package toolsTests;

import static java.nio.charset.StandardCharsets.ISO_8859_1;
import static java.nio.charset.StandardCharsets.UTF_8;
import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import java.io.ByteArrayOutputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.util.Arrays;
import java.util.List;
import java.util.zip.CRC32;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;

import org.junit.jupiter.api.Test;

import tools.Fs;
import tools.ReadZip;
import tools.ReadZip.BadZip;

final class ReadZipTest{
  private static byte[] zip(String... names){ return zip(List.of(names).stream().map(n -> n.endsWith("/") ? "" : "content of "+n).toList(), names); }
  private static byte[] zip(List<String> contents, String... names){
    var res= new ByteArrayOutputStream();
    Fs.ofV(() -> {
      try (var z= new ZipOutputStream(res)){
        for (int i= 0; i < names.length; i += 1){
          z.putNextEntry(new ZipEntry(names[i]));
          z.write(contents.get(i).getBytes(UTF_8));
          z.closeEntry();
        }
      }
    });
    return res.toByteArray();
  }
  private static byte[] replaced(byte[] zip, String from, String to){ return new String(zip, ISO_8859_1).replace(from, to).getBytes(ISO_8859_1); }
  private static List<String> names(byte[] zip) throws BadZip{ return ReadZip.entries(zip).stream().map(ReadZip.Entry::name).toList(); }
  private static void refused(String why, byte[] zip){
    var e= assertThrows(BadZip.class, () -> { for (var n : ReadZip.entries(zip)){ ReadZip.content(zip, n); } });
    assertEquals(why, e.why+": "+e.getMessage());
  }
  private static final String notTheList= "list: it is cut or damaged: the list at its end does not match its entries";
  private static byte[] with(byte[] zip, int at, int value){
    var res= zip.clone();
    ByteBuffer.wrap(res).order(ByteOrder.LITTLE_ENDIAN).putInt(at, value);
    return res;
  }
  /// A zip with one stored entry, as a tool writes it that leaves 8 bytes for each size, and with the bigger record at its end.
  private static byte[] longSizes(byte[] content, long size){
    var crc= new CRC32();
    crc.update(content);
    var b= ByteBuffer.allocate(1000).order(ByteOrder.LITTLE_ENDIAN);
    b.putInt(0x04034b50).putShort((short)45).putShort((short)0).putShort((short)0).putInt(0x5DA10000).putInt((int)crc.getValue()).putInt(-1).putInt(-1).putShort((short)1).putShort((short)20);
    b.put((byte)'a').putShort((short)1).putShort((short)16).putLong(size).putLong(size).put(content);
    var list= b.position();
    b.putInt(0x02014b50).putShort((short)45).putShort((short)45).putShort((short)0).putShort((short)0).putInt(0x5DA10000).putInt((int)crc.getValue()).putInt(content.length).putInt(content.length).putShort((short)1).put(new byte[16]).put((byte)'a');
    var end= b.position();
    b.putInt(0x06064b50).putLong(44).putShort((short)45).putShort((short)45).putInt(0).putInt(0).putLong(1).putLong(1).putLong(end-list).putLong(list);
    b.putInt(0x07064b50).putInt(0).putLong(end).putInt(1);
    b.putInt(0x06054b50).putInt(0).putShort((short)1).putShort((short)1).putInt(end-list).putInt(list).putShort((short)0);
    return Arrays.copyOf(b.array(), b.position());
  }
  @Test void theNamesAndTheContents() throws BadZip{
    var zip= zip("a.txt", "d/", "d/b.txt", "e/");
    assertEquals(List.of("a.txt", "d/", "d/b.txt", "e/"), names(zip));
    assertArrayEquals("content of d/b.txt".getBytes(UTF_8), ReadZip.file(zip, List.of(), "d/b.txt").orElseThrow());
    assertEquals(List.of(), names(zip()));
    List.of("none", "d", "d/", "e", "").forEach(n -> { try{ assertEquals(true, ReadZip.file(zip, List.of(), n).isEmpty(), n); } catch (BadZip e){ throw new AssertionError(e); } });
  }
  @Test void aFileInAZipInAZip() throws BadZip{
    var inner= zip("c.txt");
    var res= new ByteArrayOutputStream();
    Fs.ofV(() -> { try (var z= new ZipOutputStream(res)){ z.putNextEntry(new ZipEntry("libs/b.zip")); z.write(inner); } });
    assertArrayEquals("content of c.txt".getBytes(UTF_8), ReadZip.file(res.toByteArray(), List.of("libs/b.zip"), "c.txt").orElseThrow());
    assertEquals(true, ReadZip.file(res.toByteArray(), List.of("libs/none.zip"), "c.txt").isEmpty());
  }
  @Test void aNameIsTheBytesOfTheName() throws BadZip{
    assertEquals(List.of("caf\u00C3\u00A9.txt"), names(zip("caf\u00E9.txt")));
    assertEquals("caf\u00E9.txt", ReadZip.text(ReadZip.name("caf\u00E9.txt")).orElseThrow());
    var notUtf8= replaced(zip("a.txt", "cafX.txt"), "cafX.txt", "caf\u0082.txt");
    assertEquals(List.of("a.txt", "caf\u0082.txt"), names(notUtf8));
    assertEquals(true, ReadZip.text("caf\u0082.txt").isEmpty());
    assertArrayEquals("content of cafX.txt".getBytes(UTF_8), ReadZip.file(notUtf8, List.of(), "caf\u0082.txt").orElseThrow());
  }
  @Test void aNameThatIsNotThePlaceOfAFile(){
    List.of("", "/", "/a", "a//b", ".", "..", "./a", "../a", "a/./b", "a/../b", "a/.", "a/..", "a//").forEach(n -> refused("name: it holds the name \""+n+"\"", zip(n)));
    refused("name: it holds the name \"a\0\"", zip("a\0"));
  }
  @Test void aNameTwice(){
    refused("twice: it holds the name \"a\" more than once", replaced(zip("a", "b"), "b", "a"));
    refused("twice: it holds the name \"a\" more than once", zip("a/", "a"));
  }
  @Test void aFileThatIsAlsoAFolder(){
    refused("fileAsFolder: \"a/b\" is both a file and a folder", zip("a/b", "a/b/c/d"));
    refused("fileAsFolder: \"a\" is both a file and a folder", zip("a/b/", "a"));
  }
  @Test void whatIsNotAZip(){
    for (var s : List.of("", "PK", "plain text")){ refused("notAZip: it is not a zip", s.getBytes(UTF_8)); }
    refused("notAZip: it is not a zip", ("#!/bin/sh\n"+new String(zip("a"), ISO_8859_1)).getBytes(ISO_8859_1));
  }
  @Test void aZipCutAnywhere(){
    var zip= zip("a.txt", "d/b.txt");
    for (int i= 4; i < zip.length; i += 1){ refused(notTheList, Arrays.copyOf(zip, i)); }
  }
  @Test void twoZipsOneAfterTheOther(){
    var a= new String(zip("a"), ISO_8859_1);
    refused(notTheList, (a+a).getBytes(ISO_8859_1));
    refused(notTheList, (a+new String(zip("b"), ISO_8859_1)).getBytes(ISO_8859_1));
    refused(notTheList, (a+new String(zip(), ISO_8859_1)).getBytes(ISO_8859_1));
  }
  @Test void aListWithAnotherNameThanTheEntry(){
    var s= new String(zip("a.txt"), ISO_8859_1);
    refused(notTheList, (s.substring(0, s.lastIndexOf("a.txt"))+"b.txt"+s.substring(s.lastIndexOf("a.txt")+5)).getBytes(ISO_8859_1));
  }
  @Test void sizesWrittenInEightBytes() throws BadZip{
    var zip= longSizes("hi".getBytes(UTF_8), 2);
    assertEquals(List.of("a"), names(zip));
    assertArrayEquals("hi".getBytes(UTF_8), ReadZip.file(zip, List.of(), "a").orElseThrow());
    refused(notTheList, longSizes("hi".getBytes(UTF_8), 3));
    refused(notTheList, with(zip, zip.length-10, 1));
  }
  @Test void aContentThatIsNotTheDeclaredOne(){
    var zip= longSizes("hi".getBytes(UTF_8), 2);
    refused("damaged: it is cut or damaged: the content of \"a\" is not the content that its checksum declares", replaced(zip, "hi", "ho"));
  }
}
