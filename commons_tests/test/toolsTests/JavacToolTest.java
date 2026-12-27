package toolsTests;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.zip.ZipInputStream;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import tools.Fs;
import tools.JavacTool;

final class JavacToolTest{
  private static void compiles(Path folder){ compiles(folder, "class A{}\n", "A.class"); }
  private static void compiles(Path folder, String code, String... classes){
    var src= folder.resolve("src");
    Fs.writeUtf8(src.resolve("A.java"), code);
    var jar= folder.resolve("out").resolve("A.jar");
    Fs.ensureDir(jar.getParent());
    Fs.of(() -> JavacTool.compileTree(src, _ -> {}, jar, List.of()));
    assertEquals(List.of(classes), Fs.of(() -> entries(jar)).stream().sorted().toList());
  }
  private static List<String> entries(Path jar) throws IOException{
    try (var in= new ZipInputStream(Files.newInputStream(jar))){
      var res= new ArrayList<String>();
      for (var e= in.getNextEntry(); e != null; e= in.getNextEntry()){ res.add(e.getName()); }
      return res;
    }
  }
  @Test void apostropheInProjectFolder(@TempDir Path tmp){ compiles(tmp.resolve("it's")); }
  @Test void backslashInProjectFolder(@TempDir Path tmp){ compiles(tmp.resolve("a\\b")); }
  @Test void projectFolderWhoseNameIsNotUnicode(@TempDir Path tmp){
    compiles(NotUnicode.in(tmp));
  }
  @Test void aClassNameLongerThanAFileName(@TempDir Path tmp){
    var b= "B".repeat(200);
    var c= "C".repeat(200);
    compiles(tmp, "class A{ class "+b+"{ class "+c+"{} } }\n", "A$"+b+"$"+c+".class", "A$"+b+".class", "A.class");
  }
  @Test void managerFolderIsNextToTheProgramFolderOfTheLauncher(){
    var dir= Path.of("opt", "fearlessManaged0_002");
    assertEquals(Optional.of(dir.resolveSibling("fearless0_002")), JavacTool.managerFolderOf(dir.resolve("fearlessManaged0_002w.exe")));
    assertEquals(Optional.of(dir.resolveSibling("fearless0_002")), JavacTool.managerFolderOf(dir.resolve("bin").resolve("fearlessManaged0_002")));
    assertEquals(Optional.of(dir.resolveSibling("fearless0_002")), JavacTool.managerFolderOf(Path.of("opt", "fearlessManaged0_002.app", "Contents", "MacOS", "fearlessManaged0_002")));
    assertEquals(Optional.empty(), JavacTool.managerFolderOf(Path.of("opt", "fearless0_002", "bin", "fearless0_002")));
  }
}
