package typeSystem;

import java.util.List;
import java.util.Map;
import java.util.stream.Stream;

import org.junit.jupiter.api.Test;

import core.E;
import core.OtherPackages;
import main.FrontendLogicMain;
import tools.SourceOracle;
import utils.OneOr;

public final class ParallelCallTest extends testUtils.FearlessTestBase{
  static String src(String params, String args){ return """
Num: {}
MF[A:**, B:**, R:**]: { mut #(a: A, b: B): R }
MF[A:**, B:**, C:**, R:**]: { mut #(a: A, b: B, c: C): R }
ForkJoin: {
  #[A:**, B:**, R:**](a: A, b: B, f: mut MF[A,B,R]): R -> f#(a, b);
  #[A:**, B:**, C:**, R:**](a: A, b: B, c: C, f: mut MF[A,B,C,R]): R -> f#(a, b, c);
  }
Same: { #[A:**, B:**, R:**](a: A, b: B, f: mut MF[A,B,R]): R -> f#(a, b); }
Cell: { mut .set: Num; read .get: Num; imm .id: Num; mut .self: mut Cell -> this; }
Cells: { #: mut Cell -> { .set -> Num; .get -> Num; .id -> Num } }
Fun[X:**]: { read #(x: X): Num }
Join: { #(x: mut Cell): mut MF[Num,Num,Num] -> {a, b -> x.set} }
""" + "User: { mut .own: Num -> Num; .m[X:imm,mut,Y:imm]("+params+"): Num -> "+args+"; }\n"; }
  static String of(String params, String e){
    var o= SourceOracle.debugBuilder().put(0, src(params, e)).build();
    var core= errs(() -> new FrontendLogicMain().of("base", Map.of(), o.allFiles(), OtherPackages.start(Map.of(), List.of(), -1)), o);
    var user= OneOr.of("User", core.stream().filter(l -> l.name().simpleName().equals("User")));
    var m= OneOr.of(".m", user.ms().stream().filter(mi -> mi.sig().m().s().equals(".m")));
    return String.join(" ", calls(m.e().get()).filter(c -> c.name().s().equals("#") && c.es().size() > 2).map(c -> c.isParallel().inner ? "parallel" : "in order").toList());
  }
  static <T> T errs(java.util.function.Supplier<T> s, SourceOracle o){ try{ return s.get(); } catch (core.FearlessException e){ throw new AssertionError(e.render(o)); } }
  static Stream<E.Call> calls(E e){ return Stream.concat(e instanceof E.Call c ? Stream.of(c) : Stream.of(), e.children().flatMap(ParallelCallTest::calls)); }
  static void ok(String expected, String params, String args){ strCmp(expected, of(params, "ForkJoin#("+args+", {a, b -> Num})")); }
  @Test void noVariables(){ ok("parallel", "", "Cells#.get, Cells#.get"); }
  @Test void bothRead(){ ok("parallel", "x: read Cell", "x.get, x.get"); }
  @Test void bothReadAMut(){ ok("parallel", "x: mut Cell", "x.get, x.get"); }
  @Test void bothChangeTheSame(){ ok("in order", "x: mut Cell", "x.set, x.set"); }
  @Test void oneChangesWhatTheOtherReads(){ ok("in order", "x: mut Cell", "x.set, x.get"); }
  @Test void eachChangesItsOwn(){ ok("in order", "x: mut Cell, y: mut Cell", "x.set, y.set"); }
  @Test void oneChangesAndTheOtherIsImm(){ ok("parallel", "x: mut Cell, y: Cell", "x.set, y.id"); }
  @Test void eachUsesItsIso(){ ok("parallel", "x: iso Cell, y: iso Cell", "x.set, y.set"); }
  @Test void isoAndMut(){ ok("parallel", "x: iso Cell, y: mut Cell", "x.set, y.set"); }
  @Test void aReadObjectThatEscapesAsMut(){ ok("in order", "x: mut Cell", "x.self, x.get"); }
  @Test void aHygienicVariableIsRead(){ ok("parallel", "x: mutH Cell", "x.get, x.get"); }
  @Test void aHygienicVariableIsChanged(){ ok("in order", "x: mutH Cell", "x.set, x.set"); }
  @Test void aVariableDoesNoWork(){ ok("in order", "x: mut Cell", "x, x.set"); }
  @Test void aLiteralDoesNoWork(){ strCmp("in order", of("x: mut Cell", "ForkJoin#(x.set, mut Cell{.set -> x.set; .get -> x.get; .id -> Num}, {a, b -> Num})")); }
  @Test void onlyTheOnesThatWorkCount(){ strCmp("parallel", of("x: mut Cell, y: Cell", "ForkJoin#(x.set, x, y.id, {a, b, c -> Num})")); }
  @Test void theLastLambdaCanCaptureAnything(){ strCmp("parallel", of("x: mut Cell, y: Cell", "ForkJoin#(x.set, y.id, {a, b -> x.set})")); }
  @Test void theLastArgumentThatWorksCounts(){ strCmp("in order", of("x: mut Cell, y: Cell", "ForkJoin#(x.set, y.id, Join#x)")); }
  @Test void aTypeVariableThatCanBeMut(){ ok("in order", "x: X, f: Fun[X], g: Fun[X]", "f#x, g#x"); }
  @Test void aTypeVariableThatIsImm(){ ok("parallel", "x: Y, f: Fun[Y], g: Fun[Y]", "f#x, g#x"); }
  @Test void aTypeVariableThatIsRead(){ ok("parallel", "x: read/imm X, f: Fun[read/imm X], g: Fun[read/imm X]", "f#x, g#x"); }
  @Test void captured(){ ok("in order", "x: mut Cell", "mut Cell{.set -> x.set; .get -> Num; .id -> Num}.set, x.set"); }
  @Test void nested(){ strCmp("parallel in order", of("x: mut Cell, y: Cell", "ForkJoin#(ForkJoin#(x.set, x.set, {a, b -> Num}), y.id, {a, b -> Num})")); }
  @Test void nestedInside(){ strCmp("in order parallel parallel", of("x: mut Cell, y: Cell", "ForkJoin#(ForkJoin#(x.set, y.id, {a, b -> Num}), ForkJoin#(x.set, y.id, {a, b -> Num}), {a, b -> Num})")); }
  @Test void nestedReads(){ strCmp("parallel parallel parallel", of("x: mut Cell", "ForkJoin#(ForkJoin#(x.get, x.get, {a, b -> Num}), ForkJoin#(x.get, x.get, {a, b -> Num}), {a, b -> Num})")); }
  @Test void onlyForkJoin(){ strCmp("in order", of("x: read Cell", "Same#(x.get, x.get, {a, b -> Num})")); }
}
