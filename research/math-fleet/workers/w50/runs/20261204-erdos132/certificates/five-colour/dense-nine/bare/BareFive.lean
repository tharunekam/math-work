module
prelude
public import Init.Prelude
public section
namespace Erdos132.FiveResidues

inductive R where
  | r0 | r1 | r2 | r3 | r4

@[expose] def add : R → R → R
  | .r0, .r0 => .r0
  | .r0, .r1 => .r1
  | .r0, .r2 => .r2
  | .r0, .r3 => .r3
  | .r0, .r4 => .r4
  | .r1, .r0 => .r1
  | .r1, .r1 => .r2
  | .r1, .r2 => .r3
  | .r1, .r3 => .r4
  | .r1, .r4 => .r0
  | .r2, .r0 => .r2
  | .r2, .r1 => .r3
  | .r2, .r2 => .r4
  | .r2, .r3 => .r0
  | .r2, .r4 => .r1
  | .r3, .r0 => .r3
  | .r3, .r1 => .r4
  | .r3, .r2 => .r0
  | .r3, .r3 => .r1
  | .r3, .r4 => .r2
  | .r4, .r0 => .r4
  | .r4, .r1 => .r0
  | .r4, .r2 => .r1
  | .r4, .r3 => .r2
  | .r4, .r4 => .r3
@[expose] def sub : R → R → R
  | .r0, .r0 => .r0
  | .r0, .r1 => .r4
  | .r0, .r2 => .r3
  | .r0, .r3 => .r2
  | .r0, .r4 => .r1
  | .r1, .r0 => .r1
  | .r1, .r1 => .r0
  | .r1, .r2 => .r4
  | .r1, .r3 => .r3
  | .r1, .r4 => .r2
  | .r2, .r0 => .r2
  | .r2, .r1 => .r1
  | .r2, .r2 => .r0
  | .r2, .r3 => .r4
  | .r2, .r4 => .r3
  | .r3, .r0 => .r3
  | .r3, .r1 => .r2
  | .r3, .r2 => .r1
  | .r3, .r3 => .r0
  | .r3, .r4 => .r4
  | .r4, .r0 => .r4
  | .r4, .r1 => .r3
  | .r4, .r2 => .r2
  | .r4, .r3 => .r1
  | .r4, .r4 => .r0
@[expose] def mul : R → R → R
  | .r0, .r0 => .r0
  | .r0, .r1 => .r0
  | .r0, .r2 => .r0
  | .r0, .r3 => .r0
  | .r0, .r4 => .r0
  | .r1, .r0 => .r0
  | .r1, .r1 => .r1
  | .r1, .r2 => .r2
  | .r1, .r3 => .r3
  | .r1, .r4 => .r4
  | .r2, .r0 => .r0
  | .r2, .r1 => .r2
  | .r2, .r2 => .r4
  | .r2, .r3 => .r1
  | .r2, .r4 => .r3
  | .r3, .r0 => .r0
  | .r3, .r1 => .r3
  | .r3, .r2 => .r1
  | .r3, .r3 => .r4
  | .r3, .r4 => .r2
  | .r4, .r0 => .r0
  | .r4, .r1 => .r4
  | .r4, .r2 => .r3
  | .r4, .r3 => .r2
  | .r4, .r4 => .r1
@[expose] def same : R → R → Bool
  | .r0, .r0 => true
  | .r0, .r1 => false
  | .r0, .r2 => false
  | .r0, .r3 => false
  | .r0, .r4 => false
  | .r1, .r0 => false
  | .r1, .r1 => true
  | .r1, .r2 => false
  | .r1, .r3 => false
  | .r1, .r4 => false
  | .r2, .r0 => false
  | .r2, .r1 => false
  | .r2, .r2 => true
  | .r2, .r3 => false
  | .r2, .r4 => false
  | .r3, .r0 => false
  | .r3, .r1 => false
  | .r3, .r2 => false
  | .r3, .r3 => true
  | .r3, .r4 => false
  | .r4, .r0 => false
  | .r4, .r1 => false
  | .r4, .r2 => false
  | .r4, .r3 => false
  | .r4, .r4 => true

structure P where
  x : R
  y : R
@[expose] def p0 : P := ⟨.r2,.r1⟩
@[expose] def p1 : P := ⟨.r4,.r1⟩
@[expose] def p2 : P := ⟨.r3,.r2⟩
@[expose] def p3 : P := ⟨.r1,.r2⟩
@[expose] def p4 : P := ⟨.r0,.r1⟩
@[expose] def p5 : P := ⟨.r1,.r0⟩
@[expose] def p6 : P := ⟨.r3,.r0⟩
@[expose] def norm (a : P) : R := add (mul a.x a.x) (mul .r3 (mul a.y a.y))
@[expose] def dx (a b : P) : R := mul .r2 (sub b.x a.x)
@[expose] def dy (a b : P) : R := sub b.y a.y
@[expose] def dn (a b : P) : R := sub (norm b) (norm a)
@[expose] def det (x y z w : R) : R := sub (mul x w) (mul y z)
@[expose] def hex (a b c : P) : R :=
  let d := det (dx a b) (dy a b) (dx a c) (dy a c)
  let nx := det (dn a b) (dy a b) (dn a c) (dy a c)
  let ny := det (dx a b) (dn a b) (dx a c) (dn a c)
  let u := sub nx (mul d a.x)
  let v := sub ny (mul d a.y)
  sub (add (mul u u) (mul .r3 (mul v v))) (mul d d)

structure C where
  a : R
  b : R
  c : R
@[expose] def unit : C := ⟨.r1,.r0,.r0⟩
@[expose] def X : C := ⟨.r0,.r1,.r0⟩
@[expose] def X2 : C := ⟨.r0,.r0,.r1⟩
@[expose] def a0 : C := ⟨.r2,.r0,.r0⟩
@[expose] def a1 : C := X
@[expose] def a2 : C := ⟨.r3,.r0,.r1⟩
@[expose] def a3 : C := ⟨.r1,.r4,.r4⟩
@[expose] def subC (u v : C) : C := ⟨sub u.a v.a,sub u.b v.b,sub u.c v.c⟩
@[expose] def addC (u v : C) : C := ⟨add u.a v.a,add u.b v.b,add u.c v.c⟩
@[expose] def mulC (u v : C) : C :=
  let d3 := add (mul u.b v.c) (mul u.c v.b)
  let d4 := mul u.c v.c
  ⟨sub (add (mul u.a v.a) d3) d4,
    sub (add (add (mul u.a v.b) (mul u.b v.a)) (mul .r2 d3)) d4,
    add (sub (add (add (mul u.a v.c) (mul u.b v.b)) (mul u.c v.a)) d3) (mul .r3 d4)⟩
@[expose] def eqC (u v : C) : Bool := Bool.and (same u.a v.a) (Bool.and (same u.b v.b) (same u.c v.c))
@[expose] def adj (u : C) : C :=
  let v := mulC u X
  let w := mulC u X2
  ⟨det v.b w.b v.c w.c,det w.b u.b w.c u.c,det u.b v.b u.c v.c⟩
@[expose] def hept (a b c d : C) (vertexCase : Bool) : Bool :=
  let u := subC d c
  let v := subC b a
  let W := addC (subC (mulC u u) (mulC (mulC u v) a)) (mulC (subC c unit) (mulC v v))
  let z := mulC W (adj W)
  match vertexCase with
  | true => eqC u v
  | false => Bool.and (Bool.not (same z.a .r0)) (Bool.and (same z.b .r0) (same z.c .r0))

@[expose] def allHex : Bool :=
  Bool.and (Bool.not (same (hex p0 p1 p2) .r0)) (
  Bool.and (Bool.not (same (hex p0 p1 p3) .r0)) (
  Bool.and (Bool.not (same (hex p0 p1 p4) .r0)) (
  Bool.and (Bool.not (same (hex p0 p1 p5) .r0)) (
  Bool.and (Bool.not (same (hex p0 p1 p6) .r0)) (
  Bool.and (Bool.not (same (hex p0 p2 p3) .r0)) (
  Bool.and (Bool.not (same (hex p0 p2 p4) .r0)) (
  Bool.and (Bool.not (same (hex p0 p2 p5) .r0)) (
  Bool.and (Bool.not (same (hex p0 p2 p6) .r0)) (
  Bool.and (Bool.not (same (hex p0 p3 p4) .r0)) (
  Bool.and (Bool.not (same (hex p0 p3 p5) .r0)) (
  Bool.and (Bool.not (same (hex p0 p3 p6) .r0)) (
  Bool.and (Bool.not (same (hex p0 p4 p5) .r0)) (
  Bool.and (Bool.not (same (hex p0 p4 p6) .r0)) (
  Bool.and (Bool.not (same (hex p0 p5 p6) .r0)) (
  Bool.and (Bool.not (same (hex p1 p2 p3) .r0)) (
  Bool.and (Bool.not (same (hex p1 p2 p4) .r0)) (
  Bool.and (Bool.not (same (hex p1 p2 p5) .r0)) (
  Bool.and (Bool.not (same (hex p1 p2 p6) .r0)) (
  Bool.and (Bool.not (same (hex p1 p3 p4) .r0)) (
  Bool.and (Bool.not (same (hex p1 p3 p5) .r0)) (
  Bool.and (Bool.not (same (hex p1 p3 p6) .r0)) (
  Bool.and (Bool.not (same (hex p1 p4 p5) .r0)) (
  Bool.and (Bool.not (same (hex p1 p4 p6) .r0)) (
  Bool.and (Bool.not (same (hex p1 p5 p6) .r0)) (
  Bool.and (Bool.not (same (hex p2 p3 p4) .r0)) (
  Bool.and (Bool.not (same (hex p2 p3 p5) .r0)) (
  Bool.and (Bool.not (same (hex p2 p3 p6) .r0)) (
  Bool.and (Bool.not (same (hex p2 p4 p5) .r0)) (
  Bool.and (Bool.not (same (hex p2 p4 p6) .r0)) (
  Bool.and (Bool.not (same (hex p2 p5 p6) .r0)) (
  Bool.and (Bool.not (same (hex p3 p4 p5) .r0)) (
  Bool.and (Bool.not (same (hex p3 p4 p6) .r0)) (
  Bool.and (Bool.not (same (hex p3 p5 p6) .r0)) (
  Bool.and (Bool.not (same (hex p4 p5 p6) .r0)) (true)))))))))))))))))))))))))))))))))))
@[expose] def allHept : Bool :=
  Bool.and (hept a0 a1 a1 a2 false) (
  Bool.and (hept a0 a1 a1 a3 false) (
  Bool.and (hept a0 a1 a2 a1 false) (
  Bool.and (hept a0 a1 a2 a3 false) (
  Bool.and (hept a0 a1 a3 a1 false) (
  Bool.and (hept a0 a1 a3 a2 false) (
  Bool.and (hept a0 a2 a1 a2 false) (
  Bool.and (hept a0 a2 a1 a3 false) (
  Bool.and (hept a0 a2 a2 a1 false) (
  Bool.and (hept a0 a2 a2 a3 false) (
  Bool.and (hept a0 a2 a3 a1 false) (
  Bool.and (hept a0 a2 a3 a2 false) (
  Bool.and (hept a0 a3 a1 a2 false) (
  Bool.and (hept a0 a3 a1 a3 false) (
  Bool.and (hept a0 a3 a2 a1 false) (
  Bool.and (hept a0 a3 a2 a3 false) (
  Bool.and (hept a0 a3 a3 a1 false) (
  Bool.and (hept a0 a3 a3 a2 false) (
  Bool.and (hept a1 a2 a1 a2 true) (
  Bool.and (hept a1 a2 a1 a3 false) (
  Bool.and (hept a1 a2 a2 a1 false) (
  Bool.and (hept a1 a2 a2 a3 false) (
  Bool.and (hept a1 a2 a3 a1 false) (
  Bool.and (hept a1 a2 a3 a2 false) (
  Bool.and (hept a1 a3 a1 a2 false) (
  Bool.and (hept a1 a3 a1 a3 true) (
  Bool.and (hept a1 a3 a2 a1 false) (
  Bool.and (hept a1 a3 a2 a3 false) (
  Bool.and (hept a1 a3 a3 a1 false) (
  Bool.and (hept a1 a3 a3 a2 false) (
  Bool.and (hept a2 a3 a1 a2 false) (
  Bool.and (hept a2 a3 a1 a3 false) (
  Bool.and (hept a2 a3 a2 a1 false) (
  Bool.and (hept a2 a3 a2 a3 true) (
  Bool.and (hept a2 a3 a3 a1 false) (
  Bool.and (hept a2 a3 a3 a2 false) (true))))))))))))))))))))))))))))))))))))

theorem hexagon_table : Eq allHex true := rfl
theorem heptagon_table : Eq allHept true := rfl
end Erdos132.FiveResidues
#print axioms Erdos132.FiveResidues.hexagon_table
#print axioms Erdos132.FiveResidues.heptagon_table
