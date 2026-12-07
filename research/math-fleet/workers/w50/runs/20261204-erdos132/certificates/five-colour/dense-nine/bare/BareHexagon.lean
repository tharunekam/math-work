module
prelude
public import Init.Prelude
public section

namespace Erdos132.BareHexagon

structure Signed where
  pos : Nat
  neg : Nat

@[expose] def natural (n : Nat) : Signed := ⟨n,0⟩
@[expose] def difference (a b : Signed) : Signed := ⟨Nat.add a.pos b.neg,Nat.add a.neg b.pos⟩
@[expose] def plus (a b : Signed) : Signed := ⟨Nat.add a.pos b.pos,Nat.add a.neg b.neg⟩
@[expose] def times (a b : Signed) : Signed :=
  ⟨Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg),
    Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos)⟩
@[expose] def square (a : Signed) : Signed := times a a
@[expose] def unequal (a : Signed) : Bool :=
  Bool.not (Nat.beq a.pos a.neg)

structure Point where
  x : Nat
  y : Nat

@[expose] def p0 : Point := ⟨2,1⟩
@[expose] def p1 : Point := ⟨4,1⟩
@[expose] def p2 : Point := ⟨3,2⟩
@[expose] def p3 : Point := ⟨1,2⟩
@[expose] def p4 : Point := ⟨0,1⟩
@[expose] def p5 : Point := ⟨1,0⟩
@[expose] def p6 : Point := ⟨3,0⟩

@[expose] def norm (a : Point) : Signed :=
  natural (Nat.add (Nat.mul a.x a.x) (Nat.mul 3 (Nat.mul a.y a.y)))

@[expose] def dx (a b : Point) : Signed := times (natural 2) (difference (natural b.x) (natural a.x))
@[expose] def dy (a b : Point) : Signed := times (natural 6) (difference (natural b.y) (natural a.y))
@[expose] def dn (a b : Point) : Signed := difference (norm b) (norm a)
@[expose] def det (a b c d : Signed) : Signed := difference (times a d) (times b c)

/-- Evaluates the Cramer obstruction for a common squared distance of 16. -/
@[expose] def check (a b c : Point) : Bool :=
  let d := det (dx a b) (dy a b) (dx a c) (dy a c)
  let nx := det (dn a b) (dy a b) (dn a c) (dy a c)
  let ny := det (dx a b) (dn a b) (dx a c) (dn a c)
  let u := difference nx (times d (natural a.x))
  let v := difference ny (times d (natural a.y))
  unequal (difference (plus (square u) (times (natural 3) (square v))) (times (natural 16) (square d)))


/-- The centre and six vertices are given by p0 through p6, after translation
by (2,1) in the integral chart with squared form x²+3y². -/
@[expose] def allTriples : Bool :=
  Bool.and (check p0 p1 p2) (
  Bool.and (check p0 p1 p3) (
  Bool.and (check p0 p1 p4) (
  Bool.and (check p0 p1 p5) (
  Bool.and (check p0 p1 p6) (
  Bool.and (check p0 p2 p3) (
  Bool.and (check p0 p2 p4) (
  Bool.and (check p0 p2 p5) (
  Bool.and (check p0 p2 p6) (
  Bool.and (check p0 p3 p4) (
  Bool.and (check p0 p3 p5) (
  Bool.and (check p0 p3 p6) (
  Bool.and (check p0 p4 p5) (
  Bool.and (check p0 p4 p6) (
  Bool.and (check p0 p5 p6) (
  Bool.and (check p1 p2 p3) (
  Bool.and (check p1 p2 p4) (
  Bool.and (check p1 p2 p5) (
  Bool.and (check p1 p2 p6) (
  Bool.and (check p1 p3 p4) (
  Bool.and (check p1 p3 p5) (
  Bool.and (check p1 p3 p6) (
  Bool.and (check p1 p4 p5) (
  Bool.and (check p1 p4 p6) (
  Bool.and (check p1 p5 p6) (
  Bool.and (check p2 p3 p4) (
  Bool.and (check p2 p3 p5) (
  Bool.and (check p2 p3 p6) (
  Bool.and (check p2 p4 p5) (
  Bool.and (check p2 p4 p6) (
  Bool.and (check p2 p5 p6) (
  Bool.and (check p3 p4 p5) (
  Bool.and (check p3 p4 p6) (
  Bool.and (check p3 p5 p6) (
  Bool.and (check p4 p5 p6) (true)))))))))))))))))))))))))))))))))))

theorem every_triple : Eq allTriples true := rfl
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.every_triple
