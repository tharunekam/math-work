module
prelude
public import Init.Prelude
public section

namespace Erdos132.BareHeptagon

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


@[expose] def equal (a b : Signed) : Bool :=
  Nat.beq (Nat.add a.pos b.neg) (Nat.add b.pos a.neg)

structure Cubic where
  a : Signed
  b : Signed
  c : Signed

@[expose] def zero : Signed := natural 0
@[expose] def one : Signed := natural 1
@[expose] def unit : Cubic := ⟨one, zero, zero⟩
@[expose] def X : Cubic := ⟨zero, one, zero⟩
@[expose] def X2 : Cubic := ⟨zero, zero, one⟩
@[expose] def a0 : Cubic := ⟨natural 2,zero,zero⟩
@[expose] def a1 : Cubic := X
@[expose] def a2 : Cubic := ⟨Signed.mk 0 2,zero,one⟩
@[expose] def a3 : Cubic := ⟨one,Signed.mk 0 1,Signed.mk 0 1⟩

@[expose] def add (u v : Cubic) : Cubic := ⟨plus u.a v.a,plus u.b v.b,plus u.c v.c⟩
@[expose] def sub (u v : Cubic) : Cubic := ⟨difference u.a v.a,difference u.b v.b,difference u.c v.c⟩

/-- Multiplication modulo X³+X²−2X−1. -/
@[expose] def mul (u v : Cubic) : Cubic :=
  let d3 := plus (times u.b v.c) (times u.c v.b)
  let d4 := times u.c v.c
  ⟨difference (plus (times u.a v.a) d3) d4,
    difference (plus (plus (times u.a v.b) (times u.b v.a)) (times (natural 2) d3)) d4,
    plus (difference (plus (plus (times u.a v.c) (times u.b v.b)) (times u.c v.a)) d3)
       (times (natural 3) d4)⟩

@[expose] def eql (u v : Cubic) : Bool := Bool.and (equal u.a v.a) (Bool.and (equal u.b v.b) (equal u.c v.c))

@[expose] def adj (u : Cubic) : Cubic :=
  let v := mul u X
  let w := mul u X2
  ⟨difference (times v.b w.c) (times w.b v.c),
    difference (times w.b u.c) (times u.b w.c),
    difference (times u.b v.c) (times v.b u.c)⟩

/-- Either the eliminated radial parameter is one, or the residual times
its adjugate is an explicitly certified nonzero integer. -/
@[expose] def audit (a b c d : Cubic) (value : Signed) : Bool :=
  let u := sub d c
  let v := sub b a
  let P := add (sub (mul u u) (mul (mul u v) a)) (mul (sub c unit) (mul v v))
  Bool.or (eql u v) (Bool.and (unequal value) (eql (mul P (adj P)) (Cubic.mk value zero zero)))


@[expose] def allCases : Bool :=
  Bool.and (audit a0 a1 a1 a2 (Signed.mk 49 0)) (
  Bool.and (audit a0 a1 a1 a3 (Signed.mk 0 343)) (
  Bool.and (audit a0 a1 a2 a1 (Signed.mk 392 0)) (
  Bool.and (audit a0 a1 a2 a3 (Signed.mk 49 0)) (
  Bool.and (audit a0 a1 a3 a1 (Signed.mk 1421 0)) (
  Bool.and (audit a0 a1 a3 a2 (Signed.mk 49 0)) (
  Bool.and (audit a0 a2 a1 a2 (Signed.mk 1421 0)) (
  Bool.and (audit a0 a2 a1 a3 (Signed.mk 49 0)) (
  Bool.and (audit a0 a2 a2 a1 (Signed.mk 0 343)) (
  Bool.and (audit a0 a2 a2 a3 (Signed.mk 49 0)) (
  Bool.and (audit a0 a2 a3 a1 (Signed.mk 49 0)) (
  Bool.and (audit a0 a2 a3 a2 (Signed.mk 392 0)) (
  Bool.and (audit a0 a3 a1 a2 (Signed.mk 49 0)) (
  Bool.and (audit a0 a3 a1 a3 (Signed.mk 392 0)) (
  Bool.and (audit a0 a3 a2 a1 (Signed.mk 49 0)) (
  Bool.and (audit a0 a3 a2 a3 (Signed.mk 1421 0)) (
  Bool.and (audit a0 a3 a3 a1 (Signed.mk 49 0)) (
  Bool.and (audit a0 a3 a3 a2 (Signed.mk 0 343)) (
  Bool.and (audit a1 a2 a1 a2 (Signed.mk 0 0)) (
  Bool.and (audit a1 a2 a1 a3 (Signed.mk 49 0)) (
  Bool.and (audit a1 a2 a2 a1 (Signed.mk 49 0)) (
  Bool.and (audit a1 a2 a2 a3 (Signed.mk 49 0)) (
  Bool.and (audit a1 a2 a3 a1 (Signed.mk 0 637)) (
  Bool.and (audit a1 a2 a3 a2 (Signed.mk 49 0)) (
  Bool.and (audit a1 a3 a1 a2 (Signed.mk 49 0)) (
  Bool.and (audit a1 a3 a1 a3 (Signed.mk 0 0)) (
  Bool.and (audit a1 a3 a2 a1 (Signed.mk 49 0)) (
  Bool.and (audit a1 a3 a2 a3 (Signed.mk 49 0)) (
  Bool.and (audit a1 a3 a3 a1 (Signed.mk 49 0)) (
  Bool.and (audit a1 a3 a3 a2 (Signed.mk 0 637)) (
  Bool.and (audit a2 a3 a1 a2 (Signed.mk 0 637)) (
  Bool.and (audit a2 a3 a1 a3 (Signed.mk 49 0)) (
  Bool.and (audit a2 a3 a2 a1 (Signed.mk 49 0)) (
  Bool.and (audit a2 a3 a2 a3 (Signed.mk 0 0)) (
  Bool.and (audit a2 a3 a3 a1 (Signed.mk 49 0)) (
  Bool.and (audit a2 a3 a3 a2 (Signed.mk 49 0)) (true))))))))))))))))))))))))))))))))))))

theorem all_pairs : Eq allCases true := rfl
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.all_pairs
