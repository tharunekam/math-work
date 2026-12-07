module

prelude
public import PrefixTransplant

@[expose] public section

namespace Erdos41.DilateSourceOverlap

open PrefixTransplant

/-- The integer label is the difference of the two natural offsets. -/
def Represents (p q positive negative x y : Nat) : Prop :=
  p*x + negative = q*y + positive

private theorem triple_supported {A : Nat → Prop} {a b c : Nat}
    (ha : A a) (hb : A b) (hc : A c) : Supported A [a,b,c] := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- Distinct fixed labels of p*x−q*y have at most one common source x.
Only the four output vertices must be in the B₃ set. -/
theorem unique_common_source {A : Nat → Prop} (unique : B3 A)
    {p q np nn mp mn x other y z y' z' : Nat}
    (hp : 0<p) (hq : 0<q) (different : np+mn ≠ mp+nn)
    (hy : A y) (hz : A z) (hy' : A y') (hz' : A z')
    (xn : Represents p q np nn x y) (xm : Represents p q mp mn x z)
    (tn : Represents p q np nn other y') (tm : Represents p q mp mn other z') :
    x = other := by
  unfold Represents at xn xm tn tm
  have zy : z ≠ y := by
    intro h
    subst z
    omega
  have balance : q*z + q*y' = q*z' + q*y := by omega
  rw [← Nat.mul_add, ← Nat.mul_add] at balance
  have pair := Nat.mul_left_cancel hq balance
  have perm := unique [z,y',y] [z',y,y]
    (triple_supported hz hy' hy) (triple_supported hz' hy hy) rfl rfl
    (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have hmem := perm.mem_iff.mp (show z ∈ [z,y',y] from by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hzz' : z=z' := by
    rcases hmem with he | he | he
    · exact he
    · exact (zy he).elim
    · exact (zy he).elim
  subst z'
  exact Nat.mul_left_cancel hp (by omega : p*x = p*other)

/-- On a member of the original row only the diagonal represents 3*x−2*y. -/
theorem member_diagonal {A : Nat → Prop} (unique : B3 A) {n x y : Nat}
    (hn : A n) (hx : A x) (hy : A y) (r : Represents 3 2 n 0 x y) :
    x=n ∧ y=n := by
  unfold Represents at r
  have perm := unique [x,x,x] [y,y,n]
    (triple_supported hx hx hx) (triple_supported hy hy hn) rfl rfl
    (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have hmem := perm.mem_iff.mpr (show n ∈ [y,y,n] from by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with e | e | e <;> omega

end Erdos41.DilateSourceOverlap

#print axioms Erdos41.DilateSourceOverlap.unique_common_source
#print axioms Erdos41.DilateSourceOverlap.member_diagonal
