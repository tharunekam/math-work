module
prelude
public import Init.Data.Nat.Lemmas
public import Lean.Elab.Tactic.Omega
public import Init.TacticsExtra

@[expose] public section
namespace Erdos41.CubicPeakSuffix

/-- A single cubic price peak controls the entire terminal segment of
a prefix. The proportion is exact, including both endpoint ranks. -/
theorem suffix (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j)
    (i p q d e : Nat) (qpos : 0<q) (fit : e*(q+p)^3≤d*q^3)
    (peak : d*i^3<e*a i) :
    let n := i+i*p/q
    p*n≤(q+p)*(n-i+1) ∧ ∀j,i≤j → j≤n → j^3<a j := by
  let x := i*p/q
  have rem := Nat.mod_lt (i*p) qpos
  have div := Nat.mod_add_div (i*p) q
  change i*p%q+q*x=i*p at div
  have quota : i*p<q*x+q := by omega
  have capacity : q*x≤p*i := by rw [Nat.mul_comm p i]; omega
  change p*(i+x)≤(q+p)*(i+x-i+1) ∧ _
  constructor
  · have drop : i+x-i=x := by omega
    rw [drop,Nat.mul_add,Nat.add_mul,Nat.mul_succ,Nat.mul_succ,Nat.mul_comm p i]
    omega
  intro j lower upper
  have scale : q*j≤(q+p)*i := by
    calc q*j ≤ q*(i+x) := Nat.mul_le_mul_left _ upper
         _ ≤ (q+p)*i := by rw [Nat.mul_add,Nat.add_mul]; exact Nat.add_le_add_left capacity _
  have cmp : q^3*(e*j^3)≤q^3*(d*i^3) := by
    calc q^3*(e*j^3) = e*(q*j)^3 := by rw [Nat.mul_pow]; ac_rfl
         _ ≤ e*((q+p)*i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 3)
         _ = (e*(q+p)^3)*i^3 := by rw [Nat.mul_pow]; ac_rfl
         _ ≤ (d*q^3)*i^3 := Nat.mul_le_mul_right _ fit
         _ = q^3*(d*i^3) := by ac_rfl
  have point := Nat.le_of_mul_le_mul_left cmp (Nat.pow_pos qpos)
  by_cases small : a j≤j^3
  · have opposite := Nat.mul_le_mul_left e (Nat.le_trans (mono i j lower) small)
    omega
  · omega

end Erdos41.CubicPeakSuffix
#print axioms Erdos41.CubicPeakSuffix.suffix
