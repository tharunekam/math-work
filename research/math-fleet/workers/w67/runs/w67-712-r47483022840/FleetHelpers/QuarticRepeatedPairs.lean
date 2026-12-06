import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-! Repeated colours in a fourth-rank blow-up. A 3+1 word is legal exactly
on one side of the partition, and a 2+2 word exactly across the partition. -/

namespace FleetHelpers.QuarticRepeatedPairs

variable {W : Type*} [DecidableEq W]

/-- Given two copies of a, test the other two colours. -/
def rule (s : W → Bool) (a x y : W) : Prop :=
  if x=a then y≠a ∧ s y=s a
  else if y=a then s x=s a
  else if x=y then s x≠s a
  else s x≠s y

theorem symm (s : W → Bool) (a x y : W) : rule s a x y ↔ rule s a y x := by
  by_cases hx : x=a
  · subst x
    by_cases hy : y=a <;> simp [rule,hy]
  by_cases hy : y=a
  · subst y
    simp [rule,hx]
  by_cases eq : x=y
  · subst y
    rfl
  · simp [rule,hx,hy,eq,Ne.symm eq,ne_comm]

private theorem only_two (x y z : Bool) (xy : x≠y) (xz : x≠z) : y=z := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem three_copies {s : W → Bool} {a u v : W}
    (au : rule s a a u) (av : rule s a a v) (uv : rule s a u v) : False := by
  have hu : u≠a ∧ s u=s a := by simpa [rule] using au
  have hv : v≠a ∧ s v=s a := by simpa [rule] using av
  by_cases eq : u=v
  · subst v
    simpa [rule,hu.1,hu.2] using uv
  · simpa [rule,hu.1,hv.1,eq,hu.2,hv.2] using uv

private theorem two_pairs {s : W → Bool} {a b z : W} (ab : a≠b) (za : z≠a)
    (bb : rule s a b b) (bz : rule s a b z) (az : rule s b a z) : False := by
  have sides : s b≠s a := by simpa [rule,Ne.symm ab] using bb
  by_cases eq : z=b
  · subst z
    have same : s a=s b := by simpa [rule,ab] using az
    exact sides same.symm
  have h₁ : s b≠s z := by simpa [rule,Ne.symm ab,za,Ne.symm eq] using bz
  have h₂ : s a≠s z := by simpa [rule,ab,eq,Ne.symm za] using az
  exact h₂ (only_two _ _ _ sides h₁)

/-- On five vertices with the first two colours equal, some four-subset
violates the repeated-colour rule, irrespective of the ordinary four-edges. -/
theorem no_five (s : W → Bool) (a b c d : W)
    (bc : rule s a b c) (bd : rule s a b d) (cd : rule s a c d)
    (bc' : b=c → rule s b a d) (bd' : b=d → rule s b a c)
    (cd' : c=d → rule s c a b) : False := by
  by_cases ba : b=a
  · subst b
    exact three_copies bc bd cd
  by_cases ca : c=a
  · subst c
    exact three_copies ((symm _ _ _ _).mp bc) cd bd
  by_cases da : d=a
  · subst d
    exact three_copies ((symm _ _ _ _).mp bd) ((symm _ _ _ _).mp cd) bc
  by_cases eq₁ : b=c
  · subst c
    exact two_pairs (Ne.symm ba) da bc bd (bc' rfl)
  by_cases eq₂ : b=d
  · subst d
    exact two_pairs (Ne.symm ba) ca bd bc (bd' rfl)
  by_cases eq₃ : c=d
  · subst d
    exact two_pairs (Ne.symm ca) ba cd ((symm _ _ _ _).mp bc) (cd' rfl)
  have x : s b≠s c := by simpa [rule,ba,ca,eq₁] using bc
  have y : s b≠s d := by simpa [rule,ba,da,eq₂] using bd
  have z : s c≠s d := by simpa [rule,ca,da,eq₃] using cd
  exact z (only_two _ _ _ x y)

end FleetHelpers.QuarticRepeatedPairs
