import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BealCM

/-- In every quotient of the golden-integer ring, the eighth power and its
conjugate remain explicit. Their two differences from one have product −45. -/
theorem golden_unit_eighth {R : Type*} [CommRing R] (w : R) (hw : w^2=w+1) :
    w^8=21*w+13 ∧ (1-w)^8=34-21*w ∧ (w^8-1)*((1-w)^8-1)= -45 := by
  have h₁ : w^8=21*w+13 := by
    linear_combination (w^6+w^5+2*w^4+3*w^3+5*w^2+8*w+13)*hw
  have hw' : (1-w)^2=(1-w)+1 := by linear_combination hw
  have h₂ : (1-w)^8=34-21*w := by
    linear_combination ((1-w)^6+(1-w)^5+2*(1-w)^4+3*(1-w)^3
      +5*(1-w)^2+8*(1-w)+13)*hw'
  refine ⟨h₁,h₂,?_⟩
  rw [h₁,h₂]
  linear_combination -441*hw

/-- A single nontrivial local mixed-weight character at a split p would
force a residue of the golden unit to be one. Its norm prohibits this.
The same statement applies after any further finite residue-field extension. -/
theorem golden_unit_forbids_mixed_weight {k : Type*} [Field k]
    (p : ℕ) [CharP k p] (hp : 113≤p) (w : k) (hw : w^2=w+1) :
    w^8≠1 ∧ (1-w)^8≠1 := by
  have h₄₅ : (45:k)≠0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k p 45).mp h
    have := Nat.le_of_dvd (by decide : 0<45) hd
    omega
  have hn := (golden_unit_eighth w hw).2.2
  constructor <;> intro h <;> rw [h] at hn <;> apply h₄₅
  · linear_combination hn
  · linear_combination hn

/-- The golden eighth power is congruent to one at both primes allowed by
the tame conductor. At 3 this is the order-eight residue identity. At the
ramified prime over 5 the repeated root is 1/2. -/
theorem golden_unit_tame_residues {k : Type*} [Field k] (w : k) (hw : w^2=w+1) :
    ((3:k)=0 → w^8=1) ∧ ((5:k)=0 → w^8=1) := by
  obtain ⟨h₁,_,_⟩ := golden_unit_eighth w hw
  constructor
  · intro h
    linear_combination h₁+(7*w+4)*h
  · intro h
    have hh : (2*w-1)^2=0 := by linear_combination 4*hw+h
    have he : 2*w=1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    linear_combination h₁+8*he+(w+4)*h

#print axioms golden_unit_eighth
#print axioms golden_unit_forbids_mixed_weight
#print axioms golden_unit_tame_residues
end BealCM
