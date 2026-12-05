import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Basic

namespace MathFleet.W104.GoldGround

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem even_positions {a c : G} (ha : a ≠ 0) (hc : c ≠ 0) :
    ({a+a, a+c} : Finset G) = {0,c} ↔ a+a=c ∧ a+c=0 := by
  constructor
  · intro h
    have hcand : a+c ∈ ({0,c} : Finset G) := by rw [← h]; simp
    have hz : a+c=0 := by
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hcand :
        a+c=0 ∨ a+c=c) with hz | hh
      · exact hz
      · exact (ha ((add_left_inj c).mp (hh.trans (zero_add c).symm))).elim
    have hmem : c ∈ ({a+a,a+c} : Finset G) := by rw [h]; simp
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem :
      c=a+a ∨ c=a+c) with hh | hh
    · exact ⟨hh.symm,hz⟩
    · exact (hc (hh.trans hz)).elim
  · rintro ⟨hh,hz⟩
    rw [hh,hz,Finset.pair_comm]

theorem paired_extra {a c : G} :
    (a+a=c ∧ a+c=0) ↔ (c+c=a ∧ c+a=0) := by
  constructor
  · rintro ⟨h, hz⟩
    refine ⟨?_, by rwa [add_comm]⟩
    calc
      c+c = (a+a)+c := congrArg (fun v => v+c) h.symm
      _ = a+(a+c) := add_assoc _ _ _
      _ = a := by rw [hz, add_zero]
  · rintro ⟨h, hz⟩
    refine ⟨?_, by rwa [add_comm]⟩
    calc
      a+a = (c+c)+a := congrArg (fun v => v+a) h.symm
      _ = c+(c+a) := add_assoc _ _ _
      _ = c := by rw [hz, add_zero]

theorem parity_of_positions [Fintype G] {a c : G}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c)
    (P : G → Prop) [DecidablePred P]
    (support : ∀ k, P k ↔ k=0 ∨ ((k=a ∨ k=c) ∧ (a+a=c ∧ a+c=0))) :
    (Finset.univ.filter P).card % 2 = 1 := by
  classical
  by_cases h : a+a=c ∧ a+c=0
  · have he : Finset.univ.filter P = {0,a,c} := by
      ext x
      simp [support,h,or_assoc]
    rw [he]
    simp [Ne.symm ha,Ne.symm hc,hac]
  · have he : Finset.univ.filter P = {0} := by
      ext x
      simp [support,h]
    rw [he]
    decide

#print axioms even_positions
#print axioms paired_extra
#print axioms parity_of_positions
end MathFleet.W104.GoldGround
