import FleetHelpers.SixMaximalPattern
import FleetHelpers.SixUniformSamples
import FleetHelpers.SixUniformCounts
import FleetHelpers.SixColorIsomorphism

namespace FleetHelpers.SixTensorClassification

open Finset FleetHelpers.SixColorMasks FleetHelpers.SixColorEncoding
open FleetHelpers.IncompletePattern FleetHelpers.SixUniformSamples
abbrev C := Fin 6

/-- Once the three omitted pairs have been numbered, a saturated equality
tensor belongs to one of the two exact finite isomorphism classes. -/
theorem aligned (p : C → C → C → Bool) (four : FourFree p)
    (s12 : ∀ i j k,p i j k=p j i k) (s23 : ∀ i j k,p i j k=p i k j)
    (paired : ∀ i j : C,hole p i j=1 ↔ i≠j ∧ i.val/2=j.val/2)
    (regular : ∀ i, IncompleteAveraging.out p weight i=1/3)
    (attains : IncompleteAveraging.score p weight=5/9) :
    ∃ t w : Nat, (t=204 ∨ t=412) ∧ Function.Bijective (relabel w) ∧
      ∀ i j k : C,p i j k=allowed t (relabel w i).val (relabel w j).val (relabel w k).val := by
  let m := Encode p
  let Q (i j k : C) := allowed m i.val j.val k.val
  have hm : m<4096 := encode_lt p
  have dirs := SixMaximalPattern.repeated p four s12 s23 paired
  have goodDegree : balanced m=true := balanced_of p m dirs regular
  have pc : count p=120 := by
    have x := scaling p
    rw [attains] at x
    have realCount : (count p:ℝ)=120 := by linarith only [x]
    exact_mod_cast realCount
  have qc : count Q=120 := (count_word m).trans (SixUniformSize.size m hm goodDegree)
  have max := equal_of_count p Q (SixMaximalPattern.below p four s12 s23 paired) (pc.trans qc.symm)
  have qfree : FourFree Q := max ▸ four
  have legal : good m=true := by simp [good,goodDegree,safe_of m qfree]
  obtain ⟨w,chosen⟩ := two_types m hm legal
  have conclusion (t : Nat) (id : t=204 ∨ t=412) (iso : Iso m t w) :
      (t=204 ∨ t=412) ∧ Function.Bijective (relabel w) ∧
      ∀ i j k : C,p i j k=allowed t (relabel w i).val (relabel w j).val (relabel w k).val :=
    ⟨id,⟨fun _ _ h => iso.1 _ _ h,iso.2.1⟩,fun i j k => by rw [max]; exact iso.2.2 i j k⟩
  rcases chosen with one | two
  · exact ⟨204,w,conclusion 204 (Or.inl rfl) one⟩
  · exact ⟨412,w,conclusion 412 (Or.inr rfl) two⟩

#print axioms aligned
end FleetHelpers.SixTensorClassification
