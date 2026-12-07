import W51StripAutomaton
import Ruliology.CellularAutomata.Rule30ShieldDiodeMixtures

/-! A lower bound on the number of ruled-out periodic words at every length.
The strip-soundness and masked-Jen exclusion theorem are from the sponsor's
Rule30ShieldDiodeMixtures. The 120 productive observer states and the
weighted counting certificate in W51StripAutomaton are specific to this construction. -/
namespace W51.SponsorStripLanguage

open Ruliology.CellularAutomata
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips
open Rule30ShieldDiodeMixtures
open W51.StripAutomaton

private theorem legal_steps : ∀ (s : State) (a : Bool), jump s a ≠ dead →
    fsub (fimageW 6 [a] (node s).mask) (node (jump s a)).mask=true ∧
    funiqueW 6 [a] (node s).mask=true := by decide +kernel

private theorem within_full : ∀ s : State, fsub (node s).mask (fullSet 6)=true := by decide +kernel

private theorem reads_deterministically (s : State) (v : List Bool) (good : accepts s v=true) :
    BlockDet 6 (node s).mask (fullSet 6) v := by
  induction v generalizing s with
  | nil =>
    refine ⟨fun _ => false,fun x i t r enc inside _ => ?_⟩
    exact ⟨⟨r,by simpa using enc,fsub_spec (within_full s) inside⟩,by simp⟩
  | cons a v ih =>
    have both := Bool.and_eq_true_iff.mp good
    have live : jump s a≠dead := of_decide_eq_true both.1
    obtain ⟨sub,unique⟩ := legal_steps s a live
    exact blockDet_append (u:=[a]) (blockDet_of_funiqueW (by decide) sub unique) (ih _ both.2)

def blackPrefix : List Bool := List.replicate 9 true

private theorem prefix_forces : BlockDet 6 (fullSet 6) (node 0).mask blackPrefix :=
  blockDet_of_funiqueW (by decide) (by decide +kernel) (by decide +kernel)

theorem left_finite_excluded (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (vacuum : ∀ j, j<lo → x j=false) {v : List Bool} (ok : accepts 0 v=true) :
    ¬ Rule30FiniteStrips.EventuallyWord x i (blackPrefix++v) := by
  have det := blockDet_append prefix_forces (reads_deterministically 0 v ok)
  have empty : BlockMaps 6 (fullSet 6) (fullSet 6) [] := by
    exact blockMaps_of_fsub (fsub_self _)
  exact not_eventuallyWord_of_capture_and_det (k:=0) edge vacuum i (by simp [blackPrefix] <;> omega) empty det

theorem singleton_excluded {v : List Bool} (ok : accepts 0 v=true) :
    ¬ Rule30StripCertificates.EventuallyWord (blackPrefix++v) :=
  not_eventuallyWord_center_of_leftFinite fun x lo edge vacuum i => left_finite_excluded x lo i edge vacuum ok

/-- At length n+9, this finite list has pairwise distinct entries, at
least (3/2)^n/4 entries, and every entry is excluded at the singleton center. -/
theorem many_excluded (n : Nat) : ∃ ws : List (List Bool), ws.Nodup ∧
    3^n≤4*(2^n*ws.length) ∧ ∀ w∈ws, w.length=n+9 ∧ ¬Rule30StripCertificates.EventuallyWord w := by
  refine ⟨(words n 0).map (blackPrefix++·),?_,by simpa using many_words n,?_⟩
  · apply List.pairwise_map.mpr
    exact (words_nodup n 0).imp (fun ne eq => ne ((List.append_right_inj blackPrefix).mp eq))
  · intro w mem
    obtain ⟨v,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨len,ok⟩ := words_spec n 0 member
    have prefixLength : blackPrefix.length = 9 := rfl
    exact ⟨by rw [List.length_append,prefixLength,len]; omega,singleton_excluded ok⟩

#print axioms left_finite_excluded
#print axioms singleton_excluded
#print axioms many_excluded
end W51.SponsorStripLanguage
