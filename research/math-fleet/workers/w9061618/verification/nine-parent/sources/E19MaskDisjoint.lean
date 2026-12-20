import E19Select
import E19MaskKey

namespace E19MaskDisjoint
open E19Select E19MaskKey

/-- The accumulator-free reading of the exact numeric pruning predicate. -/
theorem pairwise_spec (used : Nat) (xs : List Site) :
    disjointFrom used xs ↔ (∀ a ∈ xs, a.1 &&& used = 0) ∧
      xs.Pairwise (fun a b => b.1 &&& a.1 = 0) := by
  induction xs generalizing used with
  | nil => simp [disjointFrom]
  | cons a xs ih =>
    rw [disjointFrom,ih,List.pairwise_cons]
    constructor
    · rintro ⟨ha,hall,pairs⟩
      have both (b) (hb : b ∈ xs) : b.1 &&& a.1 = 0 ∧ b.1 &&& used = 0 := by
        exact Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_left _ _ _).symm.trans (hall b hb))
      refine ⟨?_,fun b hb => (both b hb).1,pairs⟩
      intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · exact eq ▸ ha
      · exact (both b rest).2
    · rintro ⟨hall,separate,pairs⟩
      refine ⟨hall a List.mem_cons_self,?_,pairs⟩
      intro b hb
      rw [Nat.and_or_distrib_left,separate b hb,hall b (List.mem_cons_of_mem _ hb),Nat.zero_or]

/-- Two selected points have disjoint packed signatures exactly when no old row
contains both. This relates the recursion to the geometric linearity condition. -/
theorem key_disjoint (rows : List Nat) (x y : Nat) :
    key x rows &&& key y rows = 0 ↔ ∀ i, entry rows i x = true → entry rows i y = false := by
  constructor
  · intro h i hx
    have atBit := congrArg (fun n : Nat => n.testBit i) h
    simpa only [Nat.testBit_and,bit_key,hx,Bool.true_and,Nat.zero_testBit] using atBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,bit_key,Nat.zero_testBit]
    cases bx : entry rows i x with
    | false => rfl
    | true => simp [h i bx]

/-- Exact characterization of selections of the actual incidence keys. -/
theorem chosen_spec (rows : List Nat) (candidates chosen : List Site)
    (keys : ∀ a ∈ chosen, a.1 = key a.2 rows) :
    chosen ∈ select 0 candidates ↔ chosen.Sublist candidates ∧
      chosen.Pairwise (fun a b => ∀ i, entry rows i b.2 = true → entry rows i a.2 = false) := by
  rw [select_spec,pairwise_spec]
  simp only [Nat.and_zero,implies_true,true_and]
  constructor
  · rintro ⟨sub,pairs⟩
    refine ⟨sub,pairs.imp_of_mem ?_⟩
    intro a b ha hb h
    exact (key_disjoint rows b.2 a.2).mp (by simpa only [← keys b hb,← keys a ha] using h)
  · rintro ⟨sub,pairs⟩
    refine ⟨sub,pairs.imp_of_mem ?_⟩
    intro a b ha hb h
    simpa only [keys b hb,keys a ha] using (key_disjoint rows b.2 a.2).mpr h

end E19MaskDisjoint
#print axioms E19MaskDisjoint.pairwise_spec
#print axioms E19MaskDisjoint.key_disjoint
#print axioms E19MaskDisjoint.chosen_spec
