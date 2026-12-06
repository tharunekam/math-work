import Palette432Rows
import FourSixClassification

namespace Erickson432
open EricksonFamily.FourSix EricksonSevenFinite

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem failed_shift {c m h : Nat} (no : ¬(m-h∈gaps ∧ c-h∉gaps)) :
    m-h ∉ gaps ∨ c-h ∈ gaps := by
  by_cases gap : m-h∈gaps
  · exact Or.inr (Classical.byContradiction (fun miss => no ⟨gap,miss⟩))
  · exact Or.inl gap

private theorem target_lower {m : Nat} (hm : m∈targets) : 3≤m := by
  have lower : targets.all (fun j => decide (3≤j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp lower m hm)

/-- A failed admissible shift forces the full color count to be one of 432 row keys. -/
private theorem sparse_key {c m : Nat} (hm : m∈targets) (mc : m<c)
    (one : ¬(m-1∈gaps ∧ c-1∉gaps)) (two : ¬(m-2∈gaps ∧ c-2∉gaps)) : c∈targets := by
  have low := target_lower hm
  obtain ⟨j,hj,eq | eq⟩ := (shifted_iff m).mp hm
  · have gap : m-1∈gaps := by simpa [eq] using hj
    have belongs : c-1∈gaps := Classical.byContradiction (fun miss => one ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-1,belongs,Or.inl (by omega)⟩
  · have gap : m-2∈gaps := by simpa [eq] using hj
    have belongs : c-2∈gaps := Classical.byContradiction (fun miss => two ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-2,belongs,Or.inr (by omega)⟩

/-- Reduce all greater full palettes at each of the 432 target counts to four
certified cases. The finite branch uses only homogeneous coloring templates. -/
theorem dispatch {Q : Nat → Nat → Prop}
    (all77 : ∀ {c m : Nat}, m∈EricksonXorArithmetic.forbidden → m<c → Q c m)
    (sixteen : ∀ {c : Nat}, 16<c → Q c 16)
    (shift : ∀ {c m h : Nat}, 4≤c → 3≤m → m<c → (h=1 ∨ h=2) →
      c-h∉gaps → m-h∈gaps → Q c m)
    (hom : ∀ {w : Template} {c m : Nat}, Fits w c m → Q c m)
    {c m : Nat} (hm : m∈targets) (mc : m<c) : Q c m := by
  by_cases prior : m∈EricksonXorArithmetic.forbidden
  · exact all77 prior mc
  by_cases eq : m=16
  · subst m
    exact sixteen mc
  have low := target_lower hm
  by_cases one : m-1∈gaps ∧ c-1∉gaps
  · exact shift (h:=1) (by omega) low mc (Or.inl rfl) one.2 one.1
  by_cases two : m-2∈gaps ∧ c-2∉gaps
  · exact shift (h:=2) (by omega) low mc (Or.inr rfl) two.2 two.1
  have needed : requiredAt m (gaps.contains (c-1)) (gaps.contains (c-2)) = true := by
    simp [requiredAt,prior,eq]
    exact ⟨failed_shift one, failed_shift two⟩
  have bit : (rowMask c).testBit m = true := by
    rw [rowMask,Nat.testBit_mod_two_pow,mask_bit hm]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true mc, needed⟩
  obtain ⟨w,hw⟩ := sparse_cover (sparse_key hm mc one two) m bit
  exact hom hw

#print axioms dispatch
end Erickson432
