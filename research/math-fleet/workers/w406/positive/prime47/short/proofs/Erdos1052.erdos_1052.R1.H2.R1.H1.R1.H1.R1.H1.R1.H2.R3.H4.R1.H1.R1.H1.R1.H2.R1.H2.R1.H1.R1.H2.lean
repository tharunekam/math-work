import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! The exact level-44 prime-103 witness below the prime-47 branch.
TheBarLab formulated the registered witness rule, W43 and W36 developed
the search, and W114 supplied the rational prices and successor lists. -/

open Finset

namespace MathFleet.W406.Finite47Child103

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  letI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 44 ∧ b = 103 ∧ c = 1 ∧ D = 2147483648 ∧ X = {19,31,43,47,103}) ∨
  (l = 43 ∧ b = 113 ∧ c = 0 ∧ D = 4294967296 ∧ X = {31,43,47,103,113}) ∨
  (l = 42 ∧ b = 127 ∧ c = 0 ∧ D = 549755813888 ∧ X = {31,43,47,103,113,127}) ∨
  (l = 43 ∧ b = 127 ∧ c = 1 ∧ D = 274877906944 ∧ X = {19,31,43,47,103,127}) ∨
  (l = 42 ∧ b = 151 ∧ c = 1 ∧ D = 2199023255552 ∧ X = {31,43,47,103,127,151}) ∨
  (l = 41 ∧ b = 191 ∧ c = 0 ∧ D = 140737488355328 ∧ X = {31,43,47,103,127,151,191}) ∨
  (l = 40 ∧ b = 751 ∧ c = 0 ∧ D = 2251799813685248 ∧ X = {31,43,103,127,151,191,751}) ∨
  (l = 41 ∧ b = 257 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,47,103,127,151,257}) ∨
  (l = 41 ∧ b = 281 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,43,103,127,151,281}) ∨
  (l = 41 ∧ b = 383 ∧ c = 0 ∧ D = 281474976710656 ∧ X = {31,43,47,103,127,151,383}) ∨
  (l = 42 ∧ b = 191 ∧ c = 0 ∧ D = 17592186044416 ∧ X = {19,31,43,47,103,127,191}) ∨
  (l = 43 ∧ b = 151 ∧ c = 1 ∧ D = 17179869184 ∧ X = {31,43,47,103,151})

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨152, 33257, 13,
        (fun f => ((if f = 31 then 1084588 else if f = 43 then 195155 else if f = 47 then 1431656 else if f = 103 then 1306256 else 1771852) : ℚ) / 536870912),
        (5651273 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128, 41896, 13,
        (fun f => ((if f = 43 then 195155 else if f = 47 then 1431656 else if f = 103 then 1306256 else if f = 113 then 37121 else 1084588) : ℚ) / 536870912),
        (25630 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨128, 84516, 13,
        (fun f => ((if f = 43 then 390310 else if f = 47 then 2863312 else if f = 103 then 2612511 else if f = 113 then 74241 else if f = 127 then 25410 else 2169176) : ℚ) / 1073741824),
        (25410 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨192, 53111, 13,
        (fun f => ((if f = 31 then 1084588 else if f = 43 then 195155 else if f = 47 then 1431656 else if f = 103 then 1306256 else if f = 127 then 20218 else 1771852) : ℚ) / 536870912),
        (3999149 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨384, 80090, 13,
        (fun f => ((if f = 43 then 1042468 else if f = 47 then 2863312 else if f = 103 then 2612511 else if f = 127 then 1412819 else if f = 151 then 444614 else 2169176) : ℚ) / 1073741824),
        (1910573 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 40 := by omega
      refine Or.inr ⟨752, 134435, 13,
        (fun f => ((if f = 31 then 4338351 else if f = 43 then 780620 else if f = 103 then 5225022 else if f = 151 then 889228 else 31949) : ℚ) / 2147483648),
        (31949 / 2147483648 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 39 := by omega
      refine Or.inr ⟨752, 162652, 13,
        (fun f => ((if f = 31 then 4338351 else if f = 43 then 780620 else if f = 103 then 5225022 else if f = 151 then 889228 else if f = 751 then 715113 else 26407) : ℚ) / 2147483648),
        (26407 / 2147483648 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 40 := by omega
      refine Or.inr ⟨258, 100174, 13,
        (fun f => ((if f = 47 then 2863312 else if f = 103 then 2612511 else if f = 127 then 21438 else if f = 151 then 444614 else if f = 257 then 522503 else 2169176) : ℚ) / 1073741824),
        (21438 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 40 := by omega
      refine Or.inr ⟨282, 96630, 13,
        (fun f => ((if f = 43 then 390310 else if f = 103 then 2612511 else if f = 127 then 22225 else if f = 151 then 444614 else if f = 281 then 1913979 else 2169176) : ℚ) / 1073741824),
        (22225 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 40 := by omega
      refine Or.inr ⟨384, 100312, 13,
        (fun f => ((if f = 43 then 390310 else if f = 47 then 2863312 else if f = 103 then 2612511 else if f = 127 then 21409 else if f = 151 then 444614 else if f = 383 then 1403585 else 2169176) : ℚ) / 1073741824),
        (21409 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨192, 72389, 13,
        (fun f => ((if f = 19 then 3543703 else if f = 31 then 2169176 else if f = 43 then 390310 else if f = 47 then 2863312 else if f = 103 then 2612511 else 29667) : ℚ) / 1073741824),
        (29667 / 1073741824 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 43711, 13,
        (fun f => ((if f = 43 then 195155 else if f = 47 then 1431656 else if f = 103 then 1306256 else if f = 151 then 222307 else 1084588) : ℚ) / 536870912),
        (5651273 / 536870912 : ℚ),
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel

end MathFleet.W406.Finite47Child103

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  MathFleet.W406.Finite47Child103.witness
