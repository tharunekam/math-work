import Mathlib

namespace Erdos552

open scoped Classical

private theorem triangle_capacity_partition {V E I L : Type*}
    [DecidableEq V] [DecidableEq E]
    (label : V → I → L) (u v : E → V) (color : E → I)
    (W : Finset V) (F : Finset E) (i : I) (a : L)
    (hends : ∀ e ∈ F, u e ∈ W ∧ v e ∈ W)
    (hflip : ∀ e ∈ F, ∀ j, label (u e) j ≠ label (v e) j ↔ j = color e)
    (hmatch : ∀ e ∈ F, ∀ e' ∈ F, color e = color e' →
      (u e = u e' ∨ u e = v e' ∨ v e = u e' ∨ v e = v e') → e = e') :
    let P : V → Prop := fun x => label x i = a
    let W0 := W.filter P
    let W1 := W.filter (fun x => ¬ P x)
    let F0 := F.filter (fun e => P (u e) ∧ P (v e))
    let F1 := F.filter (fun e => ¬ P (u e) ∧ ¬ P (v e))
    let C := F.filter (fun e => (P (u e) ∧ ¬ P (v e)) ∨ (¬ P (u e) ∧ P (v e)))
    C.card ≤ W0.card ∧ C.card ≤ W1.card ∧
      F0.card + F1.card + C.card = F.card ∧ W0.card + W1.card = W.card := by
  classical
  dsimp only
  let P : V → Prop := fun x => label x i = a
  let W0 := W.filter P
  let W1 := W.filter (fun x => ¬ P x)
  let F0 := F.filter (fun e => P (u e) ∧ P (v e))
  let F1 := F.filter (fun e => ¬ P (u e) ∧ ¬ P (v e))
  let C := F.filter (fun e => (P (u e) ∧ ¬ P (v e)) ∨ (¬ P (u e) ∧ P (v e)))
  change C.card ≤ W0.card ∧ C.card ≤ W1.card ∧
    F0.card + F1.card + C.card = F.card ∧ W0.card + W1.card = W.card
  have hcol : ∀ e ∈ C, color e = i := by
    intro e he
    obtain ⟨heF, hcut⟩ := Finset.mem_filter.mp he
    have hd : label (u e) i ≠ label (v e) i := by
      intro heq
      change (label (u e) i = a ∧ label (v e) i ≠ a) ∨
        (label (u e) i ≠ a ∧ label (v e) i = a) at hcut
      rw [heq] at hcut
      tauto
    exact ((hflip e heF i).mp hd).symm
  let l : E → V := fun e => if P (u e) then u e else v e
  let r : E → V := fun e => if P (u e) then v e else u e
  have hlmap : Set.MapsTo l (C : Set E) (W0 : Set V) := by
    intro e he
    obtain ⟨heF, hcut⟩ := Finset.mem_filter.mp (show e ∈ C from he)
    obtain ⟨hu, hv⟩ := hends e heF
    change l e ∈ W0
    rcases hcut with h | h
    · exact Finset.mem_filter.mpr ⟨by simpa [l, h.1] using hu, by simp [l, h.1]⟩
    · exact Finset.mem_filter.mpr ⟨by simpa [l, h.1] using hv, by simp [l, h.1, h.2]⟩
  have hrmap : Set.MapsTo r (C : Set E) (W1 : Set V) := by
    intro e he
    obtain ⟨heF, hcut⟩ := Finset.mem_filter.mp (show e ∈ C from he)
    obtain ⟨hu, hv⟩ := hends e heF
    change r e ∈ W1
    rcases hcut with h | h
    · exact Finset.mem_filter.mpr ⟨by simpa [r, h.1] using hv, by simp [r, h.1, h.2]⟩
    · exact Finset.mem_filter.mpr ⟨by simpa [r, h.1] using hu, by simp [r, h.1]⟩
  have hlinj : Set.InjOn l (C : Set E) := by
    intro e he e' he' heq
    have heC : e ∈ C := he
    have he'C : e' ∈ C := he'
    apply hmatch e (Finset.mem_filter.mp heC).1 e' (Finset.mem_filter.mp he'C).1
      ((hcol e heC).trans (hcol e' he'C).symm)
    dsimp only [l] at heq
    split_ifs at heq <;> tauto
  have hrinj : Set.InjOn r (C : Set E) := by
    intro e he e' he' heq
    have heC : e ∈ C := he
    have he'C : e' ∈ C := he'
    apply hmatch e (Finset.mem_filter.mp heC).1 e' (Finset.mem_filter.mp he'C).1
      ((hcol e heC).trans (hcol e' he'C).symm)
    dsimp only [r] at heq
    split_ifs at heq <;> tauto
  have h0 : C.card ≤ W0.card := Finset.card_le_card_of_injOn l hlmap hlinj
  have h1 : C.card ≤ W1.card := Finset.card_le_card_of_injOn r hrmap hrinj
  have hW : W0.card + W1.card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) P
  let X := F.filter (fun e => P (u e) ∧ ¬ P (v e))
  let Y := F.filter (fun e => ¬ P (u e) ∧ P (v e))
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro e hx hy
    exact (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hx).2.1
  have hC : C = X ∪ Y := by
    ext e
    simp only [C, X, Y, Finset.mem_filter, Finset.mem_union]
    tauto
  have hCcard : C.card = X.card + Y.card := by
    rw [hC, Finset.card_union_of_disjoint hXY]
  have hL : F0.card + X.card = (F.filter (fun e => P (u e))).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun e => P (u e))) (fun e => P (v e))
    simpa only [Finset.filter_filter, F0, X] using h
  have hR : Y.card + F1.card = (F.filter (fun e => ¬ P (u e))).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun e => ¬ P (u e))) (fun e => P (v e))
    simpa only [Finset.filter_filter, Y, F1] using h
  have hF := Finset.card_filter_add_card_filter_not (s := F) (fun e => P (u e))
  exact ⟨h0, h1, by omega, hW⟩

theorem triangle_colored_matching_capacity {V E I L : Type*}
    [DecidableEq V] [DecidableEq E]
    (label : V → I → L) (u v : E → V) (color : E → I)
    (cap : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ cap n)
    (hsplit : ∀ a b c : ℕ, c ≤ a → c ≤ b →
      cap a + cap b + (c : ℝ) ≤ cap (a + b)) :
    ∀ (F : Finset E) (W : Finset V),
      (∀ e ∈ F, u e ∈ W ∧ v e ∈ W) →
      (∀ e ∈ F, ∀ j, label (u e) j ≠ label (v e) j ↔ j = color e) →
      (∀ e ∈ F, ∀ e' ∈ F, color e = color e' →
        (u e = u e' ∨ u e = v e' ∨ v e = u e' ∨ v e = v e') → e = e') →
      (F.card : ℝ) ≤ cap W.card := by
  classical
  intro F
  refine Finset.strongInductionOn F ?_
  intro F ih W hends hflip hmatch
  by_cases hF : F = ∅
  · simpa [hF] using hnonneg W.card
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
  let i := color e0
  let P : V → Prop := fun x => label x i = label (u e0) i
  let W0 := W.filter P
  let W1 := W.filter (fun x => ¬ P x)
  let F0 := F.filter (fun e => P (u e) ∧ P (v e))
  let F1 := F.filter (fun e => ¬ P (u e) ∧ ¬ P (v e))
  let C := F.filter (fun e => (P (u e) ∧ ¬ P (v e)) ∨ (¬ P (u e) ∧ P (v e)))
  have hp0 : P (u e0) := rfl
  have hp1 : ¬ P (v e0) := by
    intro h
    have hd := (hflip e0 he0 i).mpr rfl
    exact hd h.symm
  have hS0 : F0 ⊂ F := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨e0, he0, by intro h; exact hp1 (Finset.mem_filter.mp h).2.2⟩
  have hS1 : F1 ⊂ F := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨e0, he0, by intro h; exact (Finset.mem_filter.mp h).2.1 hp0⟩
  have h0 := ih F0 hS0 W0
    (by
      intro e he
      obtain ⟨hef, hu, hv⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨(hends e hef).1, hu⟩,
        Finset.mem_filter.mpr ⟨(hends e hef).2, hv⟩⟩)
    (by intro e he; exact hflip e (Finset.mem_filter.mp he).1)
    (by
      intro e he e' he' hc h
      exact hmatch e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 hc h)
  have h1 := ih F1 hS1 W1
    (by
      intro e he
      obtain ⟨hef, hu, hv⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_filter.mpr ⟨(hends e hef).1, hu⟩,
        Finset.mem_filter.mpr ⟨(hends e hef).2, hv⟩⟩)
    (by intro e he; exact hflip e (Finset.mem_filter.mp he).1)
    (by
      intro e he e' he' hc h
      exact hmatch e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 hc h)
  have hpart := triangle_capacity_partition label u v color W F i (label (u e0) i) hends hflip hmatch
  change C.card ≤ W0.card ∧ C.card ≤ W1.card ∧
    F0.card + F1.card + C.card = F.card ∧ W0.card + W1.card = W.card at hpart
  obtain ⟨hc0, hc1, hcardF, hcardW⟩ := hpart
  have hcap := hsplit W0.card W1.card C.card hc0 hc1
  rw [hcardW] at hcap
  have hcast : (F0.card : ℝ) + (F1.card : ℝ) + (C.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast hcardF
  linarith

#print axioms Erdos552.triangle_colored_matching_capacity

end Erdos552
