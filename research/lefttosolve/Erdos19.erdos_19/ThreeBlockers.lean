import Mathlib

open Finset

namespace W64.PairPalette

private theorem majority_complement (p q r : Prop) :
    ((¬ p ∧ ¬ q) ∨ (¬ p ∧ ¬ r) ∨ (¬ q ∧ ¬ r)) ↔
      ¬ ((p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

/-- Three linear heavy supports hit each two-point edge in exactly one
point. Its endpoint lying in at most one blocker determines the other
endpoint. At least three points are unavailable as such endpoints. -/
theorem three_heavy_blockers_bound {n : ℕ} (F : Finset (Finset (Fin n)))
    (A B C : Finset (Fin n)) (pair : ∀ e ∈ F, e.card = 2)
    (largeA : 3 ≤ A.card) (largeB : 3 ≤ B.card) (largeC : 3 ≤ C.card)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1)
    (hitsA : ∀ e ∈ F, (e ∩ A).card = 1) (hitsB : ∀ e ∈ F, (e ∩ B).card = 1)
    (hitsC : ∀ e ∈ F, (e ∩ C).card = 1) :
    F.card + 3 ≤ n := by
  classical
  let high (x : Fin n) := (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C) ∨ (x ∈ B ∧ x ∈ C)
  have orient (e : F) : ∃ u v : Fin n, e.val = {u,v} ∧ ¬ high u ∧ high v ∧
      (v ∈ A ↔ u ∉ A) ∧ (v ∈ B ↔ u ∉ B) ∧ (v ∈ C ↔ u ∉ C) := by
    obtain ⟨x,y,ne,shape⟩ := card_eq_two.mp (pair e.val e.property)
    have opposite (D : Finset (Fin n)) (one : (e.val ∩ D).card = 1) : x ∈ D ↔ y ∉ D := by
      have xe : x ∈ e.val := by simp [shape]
      have ye : y ∈ e.val := by simp [shape]
      constructor
      · intro xd yd
        exact ne (card_le_one.mp one.le x (mem_inter.mpr ⟨xe,xd⟩) y (mem_inter.mpr ⟨ye,yd⟩))
      · intro yd
        obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (e.val ∩ D).card by omega)
        have either : z = x ∨ z = y := by simpa [shape] using (mem_inter.mp hz).1
        rcases either with eqn | eqn
        · exact eqn ▸ (mem_inter.mp hz).2
        · exact (yd (eqn ▸ (mem_inter.mp hz).2)).elim
    have xa := opposite A (hitsA e.val e.property)
    have xb := opposite B (hitsB e.val e.property)
    have xc := opposite C (hitsC e.val e.property)
    have flip : high x ↔ ¬ high y := by
      dsimp only [high]
      rw [xa, xb, xc]
      exact majority_complement _ _ _
    by_cases hx : high x
    · exact ⟨y,x,shape.trans (pair_comm x y),flip.mp hx,hx,xa,xb,xc⟩
    · have hy : high y := by
        by_contra h
        exact hx (flip.mpr h)
      exact ⟨x,y,shape,hx,hy,by simpa only [not_not] using (not_congr xa).symm,
        by simpa only [not_not] using (not_congr xb).symm,
        by simpa only [not_not] using (not_congr xc).symm⟩
  choose low upper shape outside inside flagA flagB flagC using orient
  have injective : Function.Injective low := by
    intro e f eqn
    have sa : upper e ∈ A ↔ upper f ∈ A := by rw [flagA e, flagA f, eqn]
    have sb : upper e ∈ B ↔ upper f ∈ B := by rw [flagB e, flagB f, eqn]
    have sc : upper e ∈ C ↔ upper f ∈ C := by rw [flagC e, flagC f, eqn]
    have top : upper e = upper f := by
      rcases inside e with h | h | h
      · exact card_le_one.mp ab _ (mem_inter.mpr h) _ (mem_inter.mpr ⟨sa.mp h.1,sb.mp h.2⟩)
      · exact card_le_one.mp ac _ (mem_inter.mpr h) _ (mem_inter.mpr ⟨sa.mp h.1,sc.mp h.2⟩)
      · exact card_le_one.mp bc _ (mem_inter.mpr h) _ (mem_inter.mpr ⟨sb.mp h.1,sc.mp h.2⟩)
    apply Subtype.ext
    rw [shape e, shape f, eqn, top]
  have count (D : Finset (Fin n)) (big : 3 ≤ D.card) (avoid : ∀ e, low e ∉ D) :
      F.card + 3 ≤ n := by
    let f (e : F) : ↥((univ : Finset (Fin n)) \ D) := ⟨low e, mem_sdiff.mpr ⟨mem_univ _, avoid e⟩⟩
    have fi : Function.Injective f := fun _ _ eqn => injective (congrArg Subtype.val eqn)
    have lower := Fintype.card_le_of_injective f fi
    simp only [Fintype.card_coe] at lower
    have total := card_sdiff_add_card_eq_card (subset_univ D)
    simp only [card_univ, Fintype.card_fin] at total
    omega
  let U := (univ : Finset (Fin n)).filter high
  have uh (e) : upper e ∈ U := mem_filter.mpr ⟨mem_univ _, inside e⟩
  by_cases subA : U ⊆ A
  · exact count A largeA (fun e => (flagA e).mp (subA (uh e)))
  by_cases subB : U ⊆ B
  · exact count B largeB (fun e => (flagB e).mp (subB (uh e)))
  by_cases subC : U ⊆ C
  · exact count C largeC (fun e => (flagC e).mp (subC (uh e)))
  obtain ⟨a, au, aA⟩ := not_subset.mp subA
  obtain ⟨b, bu, bB⟩ := not_subset.mp subB
  obtain ⟨c, cu, cC⟩ := not_subset.mp subC
  have ha : a ∈ B ∧ a ∈ C := by simpa [high, aA] using (mem_filter.mp au).2
  have hb : b ∈ A ∧ b ∈ C := by simpa [high, bB] using (mem_filter.mp bu).2
  have nAB : a ≠ b := fun eqn => bB (eqn ▸ ha.1)
  have nAC : a ≠ c := fun eqn => cC (eqn ▸ ha.2)
  have nBC : b ≠ c := fun eqn => cC (eqn ▸ hb.2)
  have trio : ({a,b,c} : Finset (Fin n)) ⊆ U := by
    rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨au,bu,cu⟩
  have fresh : a ∉ ({b,c} : Finset (Fin n)) := by simp [nAB,nAC]
  have uc := card_le_card trio
  rw [card_insert_of_notMem fresh, card_pair nBC] at uc
  exact count U (by omega) (fun e he => outside e (mem_filter.mp he).2)

end W64.PairPalette
