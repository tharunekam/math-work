import SignedArea

namespace Erdos132.SignedFrontiers

open Erdos132.SignedArea Finset
open scoped Classical

variable {α : Type*}

private noncomputable def rank (S : Finset α) (u : α → ℝ) (x : α) : ℕ :=
  (S.filter fun y => u y < u x).card

private theorem rank_lt_card (S : Finset α) (u : α → ℝ) {x : α} (hx : x ∈ S) :
    rank S u x < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun rev => (lt_irrefl (u x)) (mem_filter.mp (rev hx)).2⟩

private theorem rank_mono (S : Finset α) (u : α → ℝ) {x y : α} (h : u x ≤ u y) :
    rank S u x ≤ rank S u y := by
  apply card_le_card
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hz'.trans_le h⟩

private theorem rank_strict (S : Finset α) (u : α → ℝ) {x y : α} (hx : x ∈ S)
    (h : u x < u y) : rank S u x < rank S u y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans h⟩
  · intro rev
    have hz := rev (mem_filter.mpr ⟨hx,h⟩)
    exact (lt_irrefl (u x)) (mem_filter.mp hz).2

/-- A noncrossing edge family fits in the sum of the sizes of its two endpoint
sets, less one. The endpoint sets may overlap in this counting lemma. -/
theorem edge_card (E : Finset (α × α)) (u : α → ℝ) (hu₁ : Set.InjOn u ↑(E.image Prod.fst)) (hu₂ : Set.InjOn u ↑(E.image Prod.snd))
    (order : ∀ e ∈ E, ∀ f ∈ E, u e.1 < u f.1 → u e.2 ≤ u f.2) :
    E.card ≤ (E.image Prod.fst).card + (E.image Prod.snd).card - 1 := by
  classical
  let P := E.image Prod.fst
  let Q := E.image Prod.snd
  have p (e : α × α) (he : e ∈ E) : e.1 ∈ P := mem_image_of_mem _ he
  have q (e : α × α) (he : e ∈ E) : e.2 ∈ Q := mem_image_of_mem _ he
  let code := fun e : α × α => rank P u e.1 + rank Q u e.2
  change E.card ≤ P.card + Q.card - 1
  rw [←card_range (P.card + Q.card - 1)]
  apply card_le_card_of_injOn code
  · intro e he
    apply mem_range.mpr
    have hp := rank_lt_card P u (p e he)
    have hq := rank_lt_card Q u (q e he)
    change rank P u e.1 + rank Q u e.2 < P.card + Q.card - 1
    omega
  · intro e he f hf eq
    change rank P u e.1 + rank Q u e.2 = rank P u f.1 + rank Q u f.2 at eq
    have first : e.1 = f.1 := by
      apply hu₁ (p e he) (p f hf)
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have h₁ := rank_strict P u (p e he) h
        have h₂ := rank_mono Q u (order e he f hf h)
        omega
      · have h₁ := rank_strict P u (p f hf) h
        have h₂ := rank_mono Q u (order f hf e he h)
        omega
    apply Prod.ext first
    rw [first] at eq
    apply hu₂ (q e he) (q f hf)
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h₂ := rank_strict Q u (q e he) h
      omega
    · have h₂ := rank_strict Q u (q f hf) h
      omega

private theorem bigger_left {x y u v w z : ℝ}
    (h₁ : x < u) (h₂ : y ≤ v) (hx : u < w) (hy : v < z) :
    area u v w z < area x y w z := by
  unfold area
  calc
    (w-u)*(z-v) < (w-x)*(z-v) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hy)
    _ ≤ (w-x)*(z-y) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (h₁.trans hx).le)

private theorem bigger_right {x y u v w z : ℝ}
    (hx : x < u) (hy : y < v) (h₁ : u < w) (h₂ : v ≤ z) :
    area x y u v < area x y w z := by
  unfold area
  calc
    (u-x)*(v-y) < (w-x)*(v-y) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hy)
    _ ≤ (w-x)*(z-y) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (hx.trans h₁).le)

/-- Every family of southwest-to-northeast pairs attaining the maximum signed
product has at most n−1 members. The two endpoint sets and their opposite
vertical orders are consequences of maximality. -/
theorem positive_pair_bound (A : Finset α) (E : Finset (α × α)) (u v : α → ℝ)
    (hu : Set.InjOn u ↑A) (D : ℝ)
    (upper : ∀ x ∈ A, ∀ y ∈ A, u x < u y → v x < v y →
      area (u x) (v x) (u y) (v y) ≤ D)
    (edge : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ u e.1 < u e.2 ∧ v e.1 < v e.2 ∧
      area (u e.1) (v e.1) (u e.2) (v e.2) = D) : E.card ≤ A.card - 1 := by
  classical
  have left_order (e) (he : e ∈ E) (f) (hf : f ∈ E) (h : u e.1 < u f.1) :
      v f.1 < v e.1 := by
    by_contra hn
    have hv : v e.1 ≤ v f.1 := le_of_not_gt hn
    obtain ⟨_,hf₂,hfx,hfy,hfD⟩ := edge f hf
    have large := bigger_left h hv hfx hfy
    have small := upper _ (edge e he).1 _ hf₂ (h.trans hfx) (hv.trans_lt hfy)
    linarith only [large,small,hfD]
  have right_order (e) (he : e ∈ E) (f) (hf : f ∈ E) (h : u e.2 < u f.2) :
      v f.2 < v e.2 := by
    by_contra hn
    have hv : v e.2 ≤ v f.2 := le_of_not_gt hn
    obtain ⟨he₁,_,hex,hey,heD⟩ := edge e he
    have large := bigger_right hex hey h hv
    have small := upper _ he₁ _ (edge f hf).2.1 (hex.trans h) (hey.trans_le hv)
    linarith only [large,small,heD]
  have ordered (e) (he : e ∈ E) (f) (hf : f ∈ E) (h : u e.1 < u f.1) :
      u e.2 ≤ u f.2 := by
    by_contra hn
    have k : u f.2 < u e.2 := lt_of_not_ge hn
    have p := left_order e he f hf h
    have q := right_order f hf e he k
    obtain ⟨he₁,he₂,hex,hey,heD⟩ := edge e he
    obtain ⟨hf₁,hf₂,hfx,hfy,hfD⟩ := edge f hf
    have aligned₁ := upper _ he₁ _ hf₂ (h.trans hfx) (hey.trans q)
    have aligned₂ := upper _ hf₁ _ he₂ (hfx.trans k) (p.trans hey)
    have strict := strict_monge h p k q
    linarith only [aligned₁,aligned₂,heD,hfD,strict]
  have dis : Disjoint (E.image Prod.fst) (E.image Prod.snd) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,xe⟩ := mem_image.mp hx
    obtain ⟨f,hf,xf⟩ := mem_image.mp hy
    change e.1 = x at xe
    change f.2 = x at xf
    have same := xf.trans xe.symm
    obtain ⟨_,_,hfx,hfy,_⟩ := edge f hf
    rw [same] at hfx hfy
    exact (lt_asymm hfy) (left_order f hf e he hfx)
  have inside : (E.image Prod.fst) ∪ (E.image Prod.snd) ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (edge e he).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (edge e he).2.1
  have enough := card_le_card inside
  rw [card_union_of_disjoint dis] at enough
  have h₁ : Set.InjOn u ↑(E.image Prod.fst) := hu.mono (fun _ hx => inside (mem_union_left _ hx))
  have h₂ : Set.InjOn u ↑(E.image Prod.snd) := hu.mono (fun _ hx => inside (mem_union_right _ hx))
  exact (edge_card E u h₁ h₂ ordered).trans (Nat.sub_le_sub_right enough 1)

end Erdos132.SignedFrontiers

#print axioms Erdos132.SignedFrontiers.positive_pair_bound
