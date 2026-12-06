import OutsideNeighbors

/-! # Missing edges across a translate and common neighbors of an anchor pair -/

open scoped BigOperators

namespace W872StabilityGeometry

open W34Signed W34Difference W872OutsideNeighbors

private theorem difference_mem_swap {A : Finset ℕ} {x y : ℤ} :
    x - y ∈ differenceSet A ↔ y - x ∈ differenceSet A := by
  constructor <;> intro h <;>
    obtain ⟨a, ha, b, hb, he⟩ := mem_differenceSet.mp h <;>
    exact mem_differenceSet.mpr ⟨b, hb, a, ha, by omega⟩

private theorem card_filter_as_sum {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card = ∑ x ∈ s, (if p x then 1 else 0 : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hp : p a <;>
      simp [Finset.filter_insert, ha, hp, ih, Nat.add_comm]

private theorem filter_complement_cards {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hp : p a <;>
      simp [Finset.filter_insert, ha, hp, Finset.mem_filter] <;> omega

private theorem filter_card_mono {α : Type*} {s t : Finset α} (hst : s ⊆ t)
    (p : α → Prop) [DecidablePred p] : (s.filter p).card ≤ (t.filter p).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hst hs, hp⟩

/-- The total missing degree counts each unordered missing edge twice.
Any region L containing at most two neighbors of every exterior point
gives a lower bound from the edges crossing the cut B ∩ L. -/
theorem cut_missing_degree_bound {A : Finset ℕ} {B L : Finset ℤ}
    (hcap : ∀ x ∈ B, x ∉ L → (neighbors A L x).card ≤ 2) :
    2 * (B.card - (B ∩ L).card) * ((B ∩ L).card - 2) ≤
      ∑ x ∈ B, (B.filter (fun y => x - y ∉ differenceSet A)).card := by
  classical
  let C := B ∩ L
  let O := B \ L
  let bad (x y : ℤ) := x - y ∉ differenceSet A
  have hCB : C ⊆ B := fun _ hx => (Finset.mem_inter.mp hx).1
  have hCL : C ⊆ L := fun _ hx => (Finset.mem_inter.mp hx).2
  have hOB : O ⊆ B := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hdis : Disjoint O C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (hCL hy)
  have hunion : O ∪ C = B := by
    ext x
    simp only [O, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have houtcard : B.card - C.card = O.card := by
    have h := Finset.card_union_of_disjoint hdis
    rw [hunion] at h
    omega
  have hcross (x : ℤ) (hx : x ∈ O) : C.card - 2 ≤ (C.filter (bad x)).card := by
    have hsmall : (C.filter (fun y => x - y ∈ differenceSet A)).card ≤ 2 :=
      (filter_card_mono hCL _).trans (hcap x (hOB hx) (Finset.mem_sdiff.mp hx).2)
    have hsum := filter_complement_cards C (fun y => x - y ∈ differenceSet A)
    change C.card - 2 ≤ (C.filter (fun y => ¬ x - y ∈ differenceSet A)).card
    omega
  have hlower : O.card * (C.card - 2) ≤ ∑ x ∈ O, (C.filter (bad x)).card := by
    calc
      O.card * (C.card - 2) = ∑ _x ∈ O, (C.card - 2) := by simp
      _ ≤ _ := Finset.sum_le_sum hcross
  have hsym (x y : ℤ) : bad x y ↔ bad y x :=
    not_congr (difference_mem_swap (A := A) (x := x) (y := y))
  have htranspose : (∑ x ∈ O, (C.filter (bad x)).card) =
      ∑ y ∈ C, (O.filter (bad y)).card := by
    simp_rw [card_filter_as_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [hsym x y]
  have hcut : (∑ x ∈ O, (C.filter (bad x)).card) +
      (∑ y ∈ C, (O.filter (bad y)).card) ≤ ∑ x ∈ B, (B.filter (bad x)).card := by
    calc
      _ ≤ (∑ x ∈ O, (B.filter (bad x)).card) + (∑ x ∈ C, (B.filter (bad x)).card) :=
        Nat.add_le_add (Finset.sum_le_sum fun x _ => filter_card_mono hCB (bad x))
          (Finset.sum_le_sum fun x _ => filter_card_mono hOB (bad x))
      _ = _ := by rw [← Finset.sum_union hdis, hunion]
  rw [← htranspose] at hcut
  change 2 * (B.card - C.card) * (C.card - 2) ≤ ∑ x ∈ B, (B.filter (bad x)).card
  rw [houtcard, Nat.mul_assoc]
  omega

/-- Apply the cut inequality to any translate of A or its reflection. -/
theorem translate_missing_degree_bound {A : Finset ℕ} {B L : Finset ℤ} (hA : IsB3 A)
    (t : ℤ) (hL : L = A.image (fun a => t + (a : ℤ)) ∨
      L = A.image (fun a => t - (a : ℤ))) :
    2 * (B.card - (B ∩ L).card) * ((B ∩ L).card - 2) ≤
      ∑ x ∈ B, (B.filter (fun y => x - y ∉ differenceSet A)).card := by
  apply cut_missing_degree_bound
  intro x _ hx
  rcases hL with h | h
  · rw [h] at hx ⊢
    exact translate_neighbors_le_two hA hx
  · rw [h] at hx ⊢
    exact reflected_neighbors_le_two hA hx

/-- With anchors t+a and t+b, the original and reflected translates cover
all common neighbors. This includes the anchors when regarded as neighbors
of themselves, since zero is in the difference set. -/
theorem anchor_cover {A : Finset ℕ} (hA : IsB3 A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (t z : ℤ)
    (hza : z - (t + (a : ℤ)) ∈ differenceSet A)
    (hzb : z - (t + (b : ℤ)) ∈ differenceSet A) :
    z ∈ A.image (fun v => t + (v : ℤ)) ∪
      A.image (fun v => t + (a : ℤ) + (b : ℤ) - (v : ℤ)) := by
  classical
  have hs : z - (t + (b : ℤ)) ∈ leftStar A a ∪ rightStar A b := by
    rw [← difference_inter_translate hA ha hb hab]
    apply Finset.mem_inter.mpr
    exact ⟨hzb, Finset.mem_image.mpr ⟨_, hza, by dsimp; omega⟩⟩
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hs with hl | hr
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hl
    exact Or.inr (Finset.mem_image.mpr ⟨v, hv, by dsimp at he ⊢; omega⟩)
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hr
    exact Or.inl (Finset.mem_image.mpr ⟨v, hv, by dsimp at he ⊢; omega⟩)

/-- Every distinct pair at difference in D has anchors for the preceding cover. -/
theorem coordinates_of_good_pair {A : Finset ℕ} {u v : ℤ} (hne : u ≠ v)
    (huv : u - v ∈ differenceSet A) :
    ∃ t : ℤ, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ u = t + (a : ℤ) ∧ v = t + (b : ℤ) := by
  obtain ⟨a, ha, b, hb, he⟩ := mem_differenceSet.mp huv
  exact ⟨v - b, a, ha, b, hb, by intro h; rw [h] at he; omega, by omega, by omega⟩

end W872StabilityGeometry
