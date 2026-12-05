import W69Rectangle
import W69Differences

/-! # Rectangle covers of a positional cut in a Sidon set -/

namespace W69Cut

/-- A cover of the accepted entries of a `P × Q` positional cut by any finite
family of all-one rectangles. Overlap between rectangles is allowed. -/
theorem rectangle_cover_bound {ι : Type*} (I : Finset ι) (P Q : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (F : Finset ℕ) (hs : IsSidon (F : Set ℕ))
    (rows : ι → Set (Fin P)) (cols : ι → Set (Fin Q))
    (cover : ∀ x, x ∈ F ↔ ∃ i ∈ I, ∃ p ∈ rows i, ∃ q ∈ cols i,
      x = Q * p.val + q.val) :
    F.card ^ 2 ≤ I.card * (F.card + 2 * (P+Q-2)) := by
  classical
  have stars (i : ι) (hi : i ∈ I) :
      (rows i).Subsingleton ∨ (cols i).Subsingleton := by
    let S : Set ℕ := Fin.val '' rows i
    let T : Set ℕ := Fin.val '' cols i
    have h := W69Rectangle.weighted_factor_subsingleton (S := S) (T := T) hs hQ (by
      rintro _ ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
      exact (cover _).mpr ⟨i,hi,p,hp,q,hq,rfl⟩)
    rcases h with h | h
    · left
      intro p hp p' hp'
      exact Fin.ext (h (Set.mem_image_of_mem Fin.val hp) (Set.mem_image_of_mem Fin.val hp'))
    · right
      intro q hq q' hq'
      exact Fin.ext (h (Set.mem_image_of_mem Fin.val hq) (Set.mem_image_of_mem Fin.val hq'))
  let select (x : ℕ) (hx : x ∈ F) := ((cover x).mp hx).choose
  let W (i : ι) := F.filter fun x => ∃ hx : x ∈ F, select x hx = i
  have sub : ∀ i ∈ I, W i ⊆ F := fun _ _ _ hx => (Finset.mem_filter.mp hx).1
  have disj : (I : Set ι).PairwiseDisjoint W := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨_,hu,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hv,hf⟩ := Finset.mem_filter.mp hj
    exact hij (he.symm.trans hf)
  have cell {i : ι} {x : ℕ} (hx : x ∈ W i) :
      ∃ p ∈ rows i, ∃ q ∈ cols i, x = Q*p.val + q.val := by
    obtain ⟨_,h,rfl⟩ := Finset.mem_filter.mp hx
    exact ((cover x).mp h).choose_spec.2
  have union_eq : I.biUnion W = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hx
      exact sub i hi hw
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨select x hx, ((cover x).mp hx).choose_spec.1,
        Finset.mem_filter.mpr ⟨hx,hx,rfl⟩⟩
  have total : (∑ i ∈ I, (W i).card) = F.card := by
    rw [← Finset.card_biUnion disj, union_eq]
  let short := Finset.Icc 1 (Q-1)
  let long := (Finset.Icc 1 (P-1)).image (fun d => Q*d)
  let D := short ∪ long
  have allowed (i : ι) (hi : i ∈ I) (x : ℕ) (hx : x ∈ W i)
      (y : ℕ) (hy : y ∈ W i) (hlt : y < x) : x-y ∈ D := by
    obtain ⟨u,hu,v,hv,rfl⟩ := cell hx
    obtain ⟨u',hu',v',hv',rfl⟩ := cell hy
    rcases stars i hi with hrow | hcol
    · obtain rfl := hrow hu hu'
      apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      have hvlt := v.isLt
      omega
    · obtain rfl := hcol hv hv'
      have hlt' : u'.val < u.val := by
        by_contra! hle
        have hh := Nat.mul_le_mul_left Q hle
        omega
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨u.val-u'.val, Finset.mem_Icc.mpr ?_, ?_⟩
      · have huLt := u.isLt
        omega
      · rw [Nat.mul_sub]
        omega
  have hc : D.card ≤ P+Q-2 := by
    have hl : long.card ≤ (Finset.Icc 1 (P-1)).card := Finset.card_image_le
    have hu := Finset.card_union_le short long
    have hs' : short.card = Q-1 := by simp [short, Nat.card_Icc]
    have hp' : (Finset.Icc 1 (P-1)).card = P-1 := by simp [Nat.card_Icc]
    change (short ∪ long).card ≤ _
    omega
  have budget := Erdos1191Research.disjoint_window_allowed_differences I F hs W D sub disj allowed
  have bound := Erdos1191Research.population_sq_le_of_pair_budget I
    (fun i => (W i).card) (2*D.card) budget
  rw [total] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (by omega))

end W69Cut
