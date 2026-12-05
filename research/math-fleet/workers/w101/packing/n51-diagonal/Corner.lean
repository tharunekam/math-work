/-!
A local necessary condition for square tilings by indexed oblongs.
Compile this file after `packing/certificate/Bridge.lean` in the same module.

At the lower left corner, A touches two boundary neighbours. B starts at
the lower right endpoint of A, and C starts at the upper left endpoint of
A. All four coordinate equalities are hypotheses. Separation of B and C
forces at least one of their perpendicular extents to fit beside A.
-/

namespace OblongCertificate
open OMA.S_mo_314229

private theorem oblong_extent_bounds (k : ℕ) (r : Bool) :
    k ≤ wd k r ∧ wd k r ≤ k + 1 ∧ k ≤ ht k r ∧ ht k r ≤ k + 1 := by
  cases r <;> simp [wd, ht] <;> omega

theorem corner_neighbor_extent {N g : ℕ} {A : Finset ℕ} {row : ℕ → Entry g}
    (sep : Separated N A row) (a b c : Fin (N + 1)) (ha : 0 < (a : ℕ))
    (hb : (b : ℕ) ∈ A) (hc : (c : ℕ) ∈ A) (hne : b ≠ c)
    (group : (row b).group = (row c).group)
    (bx : (row b).x = (row a).x + wd a (row a).upright)
    (by' : (row b).y = (row a).y)
    (cx : (row c).x = (row a).x)
    (cy : (row c).y = (row a).y + ht a (row a).upright) :
    ht b (row b).upright ≤ ht a (row a).upright ∨
      wd c (row c).upright ≤ wd a (row a).upright := by
  have h := sep b c hb hc hne group
  rw [bx, by', cx, cy] at h
  obtain ⟨haw, _, hah, _⟩ := oblong_extent_bounds a (row a).upright
  omega

theorem corner_neighbor_label {N g : ℕ} {A : Finset ℕ} {row : ℕ → Entry g}
    (sep : Separated N A row) (a b c : Fin (N + 1)) (ha : 0 < (a : ℕ))
    (hb : (b : ℕ) ∈ A) (hc : (c : ℕ) ∈ A) (hne : b ≠ c)
    (group : (row b).group = (row c).group)
    (bx : (row b).x = (row a).x + wd a (row a).upright)
    (by' : (row b).y = (row a).y)
    (cx : (row c).x = (row a).x)
    (cy : (row c).y = (row a).y + ht a (row a).upright) :
    (b : ℕ) ≤ (a : ℕ) + 1 ∨ (c : ℕ) ≤ (a : ℕ) + 1 := by
  have h := corner_neighbor_extent sep a b c ha hb hc hne group bx by' cx cy
  obtain ⟨_, haw, _, hah⟩ := oblong_extent_bounds a (row a).upright
  obtain ⟨_, _, hbh, _⟩ := oblong_extent_bounds b (row b).upright
  obtain ⟨hcw, _, _, _⟩ := oblong_extent_bounds c (row c).upright
  omega

/-- Two corner tiles and one shared boundary neighbour cannot fill this edge. -/
theorem corner_three_widths {a b c K s : ℕ} (ra rb rc : Bool)
    (ha : a ≤ K) (hb : b ≤ K + 1) (hc : c ≤ K) (hs : 3*K + 4 < s) :
    wd a ra + wd b rb + wd c rc < s := by
  obtain ⟨_, aw, _, _⟩ := oblong_extent_bounds a ra
  obtain ⟨_, bw, _, _⟩ := oblong_extent_bounds b rb
  obtain ⟨_, cw, _, _⟩ := oblong_extent_bounds c rc
  omega

/-- Count specified, globally distinct positive corner and neighbour labels. -/
theorem count_corner_neighbors {m K : ℕ} (corner neighbor : Fin m → ℕ)
    (distinct : Function.Injective (Sum.elim corner neighbor))
    (posCorner : ∀ i, 0 < corner i) (posNeighbor : ∀ i, 0 < neighbor i)
    (cornerBound : ∀ i, corner i ≤ K) (neighborBound : ∀ i, neighbor i ≤ corner i + 1) :
    m + m ≤ K + 1 := by
  let label : Fin m ⊕ Fin m → ℕ := Sum.elim corner neighbor
  have pos (i : Fin m ⊕ Fin m) : 0 < label i := by
    cases i with
    | inl i => exact posCorner i
    | inr i => exact posNeighbor i
  have bound (i : Fin m ⊕ Fin m) : label i ≤ K + 1 := by
    cases i with
    | inl i => exact (cornerBound i).trans (Nat.le_succ K)
    | inr i => exact (neighborBound i).trans (Nat.succ_le_succ (cornerBound i))
  let f : Fin m ⊕ Fin m → Fin (K + 1) := fun i => ⟨label i - 1, by
    have hi := pos i
    have hj := bound i
    omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have hv := congrArg Fin.val h
    change label i - 1 = label j - 1 at hv
    apply distinct
    change label i = label j
    have hi := pos i
    have hj := pos j
    omega
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

#print axioms corner_neighbor_extent
#print axioms corner_neighbor_label
#print axioms corner_three_widths
#print axioms count_corner_neighbors

end OblongCertificate
