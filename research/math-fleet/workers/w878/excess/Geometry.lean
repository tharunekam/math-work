import Normal35
import Excess

/-!
The local counts and the common-neighbor proof are adapted from Sean McLellan's
smaller-order result (Oceanswave, upstream PR 216508). Here the coefficients are
integers, and the conclusion compares distances on the two sides of a cage.
-/
namespace Cage70.Geometry
open Matrix Finset Erdos64Cage35 Cage70.Excess

abbrev distant {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ linked R x y ∧ ∀ w, ¬ (linked R x w ∧ linked R w y)

def linkedMatrix {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x y => if linked R x y then 1 else 0

def distantMatrix {n : ℕ} (R : Fin n → Fin n → Bool) : Square n :=
  Matrix.of fun x y => if distant R x y then 1 else 0

private lemma linked_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x :=
  ⟨h.1.symm, let ⟨z, hx, hy⟩ := h.2; ⟨z, hy, hx⟩⟩

private lemma exists_third_point {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a : Fin n} (hxy : x ≠ y) (hxa : R x a = true) (hya : R y a = true) :
    ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ R u a = true := by
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) := mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hcard : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.1, hu1.1, (mem_filter.mp hu2.2).2⟩

private lemma linked_card {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => linked R x y)).card = 6 := by
  let ls := univ.filter (fun z => R x z = true)
  let pts : Fin n → Finset (Fin n) := fun z => (univ.filter (fun a => R a z = true)).erase x
  have covers : univ.filter (fun y => linked R x y) = ls.biUnion pts := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, ls, pts, mem_erase]
    constructor
    · rintro ⟨hne, z, hxz, hyz⟩
      exact ⟨z, hxz, hne.symm, hyz⟩
    · rintro ⟨z, hxz, hne, hyz⟩
      exact ⟨hne.symm, z, hxz, hyz⟩
  have disj : (ls : Set (Fin n)).PairwiseDisjoint pts := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_erase.mp hya
    have hyb' := mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers, Finset.card_biUnion disj]
  calc
    ∑ z ∈ ls, (pts z).card = ∑ _z ∈ ls, 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hmem : x ∈ univ.filter (fun a => R a z = true) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hmem, h.cols z]
    _ = 6 := by
      rw [Finset.sum_const, smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]

private lemma common_linked_adj {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hxy : linked R x y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
  rcases hxy with ⟨hne, z, hxz, hyz⟩
  obtain ⟨u, hux, huy, huz⟩ := exists_third_point h hne hxz hyz
  have hxu : linked R x u := ⟨hux.symm, z, hxz, huz⟩
  have huy' : linked R u y := ⟨huy, z, huz, hyz⟩
  have heq : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = {u} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hxw, hwy⟩
      exact h.sq x y w u hne hxw (linked_symm hwy) hxu (linked_symm huy')
    · rintro rfl
      exact ⟨hxu, huy'⟩
  rw [heq, Finset.card_singleton]

private lemma common_linked_le_one {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y : Fin n} (hne : x ≠ y) :
    ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact h.sq x y a b hne ha.1 (linked_symm ha.2) hb.1 (linked_symm hb.2)

private lemma natEntry {n : ℕ} (k : ℕ) (x y : Fin n) :
    (k : Square n) x y = if x = y then (k : ℤ) else 0 := by
  change Matrix.diagonal (fun _ : Fin n => (k : ℤ)) x y = _
  simp [Matrix.diagonal_apply]

theorem pointAdjacency_eq {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    pointAdjacency (incidence R) = linkedMatrix R := by
  classical
  ext x y
  have scalar := natEntry 3 x y
  change (3 : Square n) x y = _ at scalar
  simp only [pointAdjacency, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    incidence, linkedMatrix, Matrix.of_apply, scalar]
  have count : (∑ z : Fin n, (if R x z = true then (1 : ℤ) else 0) *
      (if R y z = true then 1 else 0)) =
      ((univ.filter fun z => R x z = true ∧ R y z = true).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hx : R x z = true <;> by_cases hy : R y z = true <;> simp [hx, hy]
  rw [count]
  by_cases hxy : x = y
  · subst y
    simp [h.rows x, linked]
  · rw [if_neg hxy]
    by_cases hl : linked R x y
    · obtain ⟨z, hx, hy⟩ := hl.2
      have eq : (univ.filter fun a => R x a = true ∧ R y a = true) = {z} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hxa, hya⟩
          exact h.pair x y a z hxy hxa hya hx hy
        · rintro rfl
          exact ⟨hx, hy⟩
      simp [eq, hl]
    · have eq : (univ.filter fun a => R x a = true ∧ R y a = true) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hx, hy⟩
        exact hl ⟨hxy, a, hx, hy⟩
      simp [eq, hl]

theorem pointExcess_eq {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    pointExcess (incidence R) = distantMatrix R := by
  classical
  unfold pointExcess
  rw [pointAdjacency_eq h]
  have sq : linkedMatrix R ^ 2 = ones n + 5 - distantMatrix R := by
    ext x y
    have scalar := natEntry 5 x y
    change (5 : Square n) x y = _ at scalar
    rw [pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply]
    simp only [linkedMatrix, distantMatrix, ones, Matrix.of_apply, scalar]
    have hsum : (∑ w : Fin n, (if linked R x w then (1 : ℤ) else 0) *
        (if linked R w y then 1 else 0)) =
        (((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card : ℤ) := by
      rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h1 : linked R x w
      · by_cases h2 : linked R w y
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; simp
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp
      · rw [if_neg h1, if_neg h1]; simp
    rw [hsum]
    by_cases hxy : x = y
    · subst hxy
      have hfilt : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w x) =
          univ.filter (fun w => linked R x w) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        exact linked_symm
      have hnot : ¬ distant R x x := fun he => he.1 rfl
      rw [hfilt, linked_card h x, if_neg hnot]
      norm_num
    · by_cases hl : linked R x y
      · have hnot : ¬ distant R x y := fun he => he.2.1 hl
        rw [common_linked_adj h hl, if_neg hnot]
        simp [hxy]
      · by_cases hw : ∃ w, linked R x w ∧ linked R w y
        · have hnot : ¬ distant R x y := fun he => let ⟨w, hw'⟩ := hw; he.2.2 w hw'
          have hpos : 1 ≤ ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card := by
            obtain ⟨w, hxw, hwy⟩ := hw
            exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxw⟩, hwy⟩⟩
          have hle := common_linked_le_one h hxy
          have h1 : ((univ.filter (fun w => linked R x w)).filter (fun w => linked R w y)).card = 1 := by
            omega
          rw [h1, if_neg hnot]
          simp [hxy]
        · have hw' : ∀ w, ¬ (linked R x w ∧ linked R w y) := fun w h' => hw ⟨w, h'⟩
          have he : distant R x y := ⟨hxy, hl, hw'⟩
          have hempty : (univ.filter (fun w => linked R x w)).filter (fun w => linked R w y) = ∅ := by
            ext w
            simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact hw' w
          rw [hempty, Finset.card_empty, if_pos he]
          simp [hxy]
  rw [sq]
  abel

theorem distant_intertwines {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    distantMatrix R * incidence R = incidence R * distantMatrix (fun l x => R x l) := by
  have dual : pointExcess (incidence (fun l x => R x l)) = lineExcess (incidence R) := rfl
  rw [← pointExcess_eq h, ← pointExcess_eq h.transpose, dual]
  exact cubic_incidence_excess R h.rows h.cols

end Cage70.Geometry
#print axioms Cage70.Geometry.distant_intertwines
