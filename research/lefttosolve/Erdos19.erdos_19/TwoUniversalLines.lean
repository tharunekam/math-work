import Mathlib

open Finset

namespace Erdos19Packing

/-- The parts beyond their common center of the lines through a point are
disjoint. This is the local degree estimate used in the upstream reduction. -/
private theorem pencil_count {n r : ℕ} (W : Finset (Finset (Fin n)))
    (size : ∀ C ∈ W, r ≤ C.card)
    (linear : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1) (v : Fin n) :
    (W.filter (fun C => v ∈ C)).card * (r - 1) ≤ n - 1 := by
  classical
  let P := W.filter (fun C => v ∈ C)
  have apart : (P : Set (Finset (Fin n))).PairwiseDisjoint (fun C => C.erase v) := by
    intro A hA B hB hAB
    apply disjoint_left.mpr
    intro x hxA hxB
    have bound := card_le_one.mp (linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB)
    have h1 : x ∈ A ∩ B := mem_inter.mpr ⟨mem_of_mem_erase hxA, mem_of_mem_erase hxB⟩
    have h2 : v ∈ A ∩ B := mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
    exact (mem_erase.mp hxA).1 (bound x h1 v h2)
  have cover : P.biUnion (fun C => C.erase v) ⊆ (univ : Finset (Fin n)).erase v := by
    intro x hx
    obtain ⟨C, _, hC⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hC).1, mem_univ _⟩
  calc
    P.card * (r - 1) = ∑ _C ∈ P, (r - 1) := by simp
    _ ≤ ∑ C ∈ P, (C.erase v).card := by
      apply sum_le_sum
      intro C hC
      rw [card_erase_of_mem (mem_filter.mp hC).2]
      exact Nat.sub_le_sub_right (size C (mem_filter.mp hC).1) 1
    _ = (P.biUnion (fun C => C.erase v)).card := (card_biUnion apart).symm
    _ ≤ ((univ : Finset (Fin n)).erase v).card := card_le_card cover
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- The maximum number of rank-at-least-r lines through a point. -/
theorem pencil_degree_bound {n r : ℕ} (W : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (size : ∀ C ∈ W, r ≤ C.card)
    (linear : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1) (v : Fin n) :
    (W.filter (fun C => v ∈ C)).card ≤ (n - 1) / (r - 1) :=
  (Nat.le_div_iff_mul_le (show 0 < r - 1 by omega)).mpr (pencil_count W size linear v)

/-- Outside the pencil at the intersection of A and B, a line meeting both
is uniquely identified by its two intersection points. -/
theorem two_transversals {n : ℕ} (W : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ W) (hB : B ∈ W) (hne : A ≠ B)
    {v : Fin n} (hvA : v ∈ A) (hvB : v ∈ B)
    (hitA : ∀ C ∈ W, (A ∩ C).Nonempty) (hitB : ∀ C ∈ W, (B ∩ C).Nonempty) :
    (W.filter (fun C => v ∉ C)).card ≤ (A.card - 1) * (B.card - 1) := by
  classical
  let D := W.filter (fun C => v ∉ C)
  let point (T : Finset (Fin n)) (C : Finset (Fin n)) :=
    if h : (T ∩ C).Nonempty then h.choose else v
  have point_mem {T C} (h : (T ∩ C).Nonempty) : point T C ∈ T ∧ point T C ∈ C := by
    simpa only [point, dif_pos h, mem_inter] using h.choose_spec
  let ab (C : Finset (Fin n)) := (point A C, point B C)
  have pair_bound : D.card ≤ ((A.erase v) ×ˢ (B.erase v)).card := by
    apply card_le_card_of_injOn ab
    · intro C hC
      obtain ⟨inW, off⟩ := mem_filter.mp hC
      obtain ⟨aA, aC⟩ := point_mem (hitA C inW)
      obtain ⟨bB, bC⟩ := point_mem (hitB C inW)
      exact mem_product.mpr ⟨mem_erase.mpr ⟨fun eqn => off (eqn ▸ aC), aA⟩,
        mem_erase.mpr ⟨fun eqn => off (eqn ▸ bC), bB⟩⟩
    · intro C hC E hE eqn
      obtain ⟨hCW, off⟩ := mem_filter.mp hC
      have hEW := (mem_filter.mp hE).1
      have xeq : point A C = point A E := congrArg Prod.fst eqn
      have yeq : point B C = point B E := congrArg Prod.snd eqn
      have ac := point_mem (hitA C hCW)
      have bc := point_mem (hitB C hCW)
      by_contra hd
      have uniq := card_le_one.mp (linear C hCW E hEW hd)
      have hxy : point A C = point B C := uniq _ (mem_inter.mpr ⟨ac.2, xeq.symm ▸
        (point_mem (hitA E hEW)).2⟩) _ (mem_inter.mpr ⟨bc.2, yeq.symm ▸
        (point_mem (hitB E hEW)).2⟩)
      have intoAB : point A C ∈ A ∩ B := mem_inter.mpr ⟨ac.1, hxy.symm ▸ bc.1⟩
      have equalCenter := card_le_one.mp (linear A hA B hB hne) _ intoAB _ (mem_inter.mpr ⟨hvA, hvB⟩)
      exact off (equalCenter ▸ ac.2)
  simpa only [card_product, card_erase_of_mem hvA, card_erase_of_mem hvB] using pair_bound

/-- Size of a common closed neighborhood, allowing unequal sizes of the two
distinguished lines. W may be the family of all lines meeting both of them. -/
theorem common_neighborhood_budget {n r : ℕ} (W : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (size : ∀ C ∈ W, r ≤ C.card)
    (linear : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ W) (hB : B ∈ W) (hne : A ≠ B)
    {v : Fin n} (hvA : v ∈ A) (hvB : v ∈ B)
    (hitA : ∀ C ∈ W, (A ∩ C).Nonempty) (hitB : ∀ C ∈ W, (B ∩ C).Nonempty) :
    W.card ≤ (n - 1) / (r - 1) + (A.card - 1) * (B.card - 1) := by
  classical
  have onPencil := (Nat.le_div_iff_mul_le (show 0 < r - 1 by omega)).mpr
    (pencil_count W size linear v)
  have offPencil := two_transversals W linear hA hB hne hvA hvB hitA hitB
  have split := card_filter_add_card_filter_not (s := W) (p := fun C => v ∈ C)
  omega

/-- In the uniform high-rank obstruction, at most one uncovered line can
meet every representative. This already holds if n is at least 2(r-1)². -/
theorem at_most_one_universal {n r : ℕ} (W U : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : 2 * ((r - 1) * (r - 1)) ≤ n) (big : n < W.card)
    (size : ∀ A ∈ W, A.card = r)
    (linear : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1)
    (inc : U ⊆ W) (hits : ∀ A ∈ U, ∀ C ∈ W, A ≠ C → (A ∩ C).Nonempty) :
    U.card ≤ 1 := by
  classical
  by_contra! large
  obtain ⟨A, hAU, B, hBU, hne⟩ := one_lt_card.mp large
  have hA := inc hAU
  have hB := inc hBU
  obtain ⟨v, hv⟩ := hits A hAU B hB hne
  have every (T) (hTU : T ∈ U) (C) (hCW : C ∈ W) : (T ∩ C).Nonempty := by
    by_cases eqn : T = C
    · subst C
      have pos : T.Nonempty := card_pos.mp (by rw [size T (inc hTU)]; omega)
      simpa using pos
    · exact hits T hTU C hCW eqn
  have off := two_transversals W linear hA hB hne (mem_inter.mp hv).1 (mem_inter.mp hv).2
    (every A hAU) (every B hBU)
  rw [size A hA, size B hB] at off
  have degree := pencil_count W (fun C hC => (size C hC).ge) linear v
  have double := (Nat.mul_le_mul_left (W.filter fun C => v ∈ C).card
    (show 2 ≤ r - 1 by omega)).trans degree
  have split := card_filter_add_card_filter_not (s := W) (p := fun C => v ∈ C)
  omega

end Erdos19Packing
