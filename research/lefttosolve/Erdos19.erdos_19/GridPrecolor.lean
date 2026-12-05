import Mathlib

open Finset

namespace W64.GridPrecolor

/-- Points 0 through 8 are the row-major cells of a 3 × 3 grid. Point 9
is the hub. The first nine supports are spokes, the tenth is a diagonal
pair, and the final six supports are the rows followed by the columns. -/
def support : Fin 16 → Finset (Fin 10) :=
  ![{9, 0}, {9, 1}, {9, 2}, {9, 3}, {9, 4}, {9, 5}, {9, 6}, {9, 7}, {9, 8},
    {0, 4}, {0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {1, 4, 7}, {2, 5, 8}]

def spoke (v : Fin 9) : Fin 16 := v.castLE (by decide)

/-- Only the restriction to the six triples is prescribed. -/
def precolor (i : Fin 16) : Fin 10 := if i.val < 13 then 0 else 1

def pool : Finset (Fin 10) := {2, 3, 4, 5, 6, 7, 8, 9}

def available (i : Fin 16) : Finset (Fin 10) :=
  univ.filter (fun color => ∀ j : Fin 16, 10 ≤ j.val → precolor j = color →
    Disjoint (support i) (support j))

def pairDegree (v : Fin 10) : ℕ :=
  ((univ : Finset (Fin 16)).filter (fun i => i.val < 10 ∧ v ∈ support i)).card

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem linear : ∀ i j : Fin 16, i ≠ j → ((support i) ∩ (support j)).card ≤ 1 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem support_ranks : ∀ i : Fin 16, (support i).card = if i.val < 10 then 2 else 3 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem proper_on_triples : ∀ i j : Fin 16, 10 ≤ i.val → 10 ≤ j.val → i ≠ j →
    ((support i) ∩ (support j)).Nonempty → precolor i ≠ precolor j := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem pair_lists : ∀ i : Fin 16, i.val < 10 → available i = pool := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem residual_degree_bound : ∀ i : Fin 16, i.val < 10 →
    (∑ v ∈ support i, pairDegree v) + 2 ≤ 2 * pool.card := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem spokes_intersect : ∀ v w : Fin 9,
    ((support (spoke v)) ∩ (support (spoke w))).Nonempty := by decide

/-- A simultaneous proper coloring of all sixteen lines cannot agree with
the prescribed triple colors. The nine spokes would inject into eight colors. -/
theorem no_extension :
    ¬ ∃ c : Fin 16 → Fin 10,
      (∀ i : Fin 16, 10 ≤ i.val → c i = precolor i) ∧
      (∀ i j : Fin 16, i ≠ j → ((support i) ∩ (support j)).Nonempty → c i ≠ c j) := by
  rintro ⟨c, fixed, proper⟩
  have short (v : Fin 9) : (spoke v).val < 10 := by
    change v.val < 10
    omega
  have member (v : Fin 9) : c (spoke v) ∈ pool := by
    rw [← pair_lists (spoke v) (short v)]
    unfold available
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro j hj same
    by_contra meet
    have ne : spoke v ≠ j := fun h => (Nat.not_lt_of_ge hj) (h ▸ short v)
    exact proper (spoke v) j ne (not_disjoint_iff_nonempty_inter.mp meet) (same.symm.trans (fixed j hj).symm)
  let f (v : Fin 9) : pool := ⟨c (spoke v), member v⟩
  have inj : Function.Injective f := by
    intro v w eqn
    by_contra ne
    have diff : spoke v ≠ spoke w := fun h => ne (Fin.ext (congrArg (fun i : Fin 16 => i.val) h))
    exact proper _ _ diff (spokes_intersect v w) (congrArg Subtype.val eqn)
  have count := Fintype.card_le_of_injective f inj
  have eight : pool.card = 8 := by decide
  have impossible : (9 : ℕ) ≤ 8 := by
    simpa only [Fintype.card_fin, Fintype.card_coe, eight] using count
  exact (by decide : ¬ (9 : ℕ) ≤ 8) impossible

end W64.GridPrecolor
