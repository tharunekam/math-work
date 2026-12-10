import RootMoments

/-!
# Identifying the excess block of a normalized root

The excess polynomial gives four distant vertices on either side. A finite
table exhibits a walk of length four to each of the 31 tree vertices,
allowing repeated vertices. Thus all four distant labels are exactly the
four tail coordinates. Session sess-20261210-0059-a615.
-/
namespace Cage70.Geometry.RootDistance
open Erdos64Cage35 Cage70.Excess Finset Matrix
open private linked_card natEntry from Geometry

abbrev V := Fin 35
abbrev Inc := V → V → Bool

theorem distant_card {R : Inc} (h : ValidInc 35 R) (x : V) :
    (univ.filter fun u => distant R x u).card = 4 := by
  have rows (y : V) : (∑ z, linkedMatrix R y z) = 6 := by
    simp only [linkedMatrix, Matrix.of_apply, Finset.sum_boole, linked_card h]
    norm_num
  have twice : (∑ z, (linkedMatrix R ^ 2) x z) = 36 := by
    simp only [pow_two, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rows, ← Finset.sum_mul]
    norm_num [rows]
  have diag : (∑ z : V, (5 : Square 35) x z) = 5 := by
    have entry (z : V) : (5 : Square 35) x z = if x = z then 5 else 0 :=
      natEntry 5 x z
    simp [entry]
  have mass : (∑ z, distantMatrix R x z) = 4 := by
    rw [← pointExcess_eq h]
    simp only [pointExcess, pointAdjacency_eq h, Matrix.sub_apply, Matrix.add_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, twice, diag]
    norm_num [ones]
  simp only [distantMatrix, Matrix.of_apply, Finset.sum_boole] at mass
  exact_mod_cast mass

private theorem near_of_walk {R : Inc} {x a y b u : V}
    (xa : R x a = true) (ya : R y a = true)
    (yb : R y b = true) (ub : R u b = true) : ¬ distant R x u := by
  intro hd
  by_cases e : x = y
  · subst y
    exact hd.2.1 ⟨hd.1, b, yb, ub⟩
  by_cases f : y = u
  · subst y
    exact hd.2.1 ⟨hd.1, a, xa, ya⟩
  exact hd.2.2 y ⟨⟨e, a, xa, ya⟩, ⟨f, b, yb, ub⟩⟩

private def path0 : Vector (V × V × V) 31 :=
  #v[(24,16,16),(24,16,16),(24,16,17),(24,16,17),(24,17,18),(24,17,18),(24,17,19),(24,17,19),(25,18,20),(25,18,20),(25,18,21),(25,18,21),(25,19,22),(25,19,22),(25,19,23),(25,19,23),(26,20,24),(26,20,24),(26,20,25),(26,20,25),(26,20,26),(26,20,26),(26,20,26),(26,21,27),(26,21,27),(26,21,28),(26,21,28),(26,22,29),(26,22,29),(26,22,30),(26,22,30)]

private theorem path0_works (i : Fin 31) :
    let w := path0.get i
    treeEdge 20 w.1.val = true ∧ treeEdge w.2.1.val w.1.val = true ∧
    treeEdge w.2.1.val w.2.2.val = true ∧ treeEdge i.val w.2.2.val = true := by
  revert i
  decide +kernel

private def path1 : Vector (V × V × V) 31 :=
  #v[(21,27,23),(21,27,23),(21,27,24),(21,27,24),(21,28,25),(21,28,25),(21,28,26),(21,28,26),(22,29,27),(22,29,27),(22,29,28),(22,29,28),(22,30,29),(22,30,29),(22,30,30),(22,30,30),(20,24,16),(20,24,16),(20,24,17),(20,24,17),(20,25,18),(20,25,18),(20,25,19),(20,25,19),(20,26,20),(20,26,20),(20,26,20),(20,26,21),(20,26,21),(20,26,22),(20,26,22)]

private theorem path1_works (i : Fin 31) :
    let w := path1.get i
    treeEdge w.1.val 26 = true ∧ treeEdge w.1.val w.2.1.val = true ∧
    treeEdge w.2.2.val w.2.1.val = true ∧ treeEdge w.2.2.val i.val = true := by
  revert i
  decide +kernel

def tailEmbedding : Fin 4 ↪ V := ⟨excessIndex, excessIndex_injective⟩

def tails := univ.map tailEmbedding

theorem mem_tails {u : V} : u ∈ tails ↔ 31 ≤ u.val := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    change 31 ≤ 31 + i.val
    omega
  · intro h
    refine mem_map.mpr ⟨⟨u.val - 31, by omega⟩, mem_univ _, Fin.ext ?_⟩
    change 31 + (u.val - 31) = u.val
    omega

theorem point_tails {R : Inc} (h : ValidInc 35 R) (ht : HasTree 35 R) :
    (univ.filter fun u => distant R 20 u) = tails := by
  apply eq_of_subset_of_card_le _ (by rw [distant_card h]; simp [tails])
  intro u hu
  apply mem_tails.mpr
  by_contra! hu'
  let i : Fin 31 := ⟨u.val, hu'⟩
  let w := path0.get i
  obtain ⟨a,b,c,d⟩ := path0_works i
  exact near_of_walk (ht 20 w.1 a) (ht w.2.1 w.1 b)
    (ht w.2.1 w.2.2 c) (ht u w.2.2 d) (mem_filter.mp hu).2

theorem line_tails {R : Inc} (h : ValidInc 35 R) (ht : HasTree 35 R) :
    (univ.filter fun u => distant (fun l v => R v l) 26 u) = tails := by
  apply eq_of_subset_of_card_le _ (by rw [distant_card h.transpose]; simp [tails])
  intro u hu
  apply mem_tails.mpr
  by_contra! hu'
  let i : Fin 31 := ⟨u.val, hu'⟩
  let w := path1.get i
  obtain ⟨a,b,c,d⟩ := path1_works i
  exact near_of_walk (R := fun l v => R v l) (x := 26) (a := w.1) (y := w.2.1)
    (b := w.2.2) (u := u) (ht w.1 26 a) (ht w.1 w.2.1 b)
    (ht w.2.2 w.2.1 c) (ht w.2.2 u d) (mem_filter.mp hu).2

/-- The geometrically defined root statistic is exactly the score of
the normalized four-by-four block, with no checker-side assumption. -/
theorem root_eq_tail {R : Inc} (h : ValidInc 35 R) (ht : HasTree 35 R) :
    rootEdges R 20 26 =
      (univ.filter (fun q : Fin 4 × Fin 4 => tailBlock R q.1 q.2 = true)).card := by
  have pts (z : V) :
      pointCount R 20 z =
        ∑ i : Fin 4, if R (excessIndex i) z = true then 1 else 0 := by
    unfold pointCount
    rw [← Finset.filter_filter, point_tails h ht, tails, Finset.card_filter, Finset.sum_map]
    rfl
  rw [rootEdges, line_tails h ht, tails, Finset.sum_map, Finset.card_filter,
    Fintype.sum_prod_type]
  simp only [pts, tailBlock]
  exact Finset.sum_comm

end Cage70.Geometry.RootDistance
#print axioms Cage70.Geometry.RootDistance.distant_card
#print axioms Cage70.Geometry.RootDistance.point_tails
#print axioms Cage70.Geometry.RootDistance.line_tails
#print axioms Cage70.Geometry.RootDistance.root_eq_tail
