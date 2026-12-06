import SaturatedEmptyLink

/-! Scalar readback of the actual empty-direction link. The vertex mass counts
unordered empty faces by increasing pairs of axes. A positive mass also
forces two retained and six absent directions under ordinary saturation. -/

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.EmptyLinkReadback

open NoTwoDegree SaturatedEmptyLink

def triangleFlag {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) (i j : Fin n) : Nat :=
  if i < j ∧ face H x i j = 0 then 1 else 0

def bNat {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n, triangleFlag H x i j

theorem adjacent_indicator {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) (i j : Fin n) :
    (if (emptyLink H x).Adj i j then (1 : Nat) else 0) =
      triangleFlag H x i j + triangleFlag H x j i := by
  have indicator :
      (if (emptyLink H x).Adj i j then (1 : Nat) else 0) =
        (if i ≠ j ∧ face H x i j = 0 then 1 else 0) := by
    by_cases h : (emptyLink H x).Adj i j
    · exact (if_pos h).trans
        (if_pos (show i ≠ j ∧ face H x i j = 0 from h)).symm
    · exact (if_neg h).trans
        (if_neg (show ¬ (i ≠ j ∧ face H x i j = 0) from h)).symm
  rw [indicator]
  unfold triangleFlag
  rw [face_comm H x j i]
  rcases lt_trichotomy i j with h | h | h
  · simp [ne_of_lt h, h, not_lt_of_ge h.le]
  · subst j
    simp
  · simp [Ne.symm (ne_of_lt h), h, not_lt_of_ge h.le]

theorem bNat_eq_edge_card {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) : bNat H x = (emptyLink H x).edgeFinset.card := by
  let L := emptyLink H x
  have hrow (i : Fin n) :
      (∑ j : Fin n, if L.Adj i j then (1 : Nat) else 0) = L.degree i := by
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  have hhand : (∑ i : Fin n, ∑ j : Fin n, if L.Adj i j then (1 : Nat) else 0) =
      2 * L.edgeFinset.card := by
    simpa only [hrow] using L.sum_degrees_eq_twice_card_edges
  have hflip : (∑ i : Fin n, ∑ j : Fin n, triangleFlag H x j i) = bNat H x := by
    exact Finset.sum_comm
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if L.Adj i j then (1 : Nat) else 0) =
      bNat H x + bNat H x := by
    change (∑ i : Fin n, ∑ j : Fin n,
      if (emptyLink H x).Adj i j then (1 : Nat) else 0) = _
    simp_rw [adjacent_indicator H x]
    simp only [Finset.sum_add_distrib, hflip, bNat]
  have heq := hsum.symm.trans hhand
  change bNat H x + bNat H x = 2 * (emptyLink H x).edgeFinset.card at heq
  omega

theorem incident_of_bNat_pos {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) :
    ∃ i j : Fin n, i ≠ j ∧ face H x i j = 0 := by
  by_contra hnone
  have hz (i j : Fin n) : triangleFlag H x i j = 0 := by
    have h : ¬ (i < j ∧ face H x i j = 0) :=
      fun h => hnone ⟨i, j, ne_of_lt h.1, h.2⟩
    simp [triangleFlag, h]
  simp [bNat, hz] at hpos

theorem nine_le_bNat {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) : 9 ≤ bNat H x := by
  obtain ⟨i, j, hne, he⟩ := incident_of_bNat_pos H x hpos
  rw [bNat_eq_edge_card]
  exact nine_incident_empty_faces H hface hsat x hne he

/-- The two missing boundary directions must have different retained detour
axes: otherwise three parallel rungs meet the same empty square. -/
theorem boundary_two_directions {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hface : FaceCondition H) (hsat : BoundarySaturated H)
    (x : SaturatedEmptyLink.Cube n) {i j : Fin n} (hij : i ≠ j)
    (he : face H x i j = 0) :
    ∃ a b : Fin n, a ≠ b ∧ edge H x a = 1 ∧ edge H x b = 1 := by
  have hj := (empty_sides H x i j he).2.1
  obtain ⟨a, hia, ha, hai, _⟩ := hsat x i j hij he
  obtain ⟨b, _, hb, hbj, _⟩ := hsat x j i hij.symm ((face_comm H x j i).trans he)
  have hja : j ≠ a := by
    rintro rfl
    omega
  have hab : a ≠ b := by
    intro h
    subst b
    have hcap := transverse_rungs H hface x hij hia hja he
    unfold cornerRow at hcap
    omega
  exact ⟨a, b, hab, ha, hb⟩

theorem two_retained_directions {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : SaturatedEmptyLink.Cube n) {i j : Fin n} (hij : i ≠ j)
    (he : face H x i j = 0) :
    ∃ a b : Fin n, a ≠ b ∧ edge H x a = 1 ∧ edge H x b = 1 :=
  boundary_two_directions H hface (boundary_of_saturated H hsat) x hij he

theorem boundary_two_le_degree {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hH : H ≤ hypercube n) (hface : FaceCondition H) (hsat : BoundarySaturated H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) : 2 ≤ H.degree x := by
  obtain ⟨i, j, hne, he⟩ := incident_of_bNat_pos H x hpos
  obtain ⟨a, b, hab, ha, hb⟩ := boundary_two_directions H hface hsat x hne he
  calc
    2 = ∑ k ∈ ({a, b} : Finset (Fin n)), edge H x k := by simp [hab, ha, hb]
    _ ≤ ∑ k : Fin n, edge H x k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _ = H.degree x := edge_sum H hH x

theorem two_le_degree {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hH : H ≤ hypercube n) (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) : 2 ≤ H.degree x :=
  boundary_two_le_degree H hH hface (boundary_of_saturated H hsat) x hpos

theorem active_axis_absent {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (x : SaturatedEmptyLink.Cube n) {k : Fin n}
    (hk : k ∈ EmptyLinkBounds.active (emptyLink H x)) : edge H x k = 0 := by
  have hpos := (EmptyLinkBounds.mem_active (emptyLink H x) k).mp hk
  obtain ⟨j, hj⟩ := ((emptyLink H x).degree_pos_iff_exists_adj k).mp hpos
  exact (empty_sides H x k j hj.2).1

theorem boundary_six_le_active {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hface : FaceCondition H) (hsat : BoundarySaturated H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) :
    6 ≤ (EmptyLinkBounds.active (emptyLink H x)).card := by
  obtain ⟨i, j, hne, he⟩ := incident_of_bNat_pos H x hpos
  let L := emptyLink H x
  let O := boundary_orientation H hface hsat x
  have ha : L.Adj i j := ⟨hne, he⟩
  obtain ⟨r, hr, hcap⟩ := EmptyLinkBounds.exists_degree_add_three_le L O
    ⟨i, ha.degree_pos_left⟩
  have hm := EmptyLinkBounds.min_three L O r hr
  change 6 ≤ (EmptyLinkBounds.active L).card
  omega

theorem six_le_active {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) :
    6 ≤ (EmptyLinkBounds.active (emptyLink H x)).card :=
  boundary_six_le_active H hface (boundary_of_saturated H hsat) x hpos

theorem degree_add_active_le {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hH : H ≤ hypercube n) (x : SaturatedEmptyLink.Cube n) :
    H.degree x + (EmptyLinkBounds.active (emptyLink H x)).card ≤ n := by
  let A := EmptyLinkBounds.active (emptyLink H x)
  have hset : (Finset.univ.filter (fun k : Fin n => k ∈ A)) = A := by
    ext k
    simp
  have hind := congrArg Finset.card hset
  simp only [Finset.card_filter] at hind
  have hrow (k : Fin n) :
      edge H x k + (if k ∈ A then (1 : Nat) else 0) ≤ 1 := by
    by_cases hk : k ∈ A
    · have hz := active_axis_absent H x hk
      simp [hk, hz]
    · simpa [hk] using edge_le_one H x k
  have hs : (∑ k : Fin n, (edge H x k + (if k ∈ A then (1 : Nat) else 0))) ≤
      ∑ _k : Fin n, (1 : Nat) := Finset.sum_le_sum (fun k _ => hrow k)
  rw [Finset.sum_add_distrib, edge_sum H hH, hind] at hs
  simpa using hs

theorem boundary_degree_add_six_le {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hH : H ≤ hypercube n) (hface : FaceCondition H) (hsat : BoundarySaturated H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) :
    H.degree x + 6 ≤ n := by
  have ha := boundary_six_le_active H hface hsat x hpos
  have hd := degree_add_active_le H hH x
  omega

theorem degree_add_six_le {n : Nat} (H : SimpleGraph (SaturatedEmptyLink.Cube n))
    (hH : H ≤ hypercube n) (hface : FaceCondition H) (hsat : SaturatedDirections H)
    (x : SaturatedEmptyLink.Cube n) (hpos : 0 < bNat H x) :
    H.degree x + 6 ≤ n :=
  boundary_degree_add_six_le H hH hface (boundary_of_saturated H hsat) x hpos

#print axioms bNat_eq_edge_card
#print axioms nine_le_bNat
#print axioms two_le_degree
#print axioms degree_add_six_le

end MathFleet.W58.EmptyLinkReadback
