import SplitForestReachability

namespace Erdos1052.SplitForestDyadic.OrdinaryForest

variable {bin val : Nat → Nat} (F : OrdinaryForest bin val)

/-- All selected ordinary descendants, in sector order and with multiplicity. -/
noncomputable def sectorVertices (nd : F.vertices.Nodup) (marks : List (Nat → Bool)) : List Nat :=
  marks.flatMap (fun pick => (F.select nd pick).vertices)

/-- Disjoint external root selections yield a concatenation without repeated vertices. -/
theorem sectorVerticesNodup (nd : F.vertices.Nodup) {marks : List (Nat → Bool)}
    (separate : marks.Pairwise (fun l r => ∀ q ∈ F.roots, l q = true → r q = true → False)) :
    (F.sectorVertices nd marks).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun pick _ => F.selectNodup nd pick, separate.imp ?_⟩
  intro l r apart p hp q hq eq
  exact F.disjointSelections nd l r apart hp (eq ▸ hq)

theorem sectorVerticesSubset (nd : F.vertices.Nodup) (marks : List (Nat → Bool)) :
    F.sectorVertices nd marks ⊆ F.vertices := by
  intro q member
  obtain ⟨pick, _, hp⟩ := List.mem_flatMap.mp member
  exact F.selectSubset nd pick hp

private theorem extendDistinct {S U : List Nat} (sn : S.Nodup) (un : U.Nodup) (sub : U ⊆ S) :
    ∃ T, S.Perm (U ++ T) := by
  let T := S.filter (fun x => decide (x ∉ U))
  have nt : (U ++ T).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨un, sn.filter _, ?_⟩
    intro p hp q hq eq
    exact of_decide_eq_true (List.mem_filter.mp hq).2 (eq ▸ hp)
  refine ⟨T, (List.perm_ext_iff_of_nodup sn nt).mpr ?_⟩
  intro q
  by_cases h : q ∈ U
  · simp [h, sub h]
  · simp [T, h]

/-- The two binary roots supply the four anchors outside all sectors. A single
ordinary complement completes the supplier list for every finite family. -/
theorem sectorPartition (nd : F.vertices.Nodup) {marks : List (Nat → Bool)}
    (separate : marks.Pairwise (fun l r => ∀ q ∈ F.roots, l q = true → r q = true → False))
    (five : 5 ∈ F.roots) (thirteen : 13 ∈ F.roots)
    (three : 3 ∈ F.children 5) (seven : 7 ∈ F.children 13)
    (unmarked : ∀ pick ∈ marks, pick 5 = false ∧ pick 13 = false) :
    ∃ T, F.vertices.Perm (ordinaryVertices (F.sectorVertices nd marks) [] T) := by
  let A : List Nat := [3, 5, 7, 13]
  let U := F.sectorVertices nd marks
  have v5 := F.supplied.mem_iff.mpr (List.mem_append_left _ five)
  have v13 := F.supplied.mem_iff.mpr (List.mem_append_left _ thirteen)
  have anchors : A ⊆ F.vertices := by
    intro q hq
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem v5 three))
    · exact v5
    · exact F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem v13 seven))
    · exact v13
  have apart : ∀ p ∈ A, p ∉ U := by
    intro p anchor inUnion
    obtain ⟨pick, member, vp⟩ := List.mem_flatMap.mp inUnion
    obtain ⟨m5, m13⟩ := unmarked pick member
    have no5 : 5 ∉ (F.select nd pick).vertices := by rw [F.selectRoot nd pick five, m5]; decide
    have no13 : 13 ∉ (F.select nd pick).vertices := by rw [F.selectRoot nd pick thirteen, m13]; decide
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at anchor
    rcases anchor with rfl | rfl | rfl | rfl
    · exact no5 ((F.selectChild nd pick v5 three).mp vp)
    · exact no5 vp
    · exact no13 ((F.selectChild nd pick v13 seven).mp vp)
    · exact no13 vp
  have pre : (A ++ U).Nodup := List.pairwise_append.mpr
    ⟨by decide, F.sectorVerticesNodup nd separate, fun p hp _ hq eq => apart p hp (eq ▸ hq)⟩
  have sub : A ++ U ⊆ F.vertices := fun q h =>
    (List.mem_append.mp h).elim (fun h => anchors h) (fun h => F.sectorVerticesSubset nd marks h)
  obtain ⟨T, perm⟩ := extendDistinct nd pre sub
  exact ⟨T, by simpa only [ordinaryVertices, A, U, List.cons_append, List.nil_append,
    List.append_assoc] using perm⟩

private theorem bitsDivide {S : List Nat} (each : ∀ q ∈ S, 2 ^ bin q ∣ q + 1) :
    2 ^ (S.map bin).sum ∣ eulerNum S := by
  induction S with
  | nil => simp [eulerNum]
  | cons p S ih =>
    obtain ⟨x, hx⟩ := each p (by simp)
    obtain ⟨y, hy⟩ := ih (fun q h => each q (by simp [h]))
    refine ⟨x * y, ?_⟩
    change (p + 1) * eulerNum S = _
    rw [hx, hy, List.map_cons, List.sum_cons, Nat.pow_add]
    ac_rfl

/-- The joint 65/64 bound and all seven anchor bits hold for the actual union,
independently of the number, size, and ordering of the chosen root sectors. -/
theorem sectorAnchorBounds (nd : F.vertices.Nodup) {marks : List (Nat → Bool)}
    (separate : marks.Pairwise (fun l r => ∀ q ∈ F.roots, l q = true → r q = true → False))
    (five : 5 ∈ F.roots) (thirteen : 13 ∈ F.roots)
    (three : 3 ∈ F.children 5) (seven : 7 ∈ F.children 13)
    (unmarked : ∀ pick ∈ marks, pick 5 = false ∧ pick 13 = false)
    {a e : Nat} (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum F.vertices =
      2 * 2 ^ a * 53 ^ e * F.vertices.prod) (odd : F.vertices.prod % 2 = 1) :
    let U := F.sectorVertices nd marks
    64 * eulerNum U < 65 * U.prod ∧ (U.map bin).sum + 7 ≤ a := by
  let U := F.sectorVertices nd marks
  obtain ⟨T, perm⟩ := F.sectorPartition nd separate five thirteen three seven unmarked
  have num : eulerNum F.vertices = eulerNum (ordinaryVertices U [] T) :=
    (perm.map Nat.succ).prod_nat
  rw [num, perm.prod_nat] at unitary
  rw [perm.prod_nat] at odd
  have div : 2 ^ (U.map bin).sum ∣ eulerNum U := by
    apply bitsDivide
    intro q hq
    refine ⟨53 ^ val q * (F.children q).prod, ?_⟩
    simpa only [Nat.mul_assoc] using F.factor q (F.sectorVerticesSubset nd marks hq)
  refine ⟨?_, ?_⟩
  · simpa only [eulerNum, List.map_nil, List.prod_nil, Nat.mul_one] using anchorEuler unitary
  · exact anchorBinary (c := 0) unitary odd div (by decide)

end Erdos1052.SplitForestDyadic.OrdinaryForest
