import SplitForestReachability

namespace Erdos1052.SplitForestDyadic

private theorem extendPrefix {xs front : List Nat} (nd : front.Nodup) (sub : front ⊆ xs) :
    ∃ tail, xs.Perm (front ++ tail) := by
  induction front generalizing xs with
  | nil => exact ⟨xs, .rfl⟩
  | cons p ps ih =>
    obtain ⟨notMem, tailNd⟩ := List.nodup_cons.mp nd
    have hp := sub (List.mem_cons_self)
    have rest : ps ⊆ xs.erase p := by
      intro q hq
      have ne : q ≠ p := fun eq => notMem (eq ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem p hq))
    obtain ⟨T, perm⟩ := ih tailNd rest
    exact ⟨T, (List.perm_cons_erase hp).trans (perm.cons p)⟩

private def anchors : List Nat := [3,5,7,13]

/-- The binary component supplies 5 and 13, which supply 3 and 7.
If neither external root was selected then no anchor is in that forest. -/
private theorem anchorsOutside {b s} (F : OrdinaryForest b s) (nd : F.vertices.Nodup)
    (mark : Nat → Bool) (five : 5 ∈ F.roots) (thirteen : 13 ∈ F.roots)
    (three : 3 ∈ F.children 5) (seven : 7 ∈ F.children 13)
    (m5 : mark 5 = false) (m13 : mark 13 = false) :
    ∀ q ∈ anchors, q ∉ (F.select nd mark).vertices := by
  have v5 := F.supplied.mem_iff.mpr (List.mem_append_left _ five)
  have v13 := F.supplied.mem_iff.mpr (List.mem_append_left _ thirteen)
  have no5 : 5 ∉ (F.select nd mark).vertices := by rw [F.selectRoot nd mark five, m5]; decide
  have no13 : 13 ∉ (F.select nd mark).vertices := by rw [F.selectRoot nd mark thirteen, m13]; decide
  intro q hq
  simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact fun h => no5 ((F.selectChild nd mark v5 three).mp h)
  · exact no5
  · exact fun h => no13 ((F.selectChild nd mark v13 seven).mp h)
  · exact no13

/-- The sharp valuation and binary bounds from one complete supplier
partition. The two closed descendant forests and the complement are constructed. -/
theorem completeSupplierBound {bin val : Nat → Nat} (F : OrdinaryForest bin val)
    (nd : F.vertices.Nodup) (left right : Nat → Bool)
    (disjoint : ∀ q ∈ F.roots, left q = true → right q = true → False)
    {k a e : Nat} (hk : 10 ≤ k) (ambient : 3 * k ≤ e)
    (half : 2 * (F.roots.filter left).prod = 53 ^ k + 1)
    (cubic : (F.roots.filter right).prod = (53 ^ k) ^ 2 - 53 ^ k + 1)
    (split : 2 ≤ (F.roots.filter right).length)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum F.vertices =
      2 * 2 ^ a * 53 ^ e * F.vertices.prod)
    (odd : ∀ p ∈ F.vertices, p % 2 = 1) (aMod : a % 4 = 2) (aThree : 3 ∣ a)
    (five : 5 ∈ F.roots) (thirteen : 13 ∈ F.roots)
    (three : 3 ∈ F.children 5) (seven : 7 ∈ F.children 13)
    (l5 : left 5 = false) (l13 : left 13 = false)
    (r5 : right 5 = false) (r13 : right 13 = false) :
    let U := (F.select nd left).vertices
    let W := (F.select nd right).vertices
    let V := (U.map val).sum + (W.map val).sum
    let B := (U.map bin).sum + (W.map bin).sum
    V + 250 ≤ 3 * k ∧ e - 3 * k + 250 ≤ e - V ∧ 1431 ≤ B ∧ 1446 ≤ a := by
  let U := F.select nd left
  let W := F.select nd right
  have au := anchorsOutside F nd left five thirteen three seven l5 l13
  have aw := anchorsOutside F nd right five thirteen three seven r5 r13
  have uw : ∀ p ∈ U.vertices, p ∉ W.vertices :=
    fun _ h => F.disjointSelections nd left right disjoint h
  have un : U.vertices.Nodup := F.selectNodup nd left
  have wn : W.vertices.Nodup := F.selectNodup nd right
  have both : (U.vertices ++ W.vertices).Nodup :=
    List.pairwise_append.mpr ⟨un, wn, fun p hp _ hq eq => uw p hp (eq ▸ hq)⟩
  have pre : (anchors ++ (U.vertices ++ W.vertices)).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨by decide, both, ?_⟩
    intro p hp q hq eq
    subst q
    exact (List.mem_append.mp hq).elim (au p hp) (aw p hp)
  have v5 := F.supplied.mem_iff.mpr (List.mem_append_left _ five)
  have v13 := F.supplied.mem_iff.mpr (List.mem_append_left _ thirteen)
  have anchorSub : anchors ⊆ F.vertices := by
    intro q hq
    simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem v5 three))
    · exact v5
    · exact F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem v13 seven))
    · exact v13
  have inclusion : (anchors ++ (U.vertices ++ W.vertices)) ⊆ F.vertices := by
    intro p h
    rcases List.mem_append.mp h with ha | hw
    · exact anchorSub ha
    · exact (List.mem_append.mp hw).elim (fun h => F.selectSubset nd left h) (fun h => F.selectSubset nd right h)
  obtain ⟨T, part⟩ := extendPrefix pre inclusion
  have perm : F.vertices.Perm (ordinaryVertices U.vertices W.vertices T) := by
    simpa only [ordinaryVertices, anchors, List.cons_append, List.nil_append, List.append_assoc] using part
  have num : eulerNum F.vertices = eulerNum (ordinaryVertices U.vertices W.vertices T) :=
    (perm.map Nat.succ).prod_nat
  rw [num, perm.prod_nat] at unitary
  exact fullForestBound U W T hk ambient half cubic split unitary
    (fun p hp => odd p (perm.mem_iff.mpr hp)) aMod aThree

end Erdos1052.SplitForestDyadic
