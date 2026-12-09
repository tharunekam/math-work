import W57RelativeMaximal

open scoped Classical

namespace W57.ActiveConnectivity

abbrev UnitReach {ι : Type*} (P : ι → ℂ) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun a b => dist (P a) (P b) = 1) i j

theorem UnitReach.reverse {ι : Type*} {P : ι → ℂ} {i j : ι} (h : UnitReach P i j) :
    UnitReach P j i := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hstep ih =>
    exact (Relation.ReflTransGen.single (r := fun a b => dist (P a) (P b) = 1)
      (by rwa [dist_comm (P z) (P y)])).trans ih

/-- The reachable component of an excluded site is a closed unit cut. The original
diameter walk lies entirely outside it, and any two labels in it have an internal walk. -/
theorem component_lists_of_unreachable {ι : Type*} [Fintype ι] {P : ι → ℂ} {a d w : ι}
    (had : UnitReach P a d) (hw : ¬ UnitReach P a w) :
    ∃ S : Finset ι, S.Nonempty ∧
      (∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1) ∧
      (∃ fixedTail : List ι, (∀ i ∈ a::fixedTail, i ∉ S) ∧
        (a::fixedTail).IsChain (fun i j => dist (P i) (P j) = 1) ∧
        (a::fixedTail).getLast (by simp) = d) ∧
      ∀ b ∈ S, ∀ e ∈ S, ∃ movingTail : List ι, (∀ i ∈ b::movingTail, i ∈ S) ∧
        (b::movingTail).IsChain (fun i j => dist (P i) (P j) = 1) ∧
        (b::movingTail).getLast (by simp) = e := by
  classical
  let S := Finset.univ.filter (fun i => UnitReach P w i)
  have smem (i : ι) : i ∈ S ↔ UnitReach P w i := by simp [S]
  obtain ⟨L,hL,hend⟩ := List.exists_isChain_cons_of_relationReflTransGen had
  have from_a : ∀ i ∈ a::L, UnitReach P a i :=
    hL.induction (UnitReach P a) (a::L) (fun _ _ edge prev => prev.tail edge) (fun _ => .refl)
  refine ⟨S,⟨w,(smem w).mpr .refl⟩,?_,⟨L,?_,hL,hend⟩,?_⟩
  · intro i hi j hj h
    exact hj ((smem j).mpr (((smem i).mp hi).tail h))
  · intro i hi hs
    exact hw ((from_a i hi).trans (UnitReach.reverse ((smem i).mp hs)))
  · intro b hb e he
    have hr := (UnitReach.reverse ((smem b).mp hb)).trans ((smem e).mp he)
    obtain ⟨M,hM,hend'⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
    refine ⟨M,?_,hM,hend'⟩
    intro i hi
    apply (smem i).mpr
    exact hM.induction (UnitReach P w) (b::M) (fun _ _ edge prev => prev.tail edge)
      (fun _ => (smem b).mp hb) i hi

/-- The displacement of both endpoints of a unit path, and the path itself, survive
preservation of all oriented unit-edge vectors. -/
theorem KeepsUnitVectors.path {ι : Type*} [Fintype ι] {P Q : ι → ℂ}
    (h : KeepsUnitVectors P Q) {a d : ι} (hr : UnitReach P a d) :
    UnitReach Q a d ∧ Q d-Q a=P d-P a := by
  induction hr with
  | refl => exact ⟨.refl,by simp⟩
  | @tail y z _ hstep ih =>
    exact ⟨ih.1.tail (h.unit_dist hstep),by linear_combination h y z hstep + ih.2⟩

/-- Common translation preserves relative maximality, since all edge vectors are unchanged. -/
theorem TriangleFreeMaximal.add_right {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) (c : ℂ) : TriangleFreeMaximal (fun i => P i+c) D := by
  classical
  have hd (i j : ι) : dist (P i+c) (P j+c) = dist (P i) (P j) := dist_add_right _ _ _
  have hk : pairsAt (fun i => P i+c) 1 = pairsAt P 1 := by
    ext e
    simp only [pairsAt,Finset.mem_filter,Finset.mem_univ,true_and,hd]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    simpa only [hd] using hM.1 i j hij
  · intro i j k hij hjk hik
    exact hM.2.1 i j k ((hd i j) ▸ hij) ((hd j k) ▸ hjk) ((hd i k) ▸ hik)
  · intro Q hf ht hv
    rw [hk]
    apply hM.2.2 Q hf ht
    intro i j hij
    have he := hv i j ((hd i j).trans hij)
    simpa only [add_sub_add_right_eq_sub] using he

/-- Starting at a fixed placement, obtain a relatively maximal representative with
the same two endpoint positions of any prescribed unit path. -/
theorem exists_maximal_fixing_diameter_path {ι : Type*} [Fintype ι]
    {P : ι → ℂ} {D : ℝ} (hf : Feasible P D) (ht : NoUnitTriangle P)
    {a d : ι} (hr : UnitReach P a d) :
    ∃ Q : ι → ℂ, TriangleFreeMaximal Q D ∧ KeepsUnitVectors P Q ∧
      UnitReach Q a d ∧ Q a=P a ∧ Q d=P d := by
  obtain ⟨Q,hQ,hv⟩ := exists_triangleFreeMaximal hf ht
  let c := P a-Q a
  obtain ⟨hpath,he⟩ := hv.path hr
  have hk : KeepsUnitVectors Q (fun i => Q i+c) := by
    intro i j _
    exact add_sub_add_right_eq_sub _ _ _
  exact ⟨_,hQ.add_right c,hv.trans hk,(hk.path hpath).1,by dsimp [c]; abel,
    by dsimp [c]; linear_combination he⟩

#print axioms component_lists_of_unreachable
#print axioms exists_maximal_fixing_diameter_path

end W57.ActiveConnectivity
