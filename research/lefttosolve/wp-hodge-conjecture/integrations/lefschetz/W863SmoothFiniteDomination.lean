import W863AmbientPartition
import W863FiniteDomination

/-! Replace the continuous tent encoder of the finite Rips carrier by
globally smooth ambient coordinates. The carrier need not triangulate X. -/
namespace W863SmoothFiniteDomination

open Set Metric W863RipsRealization W863PrismCoordinates
open scoped BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [SigmaCompactSpace E]
  {ι : Type*} [Fintype ι] {X : Set E} {δ : ℝ}

/-- A finite ball cover and a supported retraction give a smooth ambient
encoder of a finite clique carrier, with a continuous left homotopy inverse.
The coordinates and their derivatives vanish outside the corresponding balls. -/
theorem exists_smooth_domination (hX : IsClosed X) (c : ι → E)
    (inX : ∀ i, c i ∈ X) (cover : X ⊆ ⋃ i, ball (c i) (δ / 2))
    (R : C(E,E)) (fixed : ∀ x ∈ X, R x = x)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, R (blend t x y) ∈ X) :
    ∃ (ρ : ι → E → ℝ) (f : C(X, ↥(Carrier c δ))) (g : C(↥(Carrier c δ), X)),
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ x : X, ∀ i, (f x).val.val i = ρ i x.val) ∧
      (∀ i x, x ∉ ball (c i) (δ / 2) →
        ρ i x = 0 ∧ fderiv ℝ (ρ i) x = 0) ∧
      ContinuousMap.Homotopic (ContinuousMap.id X) (g.comp f) := by
  obtain ⟨ρ, hs, hn, hsum, _hsub, hz⟩ :=
    W863AmbientPartition.exists_smooth_coordinates hX
      (fun i => ball (c i) (δ / 2)) (fun _ => isOpen_ball) cover
  have nearCoord (x : X) (i : ι) (hi : 0 < ρ i x.val) :
      dist (c i) x.val < δ / 2 := by
    have hm : x.val ∈ ball (c i) (δ / 2) := by
      by_contra h
      exact hi.ne' (hz i x.val h).1
    exact (dist_comm (c i) x.val).trans_lt (mem_ball.mp hm)
  let q : C(X, Point ι) :=
    ⟨fun x => ⟨fun i => ρ i x.val, fun i => hn i x.val, hsum x.val x.property⟩,
      Continuous.subtype_mk (continuous_pi fun i =>
        (hs i).continuous.comp continuous_subtype_val) _⟩
  have hq (x : X) : q x ∈ Carrier c δ := by
    intro i j hi hj
    calc
      dist (c i) (c j) ≤ dist (c i) x.val + dist x.val (c j) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (nearCoord x i hi)
        ((dist_comm x.val (c j)).trans_lt (nearCoord x j hj))
      _ = δ := add_halves δ
  let f : C(X, ↥(Carrier c δ)) :=
    ⟨fun x => ⟨q x, hq x⟩, q.continuous.subtype_mk _⟩
  have near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X := by
    intro x hx y hy
    simpa only [blend_one] using tube x hx y hy 1 ⟨zero_le_one, le_rfl⟩
  let g := realize c inX R near
  let b : X → E := fun x => barycenter c (f x).val
  have hb : Continuous b :=
    (continuous_barycenter c).comp (continuous_subtype_val.comp f.continuous)
  have close (x : X) : dist (b x) x.val < δ := by
    apply dist_barycenter_lt
    intro i hi
    have hhalf : dist (c i) x.val < δ / 2 := nearCoord x i hi
    have hp : 0 < δ / 2 := lt_of_le_of_lt dist_nonneg hhalf
    exact hhalf.trans (by linarith)
  refine ⟨ρ, f, g, hs, fun _ _ => rfl, hz, ?_⟩
  refine ⟨{ toFun := ?_, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · exact fun tx => ⟨R (blend tx.1.val tx.2.val (b tx.2)),
      tube tx.2.val tx.2.property _ (close tx.2) tx.1.val tx.1.property⟩
  · apply Continuous.subtype_mk
    exact R.continuous.comp ((continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((hb.comp continuous_snd).sub (continuous_subtype_val.comp continuous_snd))))
  · intro x
    apply Subtype.ext
    exact (congrArg R (blend_zero x.val (b x))).trans (fixed x.val x.property)
  · intro x
    apply Subtype.ext
    exact congrArg R (blend_one x.val (b x))

end W863SmoothFiniteDomination
