import W863NearestRepresentatives
import W863Bernstein
import W863PlanePresentation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! For a controlled nearest word, adjoining one real scale gives a set of
Hausdorff dimension at most the simplex degree plus one. The scale is
unbounded. Projecting onto one more real coordinate gives empty interior. -/

namespace W863PivotThin

open Set OMA.S_wp_hodge_conjecture W863NearestRepresentatives W863VertexRounding
open W863PlanePresentation W863RealEquations W863ProjectiveEuclidean W863SimplexInterior
open scoped ContDiff ENNReal NNReal BigOperators

/-- A pairwise estimate on two indexed families gives a Lipschitz map on the
first range onto the second. Fibers and repeated parameters are allowed. -/
theorem dimH_range_le_of_control {I E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] (u : I → E) (v : I → F) (K : ℝ≥0)
    (control : ∀ i j, dist (v i) (v j) ≤ K * dist (u i) (u j)) :
    dimH (range v) ≤ dimH (range u) := by
  classical
  let g (x : E) := if h : x ∈ range u then v (Classical.choose h) else 0
  have gv (i : I) : g (u i) = v i := by
    have mem : u i ∈ range u := mem_range_self i
    dsimp only [g]
    rw [dif_pos mem]
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    simpa only [Classical.choose_spec mem, dist_self, mul_zero] using
      control (Classical.choose mem) i
  have lip : LipschitzOnWith K g (range u) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simpa only [gv] using control i j
  refine (dimH_mono ?_).trans lip.dimH_image_le
  rintro _ ⟨i,rfl⟩
  exact ⟨u i, mem_range_self i, gv i⟩

/-- Real and imaginary entries of a fixed column, read after real scaling. -/
noncomputable def scaledTuple {n j m : ℕ} (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1))
    (s : Simplex j (HSpace n)) (w : BarySimplex j × ℝ) : Fin m → ℝ :=
  fun k => w.2 * realCoordinates (column (s w.1) p) (a k)

theorem dimH_scaled {n j m : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) (control : TwoPointControl v s)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) :
    dimH (range (scaledTuple p a s)) ≤ ((j+1 : ℕ) : ℝ≥0∞) := by
  let affineQuery (z : Param j) : HSpace n := ∑ i, W863Bernstein.coord i z • v i
  have smoothQuery : ContDiff ℝ 1 affineQuery :=
    ContDiff.sum fun i _ => (W863Bernstein.smooth_coord i 1).smul contDiff_const
  let chart (x : Fin (j+1) → ℝ) : ℝ × Ambient n := (x 0, e n (affineQuery (Fin.tail x)))
  have smoothTail : ContDiff ℝ 1 (Fin.tail : (Fin (j+1) → ℝ) → (Fin j → ℝ)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have smoothChart : ContDiff ℝ 1 chart :=
    (contDiff_apply ℝ ℝ (0 : Fin (j+1))).prodMk
      ((e n).contDiff.comp (smoothQuery.comp smoothTail))
  let query (w : BarySimplex j × ℝ) := (w.2, e n (affineSimplex v w.1))
  let values (w : BarySimplex j × ℝ) := (w.2, e n (s w.1))
  have contained : range query ⊆ range chart := by
    rintro _ ⟨⟨t,b⟩,rfl⟩
    refine ⟨Fin.cons b (affine t), Prod.ext rfl ?_⟩
    apply congrArg (e n)
    change (∑ i, W863Bernstein.coord i (Fin.tail (Fin.cons (α := fun _ : Fin (j+1) => ℝ) b (affine t))) • v i) =
      ∑ i, t.val i • v i
    simp only [Fin.tail_cons, W863Bernstein.coord_affine]
  have pair (z w : BarySimplex j × ℝ) :
      dist (values z) (values w) ≤ (2 : ℝ≥0) * dist (query z) (query w) := by
    change max (dist z.2 w.2) (dist (e n (s z.1)) (e n (s w.1))) ≤
      (2 : ℝ) * max (dist z.2 w.2) (dist (e n (affineSimplex v z.1)) (e n (affineSimplex v w.1)))
    apply max_le
    · have lower := le_max_left (dist z.2 w.2)
        (dist (e n (affineSimplex v z.1)) (e n (affineSimplex v w.1)))
      have nonneg : 0 ≤ dist z.2 w.2 := dist_nonneg
      linarith
    · exact (control z.1 w.1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  let extract (z : ℝ × Ambient n) (k : Fin m) := z.1 * z.2 ((a k).1, (a k).2, p)
  have smoothExtract : ContDiff ℝ 1 extract := by
    apply contDiff_pi.mpr
    intro k
    let L : Ambient n →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (β := fun _ : Index n => ℝ) ((a k).1, (a k).2, p)
    exact contDiff_fst.mul (L.contDiff.comp contDiff_snd)
  have component (M : HSpace n) (c : Bool × Fin (n+1)) :
      e n M (c.1,c.2,p) = realCoordinates (column M p) c := by
    rcases c with ⟨b,i⟩
    cases b <;> rfl
  have imageSub : range (scaledTuple p a s) ⊆ extract '' range values := by
    rintro _ ⟨w,rfl⟩
    refine ⟨values w,mem_range_self w,?_⟩
    funext k
    exact congrArg (fun x : ℝ => w.2 * x) (component (s w.1) (a k))
  calc
    dimH (range (scaledTuple p a s)) ≤ dimH (extract '' range values) := dimH_mono imageSub
    _ ≤ dimH (range values) := smoothExtract.contDiffOn.dimH_image_le convex_univ (subset_univ _)
    _ ≤ dimH (range query) := dimH_range_le_of_control query values 2 pair
    _ ≤ dimH (range chart) := dimH_mono contained
    _ ≤ ((j+1 : ℕ) : ℝ≥0∞) := by simpa only [Module.finrank_fin_fun] using smoothChart.dimH_range_le

/-- Restrictions to any parameter subset satisfy the same empty-interior
conclusion, including an empty subset or a zero-dimensional simplex. -/
theorem interior_empty_of_subset {n j : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) (control : TwoPointControl v s)
    (p : Fin (n+1)) (a : Fin (j+2) → Bool × Fin (n+1))
    {S : Set (Fin (j+2) → ℝ)} (hs : S ⊆ range (scaledTuple p a s)) : interior S = ∅ := by
  by_contra h
  have bound := (dimH_mono hs).trans (dimH_scaled v s control p a)
  rw [Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr h),
    Module.finrank_fin_fun] at bound
  have impossible : j+2 ≤ j+1 := by exact_mod_cast bound
  omega

end W863PivotThin
