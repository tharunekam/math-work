import W863Veronese
import W863SegreFactors
import W863SegreDifferential
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Descent of an arbitrary holomorphic homogeneous lift into the quadratic
Veronese image. A single tensor column represents the original point on a
neighborhood. The differential of its registered projector is the partial
trace of the differential of the given projector. -/
namespace W863VeroneseDescent

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreFactors W863Veronese
open Set Filter
open scoped Topology BigOperators

variable {n d : ℕ}

/-- The first partial trace on ambient matrices is a real continuous linear
map everywhere, including away from the projective image. -/
noncomputable def leftTraceMap (n : ℕ) : HSpace (dim n n) →L[ℝ] HSpace n :=
  ⟨{ toFun := leftTrace n n
     map_add' := by
       intro M N
       funext p
       exact Finset.sum_add_distrib
     map_smul' := by
       intro r M
       funext p
       change (∑ j, r • M (index n n (p.1,j), index n n (p.2,j))) =
         r • ∑ j, M (index n n (p.1,j), index n n (p.2,j))
       rw [Finset.smul_sum] }, W863SegreProduct.continuous_leftTrace⟩

@[simp] theorem leftTraceMap_apply (n : ℕ) (M : HSpace (dim n n)) :
    leftTraceMap n M = leftTrace n n M := rfl

/-- A nonzero tensor column is a homogeneous representative of the partial
trace. The statement is independent of the chosen representative of u. -/
theorem column_recovers {X : Set (HSpace n)} (hX : ProjAlg n X)
    {u : Coordinates (dim n n)} (hu : u ≠ 0) (member : projPt u ∈ W863Veronese.image X)
    (j : Fin (n+1)) (columnNZ : col u j ≠ 0) :
    projPt (col u j) ∈ X ∧ projPt (col u j) = leftTrace n n (projPt u) ∧
      matrixTensor (projPt (col u j)) (projPt (col u j)) = projPt u := by
  obtain ⟨_, _, locus⟩ := hX
  obtain ⟨x, hx, product⟩ := member
  obtain ⟨z, hz, rfl, _⟩ := (locus x).mp hx
  have point : projPt u = projPt (tensor z z) := product.symm.trans (projPt_tensor z z).symm
  obtain ⟨a, _, scaled⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hz)).mp point
  have entries (i : Fin (n+1)) : col u j i = (a * z j) * z i := by
    change u (index n n (i,j)) = _
    rw [scaled, tensor_apply]
    ring
  have coeff : a * z j ≠ 0 := by
    intro he
    apply columnNZ
    funext i
    change col u j i = 0
    rw [entries, he, zero_mul]
  have small : projPt (col u j) = projPt z :=
    (projPt_eq_iff columnNZ hz).mpr ⟨a * z j, coeff, entries⟩
  rw [small, ← product, leftTrace_matrixTensor _ _ (trace_projPt hz)]
  exact ⟨hx, rfl, rfl⟩

/-- At u one nonzero entry selects a column; it stays nonzero throughout V.
On that same V both projector identities and the real derivative identity
hold at every point. -/
theorem local_lift {X : Set (HSpace n)} (hX : ProjAlg n X) {U : Set (HChartSpace d)}
    {g : HChartSpace d → Coordinates (dim n n)} (lift : HolLiftInto (W863Veronese.image X) U g)
    {u : HChartSpace d} (hu : u ∈ U) :
    ∃ j : Fin (n+1), ∃ V : Set (HChartSpace d), IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧
      HolLiftInto X V (fun t => col (g t) j) ∧
      ∀ t ∈ V,
        projPt (col (g t) j) = leftTrace n n (projPt (g t)) ∧
        matrixTensor (projPt (col (g t) j)) (projPt (col (g t) j)) = projPt (g t) ∧
        fderiv ℝ (fun s => projPt (col (g s) j)) t =
          (leftTraceMap n).comp (fderiv ℝ (fun s => projPt (g s)) t) := by
  obtain ⟨i, j, pivot⟩ := exists_pivot (a := n) (b := n) (g u) (lift.2.2 u hu).1
  let V := U ∩ {t | entry (g t) i j ≠ 0}
  have dg (t : HChartSpace d) (ht : t ∈ U) : DifferentiableAt ℂ g t :=
    (lift.2.1 t ht).differentiableAt (lift.1.mem_nhds ht)
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ce : ContinuousAt (fun s => entry (g s) i j) t :=
      (continuous_apply (index n n (i,j))).continuousAt.comp (dg t ht.1).continuousAt
    exact inter_mem (lift.1.mem_nhds ht.1) (ce (isOpen_compl_singleton.mem_nhds ht.2))
  have nz (t : HChartSpace d) (ht : t ∈ V) : col (g t) j ≠ 0 :=
    fun zero => ht.2 (congrFun zero i)
  have facts (t : HChartSpace d) (ht : t ∈ V) :=
    column_recovers hX (lift.2.2 t ht.1).1 (lift.2.2 t ht.1).2 j (nz t ht)
  refine ⟨j, V, openV, ⟨hu, pivot⟩, fun _ h => h.1, ?_, ?_⟩
  · refine ⟨openV, ?_, fun t ht => ⟨nz t ht, (facts t ht).1⟩⟩
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro l
    exact (differentiableAt_apply (index n n (l,j)) (g t)).comp t (dg t ht.1)
  · intro t ht
    refine ⟨(facts t ht).2.1, (facts t ht).2.2, ?_⟩
    let big : HChartSpace d → HSpace (dim n n) := fun s => projPt (g s)
    have db : DifferentiableAt ℝ big t :=
      (W863SegreDifferential.differentiableAt_projector _ (lift.2.2 t ht.1).1).comp t
        ((dg t ht.1).restrictScalars ℝ)
    have germ : (fun s => projPt (col (g s) j)) =ᶠ[𝓝 t] (leftTraceMap n ∘ big) := by
      filter_upwards [openV.mem_nhds ht] with s hs
      exact (facts s hs).2.1
    exact germ.fderiv_eq.trans (((leftTraceMap n).hasFDerivAt.comp t db.hasFDerivAt).fderiv)

end W863VeroneseDescent
