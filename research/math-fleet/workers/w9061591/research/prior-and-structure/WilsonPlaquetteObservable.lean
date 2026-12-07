import WilsonFamilyConstruction
import Mathlib.Topology.Instances.Matrix

namespace W9061591.WilsonConstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- The four corners of a positively oriented plaquette, as fixed offsets in
the infinite integer lattice before reduction modulo the chosen period. -/
def corners (i j : Axis) : Finset (Axis → ℤ) :=
  {0, Pi.single i 1, Pi.single j 1, Pi.single i 1 + Pi.single j 1}

private def reduceOffset (l : ℕ+) (z : Axis → ℤ) : Site l :=
  fun k => (z k : ZMod l.val)

private theorem reduce_zero (l : ℕ+) : reduceOffset l 0 = 0 := by
  funext k
  simp [reduceOffset]

private theorem reduce_single (l : ℕ+) (i : Axis) :
    reduceOffset l (Pi.single i 1) = Pi.single i 1 := by
  funext k
  by_cases h : k=i
  · subst k
    simp [reduceOffset]
  · simp [reduceOffset, Pi.single_eq_of_ne h]

private theorem reduce_add (l : ℕ+) (z w : Axis → ℤ) :
    reduceOffset l (z+w) = reduceOffset l z + reduceOffset l w := by
  funext k
  simp [reduceOffset]

/-- Agreement on the edges with both endpoints in the four-corner stencil
is enough to identify the actual nonabelian plaquette product. -/
theorem plaquette_from_corners {g : GaugeGroup} {l : ℕ+} (x : Site l) (i j : Axis)
    (U V : Configuration g l)
    (agree : ∀ e : Site l × Axis,
      e.1 ∈ (corners i j).image (fun z => reduceOffset l z + x) →
      e.1 + Pi.single e.2 1 ∈ (corners i j).image (fun z => reduceOffset l z + x) →
      U e = V e) :
    plaquette U x i j = plaquette V x i j := by
  let sites := (corners i j).image (fun z => reduceOffset l z + x)
  have mem (z : Axis → ℤ) (hz : z ∈ corners i j) : reduceOffset l z+x ∈ sites :=
    Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have hx : x ∈ sites := by
    simpa only [reduce_zero,zero_add] using mem 0 (by simp [corners])
  have hi : x + Pi.single i 1 ∈ sites := by
    simpa only [reduce_single,add_comm] using mem (Pi.single i 1) (by simp [corners])
  have hj : x + Pi.single j 1 ∈ sites := by
    simpa only [reduce_single,add_comm] using mem (Pi.single j 1) (by simp [corners])
  have cross : reduceOffset l (Pi.single i 1 + Pi.single j 1) + x =
      x + Pi.single i 1 + Pi.single j 1 := by
    rw [reduce_add,reduce_single,reduce_single]
    ac_rfl
  have hij : x + Pi.single i 1 + Pi.single j 1 ∈ sites := by
    rw [← cross]
    exact mem (Pi.single i 1 + Pi.single j 1) (by simp [corners])
  have hji : x + Pi.single j 1 + Pi.single i 1 ∈ sites := by
    rwa [add_right_comm x]
  have h1 := agree (x,i) hx hi
  have h2 := agree (x+Pi.single i 1,j) hi hij
  have h3 := agree (x+Pi.single j 1,i) hj hji
  have h4 := agree (x,j) hx hj
  simp only [plaquette,h1,h2,h3,h4]

noncomputable def plaquetteTrace (g : GaugeGroup) (i j : Axis) : LocalObservable g where
  value N p x U := (plaquette U x i j).val.val.trace
  continuous N p x := by
    have h : Continuous (fun U : Configuration g (latticeSize N p) => plaquette U x i j) := by
      unfold plaquette
      fun_prop
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp h)).matrix_trace
  invariant N p x t U := by
    rw [WilsonGauge.plaquette_transform,WilsonGauge.trace_conjugate]
  localSupport := by
    refine ⟨corners i j, ?_⟩
    intro N p x
    dsimp only
    intro U V same
    rw [plaquette_from_corners x i j U V same]

theorem plaquetteTrace_identity (g : GaugeGroup) (i j : Axis) (N p : ℕ)
    (x : Site (latticeSize N p)) :
    (plaquetteTrace g i j).value N p x 1 = (g.n+1 : ℕ) := by
  simp [plaquetteTrace,plaquette,Matrix.trace_one]

end W9061591.WilsonConstruction
