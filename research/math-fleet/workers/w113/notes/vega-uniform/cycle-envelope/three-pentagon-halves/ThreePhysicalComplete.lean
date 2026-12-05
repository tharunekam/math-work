import ThreeCoverage
import ThreeSimplexPhysical
import FaceHalfComplete
import TubeScheduleCensus

open W113Vega13
namespace VegaThreePentagons.Physical
noncomputable section

private def IsOriginalPentagon (m : Nat) : Prop :=
  m < 8192 ∧ VegaCycleTubes.ScheduleCensus.bitCount m = 5 ∧
    VegaCycleCensus.inducedCycle m = true

private theorem listed {m : Nat} (h : IsOriginalPentagon m) :
    m ∈ VegaFaceHalves.knownCycles := by
  obtain ⟨row,mem,eq⟩ :=
    (VegaCycleTubes.ScheduleCensus.original_cycle_iff_scheduled m h.1 h.2.1).mp h.2.2
  have ids : VegaCycleTubes.schedules.map Prod.fst = VegaFaceHalves.knownCycles := rfl
  rw [← ids]
  exact List.mem_map.mpr ⟨row,mem,eq⟩

private theorem repeated_first {i k : Nat} (hi : IsOriginalPentagon i) (hk : IsOriginalPentagon k)
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (mass : u+x+y+z=1) :
    SparseHalf (originalWeight i i k u x y z) := by
  have h := VegaFaceHalves.Physical.every_two_pentagon_face i k hi.1 hk.1 hi.2.1 hk.2.1
    hi.2.2 hk.2.2 u (x+y) z hu (add_nonneg hx hy) hz (by linarith only [mass])
  have eq : originalWeight i i k u x y z =
      VegaFaceHalves.Physical.originalWeight i k u (x+y) z := by
    funext v
    unfold originalWeight VegaFaceHalves.Physical.originalWeight
    cases a : VegaC00Primitive.bit i (FlatVega.flatten v).val <;>
      cases b : VegaC00Primitive.bit k (FlatVega.flatten v).val <;>
      simp [a,b] <;> ring
  rw [eq]
  exact h

private theorem increasing {i j k : Nat}
    (hi : IsOriginalPentagon i) (hj : IsOriginalPentagon j) (hk : IsOriginalPentagon k)
    (ij : i<j) (jk : j<k)
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (mass : u+x+y+z=1) :
    SparseHalf (originalWeight i j k u x y z) := by
  obtain ⟨cert⟩ := VegaThreePentagons.covers (listed hi) (listed hj) (listed hk) ij jk
  exact cover_sparse_half cert u x y z hu hx hy hz mass

/-- On the original thirteen-vertex Vega graph, every nonnegative normalized
mixture of uniform probability and three arbitrary induced five-cycle
probabilities admits a sparse half. The cycle masks may coincide and any
individual barycentric coordinate, including the uniform coordinate, may vanish. -/
theorem every_three_pentagon_face (i j k : Nat)
    (ib : i<8192) (jb : j<8192) (kb : k<8192)
    (ifive : VegaCycleTubes.ScheduleCensus.bitCount i=5)
    (jfive : VegaCycleTubes.ScheduleCensus.bitCount j=5)
    (kfive : VegaCycleTubes.ScheduleCensus.bitCount k=5)
    (ic : VegaCycleCensus.inducedCycle i=true) (jc : VegaCycleCensus.inducedCycle j=true)
    (kc : VegaCycleCensus.inducedCycle k=true)
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (mass : u+x+y+z=1) :
    SparseHalf (originalWeight i j k u x y z) := by
  have hi : IsOriginalPentagon i := ⟨ib,ifive,ic⟩
  have hj : IsOriginalPentagon j := ⟨jb,jfive,jc⟩
  have hk : IsOriginalPentagon k := ⟨kb,kfive,kc⟩
  by_cases eij : i=j
  · subst j
    exact repeated_first hi hk u x y z hu hx hy hz mass
  by_cases eik : i=k
  · subst k
    rw [swap_last i j i u x y z]
    exact repeated_first hi hj u x z y hu hx hz hy (by linarith only [mass])
  by_cases ejk : j=k
  · subst k
    rw [swap_first i j j u x y z, swap_last j i j u y x z]
    exact repeated_first hj hi u y z x hu hy hz hx (by linarith only [mass])
  by_cases ij : i<j
  · by_cases jk : j<k
    · exact increasing hi hj hk ij jk u x y z hu hx hy hz mass
    · by_cases ik : i<k
      · rw [swap_last i j k u x y z]
        exact increasing hi hk hj ik (by omega) u x z y hu hx hz hy (by linarith only [mass])
      · rw [swap_last i j k u x y z, swap_first i k j u x z y]
        exact increasing hk hi hj (by omega) ij u z x y hu hz hx hy (by linarith only [mass])
  · by_cases ik : i<k
    · rw [swap_first i j k u x y z]
      exact increasing hj hi hk (by omega) ik u y x z hu hy hx hz (by linarith only [mass])
    · by_cases jk : j<k
      · rw [swap_first i j k u x y z, swap_last j i k u y x z]
        exact increasing hj hk hi jk (by omega) u y z x hu hy hz hx (by linarith only [mass])
      · rw [swap_first i j k u x y z, swap_last j i k u y x z, swap_first j k i u y z x]
        exact increasing hk hj hi (by omega) (by omega) u z y x hu hz hy hx
          (by linarith only [mass])

end
end VegaThreePentagons.Physical
#print axioms VegaThreePentagons.Physical.every_three_pentagon_face
