import CompactSpokePhysical
import CompactSevenData

namespace Erdos132.CompactSevenExample
open Erdos132.IntegerPolynomialTape Erdos132.CompactSpokeChart

/-- For an actual heptagon observer with a marked cross label at 1 and two
specified internal chords at z and z², the spoke at z⁴ must be new. -/
theorem fourth_is_new {z w x : ℂ} (prim : IsPrimitiveRoot z 7) (wu : ‖w‖=1)
    (away : w^14≠1) (nc : x≠0) (oc : ‖x‖≠1)
    (a : dist x 1=FourSpokeChart.old 7 z w 3) (b : dist x z=FourSpokeChart.old 7 z w 0)
    (c : dist x (z^2)=FourSpokeChart.old 7 z w 0) :
    ¬∃h<10,dist x (z^4)=FourSpokeChart.old 7 z w h := by
  letI : Fact (Nat.Prime 1051):=⟨by decide +kernel⟩
  have root : IsPrimitiveRoot (217 : ZMod 1051) 7 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide)
    · decide +kernel
    · intro j pos bound
      interval_cases j <;> decide +kernel
  have vanish : val z [1,1,1,1,1,1,1]=0 := by
    have h:=prim.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at h
    simp only [val,Int.cast_one,Int.cast_zero,mul_zero,add_zero]
    linear_combination h
  intro observed
  exact impossible (by decide : 3≤7) prim 217 root wu away nc oc _ vanish 3 0 0
    (by decide) (by decide) (by decide) a b c _ CompactSpokePages.r7_1051_0_0_8_checked observed

end Erdos132.CompactSevenExample
#print axioms Erdos132.CompactSevenExample.fourth_is_new
