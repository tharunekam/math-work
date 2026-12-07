import BareSexticDual323A
import BareSexticDual323B
import BareSexticDual323C

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323

/-- The original 36 complete signed fibres exclude every nonzero scalar linear
projection of any model whose vertical-square coefficient has degree at most
three. All reduced total-degree-at-most-five polynomials belong to this class. -/
theorem no_nonzero_quintic_signed_component (L : Point → T) (lin : Additive L)
    (a b : V H → T) (p : List (Term H)) (obs : SignedObservations L (verticalModel a b p)) :
    ∀ q, L q=0 := by
  have f := observations_trace L lin a b p obs
  have bz (i : Coordinate) : L (axis i 1)=0 := by
    cases i
    · exact vanish_witness L lin p f _ _ certificate0
    · exact vanish_witness L lin p f _ _ certificate1
    · exact vanish_witness L lin p f _ _ certificate2
    · exact vanish_witness L lin p f _ _ certificate3
    · exact vanish_witness L lin p f _ _ certificate4
    · exact vanish_witness L lin p f _ _ certificate5
    · exact vanish_witness L lin p f _ _ certificate6
  have sz (i : Coordinate) (k : T) : L (axis i k)=0 := by
    rcases trits k with hk | hk | hk
    · rw [hk,axisZero,lin.zeroEq]
    · rw [hk,bz]
    · rw [hk,axisTwo,lin.plusEq,bz] <;> rfl
  intro v
  rw [← decomposition v]
  simp only [vectorSum,lin.plusEq,lin.zeroEq,sz] <;> rfl

end W102.Sextic323
