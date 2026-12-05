import CertifiedPhaseWindow

namespace W91.CertifiedPhaseExamples

open W91.FiniteRingCertificate W91.BinaryRingCertificate
open W91.BosePhaseWindow W91.CertifiedPhaseWindow

set_option maxRecDepth 10000

/-- The archived row over F₇ uses the recurrence parameters (5,5,5,6).
It avoids 1 for seventeen consecutive sites and gives seven integer marks. -/
theorem interval_seven :
    7 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (31 : ℕ)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let x : QuadraticAlgebra (ZMod 7) (-5) 5 := QuadraticAlgebra.omega
  let top := [false,false,false,false,true,true]
  let div2 := [false,false,false,true,true]
  let div3 := [false,false,false,false,true]
  let tests : List (ℕ × List Bool) := [(2,div2),(2,div2),(2,div2),(2,div2),(3,div3)]
  have hc : checks x 48 := checks_of_binary_factorization x top tests (by decide)
    (by decide) (by decide) (by decide)
  exact interval_of_checks 7 (by decide) (ZMod.card 7) 5 5 5 6 hc
    (Or.inl (by decide)) 17 (by decide) (by decide)

end W91.CertifiedPhaseExamples
