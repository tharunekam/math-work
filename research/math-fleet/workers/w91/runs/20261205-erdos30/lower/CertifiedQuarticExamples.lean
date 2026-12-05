import CertifiedQuarticInterval

/-! Kernel-reduced nonexceptional prime rows and their integer Sidon bounds. -/

namespace W91.CertifiedQuarticExamples

open W91.FiniteRingCertificate W91.BinaryRingCertificate
open W91.CertifiedQuarticInterval

set_option maxRecDepth 10000

theorem order_certificate_eleven :
    checks (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 11) (-2) 4) 120 := by
  let x : QuadraticAlgebra (ZMod 11) (-2) 4 := QuadraticAlgebra.omega
  let top := [false,false,false,true,true,true,true]
  let div2 := [false,false,true,true,true,true]
  let div3 := [false,false,false,true,false,true]
  let div5 := [false,false,false,true,true]
  let tests : List (ℕ × List Bool) := [(2,div2),(2,div2),(2,div2),(3,div3),(5,div5)]
  exact checks_of_binary_factorization x top tests (by decide) (by decide)
    (by decide) (by decide)

theorem interval_eleven :
    11 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (96 : ℕ)) := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact interval_of_prime_row 11 (by decide) 4 2 order_certificate_eleven
    (by decide) (by decide)

theorem order_certificate_thirteen :
    checks (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 13) (-7) 11) 168 := by
  let x : QuadraticAlgebra (ZMod 13) (-7) 11 := QuadraticAlgebra.omega
  let top := [false,false,false,true,false,true,false,true]
  let div2 := [false,false,true,false,true,false,true]
  let div3 := [false,false,false,true,true,true]
  let div7 := [false,false,false,true,true]
  let tests : List (ℕ × List Bool) := [(2,div2),(2,div2),(2,div2),(3,div3),(7,div7)]
  exact checks_of_binary_factorization x top tests (by decide) (by decide)
    (by decide) (by decide)

theorem interval_thirteen :
    13 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (140 : ℕ)) := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact interval_of_prime_row 13 (by decide) 11 7 order_certificate_thirteen
    (by decide) (by decide)

end W91.CertifiedQuarticExamples
