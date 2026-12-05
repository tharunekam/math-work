import BinaryRingCertificate
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.ZMod

/-! Applying a binary order certificate to F[X]/(X²−tX+n). -/

namespace W91.QuadraticRingCertificate

open W91.FiniteRingCertificate W91.BinaryRingCertificate

theorem field_and_order {F : Type*} [Field F] [Fintype F] (t n : F)
    (m : ℕ) (hm : 0 < m) (hsize : (Fintype.card F)^2 = m+1)
    (hc : checks (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) m) :
    IsField (QuadraticAlgebra F (-n) t) ∧
      orderOf (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) = m := by
  classical
  let E := QuadraticAlgebra F (-n) t
  let e := QuadraticAlgebra.equivProd (-n) t
  let : Fintype E := Fintype.ofEquiv (F × F) e.symm
  have hcard : Fintype.card E = m+1 := by
    calc
      Fintype.card E = Fintype.card (F × F) := Fintype.card_congr e
      _ = (Fintype.card F)^2 := by rw [Fintype.card_prod, pow_two]
      _ = m+1 := hsize
  exact ⟨isField_of_checks (R := E) _ m hm hcard hc, order_eq_of_checks _ m hm hc⟩

/-- First nontrivial quartic witness. The binary exponents are 24, 12 and 8. -/
theorem order_certificate_five :
    checks (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 5) (-2) 1) 24 := by
  let x : QuadraticAlgebra (ZMod 5) (-2) 1 := QuadraticAlgebra.omega
  let top := [false,false,false,true,true]
  let twelve := [false,false,true,true]
  let eight := [false,false,false,true]
  let tests : List (ℕ × List Bool) := [(2,twelve),(2,twelve),(2,twelve),(3,eight)]
  exact checks_of_binary_factorization x top tests (by decide) (by decide)
    (by decide) (by decide)

theorem field_and_order_five :
    IsField (QuadraticAlgebra (ZMod 5) (-2) 1) ∧
      orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 5) (-2) 1) = 24 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply field_and_order (1 : ZMod 5) 2 24 (by decide)
  · simpa only [ZMod.card] using (show 5^2 = 24+1 by decide)
  · exact order_certificate_five

end W91.QuadraticRingCertificate
