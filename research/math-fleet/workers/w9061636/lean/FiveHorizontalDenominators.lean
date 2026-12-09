import FiveHorizontalSections
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdjoinRoot

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- A product of horizontal linear factors clears the corresponding
point-ideal product. The factors are sections of O(1) on either chart,
so their total twist is exactly the number of factors. -/
theorem horizontal_denominator {R ι : Type*} [CommRing R] [Fintype ι]
    (I : ι→Ideal R) (L : ι→R) (hL : ∀i,L i∈I i) :
    (∏i,L i)∈∏i,I i := by
  classical
  have step (U:Finset ι) : (∏i∈U,L i)∈∏i∈U,I i := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi]
      exact Ideal.mul_mem_mul (hL i) ih
  exact step Finset.univ

theorem homogeneous_denominator_overlap {R ι : Type*} [CommRing R] [Fintype ι]
    (a b : ι→R) (x t:R) (h:t*x=1) :
    (∏i,b i+a i*t)=t^(Fintype.card ι)*(∏i,a i+b i*x) := by
  have eq (j:ι) : b j+a j*t=t*(a j+b j*x) := by linear_combination -(b j)*h
  simp_rw [eq]
  rw [Finset.prod_mul_distrib]
  simp

/-- If a finite horizontal quotient is used to impose divisor conditions,
a residue vanishing at every order is genuinely zero. -/
theorem finite_conditions_closed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) (hj : I≤Ring.jacobson R)
    (x : M) (h : ∀n,x∈I^n • (⊤:Submodule R M)) : x=0 := by
  have hmem : x∈⨅ n:ℕ,I^n • (⊤:Submodule R M) := by simpa only [Submodule.mem_iInf] using h
  rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I hj] at hmem
  exact Submodule.mem_bot.mp hmem

/-- A formal polynomial family satisfying every finite horizontal
condition after reduction has an algebraic limit satisfying the original
condition as soon as the residual linear error lies in powers of I. -/
theorem algebraic_vanishing_of_formal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) (hj : I≤Ring.jacobson R)
    (L : R[X]×R[X]→ₗ[R]M) (P Q : R[X]) (f : ℕ→R[X]×R[X])
    (small : ∀n, L ((P,Q)-f n)∈I^n • (⊤:Submodule R M))
    (vanish : ∀n,L (f n)∈I^n • (⊤:Submodule R M)) : L (P,Q)=0 := by
  apply finite_conditions_closed I hj
  intro n
  have both := (I^n • (⊤:Submodule R M)).add_mem (small n) (vanish n)
  simpa only [map_sub,sub_add_cancel] using both

#print axioms horizontal_denominator
#print axioms homogeneous_denominator_overlap
#print axioms finite_conditions_closed
end
end BealCM.FiveFibre.FormalPicard
