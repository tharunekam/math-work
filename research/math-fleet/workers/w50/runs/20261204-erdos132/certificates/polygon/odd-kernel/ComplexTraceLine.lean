import TraceGalois
import Mathlib

namespace Erdos132.TraceGalois
open Finset
open scoped Classical

theorem embedded_line (m : ℕ) [NeZero m] (K L : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] [Field L] (f : K→+*L) (odd : Nat.Coprime 2 m)
    (small : 2<m) (a b : L) (an : a≠0) (x y : Fin 3→K)
    (xr : ∀i,(x i)^m=1) (yr : ∀i,(y i)^m=1)
    (distinct : Function.Injective (fun i => tr (x i)))
    (line : ∀i,f (tr (y i))=a*f (tr (x i))+b) : a=1 ∧ b=0 := by
  obtain ⟨σ,action⟩ := exists_power m 2 K odd small
  have ne : tr (x 0)≠tr (x 1) := fun eq => (by decide : (0 : Fin 3)≠1) (distinct eq)
  obtain ⟨s,t,as,bt⟩ := slope_descends f ne (line 0) (line 1)
  have sn : s≠0 := by
    intro zero
    rw [zero,map_zero] at as
    exact an as.symm
  have values (i : Fin 3) : s*tr (x i)+t=tr (y i) := by
    apply f.injective
    rw [map_add,map_mul,as,bt,line]
  have conclusion := three_values σ.toRingEquiv.toRingHom s t sn _ distinct
    (fun i => trace_doubles σ action (x i) (xr i)) (by
      intro i
      rw [values i]
      exact trace_doubles σ action (y i) (yr i))
  exact ⟨as.symm.trans ((congrArg f conclusion.1).trans (map_one f)),
    bt.symm.trans ((congrArg f conclusion.2).trans (map_zero f))⟩

/-- A genuine complex cyclotomic field is constructed inside ℂ; no
automorphism of the whole complex field is assumed. The affine slope
and intercept are arbitrary complex numbers. -/
theorem complex_line {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (a b : ℂ) (an : a≠0) (x y : Fin 3→ℂ)
    (xr : ∀i,(x i)^m=1) (yr : ∀i,(y i)^m=1)
    (distinct : Function.Injective (fun i => tr (x i)))
    (line : ∀i,tr (y i)=a*tr (x i)+b) : a=1 ∧ b=0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have int : IsIntegral ℚ ζ := (prim.isIntegral (NeZero.pos m)).tower_top
  letI cyc : IsCyclotomicExtension {m} ℚ K := by
    change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  letI fin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  letI nf : NumberField K := NumberField.of_module_finite ℚ K
  let f : K→+*ℂ := (algebraMap K ℂ)
  have contains (w : ℂ) (hw : w^m=1) : w∈K := by
    obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one hw
    exact K.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  let X (i : Fin 3) : K := ⟨x i,contains _ (xr i)⟩
  let Y (i : Fin 3) : K := ⟨y i,contains _ (yr i)⟩
  have lifted (w : K) : f (tr w)=tr (w : ℂ) := by
    change f (w+w⁻¹) = (w : ℂ)+(w : ℂ)⁻¹
    exact (map_add f w w⁻¹).trans (congrArg (fun y : ℂ => (w : ℂ)+y) (map_inv₀ f w))
  have root (w : K) (hw : (w : ℂ)^m=1) : w^m=1 := by
    apply f.injective
    rw [map_pow,map_one]
    exact hw
  apply embedded_line m K ℂ f odd small a b an X Y
    (fun i => root _ (xr i)) (fun i => root _ (yr i))
  · intro i j eq
    apply distinct
    exact (lifted (X i)).symm.trans ((congrArg f eq).trans (lifted (X j)))
  · intro i
    exact (lifted (Y i)).trans ((line i).trans (by rw [lifted]))

/-- At most two distinct source traces can be sent to traces of the
same odd root grid by an affine map with nonzero slope and translation. -/
theorem card_le_two {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (a b : ℂ) (an : a≠0) (bn : b≠0)
    (S : Finset ℂ) (hits : ∀z∈S,∃x y : ℂ,x^m=1 ∧ y^m=1 ∧ tr x=z ∧ tr y=a*z+b) :
    S.card≤2 := by
  classical
  by_contra! large
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := two_lt_card_iff.mp large
  let Z : Fin 3 → ℂ := ![u,v,w]
  have inside (i : Fin 3) : Z i∈S := by fin_cases i <;> simp_all [Z]
  have inj : Function.Injective Z := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [Z,ne_comm]
  choose x y hx hy xval yval using fun i => hits (Z i) (inside i)
  have actual := complex_line prim odd small a b an x y hx hy (by
    intro i j eq
    exact inj ((xval i).symm.trans (eq.trans (xval j)))) (by
    intro i
    rw [xval i]
    exact yval i)
  exact bn actual.2

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.embedded_line
#print axioms Erdos132.TraceGalois.complex_line
#print axioms Erdos132.TraceGalois.card_le_two
