import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

namespace Erdos132.TraceGalois
open Finset
open scoped Classical

def tr {K : Type*} [Field K] (x : K) : K := x+x⁻¹

/-- Any reduced exponent smaller than m acts on every mth root by the
same automorphism of the cyclotomic number field. -/
theorem exists_power (m k : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] (coprime : Nat.Coprime k m) (small : k<m) :
    ∃σ : K≃ₐ[ℚ]K,∀x : K,x^m=1 → σ x=x^k := by
  let G := IsCyclotomicExtension.Rat.galEquivZMod m K
  let t := ZMod.unitOfCoprime k coprime
  let σ := G.symm t
  refine ⟨σ,?_⟩
  intro x hx
  have order := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K σ hx
  change σ x=x^(G σ).val.val at order
  have equal : G σ=t := G.apply_symm_apply _
  rw [equal] at order
  have value : t.val.val=k := by
    change (ZMod.unitOfCoprime k coprime : ZMod m).val=k
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt small]
  rwa [value] at order

theorem trace_doubles {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    (σ : K≃ₐ[ℚ]K) (powAction : ∀x : K,x^m=1 → σ x=x^2) (x : K) (root : x^m=1) :
    σ (tr x)=(tr x)^2-2 := by
  have nz : x≠0 := by
    intro hx
    rw [hx,zero_pow (NeZero.ne m)] at root
    exact zero_ne_one root
  simp only [tr,map_add,map_inv₀,powAction x root]
  field_simp [nz]
  <;> ring

/-- Three distinct traces form enough evaluation points to recover an
affine map equivariant for the odd-order doubling law. -/
theorem three_values {K : Type*} [Field K] [CharZero K] (σ : K→+*K) (s t : K) (sne : s≠0)
    (X : Fin 3→K) (distinct : Function.Injective X)
    (hit : ∀i,σ (X i)=(X i)^2-2)
    (out : ∀i,σ (s*X i+t)=(s*X i+t)^2-2) : s=1 ∧ t=0 := by
  have equation (i : Fin 3) : σ s*((X i)^2-2)+σ t=(s*X i+t)^2-2 := by
    simpa only [map_add,map_mul,hit i] using out i
  have diff (i j : Fin 3) (ne : i≠j) : (s^2-σ s)*(X i+X j)+2*s*t=0 := by
    have fact : (X i-X j)*((s^2-σ s)*(X i+X j)+2*s*t)=0 := by
      linear_combination equation j - equation i
    exact (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr (fun eq => ne (distinct eq)))
  have A := diff 0 1 (by decide)
  have B := diff 0 2 (by decide)
  have product : (s^2-σ s)*(X 1-X 2)=0 := by linear_combination A-B
  have coeff := (mul_eq_zero.mp product).resolve_right
    (sub_ne_zero.mpr (fun eq => (by decide : (1 : Fin 3)≠2) (distinct eq)))
  rw [coeff,zero_mul,zero_add] at A
  have zero : t=0 := (mul_eq_zero.mp A).resolve_left (mul_ne_zero (by norm_num) sne)
  have base := equation 0
  have squared : s^2=σ s := sub_eq_zero.mp coeff
  rw [zero,map_zero,add_zero,add_zero,mul_pow,squared] at base
  have one : σ s=1 := by linear_combination -(1/2 : K)*base
  exact ⟨σ.injective (one.trans σ.map_one.symm),zero⟩

/-- Two points on a nonvertical affine trace line already place its
slope and intercept in the embedded coefficient field. -/
theorem slope_descends {K L : Type*} [Field K] [Field L] (f : K→+*L)
    {x y u v : K} {a b : L} (ne : x≠y) (first : f u=a*f x+b) (second : f v=a*f y+b) :
    ∃s t : K,f s=a ∧ f t=b := by
  let s := (u-v)/(x-y)
  let t := u-s*x
  have mapped : f s=a := by
    change f ((u-v)/(x-y))=a
    rw [map_div₀,map_sub,map_sub]
    apply (div_eq_iff (sub_ne_zero.mpr (fun eq => ne (f.injective eq)))).mpr
    rw [first,second]
    ring
  refine ⟨s,t,mapped,?_⟩
  change f (u-s*x)=b
  rw [map_sub,map_mul,mapped,first]
  ring

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.exists_power
#print axioms Erdos132.TraceGalois.trace_doubles
#print axioms Erdos132.TraceGalois.three_values
#print axioms Erdos132.TraceGalois.slope_descends
