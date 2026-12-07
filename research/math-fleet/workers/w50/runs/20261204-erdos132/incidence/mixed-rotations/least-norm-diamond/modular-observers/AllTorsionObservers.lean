import MannBlocks
import ModularObservers
import ObserverFrequencies

open scoped Classical

namespace Erdos132.AllTorsionObservers

open ObserverFrequencies
open Erdos132.ObserverFrequencies.Orientation

variable {F : Type*} [Field F] [CharZero F]

private def roots8 (A B V ω : F) : Fin 8 → F :=
  ![A, A⁻¹, B, B⁻¹, ω*V, ω⁻¹*V, ω*V⁻¹, ω⁻¹*V⁻¹]
private def weights8 : Fin 8 → ℚ := ![1,1,-1,-1,1,-1,-1,1]

private noncomputable def takeAt (t x : F) : F := if x^210=t then x else 0
private noncomputable def side (t x : F) : ObserverFrequencies.Orientation :=
  if x^210=t then direct else if x^210=t⁻¹ then inverse else missing

private theorem take_mul (t c x : F) (hc : c^210=1) :
    takeAt t (c*x)=c*takeAt t x := by
  classical
  by_cases h : x^210=t <;> simp [takeAt,mul_pow,hc,h]

private theorem inv_test (u t : F) : u⁻¹=t ↔ u=t⁻¹ := by
  constructor
  · intro h
    rw [←h,inv_inv]
  · intro h
    rw [h,inv_inv]

private theorem parse_cos (t x : F) (unequal : t ≠ t⁻¹) :
    takeAt t x + takeAt t x⁻¹ = front (side t x) x := by
  classical
  by_cases h : x^210=t
  · simp [takeAt,side,front,inv_pow,inv_test,h,unequal]
  · by_cases j : x^210=t⁻¹ <;> simp [takeAt,side,front,inv_pow,inv_test,h,j]

private theorem parse_sin (t x : F) (unequal : t ≠ t⁻¹) :
    takeAt t x - takeAt t x⁻¹ = sineFront (side t x) x := by
  classical
  by_cases h : x^210=t
  · simp [takeAt,side,sineFront,inv_pow,inv_test,h,unequal]
  · by_cases j : x^210=t⁻¹ <;> simp [takeAt,side,sineFront,inv_pow,inv_test,h,j]

private theorem cos_reverse (t x : F) (unequal : t ≠ t⁻¹) :
    front (side t⁻¹ x) x = back (side t x) x := by
  classical
  by_cases h : x^210=t
  · have j : x^210 ≠ t⁻¹ := by rwa [h]
    simp [side,h,j,front,back]
  · by_cases j : x^210=t⁻¹ <;> simp [side,h,j,front,back]

private theorem sin_reverse (t x : F) (unequal : t ≠ t⁻¹) :
    sineFront (side t⁻¹ x) x = -sineBack (side t x) x := by
  classical
  by_cases h : x^210=t
  · have j : x^210 ≠ t⁻¹ := by rwa [h]
    simp [side,h,j,sineFront,sineBack]
  · by_cases j : x^210=t⁻¹ <;> simp [side,h,j,sineFront,sineBack]

private theorem cubic_coefficient {ω : F} (cub : ω^3=1) (nontriv : ω≠1) :
    (ω-ω⁻¹)*(ω-ω⁻¹) = -3 := by
  have nz : ω≠0 := by rintro rfl; norm_num at cub
  have factor : (ω-1)*(ω^2+ω+1)=0 := by linear_combination cub
  have poly : ω^2+ω+1=0 := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr nontriv)
  have inv : ω⁻¹=ω^2 := by
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz]
    linear_combination -cub
  rw [inv]
  linear_combination (ω-2)*cub + poly

private theorem complement {ζ : F} (root : IsPrimitiveRoot ζ 420)
    (i : ℕ) (hi : i≤420) : ζ^(420-i)=(ζ^i)⁻¹ := by
  have nz : ζ ≠ 0 := by
    intro zero
    have r := root.pow_eq_one
    rw [zero] at r
    norm_num at r
  apply mul_left_cancel₀ (pow_ne_zero i nz)
  rw [←pow_add, show i+(420-i)=420 by omega, root.pow_eq_one, mul_inv_cancel₀ (pow_ne_zero i nz)]

private theorem off_self_inverse {x : F} (xn : x ≠ 0) (outside : x^420 ≠ 1) :
    x^210 ≠ (x^210)⁻¹ := by
  intro eq
  apply outside
  calc
    x^420 = x^210*x^210 := pow_add x 210 210
    _ = x^210*(x^210)⁻¹ := congrArg (fun y => x^210*y) eq
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero 210 xn)

/-- Every torsion solution to the four-pin observer identity satisfies one of
the two cubic chord alternatives. No bound on the order of A, B or V enters. -/
theorem chord_alternative {n : ℕ} (hn : 0<n) {z ζ A B V : F}
    (common : IsPrimitiveRoot z n) (grid : IsPrimitiveRoot ζ 420)
    (An : A^n=1) (Bn : B^n=1) (Vn : V^n=1) (three : 3 ∣ n)
    (identity : A+A⁻¹-(B+B⁻¹)+(ζ^140-(ζ^140)⁻¹)*(V-V⁻¹)=0) :
    (A*B)^3=1 ∨ A^3=B^3 := by
  classical
  let ω := ζ^140
  have cube : ω^3=1 := by dsimp [ω]; rw [←pow_mul]; exact grid.pow_eq_one
  have nontriv : ω≠1 := grid.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have coeff := cubic_coefficient cube nontriv
  have om210 : ω^210=1 := by
    change ω^(3*70)=1
    rw [pow_mul,cube,one_pow]
  have omn : ω^n=1 := by
    obtain ⟨j,hj⟩ := three
    rw [hj,pow_mul,cube,one_pow]
  have ann (x : F) (h : x^n=1) : x≠0 := by
    rintro rfl
    simpa [zero_pow hn.ne'] using h
  have original : A+A⁻¹-(B+B⁻¹)+(ω-ω⁻¹)*(V-V⁻¹)=0 := identity
  have sumzero : (∑ i ∈ (Finset.univ : Finset (Fin 8)),
      ((weights8 i : ℚ) : F) * roots8 A B V ω i) = 0 := by
    norm_num [Fin.sum_univ_succ,weights8,roots8] <;> linear_combination original
  have roots (i : Fin 8) : (roots8 A B V ω i)^n=1 := by
    fin_cases i <;> simp [roots8,An,Bn,Vn,omn,mul_pow,inv_pow]
  have allFibers (t : F) (neq : t ≠ t⁻¹) :
      front (side t A) A-front (side t B) B+(ω-ω⁻¹)*sineFront (side t V) V=0 := by
    have h := Mann.vanishing_fibers hn common (roots8 A B V ω) roots weights8 8 t
      Finset.univ (by decide) sumzero
    have p8 : Mann.primeProduct 8=210 := by decide
    simp only [p8] at h
    have pull (i : Fin 8) :
        (if (roots8 A B V ω i)^210=t then ((weights8 i : ℚ) : F)*roots8 A B V ω i else 0)
          = ((weights8 i : ℚ) : F)*takeAt t (roots8 A B V ω i) := by
      by_cases e : (roots8 A B V ω i)^210=t <;> simp [takeAt,e]
    simp_rw [pull] at h
    have ominv : (ω⁻¹)^210=1 := by simp [inv_pow,om210]
    norm_num [Fin.sum_univ_succ,weights8,roots8,take_mul t ω V om210,
      take_mul t ω⁻¹ V ominv,take_mul t ω V⁻¹ om210,take_mul t ω⁻¹ V⁻¹ ominv] at h
    rw [←parse_cos t A neq,←parse_cos t B neq,←parse_sin t V neq]
    linear_combination h
  have outside (t : F) (neq : t ≠ t⁻¹)
      (live : side t A ≠ missing ∨ side t B ≠ missing ∨ side t V ≠ missing) :
      (A*B)^3=1 ∨ A^3=B^3 := by
    apply at_frequency _ _ _ (ann A An) (ann B Bn) (ann V Vn) coeff live (allFibers t neq)
    have nrev : t⁻¹ ≠ (t⁻¹)⁻¹ := by simpa using Ne.symm neq
    have h := allFibers t⁻¹ nrev
    simpa only [cos_reverse t A neq,cos_reverse t B neq,sin_reverse t V neq,
      mul_neg,sub_eq_add_neg] using h
  by_cases ha : A^420=1
  · by_cases hb : B^420=1
    · by_cases hv : V^420=1
      · obtain ⟨a,al,ea⟩ := grid.eq_pow_of_pow_eq_one ha
        obtain ⟨b,bl,eb⟩ := grid.eq_pow_of_pow_eq_one hb
        obtain ⟨v,vl,ev⟩ := grid.eq_pow_of_pow_eq_one hv
        let i : Fin 420 := ⟨a,al⟩
        let j : Fin 420 := ⟨b,bl⟩
        let k : Fin 420 := ⟨v,vl⟩
        have result := ModularObservers.full_rank_chords grid i j k (by
          change ζ^a+ζ^(420-a)-(ζ^b+ζ^(420-b))+(ζ^140-ζ^280)*(ζ^v-ζ^(420-v))=0
          rw [complement grid a al.le,complement grid b bl.le,complement grid v vl.le,
            show ζ^280=(ζ^140)⁻¹ from complement grid 140 (by decide),ea,eb,ev]
          exact identity)
        simpa only [i,j,k,ea,eb] using result
      · exact outside (V^210) (off_self_inverse (ann V Vn) hv)
          (Or.inr (Or.inr (by simp [side])))
    · exact outside (B^210) (off_self_inverse (ann B Bn) hb)
        (Or.inr (Or.inl (by simp [side])))
  · exact outside (A^210) (off_self_inverse (ann A An) ha) (Or.inl (by simp [side]))

#print axioms chord_alternative

end Erdos132.AllTorsionObservers
