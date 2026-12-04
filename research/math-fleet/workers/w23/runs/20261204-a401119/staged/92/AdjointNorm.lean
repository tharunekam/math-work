import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AdjointNormPrereq
import Mathlib

namespace MathFleet.W23.A401119

open scoped BigOperators

def adjointNormC {K : Type*} [Field K] (T y : K) : K :=
  T^8*y^8+y^4+(T+1)*y

def adjointNormB {K : Type*} [Field K] (U h : K) : K :=
  h^8+U^4*h^4+(U+1)^4*h

theorem adjoint_norm_sign_squares {m : ℕ} (hm : m ≠ 0) (x : GaloisField 2 m) :
    kloTraceSign m (x^2)=kloTraceSign m x := by
  have h := (galoisField_artinSchreier_iff_algebraTrace hm (x^2+x)).mp ⟨x,rfl⟩
  rw [map_add] at h
  unfold kloTraceSign
  rw [CharTwo.add_eq_zero.mp h]

theorem adjoint_norm_pair_character {m : ℕ} (hm : m ≠ 0) (T x y : GaloisField 2 m) :
    kloTraceSign m (y*normEightLinear T x)=kloTraceSign m (x^8*adjointNormC T y) := by
  let χ := kloTraceSign m
  have sq (v : GaloisField 2 m) : χ (v^2)=χ v := adjoint_norm_sign_squares hm v
  have fourth (v : GaloisField 2 m) : χ (v^4)=χ v := calc
    χ (v^4)=χ ((v^2)^2) := by rw [←pow_mul]
    _=χ v := (sq (v^2)).trans (sq v)
  have eighth (v : GaloisField 2 m) : χ (v^8)=χ v := calc
    χ (v^8)=χ ((v^4)^2) := by rw [←pow_mul]
    _=χ v := (sq (v^4)).trans (fourth v)
  have hmid : χ (y*x^2)=χ (x^8*y^4) := by
    calc
      _=χ ((y*x^2)^4) := (fourth _).symm
      _=_ := congrArg χ (by ring)
  have hlast : χ (y*(T*x))=χ (x^8*(T^8*y^8)) := by
    calc
      _=χ ((y*(T*x))^8) := (eighth _).symm
      _=_ := congrArg χ (by ring)
  have hfirst : y*((T+1)*x^8)=x^8*((T+1)*y) := by ring
  unfold normEightLinear adjointNormC
  simp only [mul_add,klo_trace_sign_add]
  change χ (y*((T+1)*x^8))*χ (y*x^2)*χ (y*(T*x)) =
    χ (x^8*(T^8*y^8))*χ (x^8*y^4)*χ (x^8*((T+1)*y))
  rw [hfirst,hmid,hlast]
  ring

theorem adjoint_norm_sum_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : K → K) (q : ℤ) :
    (∑ x : K, if f x=0 then q else 0)=(Nat.card {x // f x=0} : ℤ)*q := by
  classical
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Fourier orthogonality yields equality of the two actual kernel sizes,
without choosing dual bases or taking an inverse-power Frobenius. -/
theorem adjoint_norm_kernel_card {m : ℕ} (hm : m ≠ 0) (T : GaloisField 2 m) :
    Nat.card {x // normEightLinear T x=0}=Nat.card {y // adjointNormC T y=0} := by
  classical
  let K:=GaloisField 2 m
  let _ : Fintype K:=Fintype.ofFinite _
  let q : ℤ:=Fintype.card K
  let F : K ≃ K := Equiv.ofBijective (fun x : K => x^8)
    (Finite.injective_iff_bijective.mp (iterateFrobenius K 2 3).injective)
  have left (x : K) : (∑ y : K, kloTraceSign m (y*normEightLinear T x)) =
      if normEightLinear T x=0 then q else 0 :=
    klo_trace_sign_orthogonal m _
  have right (y : K) : (∑ x : K, kloTraceSign m (x^8*adjointNormC T y)) =
      if adjointNormC T y=0 then q else 0 := calc
    _=∑ x : K, kloTraceSign m (x*adjointNormC T y) := F.sum_comp (fun x => kloTraceSign m (x*adjointNormC T y))
    _=_ := klo_trace_sign_orthogonal m _
  have he : (Nat.card {x // normEightLinear T x=0} : ℤ)*q =
      (Nat.card {y // adjointNormC T y=0} : ℤ)*q := calc
    _=∑ x : K, (if normEightLinear T x=0 then q else 0) := (adjoint_norm_sum_card _ q).symm
    _=∑ x : K, ∑ y : K, kloTraceSign m (y*normEightLinear T x) := by simp_rw [left]
    _=∑ x : K, ∑ y : K, kloTraceSign m (x^8*adjointNormC T y) := by simp_rw [adjoint_norm_pair_character hm]
    _=∑ y : K, ∑ x : K, kloTraceSign m (x^8*adjointNormC T y) := Finset.sum_comm
    _=∑ y : K, (if adjointNormC T y=0 then q else 0) := by simp_rw [right]
    _=_ := adjoint_norm_sum_card _ q
  have hq : q ≠ 0 := by dsimp [q]; positivity
  exact_mod_cast (mul_right_cancel₀ hq he)

theorem adjoint_norm_zero_card_le_four {K : Type*} [Field K] [Finite K] :
    Nat.card {y : K // adjointNormC 0 y=0} ≤ 4 := by
  classical
  let _ : Fintype K:=Fintype.ofFinite _
  let P : Polynomial K:=Polynomial.X^4+Polynomial.X
  have degree : P.natDegree=4 := by dsimp [P];compute_degree!
  have nonzero : P ≠ 0 := by
    intro eq
    rw [eq,Polynomial.natDegree_zero] at degree
    omega
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  calc
    _≤P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro y hy
      have h := (Finset.mem_filter.mp hy).2
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots nonzero).mpr
      change P.eval y=0
      simpa [P,adjointNormC] using h
    _≤P.roots.card := Multiset.toFinset_card_le _
    _≤4 := (Polynomial.card_roots' P).trans_eq degree

theorem adjoint_norm_rescale {K : Type*} [Field K] [CharP K 2]
    {T z : K} (ht : T ≠ 0) (hz : z ≠ 0) (hc : adjointNormC T z=0) (h : K) :
    adjointNormC T (z*h)=(T^8*z^8)*adjointNormB ((T^2*z)⁻¹) h := by
  let U:=(T^2*z)⁻¹
  let D:=T^8*z^8
  have mid : D*U^4=z^4 := by
    dsimp [D,U]
    field_simp
    <;> ring
  have high : D+z^4=(T+1)*z := CharTwo.add_eq_zero.mp hc
  have hs : (U+1)^4=U^4+1 := by
    change (U+1)^(2^2)=U^4+1
    rw [add_pow_char_pow,one_pow]
  have low : D*(U+1)^4=(T+1)*z := by rw [hs,mul_add,mid,mul_one];exact (add_comm _ _).trans high
  change T^8*(z*h)^8+(z*h)^4+(T+1)*(z*h) = D*(h^8+U^4*h^4+(U+1)^4*h)
  calc
    _=D*h^8+z^4*h^4+((T+1)*z)*h := by dsimp [D];ring
    _=D*h^8+(D*U^4)*h^4+(D*(U+1)^4)*h := by rw [mid,low]
    _=_ := by ring

theorem adjoint_norm_eight_transfer {m : ℕ} (hm : m ≠ 0) (T : GaloisField 2 m)
    (hA : 8 ≤ Nat.card {x // normEightLinear T x=0}) :
    ∃ U : GaloisField 2 m, 8 ≤ Nat.card {h // adjointNormB U h=0} := by
  classical
  let K:=GaloisField 2 m
  have hC : 8 ≤ Nat.card {y // adjointNormC T y=0} := (adjoint_norm_kernel_card hm T) ▸ hA
  have ht : T ≠ 0 := by
    intro e
    subst T
    have h:=adjoint_norm_zero_card_le_four (K:=K)
    omega
  have hex : ∃ z : {y : K // adjointNormC T y=0}, z.val ≠ 0 := by
    by_contra! h
    have le := Nat.card_le_card_of_injective (fun _ : {y : K // adjointNormC T y=0} => (0 : Fin 1))
      (fun x y _ => Subtype.ext ((h x).trans (h y).symm))
    rw [Nat.card_fin] at le
    omega
  obtain ⟨z,hz⟩:=hex
  let U:=(T^2*z.val)⁻¹
  have den : T^8*z.val^8 ≠ 0 := mul_ne_zero (pow_ne_zero 8 ht) (pow_ne_zero 8 hz)
  let f (x : {y : K // adjointNormC T y=0}) : {h : K // adjointNormB U h=0} :=
    ⟨x.val/z.val,by
      have e:=adjoint_norm_rescale ht hz z.property (x.val/z.val)
      have cancel : z.val*(x.val/z.val)=x.val := (mul_comm _ _).trans (div_mul_cancel₀ _ hz)
      rw [cancel,x.property] at e
      exact (mul_eq_zero.mp e.symm).resolve_left den⟩
  have fi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have e : x.val/z.val=y.val/z.val := congrArg Subtype.val h
    exact (div_mul_cancel₀ x.val hz).symm.trans ((congrArg (fun t : K => t*z.val) e).trans (div_mul_cancel₀ y.val hz))
  exact ⟨U,hC.trans (Nat.card_le_card_of_injective f fi)⟩

end MathFleet.W23.A401119
