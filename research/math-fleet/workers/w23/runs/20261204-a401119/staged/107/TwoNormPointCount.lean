import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwoNormFiniteFourier
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]
open OMA.S_oeis_a401119

theorem diffUnif_bl_eq_four {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    diffUnif (4 * k) (blExponent k) = 4 := by
  have hd : blExponent k ≠ 0 := Nat.succ_ne_zero (2 ^ (2 * k) + 2 ^ k)
  have hr : blExponent k % (2 ^ 4 - 1) ≠ 0 := by
    change blExponent k % 15 ≠ 0
    rcases bl_residue_odd k ho with h | h <;> omega
  have h := diffUnif_subfield_mod_le (t := 4) (n := 4 * k)
    (by decide) (by omega) (dvd_mul_right 4 k) (blExponent k) hd hr
  change diffUnif 4 (blExponent k % 15) ≤ diffUnif (4 * k) (blExponent k) at h
  apply le_antisymm (diffUnif_bl_le_four hk)
  rcases bl_residue_odd k ho with hres | hres
  · rwa [hres, diffUnif_four_seven] at h
  · rwa [hres, diffUnif_four_thirteen] at h

end

section

open scoped BigOperators

def adjointNormB {K : Type*} [Field K] (U h : K) : K :=
  h^8+U^4*h^4+(U+1)^4*h

def adjointNormC {K : Type*} [Field K] (T y : K) : K :=
  T^8*y^8+y^4+(T+1)*y

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

end

section

open scoped BigOperators

noncomputable def kloTraceSign (m : ℕ) (x : GaloisField 2 m) : ℤ :=
  if Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 then 1 else -1

theorem adjoint_norm_sign_squares {m : ℕ} (hm : m ≠ 0) (x : GaloisField 2 m) :
    kloTraceSign m (x^2)=kloTraceSign m x := by
  have h := (galoisField_artinSchreier_iff_algebraTrace hm (x^2+x)).mp ⟨x,rfl⟩
  rw [map_add] at h
  unfold kloTraceSign
  rw [CharTwo.add_eq_zero.mp h]

theorem klo_trace_sign_add (m : ℕ) (x y : GaloisField 2 m) :
    kloTraceSign m (x+y)=kloTraceSign m x*kloTraceSign m y := by
  unfold kloTraceSign
  rw [map_add]
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) x=a
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) y=b
  fin_cases a <;> fin_cases b <;> decide

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightLinear (T h : K) : K := (T+1)*h^8+h^2+T*h

end

section

open scoped BigOperators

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

theorem klo_character_orthogonality {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {χ : K → ℤ} (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hn : ∃ u, χ u = -1) (t : K) :
    (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0 := by
  by_cases ht : t=0
  · subst t
    simp [h0]
  rw [if_neg ht]
  obtain ⟨u,hu⟩ := hn
  have hh : (∑ a : K, χ (a*t)) = -∑ a : K, χ (a*t) := by
    calc
      _=∑ a : K, χ ((a+u/t)*t) := ((Equiv.addRight (u/t)).sum_comp (fun a : K => χ (a*t))).symm
      _=∑ a : K, -χ (a*t) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [add_mul,div_mul_cancel₀ u ht,ha,hu]
        ring
      _=_ := Finset.sum_neg_distrib
  omega

theorem klo_trace_sign_nontrivial (m : ℕ) : ∃ u, kloTraceSign m u = -1 := by
  obtain ⟨u,hu⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 m) 1
  exact ⟨u,by simp [kloTraceSign,hu]⟩

theorem klo_trace_sign_zero (m : ℕ) : kloTraceSign m 0=1 := by
  simp [kloTraceSign]

theorem klo_trace_sign_orthogonal (m : ℕ) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] (t : GaloisField 2 m) :
    (∑ a : GaloisField 2 m, kloTraceSign m (a*t)) =
      if t=0 then (Fintype.card (GaloisField 2 m) : ℤ) else 0 :=
  klo_character_orthogonality (klo_trace_sign_zero m) (klo_trace_sign_add m) (klo_trace_sign_nontrivial m) t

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
    _≤ P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro y hy
      have h := (Finset.mem_filter.mp hy).2
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots nonzero).mpr
      change P.eval y=0
      simpa [P,adjointNormC] using h
    _≤ P.roots.card := Multiset.toFinset_card_le _
    _≤4 := (Polynomial.card_roots' P).trans_eq degree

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

end

section

variable {R : Type*} [CommRing R]

def packedX (w red a : ℕ) : ℕ :=
  ((a*2) ^^^ (if (a*2).testBit w then red else 0)) % 2^w

def packedMulAux (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => (if b.testBit 0 then a else 0) ^^^ packedX w red (packedMulAux w red a k (b/2))

def packedMul (w red a b : ℕ) : ℕ := packedMulAux w red a w b % 2^w

end

section



def packedConicWords (n red h k u v s iu iv iw isv : ℕ) : Prop :=
  (packedMul n red h h ^^^ h)=u ∧ (packedMul n red k k ^^^ k)=v ∧
  ((packedMul n red u u ^^^ packedMul n red u v) ^^^ packedMul n red v v)=1 ∧
  ((1 ^^^ u) ^^^ packedMul n red (packedMul n red u u) u)=s ∧
  packedMul n red u iu=1 ∧ packedMul n red v iv=1 ∧
  packedMul n red (u ^^^ v) iw=1 ∧ packedMul n red s isv=1

end

section

variable {R : Type*} [CommRing R]

def packedPow (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let p := packedPow w red a k (d/2)
    let sq := packedMul w red p p
    if d % 2 = 1 then packedMul w red sq a else sq

def packedValue (z : R) : ℕ → ℕ → R
  | 0, _ => 0
  | w+1, a => (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)

end

section

open Polynomial

noncomputable def packedModelPolynomial (K : Type*) [CommRing K] (w red : ℕ) : K[X] :=
  X^w - packedValue X w red

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_high (z : R) (w a : ℕ) :
    packedValue z (w+1) a = packedValue z w a + (if a.testBit w then z^w else 0) := by
  induction w generalizing a with
  | zero => simp [packedValue]
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z (w+1) (a/2) =
      ((if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)) +
        (if a.testBit (w+1) then z^(w+1) else 0)
    rw [ih, Nat.testBit_add_one, pow_succ]
    cases (a/2).testBit w <;> simp
    ring

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

theorem packed_value_xor (z : R) (h2 : (1:R)+1=0) (w a b : ℕ) :
    packedValue z w (a ^^^ b) = packedValue z w a + packedValue z w b := by
  induction w generalizing a b with
  | zero => simp [packedValue]
  | succ w ih =>
    have hbit (x y : Bool) : (if x ^^ y then (1:R) else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) := by
      cases x <;> cases y <;> simp_all
    simp only [packedValue, Nat.testBit_xor, Nat.xor_div_two, ih, hbit, mul_add]
    ring

theorem packed_value_zero (z : R) (w : ℕ) : packedValue z w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [packedValue, ih]

theorem packed_value_X (z : R) (h2 : (1:R)+1=0) (w red a : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedX w red a) = z * packedValue z w a := by
  have hs : packedValue z (w+1) (a*2) = z * packedValue z w a := by
    simp [packedValue, Nat.testBit_zero]
  rw [packedX, packed_value_mod, packed_value_xor z h2, ← hs, packed_value_high]
  cases (a*2).testBit w <;> simp [hz, packed_value_zero]

theorem packed_mul_aux_sound (z : R) (h2 : (1:R)+1=0) (w red a k b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMulAux w red a k b) = packedValue z w a * packedValue z k b := by
  induction k generalizing b with
  | zero => simp [packedMulAux, packedValue, packed_value_zero]
  | succ k ih =>
    rw [packedMulAux, packed_value_xor z h2, packed_value_X z h2 w red _ hz, ih]
    change packedValue z w (if b.testBit 0 then a else 0) +
      z * (packedValue z w a * packedValue z k (b/2)) =
      packedValue z w a * ((if b.testBit 0 then 1 else 0) + z * packedValue z k (b/2))
    cases b.testBit 0 <;> simp [packed_value_zero] <;> ring

theorem packed_mul_sound (z : R) (h2 : (1:R)+1=0) (w red a b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMul w red a b) = packedValue z w a * packedValue z w b := by
  rw [packedMul, packed_value_mod, packed_mul_aux_sound z h2 w red a w b hz]

theorem packed_value_one (z : R) {w : ℕ} (hw : 0 < w) : packedValue z w 1 = 1 := by
  cases w with
  | zero => omega
  | succ w => simp [packedValue, packed_value_zero]

theorem packed_pow_sound (z : R) (h2 : (1:R)+1=0) {w : ℕ} (hw : 0 < w) (red a k d : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedPow w red a k d) = packedValue z w a ^ d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d=0 := by simpa using hd
    simp [packedPow, hd0, packed_value_one z hw]
  | succ k ih =>
    have hdiv : d/2 < 2^k := by
      rw [pow_succ] at hd
      omega
    have he := ih (d/2) hdiv
    have hpow : (packedValue z w a ^ (d/2)) * (packedValue z w a ^ (d/2)) =
        packedValue z w a ^ (d/2+d/2) := (pow_add _ _ _).symm
    by_cases h : d%2=1
    · simp only [packedPow, h, if_true, packed_mul_sound z h2 w red _ _ hz, he, hpow,
        ← pow_succ]
      congr 1
      omega
    · have hh : d/2+d/2=d := by omega
      simp only [packedPow, h, if_false, packed_mul_sound z h2 w red _ _ hz, he, hpow, hh]

end

section

open Polynomial

theorem packed_value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (w a : ℕ) : f (packedValue z w a) = packedValue (f z) w a := by
  induction w generalizing a with
  | zero => exact map_zero f
  | succ w ih =>
    change f ((if a.testBit 0 then 1 else 0)+z*packedValue z w (a/2)) =
      (if a.testBit 0 then 1 else 0) + f z * packedValue (f z) w (a/2)
    rw [map_add, map_mul, ih]
    cases a.testBit 0 <;> simp

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤ w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

theorem packed_model_polynomial_divides {K : Type*} [Field K] [CharP K 2] {w red : ℕ}
    (hw : 2≤ w) (hc : packedPow w red 2 (w+1) (2^w)=2) :
    packedModelPolynomial K w red ∣ (X^(2^w)-X : K[X]) := by
  let f := packedModelPolynomial K w red
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^w=packedValue z w red := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^w-packedValue X w red)=0 at hm
    simpa only [map_sub, map_pow, packed_value_map, AdjoinRoot.mk_X] using hm
  have hd : 2^w < 2^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have hp := packed_pow_sound z h2 (by omega : 0< w) red 2 (w+1) (2^w) hz hd
  rw [hc, packed_value_variable z hw] at hp
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hp.symm

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0< w) :
    (packedValue (X : K[X]) w a).natDegree< w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree< k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0< w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

end

end MathFleet.W23.A401119
