import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k

end

section

open OMA.S_oeis_a401119

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

section

open Classical
open OMA.S_oeis_a401119
open scoped BigOperators

theorem diffUnif_eq_of_mem_orbit {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (hdpos : 0 < d)
    (he : e ∈ orbit n d) :
    diffUnif n e = diffUnif n d := by
  have hepos : 0 < e := (Finset.mem_Icc.mp (orbit_member_Icc hn hd he)).1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  exact diffUnif_shift_mod n d k (by omega) (by omega) (by omega)

theorem admissible_orbit_stable {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (hd : d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)) :
    orbit n d ⊆ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) := by
  intro e he
  obtain ⟨hdrange, hdcop, hdunif⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr
    ⟨orbit_member_Icc hn hdcop he, orbit_member_coprime (by omega) hdcop he, ?_⟩
  exact (diffUnif_eq_of_mem_orbit hn hdcop
    (Finset.mem_Icc.mp hdrange).1 he).trans hdunif

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

end

section



def directionTraceSet (m : ℕ) : Set (GaloisField 2 (m+m)) :=
  {z | z^(2^m)=z ∧ asTraceSum m z=1}

end

section

variable {K : Type*} [Field K] [CharP K 2]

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

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

end

section

variable {K : Type*} [Field K]

def directionNorm (u : K) : K := u*(u+1)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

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

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem exists_direction_of_trace_coordinate {m : ℕ} (hm : 0< m)
    (z : ↥(directionTraceSet m)) :
    ∃ u : GaloisField 2 (m+m), u^(2^m)=u+1 ∧ directionNorm u=z.val := by
  obtain ⟨fixed,trace⟩:=z.property
  have h0:=asTraceSum_double_of_fixed fixed
  obtain ⟨u,hu⟩:=(galoisField_artinSchreier_iff (n:=m+m) (by omega) z.val).mpr h0
  have he : u^(2^m)+u=1 := by rw [←asTraceSum_artinSchreier,hu,trace]
  have hq : u^(2^m)=u+1 := calc
    _=(u^(2^m)+u)+u := by rw [add_assoc,CharTwo.add_self_eq_zero u,add_zero]
    _=u+1 := by
      rw [he]
      exact add_comm (1 : GaloisField 2 (m+m)) u
  exact ⟨u,hq,(show directionNorm u=u^2+u by unfold directionNorm;ring).trans hu⟩

end

section



noncomputable def directionChoice {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    GaloisField 2 (m+m) := Classical.choose (exists_direction_of_trace_coordinate hm z)

theorem directionChoice_spec {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    (directionChoice hm z)^(2^m)=directionChoice hm z+1 ∧ directionNorm (directionChoice hm z)=z.val :=
  Classical.choose_spec (exists_direction_of_trace_coordinate hm z)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem trace_one_conjugate (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    (x+1)^(2^m)=x := by
  rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]

theorem direction_norm_fixed {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    (directionNorm u)^(2^m)=directionNorm u := by
  unfold directionNorm
  rw [mul_pow,trace_one_conjugate m u hu,hu,mul_comm]

theorem direction_norm_trace {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    asTraceSum m (directionNorm u)=1 := by
  have he : directionNorm u=u^2+u := by unfold directionNorm;ring
  rw [he,asTraceSum_artinSchreier,hu,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

end

section



noncomputable def directionPoint {m : ℕ} (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    ↥(directionTraceSet m) := ⟨directionNorm u,direction_norm_fixed hu,direction_norm_trace hu⟩

end

section

variable {K : Type*} [Field K]

def directionDelta (d : ℕ) (u : K) : K := u^d+(u+1)^d

def directionSigma (d : ℕ) (u : K) : K := u^d/directionDelta d u

end

section



theorem direction_out_nonzero_of_injective {K : Type*} [Field K] [CharP K 2]
    {d : ℕ} (inj : Function.Injective (fun x : K=>x^d)) (x : K) :
    (x+1)^d+x^d≠0 := by
  intro h
  have e : x+1=x := inj (CharTwo.add_eq_zero.mp h)
  exact one_ne_zero (add_left_cancel (show x+1=x+0 by rw [add_zero];exact e))

theorem direction_delta_ne_zero {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) (u : K) : directionDelta d u≠0 := by
  intro h
  exact direction_out_nonzero_of_injective inj u ((add_comm _ _).trans h)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_delta_fixed {m d : ℕ} {u : K}
    (hu : u^(2^m)=u+1) : (directionDelta d u)^(2^m)=directionDelta d u := by
  have comm (x : K) : (x^d)^(2^m)=(x^(2^m))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold directionDelta
  rw [add_pow_char_pow,comm u,comm (u+1),trace_one_conjugate m u hu,hu,add_comm]

theorem direction_sigma_plus_one {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d u+1=(u+1)^d/directionDelta d u := by
  unfold directionSigma
  apply (eq_div_iff hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn,one_mul,directionDelta,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_sigma_trace_one {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) : (directionSigma d u)^(2^m)=directionSigma d u+1 := by
  have hc : (u^d)^(2^m)=(u^(2^m))^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [direction_sigma_plus_one _ hn,directionSigma,div_pow,hc,hu,direction_delta_fixed hu]

end

section



noncomputable def directionAction {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d)) (z : ↥(directionTraceSet m)) :
    ↥(directionTraceSet m) :=
  directionPoint (directionSigma d (directionChoice hm z))
    (direction_sigma_trace_one (directionChoice_spec hm z).1 (direction_delta_ne_zero inj _))

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_quadratic_same_pair {x y : K} (h : x^2+x=y^2+y) :
    x=y ∨ x=y+1 := by
  have hp : (x+y)*(x+y+1)=0 := calc
    (x+y)*(x+y+1) = ((x^2+x)+(y^2+y))+(x*y+x*y) := by ring
    _ = 0 := by rw [h,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
  rcases mul_eq_zero.mp hp with e|e
  · exact Or.inl (CharTwo.add_eq_zero.mp e)
  · rw [add_assoc] at e
    exact Or.inr (CharTwo.add_eq_zero.mp e)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_norm_pair_iff {u v : K} :
    directionNorm u=directionNorm v ↔ u=v ∨ u=v+1 := by
  constructor
  · intro h
    apply as_quadratic_same_pair
    have eq (z : K) : z^2+z=directionNorm z := by unfold directionNorm;ring
    rw [eq,eq,h]
  · rintro (rfl|rfl)
    · rfl
    · unfold directionNorm
      rw [CharTwo.add_cancel_right,mul_comm]

end

section



theorem direction_norm_translate {K : Type*} [Field K] [CharP K 2] (u : K) :
    directionNorm (u+1)=directionNorm u := by
  unfold directionNorm
  rw [CharTwo.add_cancel_right,mul_comm]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_delta_translate (d : ℕ) (u : K) :
    directionDelta d (u+1)=directionDelta d u := by
  unfold directionDelta
  rw [CharTwo.add_cancel_right,add_comm]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_sigma_translate {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d (u+1)=directionSigma d u+1 := by
  rw [direction_sigma_plus_one _ hn,directionSigma,direction_delta_translate]

end

section



theorem direction_norm_sigma_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) {u v : K} (h : directionNorm u=directionNorm v) :
    directionNorm (directionSigma d u)=directionNorm (directionSigma d v) := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_sigma_translate _ (direction_delta_ne_zero inj _),direction_norm_translate]

theorem directionAction_at {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    directionAction hm inj (directionPoint u hu)=directionPoint (directionSigma d u)
      (direction_sigma_trace_one hu (direction_delta_ne_zero inj _)) := by
  apply Subtype.ext
  exact direction_norm_sigma_respects_pair inj (directionChoice_spec hm (directionPoint u hu)).2

end

end MathFleet.W23.A401119
