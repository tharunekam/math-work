import OMAReductions.R_oeis_a401119_R1_H4_R1

-- The normalization and supremum lemmas below are W23 packet 67, snapshot 42ffba824ab222d69075213e8075fc2541c52a96.
namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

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


def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde
end

section
variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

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

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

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

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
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

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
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

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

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

end MathFleet.W23.A401119

namespace A401119.MinpolyWeights

open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

/-- This parametrization uses polynomials over the ground field. -/
def conjugates (x : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F y = minpoly F x)

theorem mem_conjugates (x y : L) :
    y ∈ conjugates F x ↔ minpoly F y = minpoly F x := by
  simp [conjugates]

/-- Normality places every root of the minimal polynomial in L and
separability ensures that the degree counts distinct elements. -/
theorem card_conjugates (x : L) :
    (conjugates F x).card = (minpoly F x).natDegree := by
  classical
  let c := ConjRootClass.mk F x
  letI : Fintype c.carrier := Fintype.ofFinite _
  have he : conjugates F x = c.carrier.toFinset := by
    ext u
    simp [mem_conjugates, c, isConjRoot_def]
  rw [he, Finset.card, ← c.aroots_minpoly_eq_carrier_val]
  change (c.minpoly.map (algebraMap F L)).roots.card = _
  rw [← c.splits_minpoly.natDegree_eq_card_roots, Polynomial.natDegree_map] <;> rfl

def fibre (P : F[X]) (x b : L) : Finset L :=
  (conjugates F x).filter (fun y => aeval y P=b)

theorem mem_fibre (P : F[X]) (x b y : L) :
    y ∈ fibre F P x b ↔ minpoly F y = minpoly F x ∧ aeval y P=b := by
  simp only [fibre, Finset.mem_filter, mem_conjugates]

/-- Transport of every projected fibre under a ground-field automorphism. -/
theorem conjugate_fibre_card (P : F[X]) (x b : L) (σ : L ≃ₐ[F] L) :
    (fibre F P x b).card = (fibre F P x (σ b)).card := by
  classical
  have hmap (τ : L ≃ₐ[F] L) (z y : L) (hy : y ∈ fibre F P x z) :
      τ y ∈ fibre F P x (τ z) := by
    obtain ⟨hm, he⟩ := (mem_fibre F P x z y).mp hy
    apply (mem_fibre F P x (τ z) (τ y)).mpr
    exact ⟨(minpoly.algEquiv_eq τ y).trans hm, by rw [Polynomial.aeval_algHom_apply, he]⟩
  apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
  · exact fun a ha => hmap σ b a ha
  · intro a ha
    simpa using hmap σ.symm (σ b) a ha
  · intro a _
    exact σ.symm_apply_apply a
  · intro a _
    exact σ.apply_symm_apply a

/-- A source irreducible contributes exactly degree(source)/degree(image)
parameters above each root of the projected minimal polynomial. This
field-theoretic theorem requires neither a chosen Frobenius generator nor an
enumerated list of roots. -/
theorem fibre_card_eq_degree_ratio (P : F[X]) (x b : L)
    (hb : minpoly F b = minpoly F (aeval x P)) :
    (fibre F P x b).card = (minpoly F x).natDegree / (minpoly F b).natDegree := by
  classical
  have hmaps : ∀ y ∈ conjugates F x, aeval y P ∈ conjugates F b := by
    intro y hy
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F x y).mp hy))
    rw [← hσ, Polynomial.aeval_algHom_apply]
    exact (mem_conjugates F b _).mpr ((minpoly.algEquiv_eq _ _).trans hb.symm)
  have hconstant (z : L) (hz : z ∈ conjugates F b) :
      (fibre F P x z).card = (fibre F P x b).card := by
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F b z).mp hz))
    rw [← hσ]
    exact (conjugate_fibre_card F P x b σ).symm
  have hcount : (conjugates F x).card = (conjugates F b).card * (fibre F P x b).card := by
    calc
      _ = ∑ z ∈ conjugates F b, (fibre F P x z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _z ∈ conjugates F b, (fibre F P x b).card :=
          Finset.sum_congr rfl hconstant
      _ = _ := by simp
  have hpos : 0 < (conjugates F b).card :=
    Finset.card_pos.mpr ⟨b, (mem_conjugates F b b).mpr rfl⟩
  rw [← card_conjugates F x, ← card_conjugates F b, hcount, Nat.mul_div_cancel_left _ hpos]

end
end A401119.MinpolyWeights

namespace A401119.GcdFibres

open Classical Polynomial A401119.MinpolyWeights
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

def fullFibre (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => aeval y P=b)

def classPreimage (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F (aeval y P)=minpoly F b)

theorem imageClass_card (P : F[X]) (b : L) :
    (classPreimage F P b).card =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  have transport (σ : L ≃ₐ[F] L) :
      (fullFibre F P b).card = (fullFibre F P (σ b)).card := by
    apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
    · intro a ha
      have h : aeval a P=b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · intro a ha
      have h : aeval a P=σ b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · exact fun a _ => σ.symm_apply_apply a
    · exact fun a _ => σ.apply_symm_apply a
  have hmaps : ∀ y ∈ classPreimage F P b, aeval y P ∈ conjugates F b :=
    fun y hy => (mem_conjugates F b _).mpr (Finset.mem_filter.mp hy).2
  have hc (z : L) (hz : z ∈ conjugates F b) :
      ((classPreimage F P b).filter (fun y => aeval y P=z)).card =
          (fullFibre F P b).card := by
    have hm := (mem_conjugates F b z).mp hz
    have hf : (classPreimage F P b).filter (fun y => aeval y P=z) = fullFibre F P z := by
      ext y
      by_cases he : aeval y P=z <;> simp [fullFibre, classPreimage, he, hm]
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp (isConjRoot_def.mpr hm)
    rw [hf, ← hσ]
    exact (transport σ).symm
  calc
    _ = ∑ z ∈ conjugates F b, ((classPreimage F P b).filter (fun y => aeval y P=z)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _z ∈ conjugates F b, (fullFibre F P b).card := Finset.sum_congr rfl hc
    _ = _ := by simp [card_conjugates]

/-- The polynomial computation uses only coefficients in the ground field.
The only datum involving b is its irreducible minimal polynomial. -/
def obstructionPoly (q : ℕ) (h P : F[X]) : F[X] :=
  EuclideanDomain.gcd (X^q-X) (h.comp P)

theorem gcd_degree_eq_fibre_card (P : F[X]) (b : L) :
    (obstructionPoly F (Fintype.card L) (minpoly F b) P).natDegree =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  let q := Fintype.card L
  let g := obstructionPoly F q (minpoly F b) P
  let c := algebraMap F L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVR : (X^q-X : L[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X L
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [hVR, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  have hd : g.map c ∣ (X^q-X : L[X]) := by
    have hd0 : g ∣ (X^q-X : F[X]) :=
      EuclideanDomain.gcd_dvd_left (X^q-X : F[X]) ((minpoly F b).comp P)
    simpa [c] using Polynomial.map_dvd (algebraMap F L) hd0
  have h0 : g.map c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hV0 hd
  have hn : (g.map c).roots.Nodup := by
    apply Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hV0 hd)
    rw [hVR]
    exact Finset.univ.nodup
  have hz (y : L) : aeval y g = 0 ↔ aeval (aeval y P) (minpoly F b)=0 := by
    rw [← Polynomial.aeval_comp, ← minpoly.dvd_iff, ← minpoly.dvd_iff]
    constructor
    · exact fun h => h.trans (EuclideanDomain.gcd_dvd_right _ _)
    · intro h
      refine EuclideanDomain.dvd_gcd ?_ h
      apply minpoly.dvd_iff.mpr
      simp [q, FiniteField.pow_card]
  have he : (g.map c).roots.toFinset = classPreimage F P b := by
    ext y
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def,
      c, Polynomial.eval_map_algebraMap, hz, classPreimage, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral b)).symm.trans
      (isConjRoot_def.trans eq_comm)
  calc
    _ = (g.map c).natDegree := (Polynomial.natDegree_map c).symm
    _ = (g.map c).roots.card := (hVS.of_dvd hV0 hd).natDegree_eq_card_roots
    _ = (g.map c).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hn).symm
    _ = _ := by rw [he, imageClass_card]

/-- The right side is a predicate entirely on polynomials over F and the
integer cardinality q. It quantifies over no elements of L. -/
def arithmeticBound (q : ℕ) (P : F[X]) (B : ℕ) : Prop :=
  ∀ h : F[X], h.Monic → Irreducible h → h ∣ X^q-X →
    (obstructionPoly F q h P).natDegree ≤ h.natDegree * B

theorem fibre_bound_iff_arithmetic (P : F[X]) (B : ℕ) :
    (∀ b : L, (fullFibre F P b).card ≤ B) ↔
      arithmeticBound F (Fintype.card L) P B := by
  classical
  let q := Fintype.card L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [FiniteField.roots_X_pow_card_sub_X L,
      FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  constructor
  · intro H h hm hi hd
    have hd' : h.map (algebraMap F L) ∣ (X^q-X : L[X]) := by
      simpa using Polynomial.map_dvd (algebraMap F L) hd
    have hdn : (h.map (algebraMap F L)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hi).ne'
    obtain ⟨b, hb⟩ := (hVS.of_dvd hV0 hd').exists_eval_eq_zero hdn
    have he := minpoly.eq_of_irreducible_of_monic hi
      (show aeval b h = 0 by simpa only [Polynomial.eval_map_algebraMap] using hb) hm
    rw [he, gcd_degree_eq_fibre_card F P b]
    exact Nat.mul_le_mul_left _ (H b)
  · intro H b
    have hb := Algebra.IsIntegral.isIntegral (R:=F) b
    have hd : minpoly F b ∣ (X^q-X : F[X]) :=
      minpoly.dvd_iff.mpr (by simp [q, FiniteField.pow_card])
    have h := H (minpoly F b) (minpoly.monic hb) (minpoly.irreducible hb) hd
    rw [gcd_degree_eq_fibre_card F P b] at h
    exact Nat.le_of_mul_le_mul_left h (minpoly.natDegree_pos hb)

end
end A401119.GcdFibres

namespace A401119.CanonicalGcd

open Classical Polynomial A401119.GcdFibres MathFleet.W23.A401119 OMA.S_oeis_a401119
open scoped Polynomial

noncomputable section

def normalizedPolynomial (d : ℕ) : (ZMod 2)[X] := (X+1)^d+X^d

/-- The arithmetic right-hand side quantifies only over binary monic
irreducible polynomials dividing X^(2^n)-X. -/
theorem diffUnif_le_iff_binary_gcd (n d B : ℕ) (hn : n ≠ 0) :
    diffUnif n d ≤ B ↔ arithmeticBound (ZMod 2) (2^n) (normalizedPolynomial d) B := by
  classical
  let K := GaloisField 2 n
  letI : NeZero n := ⟨hn⟩
  letI : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn
  have hc (b : K) : (fullFibre (ZMod 2) (normalizedPolynomial d) b).card =
      Set.ncard {x : K | (x+1)^d+x^d=b} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [fullFibre, normalizedPolynomial]
  rw [← hq, ← fibre_bound_iff_arithmetic (ZMod 2) (L:=K) (normalizedPolynomial d) B]
  constructor
  · intro h b
    rw [hc]
    exact (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro m ⟨b, rfl⟩
      exact (hc b) ▸ h b

end
end A401119.CanonicalGcd

namespace A401119.DerivativeMoments

open Finset

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

def multiplicity (d : ℕ) (a b : K) : ℕ :=
  (univ.filter fun x : K => (x+a)^d+x^d=b).card

theorem even_multiplicity (d : ℕ) (a b : K) (ha : a ≠ 0) :
    Even (multiplicity d a b) := by
  classical
  let s := univ.filter fun x : K => (x+a)^d+x^d=b
  let e := Fintype.equivFin K
  let p (x : K) := e x < e (x+a)
  have hs (x : K) : x ∈ s ↔ x+a ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, CharTwo.add_cancel_right]
    rw [add_comm (x^d) ((x+a)^d)]
  have hn (x : K) : e x ≠ e (x+a) := by
    intro h
    apply ha
    have he : x + a = x + 0 := by simpa using (e.injective h).symm
    exact add_left_cancel he
  have hp (x : K) : p x ↔ ¬p (x+a) := by
    dsimp only [p]
    rw [CharTwo.add_cancel_right]
    have := hn x
    omega
  have hsame : (s.filter p).card = (s.filter fun x => ¬ p x).card := by
    apply Finset.card_bijective (fun x : K => x+a)
      (Function.Involutive.bijective (fun x => CharTwo.add_cancel_right x a))
    intro x
    simp only [Finset.mem_filter, hs x, hp x]
  have hcount := Finset.card_filter_add_card_filter_not (s := s) p
  exact ⟨(s.filter p).card, by change s.card = _; omega⟩

/-- Ordered colliding triples corrected for assignments using only one or two
translation pairs. Every three distinct pairs contribute 48 ordered triples. -/
def excess (m : ℕ) : ℤ := (m:ℤ) * (m-2:ℤ) * (m-4:ℤ)

private theorem small_or_ge_six {m : ℕ} (hm : Even m) :
    m = 0 ∨ m = 2 ∨ m = 4 ∨ 6 ≤ m := by
  obtain ⟨k,hk⟩ := hm
  omega

theorem excess_nonneg {m : ℕ} (hm : Even m) : 0 ≤ excess m := by
  rcases small_or_ge_six hm with rfl | rfl | rfl | h
  any_goals decide
  have h' : (6:ℤ) ≤ m := by exact_mod_cast h
  unfold excess
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)

theorem excess_eq_zero_iff {m : ℕ} (hm : Even m) :
    excess m = 0 ↔ m ≤ 4 := by
  rcases small_or_ge_six hm with rfl | rfl | rfl | h
  any_goals decide
  have h' : (6:ℤ) ≤ m := by exact_mod_cast h
  have hp : 0 < excess m := by
    unfold excess
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  omega

/-- Exact integer-moment criterion for the normalized or unnormalized derivative
at any nonzero increment. This applies to every exponent and field size. -/
theorem third_moment_iff (d : ℕ) (a : K) (ha : a ≠ 0) :
    (∑ b : K, (multiplicity d a b : ℤ)^3) +
      8 * (∑ b : K, (multiplicity d a b : ℤ)) =
      6 * (∑ b : K, (multiplicity d a b : ℤ)^2) ↔
      ∀ b, multiplicity d a b ≤ 4 := by
  classical
  have expansion : (∑ b : K, excess (multiplicity d a b)) =
      (∑ b : K, (multiplicity d a b : ℤ)^3) +
      8 * (∑ b : K, (multiplicity d a b : ℤ)) -
      6 * (∑ b : K, (multiplicity d a b : ℤ)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold excess
    ring
  rw [← sub_eq_zero, ← expansion, Finset.sum_eq_zero_iff_of_nonneg]
  · simp [excess_eq_zero_iff (even_multiplicity d a _ ha)]
  · exact fun b _ => excess_nonneg (even_multiplicity d a b ha)

end A401119.DerivativeMoments

private theorem momentCriterion : OMA.R_oeis_a401119_R1.H1 := by
  intro K instField instChar instFinite d a ha
  classical
  have h (b : K) : A401119.DerivativeMoments.multiplicity d a b =
      Set.ncard {x : K | (x+a)^d+x^d=b} := by
    unfold A401119.DerivativeMoments.multiplicity
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simpa only [h] using A401119.DerivativeMoments.third_moment_iff d a ha

open OMA.S_oeis_a401119 MathFleet.W23.A401119 A401119.GcdFibres A401119.CanonicalGcd
open scoped BigOperators

private theorem uniformity_le (n d c : ℕ)
    (h : ∀ a : GaloisField 2 n, a ≠ 0 → ∀ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ c) :
    diffUnif n d ≤ c := by
  unfold diffUnif
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact h a ha b

theorem OMA.solution : OMA.R_oeis_a401119_R1_H4_R1.H1 := by
  intro n d hn
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  let V : Polynomial (ZMod 2) := Polynomial.X^(2^n)-Polynomial.X
  let bd := fun (d B : ℕ) => ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
    (EuclideanDomain.gcd V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
  change (_ ↔ bd d 4) ∧ (_ ↔ ¬ bd d 3)
  have bridge (B : ℕ) : diffUnif n d ≤ B ↔ bd d B := by
    let criterion (dec : DecidableEq (Polynomial (ZMod 2))) : Prop :=
      ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
        (@EuclideanDomain.gcd _ _ dec V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
    let i : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (fun x y => Classical.propDecidable (x=y))
    let j : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (ZMod.decidableEq 2)
    have hij : i = j := Subsingleton.elim _ _
    have same : criterion i ↔ criterion j := by rw [hij]
    exact (diffUnif_le_iff_binary_gcd n d B hn).trans same
  rw [← bridge 4, ← bridge 3]
  constructor
  · constructor
    · intro hm
      apply uniformity_le
      intro a ha b
      exact (momentCriterion (GaloisField 2 n) d a ha).mp (hm a ha) b
    · intro hu a ha
      exact (momentCriterion (GaloisField 2 n) d a ha).mpr
        (fun b => (ncard_differenceFiber_le_diffUnif n d a b ha).trans hu)
  · constructor
    · rintro ⟨a, ha, b, hb⟩ hsmall
      have h := (ncard_differenceFiber_le_diffUnif n d a b ha).trans hsmall
      exact (by decide : ¬ (4 : ℕ) ≤ 3) (hb.trans h)
    · intro hn3
      by_contra hnone
      apply hn3
      apply uniformity_le
      intro a ha b
      by_contra hsmall
      exact hnone ⟨a, ha, b, by omega⟩
