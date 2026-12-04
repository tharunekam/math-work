import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CarlitzMonicTrace
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial Module
open scoped BigOperators

theorem carlitz_prime_splits {m : ℕ} (hm : 0 < m) {p : Polynomial (ZMod 2)} (hi : Irreducible p)
    (hd : p.natDegree ∣ m) : (p.map (algebraMap (ZMod 2) (GaloisField 2 m))).Splits := by
  have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  have h2 : Nat.card (ZMod 2)=2 := by simp
  rw [h2] at h
  apply (IsSplittingField.splits (ZMod 2) (GaloisField 2 m) (X^2^m-X)).of_dvd
  · exact Polynomial.map_ne_zero (FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega : m≠0)
      (by decide : 1 < 2))
  · exact Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 m)) h

end

section

open Polynomial Module
open scoped BigOperators

theorem carlitz_prime_fiber_card {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] (p : Polynomial (ZMod 2)) (hi : Irreducible p)
    (hd : p.natDegree ∣ m) (h0 : p.coeff 0=1) :
    ((Finset.univ.erase (0:GaloisField 2 m)).filter (fun x => minpoly (ZMod 2) x=p)).card=p.natDegree := by
  classical
  let S := (Finset.univ.erase (0:GaloisField 2 m)).filter (fun x => minpoly (ZMod 2) x=p)
  have hs : (S : Set (GaloisField 2 m)) = p.rootSet (GaloisField 2 m) := by
    ext x
    change x ∈ (Finset.univ.erase 0).filter _ ↔ _
    rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,mem_rootSet_of_ne hi.ne_zero]
    constructor
    · rintro ⟨_,rfl⟩
      exact minpoly.aeval (ZMod 2) x
    · intro h
      have hx := minpoly.eq_of_irreducible_of_monic hi h (carlitz_binary_monic hi.ne_zero)
      refine ⟨?_,hx.symm⟩
      rintro rfl
      rw [hx] at h0
      simp at h0
  have hh := Polynomial.card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi)
    (carlitz_prime_splits hm hi hd)
  exact (Fintype.card_coe S).symm.trans ((Fintype.card_congr (Equiv.setCongr hs)).trans hh)

end

section

open Polynomial Module
open scoped BigOperators

noncomputable def carlitzFieldSum (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] : ℤ :=
  ∑ x ∈ Finset.univ.erase (0:GaloisField 2 m), carlitzBit (Algebra.trace (ZMod 2) (GaloisField 2 m) (x+x⁻¹))

end

section

open Polynomial Module
open scoped BigOperators

noncomputable def carlitzPrimePool (N : ℕ) : Finset (Polynomial (ZMod 2)) := by
  classical
  exact ((Finset.range (N+1)).biUnion carlitzMonics).filter Irreducible

end

section

open Polynomial Module
open scoped BigOperators

noncomputable def carlitzClosedPrimes (N m : ℕ) : Finset (Polynomial (ZMod 2)) := by
  classical
  exact (carlitzPrimePool N).filter (fun p => p.natDegree ∣ m)

end

section

open Polynomial Module
open scoped BigOperators

theorem carlitz_mem_prime_pool {N : ℕ} {p : Polynomial (ZMod 2)} :
    p ∈ carlitzPrimePool N ↔ Irreducible p ∧ p.Monic ∧ p.natDegree ≤ N ∧ p.coeff 0=1 := by
  classical
  constructor
  · intro h
    obtain ⟨hx,hi⟩ := Finset.mem_filter.mp h
    obtain ⟨k,hk,hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hm,hd,h0⟩ := carlitz_mem_monics.mp hp
    exact ⟨hi,hm,hd.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),h0⟩
  · rintro ⟨hi,hm,hd,h0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_,hi⟩
    exact ⟨p.natDegree,Finset.mem_range.mpr (Nat.lt_succ_of_le hd),carlitz_mem_monics.mpr ⟨hm,rfl,h0⟩⟩

end

section

open Polynomial Module
open scoped BigOperators

theorem carlitz_minpoly_closed {N m : ℕ} (hm : 0 < m) (hN : m ≤ N)
    {x : GaloisField 2 m} (hx : x ≠ 0) : minpoly (ZMod 2) x ∈ carlitzClosedPrimes N m := by
  classical
  have ht := IsIntegral.of_finite (ZMod 2) x
  have hd := minpoly.degree_dvd ht
  rw [GaloisField.finrank 2 (by omega : m ≠ 0)] at hd
  have hc := minpoly.coeff_zero_ne_zero ht hx
  have h1 : (minpoly (ZMod 2) x).coeff 0 = 1 := by
    generalize (minpoly (ZMod 2) x).coeff 0 = a at hc ⊢
    fin_cases a <;> simp_all
  exact Finset.mem_filter.mpr ⟨carlitz_mem_prime_pool.mpr
    ⟨minpoly.irreducible ht,minpoly.monic ht,(Nat.le_of_dvd hm hd).trans hN,h1⟩,hd⟩

end

section

open Polynomial Module
open scoped BigOperators

theorem carlitz_field_sum_closed {N m : ℕ} (hm : 0 < m) (hN : m ≤ N)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    carlitzFieldSum m = ∑ p ∈ carlitzClosedPrimes N m, (p.natDegree:ℤ)*carlitzWeight p^(m/p.natDegree) := by
  classical
  let s := Finset.univ.erase (0:GaloisField 2 m)
  let w (p : Polynomial (ZMod 2)) := carlitzWeight p^(m/p.natDegree)
  have hm' (x) (hx : x ∈ s) := carlitz_minpoly_closed hm hN (Finset.mem_erase.mp hx).1
  calc
    _=∑ x ∈ s,w (minpoly (ZMod 2) x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simpa only [w,GaloisField.finrank 2 (by omega : m≠0)] using
        carlitz_trace_minpoly_weight (Finset.mem_erase.mp hx).1
    _=∑ p ∈ carlitzClosedPrimes N m, ∑ _x ∈ s.filter (fun x => minpoly (ZMod 2) x=p),w p :=
      (Finset.sum_fiberwise_of_maps_to' hm' w).symm
    _=_ := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hmem,hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,_,_,h0⟩ := carlitz_mem_prime_pool.mp hmem
      simp only [Finset.sum_const,nsmul_eq_mul,s,carlitz_prime_fiber_card hm p hi hd h0,w]

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

noncomputable def carlitzK (m : ℕ) : ℤ := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  exact carlitzFieldSum m

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

def carlitzLucas : ℕ → ℤ
  | 0 => -2
  | 1 => 1
  | n+2 => -carlitzLucas (n+1) - 2*carlitzLucas n

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_factor_in_pool {n : ℕ} {f p : Polynomial (ZMod 2)} (hf : f ∈ carlitzMonics n)
    (hp : p ∈ normalizedFactors f) : p ∈ carlitzPrimePool n := by
  classical
  obtain ⟨hm,hd,h0⟩ := carlitz_mem_monics.mp hf
  obtain ⟨hi,hm',hdiv⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
  refine carlitz_mem_prime_pool.mpr ⟨hi,hm',(natDegree_le_of_dvd hdiv hm.ne_zero).trans_eq hd,?_⟩
  obtain ⟨g,hg⟩ := hdiv
  rw [hg,mul_coeff_zero] at h0
  have hh : p.coeff 0 ≠ 0 := by intro h;rw [h,zero_mul] at h0;exact zero_ne_one h0
  generalize p.coeff 0 = a at hh ⊢
  fin_cases a <;> simp_all

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_degree_factor_count {n : ℕ} {f : Polynomial (ZMod 2)} (hf : f ∈ carlitzMonics n) :
    n = ∑ p ∈ carlitzPrimePool n, p.natDegree*(normalizedFactors f).count p := by
  classical
  obtain ⟨hm,hd,_⟩ := carlitz_mem_monics.mp hf
  let S := normalizedFactors f
  have hs : S.prod=f := (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hsub : S.toFinset ⊆ carlitzPrimePool n := fun p h => carlitz_factor_in_pool hf (Multiset.mem_toFinset.mp h)
  calc
    _=S.prod.natDegree := by rw [hs,hd]
    _=(S.map natDegree).sum := natDegree_multiset_prod_of_monic S
      (fun _ h => (carlitz_mem_prime_pool.mp (carlitz_factor_in_pool hf h)).2.1)
    _=∑ p ∈ S.toFinset, p.natDegree*S.count p := by
      simpa only [nsmul_eq_mul,Nat.mul_comm] using Finset.sum_multiset_map_count S natDegree
    _=_ := Finset.sum_subset hsub (fun p _ h => by
      have he : S.count p=0 := Multiset.count_eq_zero.mpr (fun hp => h (Multiset.mem_toFinset.mpr hp))
      change p.natDegree*S.count p=0
      rw [he,Nat.mul_zero])

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_power_count {n : ℕ} {f p : Polynomial (ZMod 2)} (hf : f ∈ carlitzMonics n)
    (hp : p ∈ carlitzPrimePool n) :
    ((normalizedFactors f).count p:ℤ) = ∑ j ∈ Finset.Icc 1 n, if p^j ∣ f then (1:ℤ) else 0 := by
  classical
  obtain ⟨hm,hd,_⟩ := carlitz_mem_monics.mp hf
  obtain ⟨hi,hpmo,_,_⟩ := carlitz_mem_prime_pool.mp hp
  let c := (normalizedFactors f).count p
  have he (j : ℕ) : p^j ∣ f ↔ j ≤ c := by
    rw [pow_dvd_iff_le_emultiplicity,emultiplicity_eq_count_normalizedFactors hi hm.ne_zero,hpmo.normalize_eq_self]
    exact_mod_cast (Iff.rfl : j ≤ c ↔ j ≤ c)
  have hb := natDegree_le_of_dvd ((he c).mpr le_rfl) hm.ne_zero
  rw [hpmo.natDegree_pow,hd] at hb
  have hc : c ≤ n := (Nat.le_mul_of_pos_right c hi.natDegree_pos).trans hb
  have hs : (Finset.Icc 1 n).filter (fun j => p^j ∣ f) = Finset.Icc 1 c := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc,he]
    omega
  calc
    _=((Finset.Icc 1 c).card:ℤ) := by simp [c]
    _=(((Finset.Icc 1 n).filter (fun j => p^j ∣ f)).card:ℤ) := by rw [hs]
    _=_ := by simp

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_pow_constant {p : Polynomial (ZMod 2)} (h0 : p.coeff 0=1) (j : ℕ) :
    (p^j).coeff 0=1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,mul_coeff_zero,ih,h0,one_mul]

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_multiple_image {n : ℕ} {p : Polynomial (ZMod 2)} (hp : p.Monic) (h0 : p.coeff 0=1)
    {j : ℕ} (hj : j*p.natDegree ≤ n) :
    (carlitzMonics n).filter (fun f => p^j ∣ f) = (carlitzMonics (n-j*p.natDegree)).image (fun g => p^j*g) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨hmem,g,rfl⟩ := Finset.mem_filter.mp hf
    obtain ⟨hm,hd,hc⟩ := carlitz_mem_monics.mp hmem
    have hg := carlitz_binary_monic (right_ne_zero_of_mul hm.ne_zero)
    rw [(hp.pow j).natDegree_mul hg,hp.natDegree_pow] at hd
    rw [mul_coeff_zero,carlitz_pow_constant h0,one_mul] at hc
    exact Finset.mem_image.mpr ⟨g,carlitz_mem_monics.mpr ⟨hg,by omega,hc⟩,rfl⟩
  · intro hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hm,hd,hc⟩ := carlitz_mem_monics.mp hg
    refine Finset.mem_filter.mpr ⟨carlitz_mem_monics.mpr ⟨(hp.pow j).mul hm,?_,?_⟩,dvd_mul_right _ _⟩
    · rw [(hp.pow j).natDegree_mul hm,hp.natDegree_pow,hd]
      omega
    · rw [mul_coeff_zero,carlitz_pow_constant h0,hc,one_mul]

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_multiple_weight {n : ℕ} {p : Polynomial (ZMod 2)} (hp : p.Monic)
    (h0 : p.coeff 0=1) (j : ℕ) :
    (∑ f ∈ carlitzMonics n, if p^j ∣ f then carlitzWeight f else 0) =
    if j*p.natDegree ≤ n then carlitzWeight p ^ j * carlitzCoeff (n-j*p.natDegree) else 0 := by
  classical
  by_cases hj : j*p.natDegree ≤ n
  · rw [if_pos hj,←Finset.sum_filter,carlitz_multiple_image hp h0 hj,
      Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ (pow_ne_zero j hp.ne_zero) h),
      carlitzCoeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨hm,_,hc⟩ := carlitz_mem_monics.mp hg
    rw [carlitz_weight_mul (hp.pow j) hm (carlitz_pow_constant h0 j) hc,carlitz_weight_pow hp h0]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro f hf
    obtain ⟨hm,hd,_⟩ := carlitz_mem_monics.mp hf
    apply if_neg
    intro he
    have ht := natDegree_le_of_dvd he hm.ne_zero
    rw [hp.natDegree_pow,hd] at ht
    exact hj ht

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_log_derivative (n : ℕ) :
    (n:ℤ)*carlitzCoeff n = ∑ p ∈ carlitzPrimePool n, ∑ j ∈ Finset.Icc 1 n,
      (p.natDegree:ℤ)*(if j*p.natDegree ≤ n then carlitzWeight p^j*carlitzCoeff (n-j*p.natDegree) else 0) := by
  classical
  calc
    _=∑ f ∈ carlitzMonics n, ∑ p ∈ carlitzPrimePool n, ∑ j ∈ Finset.Icc 1 n,
        (p.natDegree:ℤ)*(if p^j ∣ f then carlitzWeight f else 0) := by
      rw [carlitzCoeff,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      have he : (n:ℤ)=∑ p ∈ carlitzPrimePool n, (p.natDegree:ℤ)*((normalizedFactors f).count p:ℤ) := by
        exact_mod_cast carlitz_degree_factor_count hf
      rw [he,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [carlitz_power_count hf hp,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.mul_sum,carlitz_multiple_weight (carlitz_mem_prime_pool.mp hp).2.1 (carlitz_mem_prime_pool.mp hp).2.2.2]

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_power_reindex (n r : ℕ) (hr : 0 < r) (w : ℤ) :
    (∑ j ∈ Finset.Icc 1 n, if j*r ≤ n then w^j*carlitzCoeff (n-j*r) else 0) =
    ∑ m ∈ Finset.Icc 1 n, if r ∣ m then w^(m/r)*carlitzCoeff (n-m) else 0 := by
  classical
  have hh : ((Finset.Icc 1 n).filter (fun j => j*r ≤ n)).image (fun j => j*r) =
      (Finset.Icc 1 n).filter (fun m => r ∣ m) := by
    ext m
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hj1,hjn⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hj1).1 hr,hjn⟩,
        dvd_mul_left r j⟩
    · intro hm
      obtain ⟨hi,j,rfl⟩ := Finset.mem_filter.mp hm
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
      have hj : 0 < j := by by_contra! h; have : j=0 := by omega; simp [this] at ha
      have hl := Nat.le_mul_of_pos_left j hr
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hl.trans hb⟩,
        (Nat.mul_comm j r).trans_le hb⟩,Nat.mul_comm j r⟩
  rw [←Finset.sum_filter,←Finset.sum_filter,←hh,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_div_cancel _ hr]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hr h

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_k_closed {N m : ℕ} (hm : 0 < m) (hN : m ≤ N) :
    carlitzK m = ∑ p ∈ carlitzClosedPrimes N m, (p.natDegree:ℤ)*carlitzWeight p^(m/p.natDegree) := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  exact carlitz_field_sum_closed hm hN

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_log_convolution (n : ℕ) :
    (n:ℤ)*carlitzCoeff n = ∑ m ∈ Finset.Icc 1 n, carlitzK m*carlitzCoeff (n-m) := by
  classical
  rw [carlitz_log_derivative]
  calc
    _=∑ p ∈ carlitzPrimePool n, ∑ m ∈ Finset.Icc 1 n,
        if p.natDegree ∣ m then (p.natDegree:ℤ)*carlitzWeight p^(m/p.natDegree)*carlitzCoeff (n-m) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [←Finset.mul_sum,carlitz_power_reindex n p.natDegree (carlitz_mem_prime_pool.mp hp).1.natDegree_pos,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ring
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [carlitz_k_closed (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2,
        Finset.sum_mul,carlitzClosedPrimes,Finset.sum_filter]

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_k_initial : carlitzK 1=1 ∧ carlitzK 2=3 := by
  have h1 := carlitz_log_convolution 1
  have h2 := carlitz_log_convolution 2
  have hs1 : Finset.Icc 1 1 = ({1}:Finset ℕ) := by decide
  have hs2 : Finset.Icc 1 2 = ({1,2}:Finset ℕ) := by decide
  obtain ⟨h0,ha,hb⟩ := carlitz_coeff_low
  norm_num [hs1,hs2,h0,ha,hb] at h1 h2
  omega

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_k_recurrence (n : ℕ) :
    carlitzK (n+3) = -carlitzK (n+2)-2*carlitzK (n+1) := by
  classical
  let S : Finset ℕ := {n+1,n+2,n+3}
  have hs : S ⊆ Finset.Icc 1 (n+3) := by
    intro m hm
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
    exact Finset.mem_Icc.mpr (by omega)
  have he : (∑ m ∈ S,carlitzK m*carlitzCoeff (n+3-m)) =
      ∑ m ∈ Finset.Icc 1 (n+3),carlitzK m*carlitzCoeff (n+3-m) := by
    apply Finset.sum_subset hs
    intro m hm hS
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hS
    have hle := (Finset.mem_Icc.mp hm).2
    rw [carlitz_coeff_high (by omega : 3 ≤ n+3-m),mul_zero]
  have h := carlitz_log_convolution (n+3)
  rw [carlitz_coeff_high (by omega),mul_zero,←he] at h
  have ha : n+3-(n+1)=2 := by omega
  have hb : n+3-(n+2)=1 := by omega
  obtain ⟨h0,h1,h2⟩ := carlitz_coeff_low
  have h12 : n+1 ≠ n+2 := by omega
  have h13 : n+1 ≠ n+3 := by omega
  have h23 : n+2 ≠ n+3 := by omega
  simp [S,h12,h13,h23,ha,hb,h0,h1,h2] at h
  omega

end

section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem carlitz_exact (m : ℕ) (hm : 0 < m) : carlitzK m = carlitzLucas m := by
  have h (n : ℕ) : carlitzK (n+1) = carlitzLucas (n+1) ∧ carlitzK (n+2) = carlitzLucas (n+2) := by
    induction n with
    | zero => exact carlitz_k_initial
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show n+1+2=n+3 by omega,carlitz_k_recurrence,ih.1,ih.2]
      rfl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact (h n).1

end

end MathFleet.W23.A401119
