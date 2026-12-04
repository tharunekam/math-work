import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def binaryTermSum : List ℕ → ℕ
  | [] => 0
  | i::L => 2^i+binaryTermSum L

def binaryWeight (d : ℕ) : ℕ := d.bitIndices.length

theorem binary_weight_double (d : ℕ) : binaryWeight (2 * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_mul, List.length_map]

theorem binary_weight_high_bit {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWeight (2 ^ k + x) = binaryWeight x + 1 := by
  have hnot : k ∉ x.bitIndices.toFinset := by
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))
  have hsum : (∑ i ∈ insert k x.bitIndices.toFinset, 2 ^ i) = 2 ^ k + x := by
    rw [Finset.sum_insert hnot, Finset.sum_toFinset_bitIndices_two_pow]
  have hbits : (2 ^ k + x).bitIndices.toFinset = insert k x.bitIndices.toFinset := by
    rw [← hsum, Finset.toFinset_bitIndices_sum_two_pow]
  have hc := congrArg Finset.card hbits
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  exact hc

theorem binary_weight_odd (d : ℕ) : binaryWeight (2 * d + 1) = binaryWeight d + 1 := by
  simp only [binaryWeight, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]

theorem binary_weight_double_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) :
    binaryWeight ((2 * d) % (2 ^ n - 1)) = binaryWeight d := by
  have hq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  by_cases hlo : d < 2 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ n - 1), binary_weight_double]
  · let x := d - 2 ^ (n - 1)
    have hdx : 2 ^ (n - 1) + x = d := by dsimp [x]; omega
    have hx : x < 2 ^ (n - 1) := by omega
    have hmul : 2 * d = (2 ^ n - 1) + (2 * x + 1) := by omega
    have hrem : 2 * x + 1 < 2 ^ n - 1 := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt hrem, binary_weight_odd,
      ← hdx, binary_weight_high_bit hx]

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem binary_weight_power_shift_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) (t : ℕ) :
    binaryWeight ((2 ^ t * d) % (2 ^ n - 1)) = binaryWeight d := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ t ih =>
    have hm : 0 < 2 ^ n - 1 := by omega
    have hshift : (2 * ((2 ^ t * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
        (2 ^ (t + 1) * d) % (2 ^ n - 1) := by
      simpa only [pow_one, Nat.add_comm 1 t] using shift_comp n d 1 t
    rw [← hshift, binary_weight_double_mod hn (Nat.mod_lt _ hm), ih]

theorem binary_weight_of_orbit_mem {n d e : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1)
    (he : e ∈ orbit n d) : binaryWeight e = binaryWeight d := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  exact binary_weight_power_shift_mod hn hd t

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119

theorem binary_weight_succ_le (d : ℕ) : binaryWeight (d+1) ≤ binaryWeight d+1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d
      decide
    let a := d/2
    have hsmall : a < d := by dsimp [a]; omega
    have hsplit : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hsplit with h | h
    · rw [h,binary_weight_odd,binary_weight_double]
    · have he : d+1=2*(a+1) := by omega
      rw [he,binary_weight_double,h,binary_weight_odd]
      have ha := ih a hsmall
      omega

theorem binary_weight_mersenne_reduction_le {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    binaryWeight (d%(2^m-1)) ≤ binaryWeight d := by
  let M := 2^m-1
  have hMp : 0 < M := by
    have hq : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    dsimp [M]
    omega
  change binaryWeight (d%M) ≤ binaryWeight d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · simp [hz]
    let a := d/2
    have ha : a < d := by dsimp [a]; omega
    have har : a%M < M := Nat.mod_lt _ hMp
    let r := (2*(a%M))%M
    have hrem : (2*a)%M=r := (Nat.mul_mod_mod _ _ _).symm
    have hr : r < M := Nat.mod_lt _ hMp
    have hw : binaryWeight r=binaryWeight (a%M) := binary_weight_double_mod hm har
    have hi := ih a ha
    have hd : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hd with hd | hd
    · rw [hd,hrem,hw,binary_weight_double]
      exact hi
    · have hmod : (2*a+1)%M=(r+1)%M := by rw [←hrem,Nat.mod_add_mod]
      rw [hd,hmod,binary_weight_odd]
      by_cases hlt : r+1 < M
      · rw [Nat.mod_eq_of_lt hlt]
        have hs := binary_weight_succ_le r
        omega
      · have he : r+1=M := by omega
        rw [he,Nat.mod_self]
        change 0 ≤ _
        exact Nat.zero_le _

end

section

open OMA.S_oeis_a401119

theorem binary_weight_add_power_le (i d : ℕ) :
    binaryWeight (d+2^i) ≤ binaryWeight d+1 := by
  induction i generalizing d with
  | zero => simpa only [pow_zero] using binary_weight_succ_le d
  | succ i ih =>
    let a:=d/2
    have h : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    have hpow : 2^(i+1)=2*2^i := by rw [pow_succ,Nat.mul_comm]
    rcases h with h|h
    · rw [h,hpow,←Nat.mul_add,binary_weight_double,binary_weight_double]
      exact ih a
    · have hrep : 2*a+1+2*2^i=2*(a+2^i)+1 := by ring
      rw [h,hpow,hrep,binary_weight_odd,binary_weight_odd]
      exact Nat.add_le_add_right (ih a) 1

theorem binary_weight_terms_le (L : List ℕ) : binaryWeight (binaryTermSum L) ≤ L.length := by
  induction L with
  | nil => decide
  | cons i L ih =>
    change binaryWeight (2^i+binaryTermSum L) ≤ L.length+1
    rw [Nat.add_comm]
    exact (binary_weight_add_power_le i _).trans (Nat.add_le_add_right ih 1)

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem binary_weight_strict_of_congruent_pair {t a b : ℕ} (ht : 2 ≤ t)
    (hab : a%t=b%t) (L : List ℕ) :
    binaryWeight ((2^a+2^b+binaryTermSum L)%(2^t-1)) ≤ L.length+1 := by
  let M:=2^t-1
  have cyc (k : ℕ) : Nat.ModEq M (2^k) (2^(k%t)) := by
    change 2^k%(2^t-1)=2^(k%t)%(2^t-1)
    simpa only [Nat.mul_one] using power_index_remainder t 1 k
  have h := ((cyc a).add (cyc b)).add_right (binaryTermSum L)
  rw [←hab,show 2^(a%t)+2^(a%t)=2^(a%t+1) by rw [pow_succ]; omega] at h
  change _%(2^t-1)=_%(2^t-1) at h
  rw [h]
  exact (binary_weight_mersenne_reduction_le ht _).trans (binary_weight_terms_le ((a%t+1)::L))

end

section

open OMA.S_oeis_a401119
open OMA.S_oeis_a401119
open OMA.S_oeis_a401119

noncomputable def densityCandidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1) = 1 ∧ diffUnif n d = 4)

end

section

open OMA.S_oeis_a401119

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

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

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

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

end

end MathFleet.W23.A401119
