import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1

import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic


-- Credit: @tharunekam constructed the absolute prime-count certificates.
-- Prior Lean work: @tushargupta-hy developed the segmented sieve and modular
-- certificates. @VestigeClub formalized the reduction to the endpoint bounds.

/-! The exact large-rank evaluation uses the prior LMO identities, masks and modular
certificates of @tushargupta-hy (upstream #167887, #168753 and #188865).
The arithmetic below checks absolute quotient states and Category I sums,
and lifts all special-leaf computations to modulus 2^46−1. -/


section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
namespace H2Small
open H2Seg
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
end H2Masks
end

section
open Finset
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
namespace H2Count
open H2Phi H2Seg H2Pop
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
namespace H2Glue
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
namespace H2SegT
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
theorem Fc_seg_lo {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hkY : k ≤ Y) (hA : Y ≤ 2 * A + 1) (hend : 2 * (A + S) < k ^ 2)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    apply filter_congr
    intro i hi
    simp only [mem_Ico] at hi
    exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  rw [hsame] at hcs
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem Fc_seg_gen {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2))
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  rcases hcase with rfl | ⟨h1, h2, h3⟩
  · exact Fc_seg hPL hk ht hW hg hgM
  · exact Fc_seg_lo hPL hk h1 h2 h3 ht hW hg hgM
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
set_option maxRecDepth 100000 in
def pos1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (posMask 22301 148 (primes 22301)) 0 []) = 39543967354768 := by decide +kernel
set_option maxRecDepth 100000 in
def neg1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (negMask 22301 148 (primes 22301)) 0 []) = 39550167198089 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord1 : H2Lmo.Ord (22301+1) 22301 11092009835083 = (-6199843321 : ℤ) := by
  rw [ord_eq (primes_ok (y := 22301) (by decide) (by decide)) (s := 148) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos1, neg1]
  decide
end H2TargetOrd
end

section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
def chunk (T g W u : ℕ) := classSum (Nat.mod T (Nat.pow 2 u)) g W g
theorem chunk_spec {T A S r g W M u : ℕ} (ht : Matches T A S r) (hu : u ≤ S)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    Fc r (A+u) ≡ Fc r A + chunk T g W u [MOD M] := by
  have h := classSum_count (s := T % 2^u) (W := W) hg hm
  have he : cntBits (T % 2^u) (g*2^W) =
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]
      simp [hj, show j < g*2^W by omega]
    · simp [hj]
  rw [he] at h
  have hc : Fc r (A+u) = Fc r A +
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  exact h.symm.add_left _
theorem chunk_clip {T A S r g W M : ℕ} (ht : Matches T A S r)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk T g W (clip A S t) [MOD M] := by
  by_cases h : t < A
  · have hz : chunk T g W 0 ≡ 0 [MOD M] := by
      have h0 := chunk_spec ht (Nat.zero_le S) hS hg hm
      simp only [Nat.add_zero] at h0
      exact Nat.ModEq.add_left_cancel' (Fc r A) (by simpa using h0.symm)
    rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simpa using hz.symm.add_left (Fc r t)
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk_spec ht (min_le_left ..) hS hg hm
end H2Middle
end

section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end

section
open Finset
namespace H2SegG
open H2Seg H2Pop H2Count
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
end H2SegG
end

section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
end

section
open Finset H2Lmo H2Phi ArithmeticFunction
namespace H2PrimeLevels
theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) :
    SFP (fun q => r < q ∧ q < y+1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hm := Nat.minFac_prime h1
    have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
    have hp : n.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self hn h
      nlinarith [Nat.mul_self_lt_mul_self hmin]
    exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega,hny⟩, hp.squarefree, ?_⟩
      intro q hq
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega
theorem inner_primes {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) (x : ℕ) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x/(p*r)) r : ℤ) := by
  classical
  unfold H2Lmo.Inner
  rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬r < 1 by omega])]
  simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, _⟩, hprime⟩ := hp
  rw [if_pos (by nlinarith), moebius_apply_prime hprime]
  ring
theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2)
    (hx : y^3 ≤ x) (hfour : x ≤ r^4) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x/(p*r)) : ℤ) - Nat.primeCounting (r-1)) := by
  rw [inner_primes hr hy hsmall]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p*r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x/(p*r) := (Nat.le_div_iff_mul_le hd).mpr (le_trans
    (show r*(p*r) ≤ y^3 by rw [show y^3 = y*(y*y) by ring]; gcongr) hx)
  have hhigh : x/(p*r) < r^2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r^4 < p*r*r^2 by
      rw [show r^4 = r*r*r^2 by ring]
      gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x/(p*r)+1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hi
  linarith
end H2PrimeLevels
end

section
open Finset
namespace H2Query
open H2Pop
theorem cnt_split {T o t C N1 N2 N3 : ℕ} (hot : o ≤ t) (htC : t ≤ o + C) (h1 : t ≤ N1) (h2 : o ≤ N2)
    (h3 : t - o ≤ N3) :
    cntBits (T % 2 ^ t) N1 = cntBits (T % 2 ^ o) N2 + cntBits ((T >>> o) % 2 ^ C % 2 ^ (t - o)) N3 := by
  unfold cntBits
  have e1 : ((range N1).filter (fun i => (T % 2 ^ t).testBit i)) =
      ((range N1).filter (fun i => i < o ∧ T.testBit i)) ∪
        ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    ext i; simp only [mem_filter, mem_union, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, hb⟩; by_cases hio : i < o
      · exact Or.inl ⟨hi, hio, hb⟩
      · exact Or.inr ⟨hi, by omega, h, hb⟩
    · rintro (⟨hi, hio, hb⟩ | ⟨hi, _, hit, hb⟩)
      · exact ⟨hi, by omega, hb⟩
      · exact ⟨hi, hit, hb⟩
  have hd : Disjoint ((range N1).filter (fun i => i < o ∧ T.testBit i))
      ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  rw [e1, card_union_of_disjoint hd]
  congr 1
  · congr 1; ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
  · apply card_bij (fun i _ => i - o)
    · intro i hi
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hi ⊢
      obtain ⟨_, hoi, hit, hb⟩ := hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show o + (i - o) = i by omega]; exact hb
    · intro a ha b hb h
      simp only [mem_filter] at ha hb; omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hj
      obtain ⟨_, hjt, hjC, hb⟩ := hj
      refine ⟨o + j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by omega, by omega, hb⟩
end H2Query
namespace H2Query
open H2Pop
def mkC (T g W w C o : ℕ) : ℕ × ℕ × ℕ :=
  (o, classSum (Nat.mod T (Nat.pow 2 o)) g W g, Nat.mod (Nat.shiftRight T o) (Nat.pow 2 C))
noncomputable def chunksD (T g W w C o0 : ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun k ih => mkC T g W w C (Nat.add o0 (Nat.mul k C)) :: ih) n
noncomputable def walkD (T g W w C : ℕ) (fuel : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ) → List ℕ → ℕ)
    (fun _ qs => List.rec (motive := fun _ => ℕ) 0
      (fun t _ ih => Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) ih) qs)
    (fun _ ih cs qs => List.rec (motive := fun _ => ℕ) 0
      (fun t qs' _ => List.rec (motive := fun _ => ℕ)
        (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
        (fun e cs' _ => Bool.rec (ih cs' qs)
          (Bool.rec (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
            (Nat.add (Nat.add e.2.1 (classSum (Nat.mod e.2.2 (Nat.pow 2 (Nat.sub t e.1))) g w g)) (ih cs qs'))
            (Nat.blt t (Nat.add e.1 C)))
          (Nat.ble e.1 t)) cs) qs) fuel
end H2Query
end

section
open Finset
namespace H2P2
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
noncomputable def primesSeg (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (segTab (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSeg_spec {S k a b d : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL)
    (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2) (hS : b / 2 - a / 2 ≤ S)
    (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesSeg S k a b d PL).Nodup ∧
      ∀ p, p ∈ primesSeg S k a b d PL ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := segTab lo S PL % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesSeg S k a b d PL = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesSeg; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), fun p => ?_⟩
  rw [List.mem_map]
  have hbit : ∀ j, j < len → (m.testBit j = true ↔ Surv k (2 * (lo + j) + 1)) := by
    intro j hj
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hj, true_and]
    unfold segTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg (by omega) _ _ primePats_valid, Nat.testBit_two_pow_sub_one]
    simp only [show j < S by omega, decide_true, true_and]
    exact surv_iff hk (by omega) (primePats_complete hPL hk)
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hjl : j < len := by
      by_contra hc
      rw [hm, Nat.testBit_mod_two_pow] at hj; simp at hj; omega
    have hs := (hbit j hjl).mp hj
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hs, by omega, by omega⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    rw [hbit _ (by omega), show 2 * (lo + (p / 2 - lo)) + 1 = p by omega]
    exact (surv_prime (by omega) (by omega) (by omega)).mpr hp
theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega
theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)
theorem p2_terms {x k A S W g M kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2))
    (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum ≡
      (lp.length : ℤ) * ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
        (lp.map (fun p => ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ))).sum
        [ZMOD M] := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_seg_gen (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) (W := W) (g := g)
      (M := M) hPL hkt hcase (by omega) hW hg hgM
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    have hterm : ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡
        ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
          ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ) [ZMOD M] := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at this hf' ⊢
      rw [← this]
      have := hf'.add_right ((Nat.primeCounting (k - 1) : ℤ))
      refine this.trans ?_
      unfold Int.ModEq; ring_nf
    refine (hterm.add iht).trans ?_
    unfold Int.ModEq; push_cast; ring_nf
def pLo (x Y S s : ℕ) : ℕ := max Y (x / (2 * ((s + 1) * S) - 1) + 1)
def pHi (x K S s : ℕ) : ℕ := if s = 0 then K else min K (x / (2 * (s * S) - 1) + 1)
theorem mem_seg_iff {x Y K S s p : ℕ} (hS : 1 ≤ S) (hp : 0 < p) :
    (Y ≤ p ∧ p < K ∧ ((x / p + 1) / 2) / S = s) ↔ (pLo x Y S s ≤ p ∧ p < pHi x K S s) := by
  have hdiv : ((x / p + 1) / 2) / S = s ↔ s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < (s + 1) * S := by
    constructor
    · intro h; subst h
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
        nlinarith⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv]
  have hc1 : 1 ≤ (s + 1) * S := by nlinarith
  rw [lt_seg (x := x) hp hc1]
  unfold pLo pHi
  by_cases hs : s = 0
  · subst hs; simp only [zero_mul, zero_le, true_and, if_true, ge_iff_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨max_le h1 (by omega), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨le_of_max_le_left h1, h2, by have := le_of_max_le_right h1; omega⟩
  · rw [if_neg hs, le_seg (x := x) hp (by nlinarith [Nat.pos_of_ne_zero hs])]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨max_le h1 (by omega), lt_min h2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_max_le_left h1, lt_of_lt_of_le h2 (min_le_left _ _),
        by have := le_of_max_le_right h1; omega,
        by have := lt_of_lt_of_le h2 (min_le_right _ _); omega⟩
noncomputable def p2list (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (Nat.log2 len) 1
  primesSeg (Nat.pow 2 dp) kp a b dp PLp
noncomputable def p2step (x Y K S W g M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (lsum (fun p => classSum (Nat.mod T (Nat.pow 2 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)))) g W g) ps)) M)
def P2set (Y K : ℕ) : Finset ℕ := (Ico Y K).filter Nat.Prime
def Q (x Y K S M : ℕ) (s : ℕ) (v : ℕ × ℕ) : Prop :=
  (Fc Y (s * S) : ℤ) ≡ v.1 [ZMOD M] ∧
  ∑ p ∈ (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s),
      ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M]
theorem Q_zero (x Y K S M : ℕ) : Q x Y K S M 0 (0, 0) := by
  constructor
  · simp [Fc]
  · simp
theorem sieveSeg_le (A S : ℕ) : ∀ (L : List (ℕ × ℕ)) (s : ℕ), sieveSeg A S L s ≤ s := by
  intro L; induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem segTab_lt (A S : ℕ) (PL : List ℕ) : segTab A S PL < 2 ^ S := by
  unfold segTab
  have := sieveSeg_le A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
  have h : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    show 2 ^ S - 1 < 2 ^ S
    have : 0 < 2 ^ S := by positivity
    omega
  omega
theorem lsum_cast' (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]; induction l with
  | nil => simp
  | cons a t ih => simp [ih]
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_step {x Y K S W g M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g)
    (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2step x Y K S W g M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hterms := p2_terms (x := x) (A := s * S) (S := S) (W := W) (g := g) (M := M) hPLt hY hkt hcase hW hg hgM ps
    (by
      intro p hp
      obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
      have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
      obtain ⟨hYp, hpK, hidx⟩ := hseg
      have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
      have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
      rw [hidx] at hd1 hd2
      have hpp : p * p ≤ x := by
        have : p ≤ K - 1 := by omega
        nlinarith [Nat.pow_le_pow_left this 2]
      have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
      refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
      have : x / p * p ≤ x := Nat.div_mul_le_self x p
      have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
      by_contra hc'; push Not at hc'
      nlinarith [Nat.mul_le_mul_right p hc'])
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  constructor
  · -- base
    have hf := Fc_seg_gen (A := s * S) (S := S) (t := S) (Y := Y) (W := W) (g := g) (M := M) hPLt hkt
      hcase le_rfl hW hg hgM
    rw [Nat.mod_eq_of_lt (segTab_lt _ _ _), show s * S + S = (s + 1) * S by ring] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) [ZMOD M]
    refine hf'.trans ?_
    have : ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) ≡ (v.1 : ℤ) + classSum T g W g
        [ZMOD M] := by
      show (((v.1 + classSum T g W g) % M : ℕ) : ℤ) ≡ _ [ZMOD M]
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    push_cast
    exact (hb.add_right _).trans this.symm
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    show _ ≡ (((v.2 + lsum (fun _ => 1) ps * (v.1 + c) +
      lsum (fun p => classSum (T % 2 ^ ((x / p + 1) / 2 - s * S)) g W g) ps) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    rw [lsum_one]
    push_cast
    rw [lsum_cast']
    refine (ha.add hterms).trans ?_
    have := ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have key := (this.add_right ((ps.map (fun p => ((classSum (segTab (s * S) S PLt %
      2 ^ ((x / p + 1) / 2 - s * S)) g W g : ℕ) : ℤ))).sum)).add_left (v.2 : ℤ)
    refine key.trans ?_
    rw [hT]
    unfold Int.ModEq; ring_nf
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
theorem lsum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    lsum f l ≡ lsum g l [MOD M] := by
  rw [lsum_eq, lsum_eq]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def p2stepW (x Y K S W g M kp c C nC w : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (H2Query.walkD T g W w C 1000000 (H2Query.chunksD T g W w C 0 nC)
        (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))) M)
end H2P2
end

section
open Finset
namespace H2EasyI
open H2Enum H2Glue H2P2 H2SegT H2PackedRank
theorem list_sum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    (l.map f).sum ≡ (l.map g).sum [MOD M] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def pbits (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (Nat.pow 2 p) ih) L
theorem testBit_pbits (L : List ℕ) (i : ℕ) : (pbits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pbits]
  | cons a t ih =>
    show (2 ^ a ||| pbits t).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
def tt (x r p : ℕ) : ℕ := (x / r / p + 1) / 2
theorem seg_iff {x r p D j : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (1 ≤ tt x r p ∧ (tt x r p - 1) / D = j) ↔
      (x / r / (2 * ((j + 1) * D) + 1) < p ∧ p ≤ x / r / (2 * (j * D) + 1)) := by
  unfold tt
  have e1 := lt_seg (x := x / r) (c := (j + 1) * D + 1) hp (by omega)
  have e2 := le_seg (x := x / r) (c := j * D + 1) hp (by omega)
  rw [show 2 * ((j + 1) * D + 1) - 1 = 2 * ((j + 1) * D) + 1 by ring_nf; omega] at e1
  rw [show 2 * (j * D + 1) - 1 = 2 * (j * D) + 1 by ring_nf; omega] at e2
  rw [← e1, ← e2]
  set t := (x / r / p + 1) / 2
  constructor
  · rintro ⟨h1, h2⟩
    have a := Nat.div_mul_le_self (t - 1) D
    have b := Nat.lt_mul_div_succ (t - 1) hD
    rw [h2] at a b
    have m1 : D * (j + 1) = j * D + D := by ring
    have m2 : (j + 1) * D = j * D + D := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have m2 : (j + 1) * D = j * D + D := by ring
    refine ⟨by omega, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega
def Sset (Re y : ℕ) : Finset ℕ := (Icc Re y).filter Nat.Prime
def Pset (r y : ℕ) : Finset ℕ := (Ioc r y).filter Nat.Prime
def segOf (D x r p : ℕ) : ℕ := (tt x r p - 1) / D
def QI (x y Re ke D M j : ℕ) (v : ℕ × ℕ) : Prop :=
  Fc ke (j * D) ≡ v.1 [MOD M] ∧
  ∑ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) ≡ v.2 [MOD M]
theorem QI_zero (x y Re ke D M : ℕ) : QI x y Re ke D M 0 (0, 0) := by
  constructor
  · simp [Fc]; rfl
  · simp; rfl
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
noncomputable def innerL (x y D dd PB j r : ℕ) : List ℕ :=
  ivalA PB (max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1)) (min (y + 1) (x / r / (2 * (j * D) + 1) + 1))
theorem innerL_spec {x y D dd PB j r : ℕ} (hdd : y + 1 ≤ 2 ^ dd) :
    (innerL x y D dd PB j r).Nodup ∧ ∀ p, p ∈ innerL x y D dd PB j r ↔
      max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1) ≤ p ∧
      p < min (y + 1) (x / r / (2 * (j * D) + 1) + 1) ∧ PB.testBit p = true := by
  unfold innerL
  exact ivalA_spec
noncomputable def stepI (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + atField T g (2 ^ d - 1)) % M,
   (v.2 + lsum (fun r => lsum (fun p => v.1 + atField T g (tt x r p - j * 2 ^ d - 1))
      (innerL x y (2 ^ d) dd PB j r)) (ival PB ra (rb + 1) dd)) % M)
theorem stepI_spec {x y Re ke d g M dd ra rb j : ℕ} {PLe PLy : List ℕ} {v v' : ℕ × ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hPLe : H2Masks.PrimeList (ke - 1) PLe) (hke : 3 ≤ ke)
    (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hRe : Re ≤ ra) (hrb : rb ≤ y) (hy2 : y * y ≤ x)
    (hlo : ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / (2 * ((j + 1) * 2 ^ d) + 1))
    (hhi : ∀ r ∈ Sset Re y, rb < r → x / r / (2 * (j * 2 ^ d) + 1) ≤ r)
    (hQ : QI x y Re ke (2 ^ d) M j v) (h : stepI x y d g M dd ra rb PLe PLy v j = v') :
    QI x y Re ke (2 ^ d) M (j + 1) v' := by
  subst h
  obtain ⟨hb, ha⟩ := hQ
  set D := 2 ^ d with hD
  have hD0 : 0 < D := by positivity
  set T := packed (j * D) d g PLe with hT
  set PB := pbits PLy with hPB
  have hPBb : ∀ i, PB.testBit i = true ↔ i.Prime ∧ i ≤ y := by
    intro i; rw [hPB, testBit_pbits, hPLy.mem]
  have hcp : ∀ r p, 0 < r → 0 < p → 1 ≤ tt x r p → (tt x r p - 1) / D = j →
      Fc ke (tt x r p) ≡ v.1 + atField T g (tt x r p - j * D - 1) [MOD M] := by
    intro r p _ _ h1 h2
    have a := Nat.div_mul_le_self (tt x r p - 1) D
    have b := Nat.lt_mul_div_succ (tt x r p - 1) hD0
    rw [h2] at a b
    have hm : D * (j + 1) = j * D + D := by ring
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe
      (j := tt x r p - j * D - 1) (by omega)
    rw [show j * D + (tt x r p - j * D - 1 + 1) = tt x r p by omega] at hc
    rw [hc]
    exact Nat.ModEq.add_right _ hb
  constructor
  · -- base
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe (j := D - 1) (by omega)
    rw [show j * D + (D - 1 + 1) = (j + 1) * D by rw [Nat.sub_add_cancel hD0]; ring] at hc
    show Fc ke ((j + 1) * D) ≡ (v.1 + atField T g (D - 1)) % M [MOD M]
    rw [hc]
    exact (Nat.ModEq.add_right _ hb).trans (Nat.mod_modEq _ _).symm
  · -- partial sums
    show _ ≡ (v.2 + _) % M [MOD M]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    have hsplit : ∀ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j + 1), Fc ke (tt x r p) =
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) +
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) := by
      intro r _
      rw [← sum_union]
      · congr 1; ext p; simp only [mem_filter, mem_union]
        by_cases hp : p ∈ Pset r y <;> simp [hp]; omega
      · rw [disjoint_filter]; intro p _ h1 h2; omega
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.ModEq.add ha ?_
    have hrs : (Sset Re y).filter (fun r => ra ≤ r ∧ r ≤ rb) = (ival PB ra (rb + 1) dd).toFinset := by
      ext r
      rw [mem_filter, List.mem_toFinset, (ival_spec (by omega)).2, hPBb]
      simp only [Sset, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3, h2⟩
      · rintro ⟨h4, h5, h3, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4, by omega⟩
    have hout : ∀ r ∈ Sset Re y, ¬ (ra ≤ r ∧ r ≤ rb) →
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) = 0 := by
      intro r hr hn
      apply sum_eq_zero
      intro p hp
      exfalso
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩ := hp
      have hr0 : 0 < r := by simp only [Sset, mem_filter] at hr; exact hr.2.pos
      have htt : 1 ≤ tt x r p := by
        unfold tt
        have : 1 ≤ x / r / p := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
        omega
      obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
      rcases not_and_or.mp hn with h | h
      · have := hlo r hr (by omega); omega
      · have := hhi r hr (by omega); omega
    rw [← sum_filter_add_sum_filter_not (Sset Re y) (fun r => ra ≤ r ∧ r ≤ rb)]
    rw [sum_eq_zero (fun r hr => hout r (mem_filter.mp hr).1 (mem_filter.mp hr).2), add_zero, hrs,
      List.sum_toFinset _ (ival_spec (by omega)).1, ← lsum_eq]
    rw [lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := ((ival_spec (by omega)).2 r).mp hr
    rw [hPBb] at hr3
    have hr0 : 0 < r := hr3.1.pos
    have hset : (Pset r y).filter (fun p => segOf D x r p = j) = (innerL x y D dd PB j r).toFinset := by
      ext p
      rw [mem_filter, List.mem_toFinset, (innerL_spec hdd).2, hPBb]
      simp only [Pset, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩
        have htt : 1 ≤ tt x r p := by
          unfold tt
          have : 1 ≤ x / r / p := by
            rw [Nat.div_div_eq_div_mul]
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
          omega
        obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
        exact ⟨max_le (by omega) (by omega), lt_min (by omega) (by omega), hpp, hpy⟩
      · rintro ⟨h1, h2, hpp, hpy⟩
        have a1 := le_of_max_le_left h1; have a2 := le_of_max_le_right h1
        have b1 := lt_of_lt_of_le h2 (min_le_left _ _); have b2 := lt_of_lt_of_le h2 (min_le_right _ _)
        have := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mpr ⟨by omega, by omega⟩
        exact ⟨⟨⟨by omega, hpy⟩, hpp⟩, this.2⟩
    rw [hset, List.sum_toFinset _ (innerL_spec hdd).1, ← lsum_eq, lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := ((innerL_spec hdd).2 p).mp hp
    rw [hPBb] at hp3
    have htt : 1 ≤ tt x r p := by
      unfold tt
      have : 1 ≤ x / r / p := by
        rw [Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hp3.1.pos)).mpr (by nlinarith [hr2, hp3.2])
      omega
    have hseg := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hp3.1.pos hD0).mpr
      ⟨by have := le_of_max_le_right hp1; omega, by have := lt_of_lt_of_le hp2 (min_le_right _ _); omega⟩
    exact hcp r p hr0 hp3.1.pos htt hseg.2
theorem hhi_of {x y Re rb c : ℕ} (h : x / (rb + 1) / c ≤ rb + 1) :
    ∀ r ∈ Sset Re y, rb < r → x / r / c ≤ r := by
  intro r _ hr
  have : x / r / c ≤ x / (rb + 1) / c := Nat.div_le_div_right (Nat.div_le_div_left (by omega) (by omega))
  omega
theorem hlo_of {x y Re ra c : ℕ} (h : ra ≤ Re ∨ (2 ≤ ra ∧ y ≤ x / (ra - 1) / c)) :
    ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / c := by
  intro r hr hra
  simp only [Sset, mem_filter, mem_Icc] at hr
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have : x / (ra - 1) / c ≤ x / r / c :=
      Nat.div_le_div_right (Nat.div_le_div_left (by omega) hr.2.pos)
    omega
theorem QI_final {x y Re ke D M NS : ℕ} {v : ℕ × ℕ} (hQ : QI x y Re ke D M NS v)
    (hall : ∀ r ∈ Sset Re y, ∀ p ∈ Pset r y, segOf D x r p < NS) :
    ∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, Fc ke (tt x r p) ≡ v.2 [MOD M] := by
  have := hQ.2
  rwa [sum_congr rfl (fun r hr => by rw [filter_true_of_mem (hall r hr)])] at this
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
def cutCount (B a b g W : ℕ) :=
  classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W g
theorem cutCount_ok {B a b g W M : ℕ} (hb : b-a ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) : cutCount B a b g W ≡ (bits B a b).card [MOD M] := by
  have hh := classSum_count (s := (B >>> a) % 2^(b-a)) (W := W) hg hm
  apply hh.trans
  apply congrArg (fun n => n % M)
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def piece (T B w a b A S g W V : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (chunk T g W S))
    (lsum (fun n => chunk T g W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece_ok {T B w a b A S g W V k M : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece T B w a b A S g W V [MOD M] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk T g W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD M] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk_clip ht hS hg hm _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk T g W S := by
    trans ∑ _n ∈ bits B a u, chunk T g W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk T g W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk T g W _ = _
    rw [hz]
    change classSum (T % 1) g W g = 0
    rw [Nat.mod_one]
    have hz0 (n : ℕ) : classSum 0 g W n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change classSum 0 g W n + ((0 &&& _) >>> n) = 0
        simp [ih]
    exact hz0 g
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk T g W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk T g W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk T g W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  exact (cutCount_ok (B := B) (a := a) (b := u) (by omega) hg hm).symm.mul_right _
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
noncomputable def increment (x y r A S g W V T P N R : ℕ) : ℤ :=
  (piece T (P &&& R) (x/r) (y/r+1) (y+1) A S g W V : ℤ) -
   piece T (N &&& R) (x/r) (y/r+1) (y+1) A S g W V
theorem level_step {x y r A S g W V T M P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    level x y r (A+S) P N R ≡ level x y r A P N R +
      increment x y r A S g W V T P N R [ZMOD M] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hg hm
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment, signTotal] <;> ring
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def sweep (x y A S g W V P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment x y p A S g W V T P N R' else 0
    val + sweep x y A S g W V P N ps (clr A T p (depthOf S p) S) R'
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
theorem sweep_step {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_step (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hg hm
    simp only [total, List.map_cons, List.sum_cons, sweep] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (M:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
end H2MiddleSweep
end

section
open H2TargetOrd
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
def sortedB22301 : incFrom (primes 22301) 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted22301 : (primes 22301).Pairwise (· < ·) := (incFrom_spec _ _ sortedB22301).2
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end

section
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
noncomputable def value (x y Re s A S g W V : ℕ) :=
  sweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem step {x y Re s A S g W V M : ℕ}
    (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    state x y Re s (A+S) ≡ state x y Re s A + value x y Re s A S g W V [ZMOD M] :=
  sweep_step (primes_ok hy0 hy1) hRe hy hS hg hm _ le_rfl
    (covers (primes_ok hy0 hy1) hsort hRe) (initial A S)
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
noncomputable def fastSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment x y p A S g W V t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep x y A S g W V P N ps T (prior y a PL) ≡
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_step (P := P) (N := N) (x := x) hPL hb hy hS hg hm (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
end H2MiddlePrune
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace H2MiddleRun
noncomputable def blockValue (x y Re s g V A S W : ℕ) : ℤ :=
  fastSweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run (x y Re s g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue x y Re s g V a S W) (ih (Nat.add a S))) n A
theorem chain {x y Re s g V S W M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run x y Re s g V S W n A [ZMOD M] := by
  induction n generalizing A with
  | zero => simp [run, Int.ModEq]
  | succ n ih =>
    have h := step (x := x) (A := A) (s := s) hy0 hy1 hsort hRe hy hS hg hm
    have hPL := primes_ok hy0 hy1
    have hf : blockValue x y Re s g V A S W ≡ value x y Re s A S g W V [ZMOD M] :=
      fast_ok hPL hRe hy hS hg hm _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' := h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue x y Re s g V A S W + run x y Re s g V S W n (A+S)) [ZMOD M]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H2MiddleRun
end

section
namespace H2FastLog
def lgStep : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun D ih m => Bool.rec (Nat.add (Nat.pow 2 D) (ih (Nat.shiftRight m (Nat.pow 2 D))))
    (ih m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0))
theorem beq_f {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases hb : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem log2_shift {m k : ℕ} (h : m / 2 ^ k ≠ 0) :
    Nat.log2 m = k + Nat.log2 (m / 2 ^ k) := by
  have hm : m ≠ 0 := by
    intro h0; apply h; simp [h0]
  have h1 := Nat.log2_self_le h
  have h2 := @Nat.lt_log2_self (m / 2 ^ k)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt hm]
    have : m < (m / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ k) (by positivity)
      nlinarith [Nat.div_add_mod m (2 ^ k), Nat.mod_lt m (show 0 < 2 ^ k by positivity)]
    calc m < (m / 2 ^ k + 1) * 2 ^ k := this
      _ ≤ 2 ^ (Nat.log2 (m / 2 ^ k) + 1) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k + Nat.log2 (m / 2 ^ k) + 1) := by rw [← pow_add]; ring_nf
  · rw [Nat.le_log2 hm]
    calc 2 ^ (k + Nat.log2 (m / 2 ^ k)) = 2 ^ Nat.log2 (m / 2 ^ k) * 2 ^ k := by
          rw [pow_add, mul_comm]
      _ ≤ m / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
      _ ≤ m := Nat.div_mul_le_self m _
theorem lgStep_eq : ∀ (D m : ℕ), m < 2 ^ 2 ^ D → lgStep D m = Nat.log2 m := by
  intro D
  induction D with
  | zero =>
    intro m hm
    have : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases this with rfl | rfl <;> rfl
  | succ D ih =>
    intro m hm
    show Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.pow 2 D) (lgStep D (Nat.shiftRight m (Nat.pow 2 D))))
      (lgStep D m) (Nat.beq (Nat.shiftRight m (Nat.pow 2 D)) 0) = _
    have hs : Nat.shiftRight m (Nat.pow 2 D) = m / 2 ^ 2 ^ D := by
      show m >>> 2 ^ D = _
      exact Nat.shiftRight_eq_div_pow m _
    rw [hs]
    by_cases h0 : m / 2 ^ 2 ^ D = 0
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = true := by rw [h0]; rfl
      rw [hb]
      apply ih
      rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
      · exact h
      · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
    · have hb : Nat.beq (m / 2 ^ 2 ^ D) 0 = false := beq_f h0
      rw [hb]
      show 2 ^ D + lgStep D (m / 2 ^ 2 ^ D) = _
      rw [ih, log2_shift h0]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert hm using 2
      rw [pow_succ]; ring
theorem lgStep_shift {m : ℕ} (D : ℕ) (h0 : Nat.shiftRight m (2 ^ D) = 0) :
    lgStep D m = Nat.log2 m := by
  apply lgStep_eq
  change m >>> 2 ^ D = 0 at h0
  rw [Nat.shiftRight_eq_div_pow] at h0
  rcases Nat.lt_or_ge m (2 ^ 2 ^ D) with h | h
  · exact h
  · exact absurd h0 (Nat.ne_of_gt (Nat.div_pos h (by positivity)))
def flogBig (m : ℕ) : ℕ :=
  Bool.rec (Nat.log2 m) (lgStep 16 m) (Nat.beq (Nat.shiftRight m 65536) 0)
theorem flogBig_eq (m : ℕ) : flogBig m = Nat.log2 m := by
  unfold flogBig
  by_cases h0 : Nat.shiftRight m 65536 = 0
  · rw [show Nat.beq (Nat.shiftRight m 65536) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 16 h0
  · rw [beq_f h0]
def flog (m : ℕ) : ℕ :=
  Bool.rec (flogBig m) (lgStep 6 m) (Nat.beq (Nat.shiftRight m 64) 0)
theorem flog_eq (m : ℕ) : flog m = Nat.log2 m := by
  unfold flog
  by_cases h0 : Nat.shiftRight m 64 = 0
  · rw [show Nat.beq (Nat.shiftRight m 64) 0 = true by rw [h0]; rfl]
    exact lgStep_shift 6 h0
  · rw [beq_f h0]; exact flogBig_eq m
theorem flog_fun : flog = Nat.log2 := funext flog_eq
end H2FastLog
end

section
open Finset H2PrefixProduct H2Pop
namespace H2Grouped
def digit (T g W r j : ℕ) : ℕ :=
  if j < 2^W ∧ T.testBit (g*j+r) then 1 else 0
theorem partField {T g W r j : ℕ} (hg : 0 < g) :
    classPart T g W r / (2^g)^j % 2^g = digit T g W r j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,testBit_classPart hg]
  by_cases hb : b < g
  · simp only [hb,decide_true,Bool.true_and]
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero,Nat.mul_mod_right, and_true,
        Nat.mul_lt_mul_left hg]
      unfold digit
      split <;> simp_all <;> grind
    · have hmod : (g*j+b)%g = b := by simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
      have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) h0)
      simp only [hmod,h0,and_false,decide_false,Bool.and_false]
      unfold digit
      split <;> simp [hone]
  · have hn : b ≠ 0 := by omega
    have hone : (1:ℕ).testBit b = false := Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hn)
    simp only [hb,decide_false,Bool.false_and]
    unfold digit
    split <;> simp [hone]
def counts (T g W : ℕ) (n j : ℕ) := ∑ r ∈ range n, digit T g W r j
theorem counts_le (T g W n j : ℕ) : counts T g W n j ≤ n := by
  calc
    _ ≤ ∑ _r ∈ range n, 1 := sum_le_sum (fun r _ => by unfold digit; split <;> decide)
    _ = _ := by simp
theorem groups_mod {T g W : ℕ} (hg : 0 < g) (N n : ℕ) :
    classSum T g W n ≡ pack (2^g) (counts T g W n) N [MOD (2^g)^N] := by
  induction n with
  | zero => simp [classSum, pack, counts, Nat.ModEq]
  | succ n ih =>
    have hp : classPart T g W n ≡ pack (2^g) (digit T g W n) N [MOD (2^g)^N] := by
      have h := pack_digits (2^g) (classPart T g W n) N
      simp_rw [partField hg] at h
      exact h ▸ (Nat.mod_modEq _ _).symm
    refine (ih.add hp).trans ?_
    unfold pack counts
    simp only [sum_range_succ, add_mul, sum_add_distrib]
    rfl
theorem pack_lt {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (h : ∀ j, f j < B) (n : ℕ) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,pow_succ]
    have h1 := Nat.mul_le_mul_right (B^n) (show f n + 1 ≤ B from h n)
    nlinarith
theorem aligned {T g W : ℕ} (hg : 0 < g) (k : ℕ) :
    classSum T g W g % 2^(g*k) = classSum (T % 2^(g*k)) g W g := by
  have hval (v : ℕ) (j : ℕ) : counts v g W g j < 2^g :=
    (counts_le ..).trans_lt (Nat.lt_two_pow_self)
  have h := groups_mod (T := T) (W := W) hg k g
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval T) _), ← pow_mul] at h
  rw [h]
  set U := T % 2^(g*k) with hU
  have hz {r j : ℕ} (hj : k ≤ j) : digit U g W r j = 0 := by
    have hle := Nat.mul_le_mul_left g hj
    simp [digit,hU,Nat.testBit_mod_two_pow,show ¬g*j+r < g*k by omega]
  have same {r j : ℕ} (hr : r < g) (hj : j < k) : digit U g W r j = digit T g W r j := by
    have hle := Nat.mul_le_mul_left g (show j+1 ≤ k from hj)
    rw [Nat.mul_succ] at hle
    simp [digit,hU,Nat.testBit_mod_two_pow,show g*j+r < g*k by omega]
  have hp : pack (2^g) (counts T g W g) k = pack (2^g) (counts U g W g) k := by
    apply sum_congr rfl
    intro j hj
    congr 1
    apply sum_congr rfl
    intro r hr
    exact (same (mem_range.mp hr) (mem_range.mp hj)).symm
  rw [hp]
  set L := max k (classSum U g W g+1) with hL
  have hh := groups_mod (T := U) (W := W) hg L g
  have hb : classSum U g W g < (2^g)^L := by
    have h2 : 2 ≤ 2^g := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0)
    exact (show classSum U g W g < L by omega).trans
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left h2 L))
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (pack_lt (by positivity) _ (hval U) _)] at hh
  rw [hh,show L = k+(L-k) by omega]
  unfold pack
  rw [sum_range_add]
  simp [counts,hz]
def tiny (z : ℕ) := Nat.mod (Nat.shiftRight 5266721624626081916652898579601397356032429460333936579656 (Nat.mul 3 z)) 8
theorem tiny_ok : ∀ z < 64, tiny z = cntBits z 6 := by decide +kernel
def grouped (D T t g : ℕ) :=
  let o := Nat.mul g (Nat.div t g)
  Nat.add (Nat.mod D (Nat.pow 2 o))
    (tiny (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.mod t g))))
theorem grouped_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (ht : t ≤ g*2^W) :
    grouped (classSum T g W g) T t g ≡ classSum (T % 2^t) g W g [MOD M] := by
  let o := g*(t/g)
  let r := t%g
  have he : o+r=t := Nat.div_add_mod t g
  have hr : r < g := Nat.mod_lt t hg
  have hol : o ≤ t := by omega
  have hh := H2Query.cnt_split (T := T) (C := r) (N1 := g*2^W) (N2 := g*2^W)
    (N3 := 6) hol (by omega) ht (by omega) (by omega)
  rw [show t-o=r by omega,Nat.mod_mod] at hh
  have hsmall : (T >>> o)%2^r < 64 := (Nat.mod_lt _ (by positivity)).trans_le
    (show 2^r ≤ 2^6 from Nat.pow_le_pow_right (by decide) (by omega))
  change (classSum T g W g % 2^(g*(t/g)) + tiny ((T >>> o)%2^r)) ≡ _ [MOD M]
  rw [aligned hg, tiny_ok _ hsmall]
  have h := classSum_count (s := T%2^t) (W := W) hg hm
  rw [hh] at h
  exact ((classSum_count (s := T%2^o) (W := W) hg hm).add_right _).trans h.symm
end H2Grouped
end

section
open Finset H2Glue H2EasyI
namespace H2SparseSum
noncomputable def sumTop (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (Nat.log2 m))) (ih (Nat.mod m (Nat.pow 2 (Nat.log2 m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTop_spec (f : ℕ → ℕ) (a n m : ℕ) (hm : m < 2^n) :
    sumTop f a n m = ∑ j ∈ (range n).filter (m.testBit ·), f (a+j) := by
  induction n generalizing m with
  | zero => simp [sumTop]
  | succ n ih =>
    by_cases h0 : m=0
    · simp [h0,sumTop]
    · let h := Nat.log2 m
      have h1 : 2^h ≤ m := Nat.log2_self_le h0
      have h2 : m < 2^(h+1) := Nat.lt_log2_self
      have h3 : h ≤ n := by
        by_contra! hn
        exact hm.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans h1)
      have hh : m.testBit h = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
      let v := m % 2^h
      have hv : v < 2^h := Nat.mod_lt _ (by positivity)
      have he : (range (n+1)).filter (m.testBit ·) = insert h ((range n).filter (v.testBit ·)) := by
        ext j
        simp only [mem_filter,mem_insert,mem_range,v,Nat.testBit_mod_two_pow,
          Bool.and_eq_true,decide_eq_true_eq]
        by_cases hj : j = h
        · simp [hj, hh, Nat.lt_succ_of_le h3]
        · by_cases hlt : j < h
          · simp [hj,hlt,show j<n by omega,show j<n+1 by omega]
          · have z : m.testBit j = false := Nat.testBit_lt_two_pow
                (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hj,hlt,z]
      rw [he,sum_insert (by simp [v,Nat.testBit_mod_two_pow])]
      change Bool.rec (motive := fun _ => ℕ) _ _ (Nat.beq m 0) = _
      have hne : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
      rw [hne]
      exact congrArg (fun c => f (a+h)+c) (ih v (hv.trans_le (Nat.pow_le_pow_right (by decide) h3)))
noncomputable def interval (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTop f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem interval_ok (B a b : ℕ) (f : ℕ → ℕ) :
    interval B a b f = lsum f (ivalA B a b) := by
  change sumTop f a (b-a) ((B >>> a) % 2^(b-a)) = _
  rw [sumTop_spec _ _ _ _ (Nat.mod_lt _ (by positivity))]
  have he := sum_ival (B := B) (a := a) (b := b) (le_of_lt Nat.lt_log2_self)
    (s := H2MiddleRange.bits B a b) (fun n => by simp [H2MiddleRange.bits,and_assoc]) f
  change _ = lsum f (ival B a b ((b-a).log2+1))
  rw [← he]
  apply sum_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hj.2.2⟩
  · intro i hi j hj h; omega
  · intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
    refine ⟨n-a,?_,by omega⟩
    simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_shiftRight,Nat.add_sub_of_le hna]
    exact ⟨by omega,by omega,hbit⟩
  · intro _ _; rfl
end H2SparseSum
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI H2MiddleSweep
namespace H2GroupedMiddle
def sumClasses (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) g
theorem sumClasses_eq (T g W : ℕ) : sumClasses T g W = classSum T g W g := by
  have h (n : ℕ) : Nat.rec 0 (fun r a => Nat.add a (classPart T g W r)) n = classSum T g W n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun a => Nat.add a (classPart T g W n)) ih
  exact h g
noncomputable def evalPiece (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (grouped D T S g))
    (H2SparseSum.interval B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPiece_ok {T B w a b A S g W V M : ℕ}
    (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ha : 0 < a) :
    evalPiece T (sumClasses T g W) B w a b A S g V ≡ piece T B w a b A S g W V [MOD M] := by
  unfold evalPiece piece
  simp only [sumClasses_eq, H2SparseSum.interval_ok]
  apply Nat.ModEq.add
  · exact (grouped_ok hg h6 hm hS).mul_left _
  · apply H2P2.lsum_modEq
    intro n hn
    obtain ⟨hlo,hhi,_⟩ := ivalA_spec.2 n |>.mp hn
    have hnb : n < b := by
      unfold cut at hlo hhi
      omega
    have han : a ≤ n := (le_max_left ..).trans hlo
    have he := (before (w := w) (t := A+S) han hnb (by omega)).not.mp (not_lt.mpr hlo)
    exact grouped_ok hg h6 hm (by omega : target w n - A ≤ g*2^W)
noncomputable def evalSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextR mask y p
        let ds := sumClasses t g W
        let get := fun sg => evalPiece t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clr A t p (depthOf S p) S) mask')) ps T R
theorem evalSweep_ok {x y A S g W V P N M : ℕ} (hg : 0 < g) (h6 : g ≤ 6)
    (hm : 2^g ≡ 1 [MOD M]) (hS : S ≤ g*2^W) (ps : List ℕ) (T R : ℕ) :
    evalSweep x y A S g W V P N ps T R ≡ fastSweep x y A S g W V P N ps T R [ZMOD M] := by
  induction ps generalizing T R with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalSweep,fastSweep]
    split
    · rfl
    · apply Int.ModEq.add
      · split
        · apply Int.ModEq.sub <;> exact Int.natCast_modEq_iff.mpr (evalPiece_ok hg h6 hm hS (Nat.zero_lt_succ _))
        · rfl
      · exact ih _ _
noncomputable def runG (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweep x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
end H2GroupedMiddle
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI
open H2MiddleSweep H2Masks H2GroupedMiddle H2FastLog
namespace H2FastMid
def periodicF (step : ℕ) (d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun k b => Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.pow 2 k)))) d
theorem periodicF_fun : periodicF = periodic := by
  funext step d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show periodicF step (d+1) = Nat.lor (periodicF step d)
      (Nat.shiftLeft (periodicF step d) (Nat.mul step (Nat.pow 2 d))) from rfl, ih, periodic]
def cpatF (p depth len : ℕ) : ℕ := Nat.xor (periodicF p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem cpatF_fun : cpatF = cpat := by
  funext p depth len; simp only [cpatF, periodicF_fun]; rfl
def depthF (S p : ℕ) : ℕ := Nat.add (flog (Nat.div (Nat.add S p) p)) 1
theorem depthF_fun : depthF = depthOf := by
  funext S p; simp only [depthF, flog_fun]; rfl
def depthCF (N m : ℕ) : ℕ := Nat.add (flog (Nat.div N m)) 1
theorem depthCF_fun : depthCF = depthC := by
  funext N m; simp only [depthCF, flog_fun]; rfl
def clrF (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpatF p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem clrF_fun : clrF = clr := by
  funext A s p depth S; simp only [clrF, cpatF_fun]; rfl
def nextRF (R y p : ℕ) := Nat.land R (cpatF p (depthCF (Nat.add y 1) p) (Nat.add y 1))
theorem nextRF_fun : nextRF = nextR := by
  funext R y p; simp only [nextRF, cpatF_fun, depthCF_fun]; rfl
def classPartF (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (periodicF g W) r)) r
theorem classPartF_fun : classPartF = classPart := by
  funext s g W r; simp only [classPartF, periodicF_fun]; rfl
def sumClassesF (T g W : ℕ) : ℕ := Nat.rec 0 (fun r a => Nat.add a (classPartF T g W r)) g
theorem sumClassesF_fun : sumClassesF = sumClasses := by
  funext T g W; simp only [sumClassesF, classPartF_fun]; rfl
def cutCountF (B a b g W : ℕ) :=
  sumClassesF (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W
theorem cutCountF_fun : cutCountF = cutCount := by
  funext B a b g W; simp only [cutCountF, sumClassesF_fun, cutCount]; exact sumClasses_eq ..
noncomputable def sumTopF (f : ℕ → ℕ) (a fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m =>
    Bool.rec (Nat.add (f (Nat.add a (flog m))) (ih (Nat.mod m (Nat.pow 2 (flog m)))))
      0 (Nat.beq m 0)) fuel
theorem sumTopF_fun : sumTopF = H2SparseSum.sumTop := by
  funext f a fuel; simp only [sumTopF, flog_fun]; rfl
noncomputable def intervalF (B a b : ℕ) (f : ℕ → ℕ) :=
  sumTopF f a (Nat.sub b a) (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a)))
theorem intervalF_fun : intervalF = H2SparseSum.interval := by
  funext B a b f; simp only [intervalF, sumTopF_fun]; rfl
noncomputable def evalPieceF (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountF B a u g V) (grouped D T S g))
    (intervalF B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPieceF_fun : evalPieceF = evalPiece := by
  funext T D B w a b A S g V; simp only [evalPieceF, cutCountF_fun, intervalF_fun]; rfl
noncomputable def evalSweepF (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextRF mask y p
        let ds := sumClassesF t g W
        let get := fun sg => evalPieceF t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clrF A t p (depthF S p) S) mask')) ps T R
theorem evalSweepF_fun : evalSweepF = evalSweep := by
  funext x y A S g W V P N ps T R
  simp only [evalSweepF, nextRF_fun, sumClassesF_fun, evalPieceF_fun, clrF_fun, depthF_fun]; rfl
noncomputable def runGF (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweepF x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
theorem runGF_eq (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) :
    runGF x y g V S W P N R ps n A = runG x y g V S W P N R ps n A := by
  simp only [runGF, evalSweepF_fun]; rfl
end H2FastMid
end

section
open H2Pop H2Grouped H2MiddleRange H2MiddleTotal H2MiddlePrune H2Seg H2Demo H2Glue H2EasyI
open H2MiddleSweep H2Masks H2GroupedMiddle H2FastLog H2FastMid
namespace H2FastMidE
noncomputable def ivalE (B a b : ℕ) (f : ℕ → ℕ) :=
  lsum f (ival B a b (Nat.add (flog (Nat.sub b a)) 1))
theorem ivalE_fun : ivalE = intervalF := by
  funext B a b f
  rw [intervalF_fun, H2SparseSum.interval_ok]
  simp only [ivalE, ivalA, flog_fun]
noncomputable def evalPieceE (T D B w a b A S g V : ℕ) :=
  let u := cut w a b (Nat.add A S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountF B a u g V) (grouped D T S g))
    (ivalE B u v (fun n => grouped D T (Nat.sub (Nat.div (Nat.add (Nat.div w n) 1) 2) A) g))
theorem evalPieceE_fun : evalPieceE = evalPieceF := by
  funext T D B w a b A S g V; simp only [evalPieceE, evalPieceF, ivalE_fun]
noncomputable def evalSweepE (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let mask' := nextRF mask y p
        let ds := sumClassesF t g W
        let get := fun sg => evalPieceE t ds (Nat.land sg mask') (Nat.div x p) (Nat.add (Nat.div y p) 1)
          (Nat.add y 1) A S g V
        Int.add (if 17 ≤ p then Int.sub (Int.ofNat (get P)) (Int.ofNat (get N)) else 0)
          (ih (clrF A t p (depthF S p) S) mask')) ps T R
theorem evalSweepE_fun : evalSweepE = evalSweepF := by
  funext x y A S g W V P N ps T R; simp only [evalSweepE, evalSweepF, evalPieceE_fun]
noncomputable def runGE (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (evalSweepE x y a S g W V P N ps (Nat.sub (Nat.pow 2 S) 1) R) (ih (Nat.add a S))) n A
theorem runGE_eq (x y g V S W P N R : ℕ) (ps : List ℕ) (n A : ℕ) :
    runGE x y g V S W P N R ps n A = runGF x y g V S W P N R ps n A := by
  simp only [runGE, runGF, evalSweepE_fun]
end H2FastMidE
end

section
open Finset
namespace H2Cursor
open H2Glue H2EasyI
noncomputable def dropLT (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p t ih => Bool.rec (p :: t) ih (Nat.blt p a)) l
noncomputable def sumLT (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec 0 (Nat.add (f p) ih) (Nat.blt p b)) l
theorem dropLT_eq {a : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → dropLT a l = l.filter (fun p => a ≤ p) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => List ℕ) (p :: t) (dropLT a t) (Nat.blt p a) = _
    by_cases hpa : p < a
    · rw [Nat.blt_eq.mpr hpa, List.filter_cons, if_neg (by simp; omega)]; exact ih ht
    · rw [Bool.eq_false_iff.mpr (fun h' => hpa (Nat.blt_eq.mp h')), List.filter_cons,
        if_pos (by simp; omega)]
      show p :: t = _
      congr 1
      symm; rw [List.filter_eq_self]; intro q hq; have := hp q hq; simp; omega
theorem sumLT_eq {f : ℕ → ℕ} {b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    sumLT f b l = ((l.filter (fun p => p < b)).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add (f p) (sumLT f b t)) (Nat.blt p b) = _
    by_cases hpb : p < b
    · rw [Nat.blt_eq.mpr hpb, List.filter_cons, if_pos (by simp; omega), List.map_cons, List.sum_cons]
      show f p + sumLT f b t = _
      rw [ih ht]
    · rw [Bool.eq_false_iff.mpr (fun h' => hpb (Nat.blt_eq.mp h')), List.filter_cons,
        if_neg (by simp; omega)]
      have : t.filter (fun q => q < b) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      rw [this]; rfl
noncomputable def loopC (L : List ℕ) (A B : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (levels : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun r _ ih cur a0 =>
      let cur' := Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L) (dropLT (A r) cur) (Nat.ble a0 (A r))
      Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) cur')) (ih cur' (A r))) levels
theorem loopC_eq {L : List ℕ} (hL : L.Pairwise (· < ·)) {A B : ℕ → ℕ} {F : ℕ → ℕ → ℕ} :
    ∀ (levels : List ℕ) (a0 : ℕ), loopC L A B F levels (L.filter (fun p => a0 ≤ p)) a0 =
      (levels.map (fun r => ((L.filter (fun p => max (r + 1) (A r) ≤ p ∧ p < B r)).map (F r)).sum)).sum := by
  intro levels
  induction levels with
  | nil => intro _; rfl
  | cons r t ih =>
    intro a0
    have hcur : Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)) = L.filter (fun p => A r ≤ p) := by
      cases h : Nat.ble a0 (A r)
      · exact dropLT_eq hL
      · show dropLT (A r) (L.filter (fun p => a0 ≤ p)) = _
        rw [dropLT_eq (hL.filter _), List.filter_filter]
        have := Nat.le_of_ble_eq_true h
        congr 1; funext p; simp; omega
    show Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)))))
      (loopC L A B F t (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r))) (A r)) = _
    rw [hcur, ih, List.map_cons, List.sum_cons]
    show (_ : ℕ) + _ = _ + _
    congr 1
    rw [dropLT_eq (hL.filter _), sumLT_eq ((hL.filter _).filter _), List.filter_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Nat.add_eq]
    by_cases h1 : p < B r <;> by_cases h2 : r + 1 ≤ p <;> by_cases h3 : A r ≤ p <;> simp [h1, h2, h3] <;> omega
noncomputable def stepC (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := H2PackedRank.packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + H2PackedRank.atField T g (2 ^ d - 1)) % M,
   (v.2 + loopC PLy (fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
      (fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
      (fun r p => v.1 + H2PackedRank.atField T g (tt x r p - j * 2 ^ d - 1))
      (ival PB ra (rb + 1) dd).reverse PLy 0) % M)
theorem lsum_ivalA {PLy : List ℕ} (hnd : PLy.Nodup) {a b : ℕ} (f : ℕ → ℕ) :
    lsum f (ivalA (pbits PLy) a b) = ((PLy.filter (fun p => a ≤ p ∧ p < b)).map f).sum := by
  obtain ⟨h1, h2⟩ := ivalA_spec (B := pbits PLy) (a := a) (b := b)
  rw [lsum_eq, ← List.sum_toFinset f h1, ← List.sum_toFinset f (hnd.filter _)]
  congr 1; ext p
  rw [List.mem_toFinset, List.mem_toFinset, h2, testBit_pbits, List.mem_filter]
  simp only [decide_eq_true_eq]; tauto
theorem stepC_eq {x y d g M dd ra rb : ℕ} {PLe PLy : List ℕ} (hs : PLy.Pairwise (· < ·)) (v : ℕ × ℕ) (j : ℕ) :
    stepC x y d g M dd ra rb PLe PLy v j = stepI x y d g M dd ra rb PLe PLy v j := by
  have hnd : PLy.Nodup := hs.imp (fun h => ne_of_lt h)
  unfold stepC stepI
  dsimp only
  have h0 : PLy.filter (fun p => 0 ≤ p) = PLy := by rw [List.filter_eq_self]; intro p _; simp
  have key := loopC_eq hs (A := fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
    (B := fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
    (F := fun r p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))
    (ival (pbits PLy) ra (rb + 1) dd).reverse 0
  rw [h0] at key
  rw [key, List.map_reverse, List.sum_reverse, lsum_eq]
  have hm : ∀ r, lsum (fun p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g
      (tt x r p - j * 2 ^ d - 1)) (innerL x y (2 ^ d) dd (pbits PLy) j r) =
      ((PLy.filter (fun p => max (r + 1) (x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1) ≤ p ∧
        p < min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))).map (fun p => v.1 +
        H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))).sum := by
    intro r; unfold innerL; rw [lsum_ivalA hnd]
  simp only [hm]
noncomputable def stepCK (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let D := Nat.pow 2 d
  let T := H2PackedRank.packed (Nat.mul j D) d g PLe
  let jD := Nat.mul j D
  let c1 := Nat.add (Nat.mul 2 (Nat.mul (Nat.add j 1) D)) 1
  let c0 := Nat.add (Nat.mul 2 jD) 1
  (Nat.mod (Nat.add v.1 (H2PackedRank.atField T g (Nat.sub D 1))) M,
   Nat.mod (Nat.add v.2 (loopC PLy (fun r => Nat.add (Nat.div (Nat.div x r) c1) 1)
      (fun r => min (Nat.add y 1) (Nat.add (Nat.div (Nat.div x r) c0) 1))
      (fun r p => Nat.add v.1 (H2PackedRank.atField T g
        (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div (Nat.div x r) p) 1) 2) jD) 1)))
      (ival (pbits PLy) ra (Nat.add rb 1) dd).reverse PLy 0)) M)
theorem stepCK_eq (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) :
    stepCK x y d g M dd ra rb PLe PLy v j = stepC x y d g M dd ra rb PLe PLy v j := rfl
def okI (x y Re d : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (Re ≤ e.2.1) && decide (e.2.2 ≤ y) &&
  (decide (e.2.1 ≤ Re) || (decide (2 ≤ e.2.1) &&
    decide (y ≤ x / (e.2.1 - 1) / (2 * ((e.1 + 1) * 2 ^ d) + 1)))) &&
  (decide (e.2.2 = y) || decide (x / (e.2.2 + 1) / (2 * (e.1 * 2 ^ d) + 1) ≤ e.2.2 + 1))
def allOk (x y Re d : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | j0, e :: t => decide (e.1 = j0) && okI x y Re d e && allOk x y Re d (j0 + 1) t
noncomputable def runI (x y d g M dd : ℕ) (PLe PLy : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun v => v)
    (fun e _ ih v => ih (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1)) l
theorem blockI {x y Re ke d g M dd : ℕ} {PLe PLy : List ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hs : PLy.Pairwise (· < ·)) (hPLe : H2Masks.PrimeList (ke - 1) PLe)
    (hke : 3 ≤ ke) (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hy2 : y * y ≤ x) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (j0 : ℕ) (v : ℕ × ℕ), allOk x y Re d j0 l = true →
      QI x y Re ke (2 ^ d) M j0 v → QI x y Re ke (2 ^ d) M (j0 + l.length) (runI x y d g M dd PLe PLy l v) := by
  intro l
  induction l with
  | nil => intro j0 v _ h; exact h
  | cons e t ih =>
    intro j0 v hok hQ
    simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, hk⟩, ht⟩ := hok
    simp only [okI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    have hQ' : QI x y Re ke (2 ^ d) M (j0 + 1) (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1) := by
      rw [stepCK_eq, stepC_eq hs]
      subst he
      have hhi : ∀ r ∈ Sset Re y, e.2.2 < r → x / r / (2 * (e.1 * 2 ^ d) + 1) ≤ r := by
        rcases h4 with h | h
        · intro r hr hlt; simp only [Sset, mem_filter, mem_Icc] at hr; omega
        · exact hhi_of h
      exact stepI_spec hPLy hPLe hke hdg hdd h1 h2 hy2 (hlo_of h3) hhi hQ rfl
    have := ih (j0 + 1) _ ht hQ'
    rw [List.length_cons, show j0 + (t.length + 1) = j0 + 1 + t.length by omega]
    exact this
end H2Cursor
end

section
open H2Seg H2SegT H2Demo H2Masks
namespace H2FastTable
def period (p d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul p (Nat.pow 2 k)))) d
theorem period_eq (p d : ℕ) : period p d = periodic p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (period p d ||| (period p d <<< _)) = (periodic p d ||| (periodic p d <<< _))
    rw [ih]
def pattern (p S : ℕ) := Nat.xor (period p (depthOf S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def update (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (pattern p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def fold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (update A S p m) (Nat.beq (Nat.mod p 2) 1))) l
theorem fold_eq (A S : ℕ) (l : List ℕ) (m : ℕ) :
    fold A S l m = sieveSeg A S (primePats S l) m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    unfold primePats
    rw [List.filter_cons]
    cases h : Nat.beq (Nat.mod p 2) 1 with
    | false =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      exact ih _
    | true =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      change fold A S l (update A S p m) = sieveSeg A S (primePats S l) (clr A m p (depthOf S p) S)
      rw [ih]
      unfold update pattern clr cpat
      rw [period_eq]
noncomputable def table (A S : ℕ) (l : List ℕ) := fold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem table_eq (A S : ℕ) (l : List ℕ) : table A S l = segTab A S l := fold_eq ..
end H2FastTable
end

section
open Finset
namespace H2Rank
theorem sum_rank (s : Finset ℕ) :
    2 * ∑ p ∈ s, (s.filter (· < p)).card = s.card * (s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 : ((insert a s).filter (· < a)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ p ∈ s, ((insert a s).filter (· < p)).card = (s.filter (· < p)).card := by
      intro p hp
      rw [filter_insert, if_neg (by have := hlt p hp; omega)]
    rw [sum_congr rfl h2, h1, mul_add, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h]
    · cases hc : s.card with
      | zero => omega
      | succ m => simp [Nat.succ_sub_one]; ring
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
theorem sum_pi_sub_one (y K : ℕ) :
    2 * ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      2 * ((Ico (y + 1) K).filter Nat.Prime).card * Nat.primeCounting y +
        ((Ico (y + 1) K).filter Nat.Prime).card * (((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  set s := (Ico (y + 1) K).filter Nat.Prime with hs
  have h : ∀ p ∈ s, Nat.primeCounting (p - 1) = Nat.primeCounting y + (s.filter (· < p)).card := by
    intro p hp
    simp only [hs, mem_filter, mem_Ico] at hp
    rw [pi_sub_one hp.1.1]
    congr 1
    congr 1; ext q; simp only [hs, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h, sum_add_distrib, mul_add, ← sum_rank s, sum_const, smul_eq_mul]
  ring
end H2Rank
end

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
set_option maxRecDepth 100000 in
def size2399 : (primes 2399).length = 357 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi2399 : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2399
set_option maxRecDepth 100000 in
def size22301 : (primes 22301).length = 2498 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi22301 : Nat.primeCounting 22301 = 2498 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size22301
set_option maxRecDepth 100000 in
theorem step {a t c d : ℕ} (ha : Fc 2400 a = c) (ht : t ≤ 131072)
    (hn : a+t < 16777215) (hd : d < 16777215)
    (h : (c + classSum (segTab a 131072 (primes 2399) % 2^t) 24 13 24) % 16777215 = d) :
    Fc 2400 (a+t) = d := by
  have he := Fc_seg (A := a) (k := 2400) (W := 13) (g := 24) (M := 16777215)
    (primes_ok (y := 2399) (by decide) (by decide)) (by decide) ht
    (by decide) (by decide) (by decide)
  have hb : Fc 2400 (a+t) ≤ a+t := by
    unfold Fc
    exact (card_filter_le _ _).trans_eq (card_range _)
  unfold Nat.ModEq at he
  rw [ha, Nat.mod_eq_of_lt (lt_of_le_of_lt hb hn), h] at he
  exact he
set_option maxRecDepth 100000 in
theorem fc0 : Fc 2400 0 = 0 := by simp [Fc]
set_option maxRecDepth 100000 in
def seg131072 : (0 + classSum (segTab 0 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 22644 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc131072 : Fc 2400 131072 = 22644 :=
  step (t := 131072) fc0 (by decide) (by decide) (by decide) seg131072
set_option maxRecDepth 100000 in
def seg262144 : (22644 + classSum (segTab 131072 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 43034 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc262144 : Fc 2400 262144 = 43034 :=
  step (t := 131072) fc131072 (by decide) (by decide) (by decide) seg262144
set_option maxRecDepth 100000 in
def seg393216 : (43034 + classSum (segTab 262144 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 62590 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc393216 : Fc 2400 393216 = 62590 :=
  step (t := 131072) fc262144 (by decide) (by decide) (by decide) seg393216
set_option maxRecDepth 100000 in
def seg524288 : (62590 + classSum (segTab 393216 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 81669 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc524288 : Fc 2400 524288 = 81669 :=
  step (t := 131072) fc393216 (by decide) (by decide) (by decide) seg524288
set_option maxRecDepth 100000 in
def seg655360 : (81669 + classSum (segTab 524288 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 100430 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc655360 : Fc 2400 655360 = 100430 :=
  step (t := 131072) fc524288 (by decide) (by decide) (by decide) seg655360
set_option maxRecDepth 100000 in
def seg786432 : (100430 + classSum (segTab 655360 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 118912 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc786432 : Fc 2400 786432 = 118912 :=
  step (t := 131072) fc655360 (by decide) (by decide) (by decide) seg786432
set_option maxRecDepth 100000 in
def seg917504 : (118912 + classSum (segTab 786432 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 137168 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc917504 : Fc 2400 917504 = 137168 :=
  step (t := 131072) fc786432 (by decide) (by decide) (by decide) seg917504
set_option maxRecDepth 100000 in
def seg1048576 : (137168 + classSum (segTab 917504 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 155255 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1048576 : Fc 2400 1048576 = 155255 :=
  step (t := 131072) fc917504 (by decide) (by decide) (by decide) seg1048576
set_option maxRecDepth 100000 in
def seg1179648 : (155255 + classSum (segTab 1048576 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 173158 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1179648 : Fc 2400 1179648 = 173158 :=
  step (t := 131072) fc1048576 (by decide) (by decide) (by decide) seg1179648
set_option maxRecDepth 100000 in
def seg1310720 : (173158 + classSum (segTab 1179648 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 190952 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1310720 : Fc 2400 1310720 = 190952 :=
  step (t := 131072) fc1179648 (by decide) (by decide) (by decide) seg1310720
set_option maxRecDepth 100000 in
def seg1441792 : (190952 + classSum (segTab 1310720 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 208658 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1441792 : Fc 2400 1441792 = 208658 :=
  step (t := 131072) fc1310720 (by decide) (by decide) (by decide) seg1441792
set_option maxRecDepth 100000 in
def seg1572864 : (208658 + classSum (segTab 1441792 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 226193 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1572864 : Fc 2400 1572864 = 226193 :=
  step (t := 131072) fc1441792 (by decide) (by decide) (by decide) seg1572864
set_option maxRecDepth 100000 in
def seg1665233 : (226193 + classSum (segTab 1572864 131072 (primes 2399) % 2^92369) 24 13 24) % 16777215 = 238579 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1665233 : Fc 2400 1665233 = 238579 :=
  step (t := 92369) fc1572864 (by decide) (by decide) (by decide) seg1665233
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi3330466 : Nat.primeCounting 3330466 = 238935 :=
  pi_from_fc (z := 3330466) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc1665233 pi2399
end H2TargetRank
end

section
open H2P2 H2TargetOrd H2TargetRank H2Primes H2Masks
namespace H2Blocks
abbrev V := ℕ × ℕ
def run (f : V → ℕ → V) (s : ℕ) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (run f s v n) (Nat.add s n)
theorem run_ind {f : V → ℕ → V} {I : ℕ → V → Prop} {s n : ℕ} {v : V}
    (h : I s v) (hf : ∀ j, j < n → ∀ u, I (s+j) u → I (s+j+1) (f u (s+j))) :
    I (s+n) (run f s v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hf n (by omega) _ (ih (fun j hj => hf j (by omega)))
noncomputable def trans (x Y K M g c kt : ℕ) : V → ℕ → V :=
  p2stepW x Y K 262144 16 g M 2400 c 512 512 7 (primes (kt-1)) (primes 2399)
end H2Blocks
end

section
open H2Grouped H2GroupedMiddle H2Pop H2P2 H2Blocks H2SegT H2Glue H2Masks
namespace H2GroupedP2
def bounded (D T t g W : ℕ) :=
  if Nat.ble t (Nat.mul g (Nat.pow 2 W)) then grouped D T t g
  else classSum (Nat.mod T (Nat.pow 2 t)) g W g
theorem bounded_ok {T t g W M : ℕ} (hg : 0 < g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M]) :
    bounded (sumClasses T g W) T t g W ≡ classSum (T%2^t) g W g [MOD M] := by
  unfold bounded
  split
  · rw [sumClasses_eq]
    exact grouped_ok hg h6 hm (Nat.ble_eq.mp ‹_›)
  · rfl
noncomputable def step (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let T := H2FastTable.table A 262144 lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) A) g 16) ps)) M)
end H2GroupedP2
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo
namespace H2Wheel
def compress (t : ℕ) := Nat.sub t (Nat.div (Nat.add t 1) 3)
def val (i : ℕ) := 3*i+1+i%2
def seed (p : ℕ) :=
  Nat.lor (Nat.pow 2 (compress (Nat.div p 2))) (Nat.pow 2 (compress (Nat.div (Nat.mul 5 p) 2)))
def tile (P d base : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) base
  (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul P (Nat.pow 2 k)))) d
def pattern (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthOf C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
noncomputable def wheelTable (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
noncomputable def eval (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTable a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClasses T g 16
  let ps := p2list x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
end H2Wheel
end

section
open Finset hiding val
open H2Wheel H2Count H2Pop H2SegT H2Masks
namespace H2WheelProof
theorem val_eq (c : ℕ) : val c = 3 * c + 1 + c % 2 := rfl
theorem compress_eq (t : ℕ) : compress t = t - (t + 1) / 3 := rfl
theorem val_odd (c : ℕ) : val c % 2 = 1 := by rw [val_eq]; omega
theorem val_three (c : ℕ) : val c % 3 ≠ 0 := by rw [val_eq]; omega
theorem val_inj {a b : ℕ} (h : val a = val b) : a = b := by rw [val_eq, val_eq] at h; omega
theorem val_shift (r q p : ℕ) : val (r + 2 * p * q) = val r + 6 * p * q := by
  rw [val_eq, val_eq]
  have : (r + 2 * p * q) % 2 = r % 2 := by
    rw [show r + 2 * p * q = r + 2 * (p * q) by ring]; omega
  rw [this]; ring
theorem val_compress {i : ℕ} (h : i % 3 ≠ 1) : val (compress i) = 2 * i + 1 := by
  rw [val_eq, compress_eq]; omega
theorem compress_val (c : ℕ) : compress ((val c - 1) / 2) = c ∧ ((val c - 1) / 2) % 3 ≠ 1 ∧
    2 * ((val c - 1) / 2) + 1 = val c := by
  rw [val_eq, compress_eq]; omega
theorem compress_mono {a b : ℕ} (h : a ≤ b) : compress a ≤ compress b := by
  rw [compress_eq, compress_eq]; omega
theorem compress_lt_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress i < compress j ↔ i < j := by
  rw [compress_eq, compress_eq]; omega
theorem le_compress_iff {i j : ℕ} (hi : i % 3 ≠ 1) : compress j ≤ compress i ↔ j ≤ i := by
  rw [compress_eq, compress_eq]; omega
theorem seed_pos (p : ℕ) (hp : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    val (compress (p / 2)) = p ∧ val (compress (5 * p / 2)) = 5 * p := by
  constructor
  · rw [val_compress (by omega)]; omega
  · rw [val_compress (by omega)]; omega
theorem seeds_lt (p : ℕ) (h5 : 5 ≤ p) : compress (p / 2) < 2 * p ∧ compress (5 * p / 2) < 2 * p := by
  rw [compress_eq, compress_eq]; omega
theorem dvd_val_iff {p c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p ∣ val c ↔ (c % (2 * p) = compress (p / 2) ∨ c % (2 * p) = compress (5 * p / 2)) := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨e1, e5⟩ := seed_pos p hodd h3
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  set r := c % (2 * p)
  have hc : c = r + 2 * p * (c / (2 * p)) := (Nat.mod_add_div c (2 * p)).symm
  have hr : r < 2 * p := Nat.mod_lt _ (by omega)
  have hv : val c = val r + 6 * p * (c / (2 * p)) := by
    have := val_shift r (c / (2 * p)) p; rw [← hc] at this; exact this
  rw [hv]
  have hdvd : p ∣ val r + 6 * p * (c / (2 * p)) ↔ p ∣ val r :=
    Nat.dvd_add_left (Dvd.intro (6 * (c / (2 * p))) (by ring))
  rw [hdvd]
  constructor
  · rintro ⟨m, hm⟩
    have hvr : val r < 6 * p + 2 := by rw [val_eq]; omega
    have hm6 : m < 7 := by nlinarith
    have hmo : m % 2 = 1 := by
      have := val_odd r; rw [hm] at this
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk; exfalso; rw [show p * (k + k) = 2 * (p * k) by ring] at this; omega
      · omega
    have hm3 : m % 3 ≠ 0 := by
      intro h0
      have := val_three r; rw [hm] at this
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [show p * (3 * k) = 3 * (p * k) by ring] at this; omega
    have : m = 1 ∨ m = 5 := by omega
    rcases this with rfl | rfl
    · left; apply val_inj; rw [e1, hm]; ring
    · right; apply val_inj; rw [e5, hm]; ring
  · rintro (h | h)
    · rw [h, e1]
    · rw [h, e5]; exact Dvd.intro_left 5 rfl
theorem testBit_tile {P base : ℕ} (hP : 0 < P) (hb : base < 2 ^ P) (d k : ℕ) :
    (tile P d base).testBit k = (decide (k < P * 2 ^ d) && base.testBit (k % P)) := by
  induction d generalizing k with
  | zero =>
    show base.testBit k = _
    simp only [pow_zero, Nat.mul_one]
    by_cases h : k < P
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, decide_false, Bool.false_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | succ d ih =>
    show (tile P d base ||| (tile P d base <<< (P * 2 ^ d))).testBit k = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have hdouble : P * 2 ^ (d + 1) = P * 2 ^ d + P * 2 ^ d := by rw [pow_succ]; ring
    have hdv : (P * 2 ^ d) % P = 0 := by simp
    by_cases hk : k < P * 2 ^ d
    · have : ¬ P * 2 ^ d ≤ k := by omega
      simp [hk, this, show k < P * 2 ^ (d + 1) by omega]
    · have hle : P * 2 ^ d ≤ k := by omega
      have hmod : (k - P * 2 ^ d) % P = k % P := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        rw [Nat.add_mod, hdv, Nat.add_zero, Nat.mod_mod]
      have hiff : (k - P * 2 ^ d < P * 2 ^ d) ↔ k < P * 2 ^ (d + 1) := by omega
      simp [hk, hle, hmod, hiff]
theorem testBit_seed {p j : ℕ} : (seed p).testBit j = (decide (j = compress (p / 2)) || decide (j = compress (5 * p / 2))) := by
  show (2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]
theorem seed_lt {p : ℕ} (h5 : 5 ≤ p) : seed p < 2 ^ (2 * p) := by
  obtain ⟨l1, l5⟩ := seeds_lt p h5
  show 2 ^ compress (p / 2) ||| 2 ^ compress (5 * p / 2) < _
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) l1) (Nat.pow_lt_pow_right (by norm_num) l5)
theorem testBit_pattern {p C k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hk : k < C + 2 * p) :
    (pattern p C).testBit k = decide (¬ p ∣ val k) := by
  have hP : 0 < 2 * p := by omega
  have hdep : C + 2 * p ≤ 2 * p * 2 ^ H2Demo.depthOf C (2 * p) :=
    (Nat.lt_mul_div_succ (C + 2 * p) hP).le.trans
      (Nat.mul_le_mul_left _ (@Nat.lt_log2_self ((C + 2 * p) / (2 * p))))
  show (tile (2 * p) (H2Demo.depthOf C (2 * p)) (seed p) ^^^ (2 ^ (C + 2 * p) - 1)).testBit k = _
  rw [Nat.testBit_xor, testBit_tile hP (seed_lt h5), Nat.testBit_two_pow_sub_one, testBit_seed]
  simp only [dvd_val_iff hp h5]
  simp only [show k < 2 * p * 2 ^ H2Demo.depthOf C (2 * p) by omega, hk, decide_true, Bool.true_and]
  cases h1 : decide (k % (2 * p) = compress (p / 2)) <;> cases h2 : decide (k % (2 * p) = compress (5 * p / 2)) <;>
    simp_all
noncomputable def wfold (a C : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p))) l
theorem wheelTable_eq (a C len : ℕ) (l : List ℕ) :
    wheelTable a C len l = wfold a C l (Nat.sub (Nat.pow 2 len) 1) := rfl
theorem testBit_wfold {a C j : ℕ} (hj : j < C) : ∀ (l : List ℕ) (T : ℕ), (∀ p ∈ l, p.Prime) →
    ((wfold a C l T).testBit j = true ↔ (T.testBit j = true ∧ ∀ p ∈ l, 5 ≤ p → ¬ p ∣ val (a + j))) := by
  intro l
  induction l with
  | nil => intro T _; simp [wfold]
  | cons p t ih =>
    intro T hl
    have hp := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    show (wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p))).testBit j = true ↔ _
    by_cases h5 : 5 ≤ p
    · rw [Nat.ble_eq.mpr h5, ih _ ht]
      have hb : (Nat.land T (Nat.shiftRight (pattern p C) (Nat.mod a (Nat.mul 2 p)))).testBit j =
          (T.testBit j && decide (¬ p ∣ val (a + j))) := by
        show (T &&& (pattern p C >>> (a % (2 * p)))).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_shiftRight,
          testBit_pattern hp h5 (by have := Nat.mod_lt a (show 0 < 2 * p by omega); omega)]
        congr 2
        apply propext
        rw [dvd_val_iff hp h5, dvd_val_iff hp h5]
        rw [show (a % (2 * p) + j) % (2 * p) = (a + j) % (2 * p) by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]]
      rw [hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun _ => h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2 h5⟩, h3⟩
    · rw [Bool.eq_false_iff.mpr (fun h => h5 (Nat.ble_eq.mp h)), ih _ ht]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => absurd h h5, h3⟩
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
theorem surv_iff_wheel {kt n : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    Surv kt n ↔ ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ n := by
  constructor
  · intro h p hp _ hd
    obtain ⟨hpr, hpk⟩ := (hPL.mem p).mp hp
    exact h p (by omega) hpr.two_le hd
  · intro h m hm hm2 hd
    have hq := Nat.minFac_prime (show m ≠ 1 by omega)
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hd
    have hq2 : m.minFac ≠ 2 := by intro he; rw [he] at hqn; omega
    have hq3 : m.minFac ≠ 3 := by intro he; rw [he] at hqn; omega
    have hq5 : 5 ≤ m.minFac := by
      have := hq.two_le
      rcases (show m.minFac = 4 ∨ 5 ≤ m.minFac by omega) with h4 | h4
      · exact absurd (h4 ▸ hq) (by decide)
      · exact h4
    exact h _ ((hPL.mem _).mpr ⟨hq, by omega⟩) hq5 hqn
theorem wfold_le (a C : ℕ) : ∀ (l : List ℕ) (T : ℕ), wfold a C l T ≤ T := by
  intro l; induction l with
  | nil => intro T; exact le_rfl
  | cons p t ih =>
    intro T
    show wfold a C t (Bool.rec (motive := fun _ => ℕ) T _ (Nat.ble 5 p)) ≤ T
    cases Nat.ble 5 p
    · exact ih T
    · exact le_trans (ih _) Nat.and_le_left
theorem wheel_count {A t len C kt N : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hlen : compress (A + t) - compress A ≤ len) (hC : len ≤ C) :
    cntBits (wheelTable (compress A) C len lt % 2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card ∨
    N < compress (A + t) - compress A := by
  by_cases hN : N < compress (A + t) - compress A
  · exact Or.inr hN
  left
  set a := compress A
  set t' := compress (A + t) - a
  have hprime : ∀ p ∈ lt, p.Prime := fun p hp => ((hPL.mem p).mp hp).1
  have hbit : ∀ j, j < t' → ((wheelTable a C len lt).testBit j = true ↔
      ∀ p ∈ lt, 5 ≤ p → ¬ p ∣ val (a + j)) := by
    intro j hj
    rw [wheelTable_eq, testBit_wfold (by omega) lt _ hprime]
    show (2 ^ len - 1).testBit j = true ∧ _ ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq, show j < len by omega, true_and]
  symm
  unfold cntBits
  apply card_bij (fun i _ => compress i - a)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, hs⟩ := hi
    have hi3 : i % 3 ≠ 1 := by
      intro h; exact hs 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have hca : a ≤ compress i := compress_mono h1
    have hlt : compress i < compress (A + t) := (compress_lt_iff hi3).mpr h2
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, (hbit _ (by omega)).mpr ?_⟩
    rw [show a + (compress i - a) = compress i by omega, val_compress hi3]
    exact (surv_iff_wheel hPL hk (by omega) (by omega)).mp hs
  · intro i1 h1 i2 h2 h
    simp only [mem_filter, mem_Ico] at h1 h2
    have e1 : i1 % 3 ≠ 1 := by
      intro h; exact h1.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have e2 : i2 % 3 ≠ 1 := by
      intro h; exact h2.2 3 (by omega) (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    have m1 := compress_mono h1.1.1; have m2 := compress_mono h2.1.1
    have : compress i1 = compress i2 := by omega
    have v := congrArg val this
    rw [val_compress e1, val_compress e2] at v
    omega
  · intro j hj
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨_, hjt, hb⟩ := hj
    obtain ⟨hc, hi3, hv⟩ := compress_val (a + j)
    set i := (val (a + j) - 1) / 2
    refine ⟨i, ?_, by rw [hc]; omega⟩
    simp only [mem_filter, mem_Ico]
    have hlo : A ≤ i := (le_compress_iff hi3).mp (by rw [hc]; omega)
    have hhi : i < A + t := (compress_lt_iff hi3).mp (by rw [hc]; omega)
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [hv]
    exact (surv_iff_wheel hPL hk (val_odd _) (val_three _)).mpr ((hbit j hjt).mp hb)
theorem wheelTable_lt (a C len : ℕ) (l : List ℕ) : wheelTable a C len l < 2 ^ len := by
  rw [wheelTable_eq]
  have := wfold_le a C l (Nat.sub (Nat.pow 2 len) 1)
  have h : Nat.sub (Nat.pow 2 len) 1 < 2 ^ len := by
    show 2 ^ len - 1 < 2 ^ len; have : 0 < 2 ^ len := by positivity
    omega
  omega
theorem cnt_mod_big {s n m N : ℕ} (hs : s < 2 ^ n) (hm : n ≤ m) : cntBits (s % 2 ^ m) N = cntBits s N := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hm))]
theorem prefix_same {A kt N S C : ℕ} {lt : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hN : S ≤ N) (hlen : compress (A + S) - compress A ≤ C) (hNl : compress (A + S) - compress A ≤ N) (tg : ℕ) :
    cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress tg - compress A)) N =
      cntBits (segTab A S lt % 2 ^ (tg - A)) N := by
  have hseg (t : ℕ) (ht : t ≤ S) : cntBits (segTab A S lt % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card :=
    seg_count (by omega) ht primePats_valid (primePats_complete hPL (by omega)) N (by omega)
  have hwh (t : ℕ) (ht : t ≤ S) :
      cntBits (wheelTable (compress A) C (compress (A + S) - compress A) lt %
        2 ^ (compress (A + t) - compress A)) N =
      ((Ico A (A + t)).filter (fun i => Surv kt (2 * i + 1))).card := by
    have hl : compress (A + t) - compress A ≤ compress (A + S) - compress A := by
      have := compress_mono (show A + t ≤ A + S by omega); omega
    rcases wheel_count (N := N) hPL hk hl hlen with h | h
    · exact h
    · exfalso; have := compress_mono (show A + t ≤ A + S by omega); omega
  by_cases h1 : tg ≤ A
  · have : compress tg - compress A = 0 := by have := compress_mono h1; omega
    rw [this, show tg - A = 0 by omega]
    simp [cntBits, Nat.mod_one]
  · by_cases h2 : tg ≤ A + S
    · have := hwh (tg - A) (by omega)
      rw [show A + (tg - A) = tg by omega] at this
      rw [this, hseg _ (by omega), show A + (tg - A) = tg by omega]
    · have hw := hwh S le_rfl
      have hs := hseg S le_rfl
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) (by have := compress_mono (show A + S ≤ tg by omega); omega)]
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) (by omega)]
      rw [cnt_mod_big (wheelTable_lt _ _ _ _) le_rfl] at hw
      rw [cnt_mod_big (H2P2.segTab_lt _ _ _) le_rfl] at hs
      rw [hw, hs]
theorem eval_eq {x Y K M g c kt : ℕ} {lt lp : List ℕ} (hPL : PrimeList (kt - 1) lt) (hk : 5 ≤ kt)
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2 ^ g ≡ 1 [MOD M]) (v : H2Blocks.V) (s : ℕ) :
    eval x Y K M g c lt lp v s = H2P2.p2step x Y K 262144 16 g M 2400 c lt lp v s := by
  have hN : 262144 ≤ g * 2 ^ 16 := by norm_num; omega
  set A := s * 262144
  have hcs : ∀ T, classSum T g 16 g ≡ cntBits T (g * 2 ^ 16) [MOD M] := fun T =>
    classSum_count (by omega) hm
  have key : ∀ tg, classSum (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt %
      2 ^ (compress tg - compress A)) g 16 g ≡ classSum (segTab A 262144 lt % 2 ^ (tg - A)) g 16 g [MOD M] := by
    intro tg
    refine (hcs _).trans ?_
    rw [prefix_same hPL hk hN (by rw [compress_eq, compress_eq]; omega) (by rw [compress_eq, compress_eq]; omega) tg]
    exact (hcs _).symm
  have hfull : H2GroupedMiddle.sumClasses (wheelTable (compress A) 174764 (compress (A + 262144) - compress A) lt) g 16 ≡
      classSum (segTab A 262144 lt) g 16 g [MOD M] := by
    rw [H2GroupedMiddle.sumClasses_eq]
    have := key (A + 262144)
    rw [Nat.mod_eq_of_lt (wheelTable_lt _ _ _ _), show A + 262144 - A = 262144 by omega,
      Nat.mod_eq_of_lt (H2P2.segTab_lt _ _ _)] at this
    exact this
  unfold eval H2P2.p2step
  apply Prod.ext
  · exact Nat.ModEq.add_left _ hfull
  · show (_ + _ + _) % M = (_ + _ + _) % M
    have h1 := hfull
    refine Nat.ModEq.add (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.ModEq.add_right _ ?_))) ?_
    · exact Nat.ModEq.refl _
    · apply H2P2.lsum_modEq
      intro p _
      refine (H2GroupedP2.bounded_ok (by omega) h6 hm).trans ?_
      exact key _
end H2WheelProof
end

section
open H2Blocks H2GroupedMiddle H2GroupedP2 H2P2 H2Glue H2Pop H2Demo H2Wheel H2FastMid H2FastLog
open H2Primes H2Enum H2Masks
namespace H2WheelF
def patternF (p C : ℕ) :=
  let P := Nat.mul 2 p
  Nat.xor (tile P (depthF C P) (seed p)) (Nat.sub (Nat.pow 2 (Nat.add C P)) 1)
theorem patternF_fun : patternF = pattern := by
  funext p C; simp only [patternF, depthF_fun]; rfl
noncomputable def wheelTableF (a C len : ℕ) (l : List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih T =>
    ih (Bool.rec T (Nat.land T (Nat.shiftRight (patternF p C) (Nat.mod a (Nat.mul 2 p)))) (Nat.ble 5 p)))
    l (Nat.sub (Nat.pow 2 len) 1)
theorem wheelTableF_fun : wheelTableF = wheelTable := by
  funext a C len l; simp only [wheelTableF, patternF_fun]; rfl
def tpat (p S : ℕ) := Nat.xor (periodicF p (depthF S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def tupdate (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (tpat p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def tfold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (tupdate A S p m) (Nat.beq (Nat.mod p 2) 1))) l
noncomputable def ttable (A S : ℕ) (l : List ℕ) := tfold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem period_fun : H2FastTable.period = H2Seg.periodic := by
  funext p d; exact H2FastTable.period_eq p d
theorem ttable_fun : ttable = H2FastTable.table := by
  funext A S l
  simp only [ttable, tfold, tupdate, tpat, periodicF_fun, depthF_fun, H2FastTable.table,
    H2FastTable.fold, H2FastTable.update, H2FastTable.pattern, period_fun]
noncomputable def primesSegF (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (ttable (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSegF_fun : primesSegF = primesSeg := by
  funext S k a b d PL
  simp only [primesSegF, ttable_fun, H2FastTable.table_eq]; rfl
noncomputable def p2listF (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (flog len) 1
  primesSegF (Nat.pow 2 dp) kp a b dp PLp
theorem p2listF_fun : p2listF = p2list := by
  funext x Y K S kp s PLp z; simp only [p2listF, flog_fun, primesSegF_fun]; rfl
noncomputable def evalF (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTableF a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClassesF T g 16
  let ps := p2listF x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) ps)) M)
theorem evalF_fun : evalF = eval := by
  funext x Y K M g c lt lp v s
  simp only [evalF, eval, wheelTableF_fun, sumClassesF_fun, p2listF_fun]
theorem run_okFL {x Y K M g c kt s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList 2399 lp)
    (hk : 5 ≤ kt) (hY : 2400 ≤ Y) (hK : K ≤ 2400^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hg : 4 ≤ g) (h6 : g ≤ 6) (hm : 2^g ≡ 1 [MOD M])
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (evalF x Y K M g c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [evalF_fun] at hv
  rw [← hv]
  apply run_ind hu
  intro j hj w hw
  rw [H2WheelProof.eval_eq ht hk hg h6 hm]
  apply p2_step (kt := kt) ht (by omega) (by omega) (by decide) (by omega) (by omega) hm hp (by decide)
    hY hK hc hx hxK hw _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
def filt (k : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p _ ih => Bool.rec ih (p :: ih) (Nat.blt p k)) l
theorem filt_eq (k : ℕ) (l : List ℕ) : filt k l = l.filter (fun p => decide (p < k)) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    show Bool.rec (motive := fun _ => List ℕ) (filt k t) (p :: filt k t) (Nat.blt p k) = _
    rw [ih, List.filter_cons]
    by_cases h : p < k
    · simp [h, Nat.blt_eq.mpr h]
    · have : Nat.blt p k = false := by
        cases hb : Nat.blt p k
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h
      simp [h, this]
theorem filt_ok {y k : ℕ} {l : List ℕ} (hl : PrimeList y l) (hk : k - 1 ≤ y) (k1 : 1 ≤ k) :
    PrimeList (k-1) (filt k l) := by
  rw [filt_eq]
  refine ⟨hl.nodup.filter _, fun p => ?_⟩
  rw [List.mem_filter, hl.mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
end H2WheelF
end

section
open H2WheelF H2Masks H2TargetOrd
namespace H2FL
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 31110 := by decide +kernel
theorem FLok : PrimeList 31110 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq, FL_eq]; exact sorted31110.filter _
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
end

section
open Finset
namespace H2EasyI
theorem QI_conv {x y Re ke D D' M j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D) (hD' : 0 < D')
    (he : j * D = j' * D') (h : QI x y Re ke D M j v) : QI x y Re ke D' M j' v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨he ▸ h1, ?_⟩
  have hf : ∀ r p, (segOf D x r p < j ↔ segOf D' x r p < j') := by
    intro r p; unfold segOf; rw [Nat.div_lt_iff_lt_mul hD, Nat.div_lt_iff_lt_mul hD', he]
  have hs : ∀ r, (Pset r y).filter (fun p => segOf D x r p < j) =
      (Pset r y).filter (fun p => segOf D' x r p < j') := fun r => filter_congr (fun p _ => hf r p)
  simpa only [hs] using h2
end H2EasyI
end

section
namespace H2WheelF
open H2Blocks H2P2 H2TargetRank H2Wheel H2FastMid H2GroupedP2 H2Grouped H2Glue
noncomputable def evalM (x Y K M g c : ℕ) (lt lp : List ℕ) (v : V) (s : ℕ) : V :=
  let A := Nat.mul s 262144
  let a := compress A
  let T := wheelTableF a 174764 (Nat.sub (compress (Nat.add A 262144)) a) lt
  let D := sumClassesF T g 16
  let ps := p2listF x Y K 262144 2400 s lp 0
  (Nat.mod (Nat.add v.1 D) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
     (lsum (fun p => Nat.mod (bounded D T (Nat.sub (compress (Nat.div (Nat.add (Nat.div x p) 1) 2)) a) g 16) M) ps)) M)
theorem evalM_eq (x Y K M g c : ℕ) (lt lp : List ℕ) : evalM x Y K M g c lt lp = evalF x Y K M g c lt lp := by
  funext v s
  simp only [evalM, evalF]
  congr 1
  exact Nat.ModEq.add_left _ (lsum_modEq _ _ _ (fun p _ => Nat.mod_modEq _ _))
end H2WheelF
end

section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev C := QI 11092009835083 22301 1825 2400 (2^10) 0
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem adv (d g a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : QI 11092009835083 22301 1825 2400 (2^d) 0 a u)
    (hdg : d < g := by decide) (hlen : a+l.length=b := by decide)
    (hok : allOk 11092009835083 22301 1825 d a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 11092009835083 22301 d g 0 15 (filt 2400 FL) (filt 22302 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : QI 11092009835083 22301 1825 2400 (2^d) 0 b v := by
  have hh := blockI (Re := 1825) (ke := 2400) (dd := 15) (g := g)
    (okF (k := 22302) (by decide) (by decide)) (sortedF 22302) (okF (k := 2400) (by decide) (by decide))
    (by decide) hdg (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
theorem cv {D D' j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D := by decide) (hD' : 0 < D' := by decide)
    (he : j * D = j' * D' := by decide) (h : QI 11092009835083 22301 1825 2400 D 0 j v) : QI 11092009835083 22301 1825 2400 D' 0 j' v := QI_conv hD hD' he h
abbrev q10_12 : QI 11092009835083 22301 1825 2400 (2^10) 0 12 (2369,27236948) := adv 10 11 0 12 (0,0) (2369,27236948) [(0,22302,22301),(1,22302,22301),(2,22302,22301),(3,22302,22301),(4,22302,22301),(5,22302,22301),(6,22302,22301),(7,22302,22301),(8,22302,22301),(9,22302,22301),(10,22078,22301),(11,20238,22188)] q0
abbrev q10_13 : QI 11092009835083 22301 1825 2400 (2^10) 0 13 (2562,88805247) := adv 10 11 12 13 (2369,27236948) (2562,88805247) [(12,18681,21243)] q10_12
abbrev q10_14 : QI 11092009835083 22301 1825 2400 (2^10) 0 14 (2768,174721983) := adv 10 11 13 14 (2562,88805247) (2768,174721983) [(13,17347,20410)] q10_13
abbrev q10_15 : QI 11092009835083 22301 1825 2400 (2^10) 0 15 (2958,282604342) := adv 10 11 14 15 (2768,174721983) (2958,282604342) [(14,16191,19667)] q10_14
abbrev q10_16 : QI 11092009835083 22301 1825 2400 (2^10) 0 16 (3156,406872996) := adv 10 11 15 16 (2958,282604342) (3156,406872996) [(15,15179,19000)] q10_15
abbrev q10_17 : QI 11092009835083 22301 1825 2400 (2^10) 0 17 (3360,547820839) := adv 10 11 16 17 (3156,406872996) (3360,547820839) [(16,14286,18397)] q10_16
abbrev q10_18 : QI 11092009835083 22301 1825 2400 (2^10) 0 18 (3552,699024134) := adv 10 11 17 18 (3360,547820839) (3552,699024134) [(17,13492,17848)] q10_17
abbrev q10_19 : QI 11092009835083 22301 1825 2400 (2^10) 0 19 (3742,858679072) := adv 10 11 18 19 (3552,699024134) (3742,858679072) [(18,12782,17345)] q10_18
abbrev q10_20 : QI 11092009835083 22301 1825 2400 (2^10) 0 20 (3932,1027041995) := adv 10 11 19 20 (3742,858679072) (3932,1027041995) [(19,12143,16882)] q10_19
abbrev q10_21 : QI 11092009835083 22301 1825 2400 (2^10) 0 21 (4139,1203072477) := adv 10 11 20 21 (3932,1027041995) (4139,1203072477) [(20,11565,16455)] q10_20
abbrev q10_22 : QI 11092009835083 22301 1825 2400 (2^10) 0 22 (4322,1382416654) := adv 10 11 21 22 (4139,1203072477) (4322,1382416654) [(21,11039,16058)] q10_21
abbrev q10_23 : QI 11092009835083 22301 1825 2400 (2^10) 0 23 (4502,1564869939) := adv 10 11 22 23 (4322,1382416654) (4502,1564869939) [(22,10559,15689)] q10_22
abbrev q10_24 : QI 11092009835083 22301 1825 2400 (2^10) 0 24 (4695,1749427319) := adv 10 11 23 24 (4502,1564869939) (4695,1749427319) [(23,10119,15344)] q10_23
abbrev q10_25 : QI 11092009835083 22301 1825 2400 (2^10) 0 25 (4883,1937076852) := adv 10 11 24 25 (4695,1749427319) (4883,1937076852) [(24,9715,15021)] q10_24
abbrev q10_26 : QI 11092009835083 22301 1825 2400 (2^10) 0 26 (5076,2127150328) := adv 10 11 25 26 (4883,1937076852) (5076,2127150328) [(25,9341,14718)] q10_25
abbrev q10_27 : QI 11092009835083 22301 1825 2400 (2^10) 0 27 (5260,2319851091) := adv 10 11 26 27 (5076,2127150328) (5260,2319851091) [(26,8995,14432)] q10_26
abbrev q10_28 : QI 11092009835083 22301 1825 2400 (2^10) 0 28 (5458,2513679763) := adv 10 11 27 28 (5260,2319851091) (5458,2513679763) [(27,8674,14162)] q10_27
abbrev q10_29 : QI 11092009835083 22301 1825 2400 (2^10) 0 29 (5647,2710212805) := adv 10 11 28 29 (5458,2513679763) (5647,2710212805) [(28,8375,13907)] q10_28
abbrev q10_30 : QI 11092009835083 22301 1825 2400 (2^10) 0 30 (5823,2906258456) := adv 10 11 29 30 (5647,2710212805) (5823,2906258456) [(29,8096,13665)] q10_29
abbrev q10_31 : QI 11092009835083 22301 1825 2400 (2^10) 0 31 (6007,3101495271) := adv 10 11 30 31 (5823,2906258456) (6007,3101495271) [(30,7835,13435)] q10_30
abbrev q10_32 : QI 11092009835083 22301 1825 2400 (2^10) 0 32 (6186,3296453776) := adv 10 11 31 32 (6007,3101495271) (6186,3296453776) [(31,7590,13217)] q10_31
abbrev q10_33 : QI 11092009835083 22301 1825 2400 (2^10) 0 33 (6378,3492690050) := adv 10 11 32 33 (6186,3296453776) (6378,3492690050) [(32,7360,13009)] q10_32
abbrev q10_34 : QI 11092009835083 22301 1825 2400 (2^10) 0 34 (6550,3687399536) := adv 10 11 33 34 (6378,3492690050) (6550,3687399536) [(33,7143,12810)] q10_33
abbrev q10_35 : QI 11092009835083 22301 1825 2400 (2^10) 0 35 (6739,3881113047) := adv 10 11 34 35 (6550,3687399536) (6739,3881113047) [(34,6939,12620)] q10_34
abbrev q10_36 : QI 11092009835083 22301 1825 2400 (2^10) 0 36 (6925,4074898011) := adv 10 11 35 36 (6739,3881113047) (6925,4074898011) [(35,6747,12439)] q10_35
abbrev q10_37 : QI 11092009835083 22301 1825 2400 (2^10) 0 37 (7109,4268921906) := adv 10 11 36 37 (6925,4074898011) (7109,4268921906) [(36,6564,12265)] q10_36
abbrev q10_38 : QI 11092009835083 22301 1825 2400 (2^10) 0 38 (7293,4460668499) := adv 10 11 37 38 (7109,4268921906) (7293,4460668499) [(37,6391,12098)] q10_37
abbrev q10_39 : QI 11092009835083 22301 1825 2400 (2^10) 0 39 (7468,4651702135) := adv 10 11 38 39 (7293,4460668499) (7468,4651702135) [(38,6228,11937)] q10_38
abbrev q10_40 : QI 11092009835083 22301 1825 2400 (2^10) 0 40 (7653,4843584165) := adv 10 11 39 40 (7468,4651702135) (7653,4843584165) [(39,6072,11783)] q10_39
abbrev q10_41 : QI 11092009835083 22301 1825 2400 (2^10) 0 41 (7831,5034157491) := adv 10 11 40 41 (7653,4843584165) (7831,5034157491) [(40,5924,11635)] q10_40
abbrev q10_42 : QI 11092009835083 22301 1825 2400 (2^10) 0 42 (8007,5222679978) := adv 10 11 41 42 (7831,5034157491) (8007,5222679978) [(41,5783,11492)] q10_41
abbrev q10_43 : QI 11092009835083 22301 1825 2400 (2^10) 0 43 (8192,5411447019) := adv 10 11 42 43 (8007,5222679978) (8192,5411447019) [(42,5648,11355)] q10_42
abbrev q10_44 : QI 11092009835083 22301 1825 2400 (2^10) 0 44 (8371,5598796815) := adv 10 11 43 44 (8192,5411447019) (8371,5598796815) [(43,5520,11222)] q10_43
abbrev q10_45 : QI 11092009835083 22301 1825 2400 (2^10) 0 45 (8543,5786459610) := adv 10 11 44 45 (8371,5598796815) (8543,5786459610) [(44,5397,11094)] q10_44
abbrev q10_46 : QI 11092009835083 22301 1825 2400 (2^10) 0 46 (8731,5973220550) := adv 10 11 45 46 (8543,5786459610) (8731,5973220550) [(45,5280,10970)] q10_45
abbrev q10_47 : QI 11092009835083 22301 1825 2400 (2^10) 0 47 (8915,6157922856) := adv 10 11 46 47 (8731,5973220550) (8915,6157922856) [(46,5168,10850)] q10_46
abbrev q10_48 : QI 11092009835083 22301 1825 2400 (2^10) 0 48 (9083,6341552604) := adv 10 11 47 48 (8915,6157922856) (9083,6341552604) [(47,5060,10734)] q10_47
abbrev q10_49 : QI 11092009835083 22301 1825 2400 (2^10) 0 49 (9262,6523894713) := adv 10 11 48 49 (9083,6341552604) (9262,6523894713) [(48,4957,10621)] q10_48
abbrev q10_50 : QI 11092009835083 22301 1825 2400 (2^10) 0 50 (9449,6705923774) := adv 10 11 49 50 (9262,6523894713) (9449,6705923774) [(49,4858,10512)] q10_49
abbrev q10_51 : QI 11092009835083 22301 1825 2400 (2^10) 0 51 (9615,6885903013) := adv 10 11 50 51 (9449,6705923774) (9615,6885903013) [(50,4762,10407)] q10_50
abbrev q10_52 : QI 11092009835083 22301 1825 2400 (2^10) 0 52 (9795,7065083582) := adv 10 11 51 52 (9615,6885903013) (9795,7065083582) [(51,4671,10304)] q10_51
abbrev q10_53 : QI 11092009835083 22301 1825 2400 (2^10) 0 53 (9968,7243342392) := adv 10 11 52 53 (9795,7065083582) (9968,7243342392) [(52,4583,10205)] q10_52
abbrev q10_54 : QI 11092009835083 22301 1825 2400 (2^10) 0 54 (10143,7419340594) := adv 10 11 53 54 (9968,7243342392) (10143,7419340594) [(53,4498,10108)] q10_53
abbrev q10_55 : QI 11092009835083 22301 1825 2400 (2^10) 0 55 (10318,7595999454) := adv 10 11 54 55 (10143,7419340594) (10318,7595999454) [(54,4416,10014)] q10_54
abbrev q10_56 : QI 11092009835083 22301 1825 2400 (2^10) 0 56 (10490,7769997074) := adv 10 11 55 56 (10318,7595999454) (10490,7769997074) [(55,4337,9922)] q10_55
abbrev q10_57 : QI 11092009835083 22301 1825 2400 (2^10) 0 57 (10665,7942755804) := adv 10 11 56 57 (10490,7769997074) (10665,7942755804) [(56,4261,9833)] q10_56
abbrev q10_58 : QI 11092009835083 22301 1825 2400 (2^10) 0 58 (10840,8114970319) := adv 10 11 57 58 (10665,7942755804) (10840,8114970319) [(57,4188,9747)] q10_57
abbrev q10_59 : QI 11092009835083 22301 1825 2400 (2^10) 0 59 (11015,8285460048) := adv 10 11 58 59 (10840,8114970319) (11015,8285460048) [(58,4117,9662)] q10_58
abbrev q10_60 : QI 11092009835083 22301 1825 2400 (2^10) 0 60 (11198,8455660864) := adv 10 11 59 60 (11015,8285460048) (11198,8455660864) [(59,4048,9580)] q10_59
abbrev q10_62 : QI 11092009835083 22301 1825 2400 (2^10) 0 62 (11544,8792055173) := adv 10 11 60 62 (11198,8455660864) (11544,8792055173) [(60,3982,9500),(61,3918,9422)] q10_60
abbrev q10_64 : QI 11092009835083 22301 1825 2400 (2^10) 0 64 (11895,9126245332) := adv 10 11 62 64 (11544,8792055173) (11895,9126245332) [(62,3855,9345),(63,3795,9271)] q10_62
abbrev q10_66 : QI 11092009835083 22301 1825 2400 (2^10) 0 66 (12233,9455441144) := adv 10 11 64 66 (11895,9126245332) (12233,9455441144) [(64,3737,9198),(65,3680,9127)] q10_64
abbrev q10_68 : QI 11092009835083 22301 1825 2400 (2^10) 0 68 (12585,9780772018) := adv 10 11 66 68 (12233,9455441144) (12585,9780772018) [(66,3625,9058),(67,3572,8990)] q10_66
abbrev q10_70 : QI 11092009835083 22301 1825 2400 (2^10) 0 70 (12933,10103605044) := adv 10 11 68 70 (12585,9780772018) (12933,10103605044) [(68,3520,8924),(69,3470,8859)] q10_68
abbrev q10_72 : QI 11092009835083 22301 1825 2400 (2^10) 0 72 (13275,10423357115) := adv 10 11 70 72 (12933,10103605044) (13275,10423357115) [(70,3421,8795),(71,3374,8733)] q10_70
abbrev q10_74 : QI 11092009835083 22301 1825 2400 (2^10) 0 74 (13626,10738663327) := adv 10 11 72 74 (13275,10423357115) (13626,10738663327) [(72,3327,8672),(73,3282,8612)] q10_72
abbrev q10_76 : QI 11092009835083 22301 1825 2400 (2^10) 0 76 (13971,11050652888) := adv 10 11 74 76 (13626,10738663327) (13971,11050652888) [(74,3239,8554),(75,3196,8497)] q10_74
abbrev q10_78 : QI 11092009835083 22301 1825 2400 (2^10) 0 78 (14306,11359218824) := adv 10 11 76 78 (13971,11050652888) (14306,11359218824) [(76,3155,8441),(77,3114,8386)] q10_76
abbrev q10_80 : QI 11092009835083 22301 1825 2400 (2^10) 0 80 (14643,11662154394) := adv 10 11 78 80 (14306,11359218824) (14643,11662154394) [(78,3075,8332),(79,3036,8279)] q10_78
abbrev q10_83 : QI 11092009835083 22301 1825 2400 (2^10) 0 83 (15139,12107816310) := adv 10 11 80 83 (14643,11662154394) (15139,12107816310) [(80,2999,8227),(81,2962,8176),(82,2927,8126)] q10_80
abbrev q10_86 : QI 11092009835083 22301 1825 2400 (2^10) 0 86 (15647,12546197215) := adv 10 11 83 86 (15139,12107816310) (15647,12546197215) [(83,2892,8077),(84,2858,8029),(85,2824,7981)] q10_83
abbrev q10_89 : QI 11092009835083 22301 1825 2400 (2^10) 0 89 (16163,12977609992) := adv 10 11 86 89 (15647,12546197215) (16163,12977609992) [(86,2792,7935),(87,2760,7889),(88,2729,7844)] q10_86
abbrev q10_92 : QI 11092009835083 22301 1825 2400 (2^10) 0 92 (16676,13406131336) := adv 10 11 89 92 (16163,12977609992) (16676,13406131336) [(89,2699,7800),(90,2669,7756),(91,2640,7714)] q10_89
abbrev q10_95 : QI 11092009835083 22301 1825 2400 (2^10) 0 95 (17180,13828218519) := adv 10 11 92 95 (16676,13406131336) (17180,13828218519) [(92,2612,7672),(93,2584,7630),(94,2557,7590)] q10_92
abbrev q10_98 : QI 11092009835083 22301 1825 2400 (2^10) 0 98 (17682,14242188111) := adv 10 11 95 98 (17180,13828218519) (17682,14242188111) [(95,2530,7550),(96,2504,7510),(97,2479,7471)] q10_95
abbrev q10_102 : QI 11092009835083 22301 1825 2400 (2^10) 0 102 (18354,14781186646) := adv 10 11 98 102 (17682,14242188111) (18354,14781186646) [(98,2454,7433),(99,2429,7395),(100,2405,7358),(101,2381,7322)] q10_98
abbrev q10_106 : QI 11092009835083 22301 1825 2400 (2^10) 0 106 (19014,15312316330) := adv 10 11 102 106 (18354,14781186646) (19014,15312316330) [(102,2358,7286),(103,2336,7250),(104,2313,7215),(105,2292,7181)] q10_102
abbrev q10_110 : QI 11092009835083 22301 1825 2400 (2^10) 0 110 (19687,15834715650) := adv 10 11 106 110 (19014,15312316330) (19687,15834715650) [(106,2270,7147),(107,2249,7114),(108,2229,7081),(109,2208,7048)] q10_106
abbrev q10_114 : QI 11092009835083 22301 1825 2400 (2^10) 0 114 (20353,16345532090) := adv 10 11 110 114 (19687,15834715650) (20353,16345532090) [(110,2188,7016),(111,2169,6984),(112,2150,6953),(113,2131,6922)] q10_110
abbrev q10_118 : QI 11092009835083 22301 1825 2400 (2^10) 0 118 (21003,16847019814) := adv 10 11 114 118 (20353,16345532090) (21003,16847019814) [(114,2112,6892),(115,2094,6862),(116,2076,6832),(117,2059,6803)] q10_114
abbrev q10_123 : QI 11092009835083 22301 1825 2400 (2^10) 0 123 (21840,17460378188) := adv 10 11 118 123 (21003,16847019814) (21840,17460378188) [(118,2041,6774),(119,2024,6745),(120,2008,6717),(121,1991,6689),(122,1975,6662)] q10_118
abbrev q10_128 : QI 11092009835083 22301 1825 2400 (2^10) 0 128 (22644,18062007442) := adv 10 11 123 128 (21840,17460378188) (22644,18062007442) [(123,1959,6635),(124,1943,6608),(125,1928,6581),(126,1913,6555),(127,1898,6529)] q10_123
theorem c12_32 : QI 11092009835083 22301 1825 2400 (2^12) 0 32 (22644,18062007442) := cv (h := q10_128)
abbrev q12_33 : QI 11092009835083 22301 1825 2400 (2^12) 0 33 (23316,18534403828) := adv 12 13 32 33 (22644,18062007442) (23316,18534403828) [(32,1840,6504)] c12_32
abbrev q12_34 : QI 11092009835083 22301 1825 2400 (2^12) 0 34 (23962,18992199361) := adv 12 13 33 34 (23316,18534403828) (23962,18992199361) [(33,1825,6404)] q12_33
abbrev q12_35 : QI 11092009835083 22301 1825 2400 (2^12) 0 35 (24617,19432531357) := adv 12 13 34 35 (23962,18992199361) (24617,19432531357) [(34,1825,6310)] q12_34
abbrev q12_36 : QI 11092009835083 22301 1825 2400 (2^12) 0 36 (25251,19854054790) := adv 12 13 35 36 (24617,19432531357) (25251,19854054790) [(35,1825,6219)] q12_35
abbrev q12_37 : QI 11092009835083 22301 1825 2400 (2^12) 0 37 (25892,20261737667) := adv 12 13 36 37 (25251,19854054790) (25892,20261737667) [(36,1825,6132)] q12_36
abbrev q12_39 : QI 11092009835083 22301 1825 2400 (2^12) 0 39 (27210,21031378284) := adv 12 13 37 39 (25892,20261737667) (27210,21031378284) [(37,1825,6048),(38,1825,5968)] q12_37
abbrev q12_41 : QI 11092009835083 22301 1825 2400 (2^12) 0 41 (28509,21751961343) := adv 12 13 39 41 (27210,21031378284) (28509,21751961343) [(39,1825,5891),(40,1825,5817)] q12_39
abbrev q12_43 : QI 11092009835083 22301 1825 2400 (2^12) 0 43 (29796,22422557031) := adv 12 13 41 43 (28509,21751961343) (29796,22422557031) [(41,1825,5746),(42,1825,5677)] q12_41
abbrev q12_45 : QI 11092009835083 22301 1825 2400 (2^12) 0 45 (31075,23050903150) := adv 12 13 43 45 (29796,22422557031) (31075,23050903150) [(43,1825,5610),(44,1825,5546)] q12_43
abbrev q12_48 : QI 11092009835083 22301 1825 2400 (2^12) 0 48 (32979,23922324119) := adv 12 13 45 48 (31075,23050903150) (32979,23922324119) [(45,1825,5484),(46,1825,5424),(47,1825,5366)] q12_45
abbrev q12_51 : QI 11092009835083 22301 1825 2400 (2^12) 0 51 (34857,24717742516) := adv 12 13 48 51 (32979,23922324119) (34857,24717742516) [(48,1825,5310),(49,1825,5256),(50,1825,5203)] q12_48
abbrev q12_55 : QI 11092009835083 22301 1825 2400 (2^12) 0 55 (37401,25678732546) := adv 12 13 51 55 (34857,24717742516) (37401,25678732546) [(51,1825,5152),(52,1825,5102),(53,1825,5053),(54,1825,5006)] q12_51
abbrev q12_60 : QI 11092009835083 22301 1825 2400 (2^12) 0 60 (40527,26744522340) := adv 12 13 55 60 (37401,25678732546) (40527,26744522340) [(55,1825,4961),(56,1825,4916),(57,1825,4873),(58,1825,4831),(59,1825,4790)] q12_55
abbrev q12_66 : QI 11092009835083 22301 1825 2400 (2^12) 0 66 (44266,27858979718) := adv 12 13 60 66 (40527,26744522340) (44266,27858979718) [(60,1825,4749),(61,1825,4710),(62,1825,4672),(63,1825,4635),(64,1825,4599),(65,1825,4563)] q12_60
abbrev q12_68 : QI 11092009835083 22301 1825 2400 (2^12) 0 68 (45502,28199101246) := adv 12 13 66 68 (44266,27858979718) (45502,28199101246) [(66,1825,4528),(67,1825,4494)] q12_66
theorem c13_34 : QI 11092009835083 22301 1825 2400 (2^13) 0 34 (45502,28199101246) := cv (h := q12_68)
abbrev q13_38 : QI 11092009835083 22301 1825 2400 (2^13) 0 38 (50449,29418506773) := adv 13 14 34 38 (45502,28199101246) (50449,29418506773) [(34,1825,4461),(35,1825,4397),(36,1825,4336),(37,1825,4277)] c13_34
abbrev q13_44 : QI 11092009835083 22301 1825 2400 (2^13) 0 44 (57740,30906783583) := adv 13 14 38 44 (50449,29418506773) (57740,30906783583) [(38,1825,4220),(39,1825,4165),(40,1825,4113),(41,1825,4063),(42,1825,4014),(43,1825,3967)] q13_38
abbrev q13_52 : QI 11092009835083 22301 1825 2400 (2^13) 0 52 (67407,32446634880) := adv 13 14 44 52 (57740,30906783583) (67407,32446634880) [(44,1825,3922),(45,1825,3878),(46,1825,3835),(47,1825,3794),(48,1825,3755),(49,1825,3716),(50,1825,3679),(51,1825,3642)] q13_44
abbrev q13_60 : QI 11092009835083 22301 1825 2400 (2^13) 0 60 (76923,33632200668) := adv 13 14 52 60 (67407,32446634880) (76923,33632200668) [(52,1825,3607),(53,1825,3573),(54,1825,3540),(55,1825,3507),(56,1825,3476),(57,1825,3445),(58,1825,3415),(59,1825,3386)] q13_52
abbrev q13_68 : QI 11092009835083 22301 1825 2400 (2^13) 0 68 (86400,34563774865) := adv 13 14 60 68 (76923,33632200668) (86400,34563774865) [(60,1825,3358),(61,1825,3330),(62,1825,3303),(63,1825,3277),(64,1825,3251),(65,1825,3226),(66,1825,3202),(67,1825,3178)] q13_60
abbrev q13_76 : QI 11092009835083 22301 1825 2400 (2^13) 0 76 (95757,35309880617) := adv 13 14 68 76 (86400,34563774865) (95757,35309880617) [(68,1825,3154),(69,1825,3131),(70,1825,3109),(71,1825,3087),(72,1825,3065),(73,1825,3044),(74,1825,3024),(75,1825,3003)] q13_68
abbrev q13_82 : QI 11092009835083 22301 1825 2400 (2^13) 0 82 (102753,35775003958) := adv 13 14 76 82 (95757,35309880617) (102753,35775003958) [(76,1825,2984),(77,1825,2964),(78,1825,2945),(79,1825,2926),(80,1825,2908),(81,1825,2890)] q13_76
theorem c14_41 : QI 11092009835083 22301 1825 2400 (2^14) 0 41 (102753,35775003958) := cv (h := q13_82)
abbrev q14_49 : QI 11092009835083 22301 1825 2400 (2^14) 0 49 (121194,36730685470) := adv 14 15 41 49 (102753,35775003958) (121194,36730685470) [(41,1825,2872),(42,1825,2838),(43,1825,2805),(44,1825,2773),(45,1825,2742),(46,1825,2712),(47,1825,2683),(48,1825,2655)] c14_41
abbrev q14_57 : QI 11092009835083 22301 1825 2400 (2^14) 0 57 (139446,37376452195) := adv 14 15 49 57 (121194,36730685470) (139446,37376452195) [(49,1825,2627),(50,1825,2601),(51,1825,2575),(52,1825,2550),(53,1825,2526),(54,1825,2503),(55,1825,2480),(56,1825,2458)] q14_49
abbrev q14_65 : QI 11092009835083 22301 1825 2400 (2^14) 0 65 (157524,37819459622) := adv 14 15 57 65 (139446,37376452195) (157524,37819459622) [(57,1825,2436),(58,1825,2415),(59,1825,2394),(60,1825,2374),(61,1825,2355),(62,1825,2336),(63,1825,2317),(64,1825,2299)] q14_57
abbrev q14_73 : QI 11092009835083 22301 1825 2400 (2^14) 0 73 (175405,38114710041) := adv 14 15 65 73 (157524,37819459622) (175405,38114710041) [(65,1825,2281),(66,1825,2264),(67,1825,2247),(68,1825,2230),(69,1825,2214),(70,1825,2198),(71,1825,2182),(72,1825,2167)] q14_65
abbrev q14_81 : QI 11092009835083 22301 1825 2400 (2^14) 0 81 (193184,38307825331) := adv 14 15 73 81 (175405,38114710041) (193184,38307825331) [(73,1825,2152),(74,1825,2138),(75,1825,2123),(76,1825,2109),(77,1825,2096),(78,1825,2082),(79,1825,2069),(80,1825,2056)] q14_73
abbrev q14_89 : QI 11092009835083 22301 1825 2400 (2^14) 0 89 (210849,38415602875) := adv 14 15 81 89 (193184,38307825331) (210849,38415602875) [(81,1825,2043),(82,1825,2031),(83,1825,2018),(84,1825,2006),(85,1825,1995),(86,1825,1983),(87,1825,1972),(88,1825,1960)] q14_81
abbrev q14_97 : QI 11092009835083 22301 1825 2400 (2^14) 0 97 (228398,38461988143) := adv 14 15 89 97 (210849,38415602875) (228398,38461988143) [(89,1825,1949),(90,1825,1938),(91,1825,1928),(92,1825,1917),(93,1825,1907),(94,1825,1897),(95,1825,1887),(96,1825,1877)] q14_89
abbrev q14_102 : QI 11092009835083 22301 1825 2400 (2^14) 0 102 (239369,38466375021) := adv 14 15 97 102 (228398,38461988143) (239369,38466375021) [(97,1825,1867),(98,1825,1858),(99,1825,1848),(100,1825,1839),(101,1825,1830)] q14_97
theorem qfin : C 1632 (239369,38466375021) := cv (h := q14_102)
end H2EI1
end


section
open Finset
namespace H2EasyIFinal
open H2EasyI H2Phi H2SegT H2Lmo
theorem rank_sum (f : ℕ → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, f ((S.filter (fun q => r < q)).card) = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    have h1 : ((insert a s).filter (fun q => a < q)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ r ∈ s, ((insert a s).filter (fun q => r < q)).card = (s.filter (fun q => r < q)).card := by
      intro r hr; rw [filter_insert, if_neg (by have := hlt r hr; omega)]
    rw [sum_congr rfl (fun r hr => by rw [h2 r hr]), ih, h1]
theorem catI {x y Re ke : ℕ} (hRe2 : 2 ≤ Re) (hRey : Re ≤ y) (hsmall : y ≤ Re ^ 2) (hx3 : y ^ 3 ≤ x)
    (hx4 : x ≤ Re ^ 4) (hke : 3 ≤ ke) (hkey : ke ≤ y) (hw : x / Re / Re < ke ^ 2) :
    ∑ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
      ∑ k ∈ range (Sset Re y).card,
        (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y) := by
  have hlev : ∀ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
        ((Pset r y).card : ℤ) * (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    rw [H2PrimeLevels.inner_easy hrp.two_le h2 (le_trans hsmall (Nat.pow_le_pow_left h1 2)) hx3
      (le_trans hx4 (Nat.pow_le_pow_left h1 4))]
    have hterm : ∀ p ∈ Pset r y, (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) =
        (Fc ke (tt x r p) : ℤ) + (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
      intro p hp
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨hrp', hpy⟩, hpp⟩ := hp
      have hwd : x / (p * r) = x / r / p := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlow : ke ≤ x / (p * r) + 1 := by
        have : y ≤ x / (p * r) := (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hrp.pos)).mpr (by
          calc y * (p * r) ≤ y * (y * y) := by gcongr <;> omega
            _ = y ^ 3 := by ring
            _ ≤ x := hx3)
        omega
      have hhigh : x / (p * r) < ke ^ 2 := by
        rw [hwd]
        exact lt_of_le_of_lt (le_trans (Nat.div_le_div_right (Nat.div_le_div_left h1 (by omega)))
          (Nat.div_le_div_left (by omega : Re ≤ p) (by omega))) hw
      have he := phi_easy (by omega : 2 ≤ ke) hhigh hlow
      rw [phi_Fc hke, hwd] at he
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at he'
      unfold tt
      rw [hwd]
      linarith
    show -∑ p ∈ Pset r y, _ = _
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hlev, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  have hrank : ∀ r ∈ Sset Re y, (Pset r y).card = ((Sset Re y).filter (fun q => r < q)).card ∧
      Nat.primeCounting (r - 1) + 1 + (Pset r y).card = Nat.primeCounting y := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    constructor
    · congr 1; ext q; simp only [Pset, Sset, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨by omega, b⟩, c⟩, a⟩
      · rintro ⟨⟨⟨_, b⟩, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    · have h3 := H2Rank.pi_sub_one (y := r) (p := y + 1) (by omega)
      have h4 := H2Rank.pi_sub_one (y := r - 1) (p := r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h3 h4
      rw [show r - 1 + 1 = r by omega] at h4
      have h5' : (Ico r (r + 1)).filter Nat.Prime = {r} := by
        ext q; simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨h, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, hrp⟩
      have h5 : ((Ico r (r + 1)).filter Nat.Prime).card = 1 := by rw [h5']; simp
      have h6 : (Pset r y).card = ((Ico (r + 1) (y + 1)).filter Nat.Prime).card := by
        congr 1; ext q; simp [Pset, mem_Ioc, mem_Ico]
      omega
  have := rank_sum (fun k => (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y))
    (Sset Re y)
  rw [← this]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hc, hp⟩ := hrank r hr
  rw [← hc]
  have : (Nat.primeCounting (r - 1) : ℤ) = Nat.primeCounting y - 1 - (Pset r y).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hp; push_cast at this; linarith
  rw [this]; ring
end H2EasyIFinal
end

section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI1
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size1824 : (primes 1824).length = 281 := by decide +kernel
theorem pi1824 : Nat.primeCounting 1824 = 281 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size1824
theorem card_S : (Sset 1825 22301).card = 2217 := by
  have h1 : Sset 1825 22301 = Nat.primesLE 22301 \ Nat.primesLE 1824 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 1824 ⊆ Nat.primesLE 22301 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi22301, pi1824]
theorem catI_exact : (∑ r ∈ Sset 1825 22301, Inner r (22301 + 1) 22301 11092009835083) = (-36839395577 : ℤ) := by
  have hU := QI_final H2EI1.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 11092009835083 / r / p ≤ 11092009835083 / 1825 / 1825 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (11092009835083 / r / p + 1) / 2 ≤ 1665154 := by
      have h2 : 11092009835083 / 1825 / 1825 = 3330308 := by decide
      omega
    omega)
  have hc := catI (x := 11092009835083) (y := 22301) (Re := 1825) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi22301] at hc
  have hq := sq_sum 2217 357 2498
  have hU' := (Int.natCast_modEq_iff (n := 0)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 2217, (k : ℤ) * ((k : ℤ) + 357 + 1 - 2498)) = Q at hc hq
  generalize (∑ r ∈ Sset 1825 22301, ∑ p ∈ Pset r 22301, (Fc 2400 (tt 11092009835083 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI1
end


section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
set_option maxRecDepth 100000 in
def v1P2 : leafSum 11092009835083 22301 148 2 f2 (posMask 22301 148 (primes 22301)) = 777224482725 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N2 : leafSum 11092009835083 22301 148 2 f2 (negMask 22301 148 (primes 22301)) = 780416430091 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_2 : Inner 2 (22301+1) 22301 11092009835083 ≡ (-3191947366 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [v1P2, v1N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P3 : leafSum 11092009835083 22301 148 3 f3 (posMask 22301 148 (primes 22301)) = 305908348014 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N3 : leafSum 11092009835083 22301 148 3 f3 (negMask 22301 148 (primes 22301)) = 312130305688 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_3 : Inner 3 (22301+1) 22301 11092009835083 ≡ (-6221957674 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [v1P3, v1N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P5 : leafSum 11092009835083 22301 148 5 f5 (posMask 22301 148 (primes 22301)) = 146390138117 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N5 : leafSum 11092009835083 22301 148 5 f5 (negMask 22301 148 (primes 22301)) = 154914850101 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_5 : Inner 5 (22301+1) 22301 11092009835083 ≡ (-8524711984 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [v1P5, v1N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P7 : leafSum 11092009835083 22301 148 7 f7 (posMask 22301 148 (primes 22301)) = 83935607814 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N7 : leafSum 11092009835083 22301 148 7 f7 (negMask 22301 148 (primes 22301)) = 98178476116 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_7 : Inner 7 (22301+1) 22301 11092009835083 ≡ (-14242868302 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [v1P7, v1N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P11 : leafSum 11092009835083 22301 148 11 f11 (posMask 22301 148 (primes 22301)) = 48109583085 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N11 : leafSum 11092009835083 22301 148 11 f11 (negMask 22301 148 (primes 22301)) = 64239195508 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_11 : Inner 11 (22301+1) 22301 11092009835083 ≡ (-16129612423 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [v1P11, v1N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P13 : leafSum 11092009835083 22301 148 13 f13 (posMask 22301 148 (primes 22301)) = 33640418430 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N13 : leafSum 11092009835083 22301 148 13 f13 (negMask 22301 148 (primes 22301)) = 52345184690 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_13 : Inner 13 (22301+1) 22301 11092009835083 ≡ (-18704766260 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [v1P13, v1N13] at h
  exact h.trans (by decide)
end H2Levels
end

section
open Finset
namespace H2Phi
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end

section
open Finset
namespace H2Assemble
open H2Phi H2Lmo H2Masks H2Enum H2Primes
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
end

section
open Finset H2TargetOrd H2TargetRank H2Rank H2Assemble H2Lmo
namespace H2Target
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
theorem identity1 : (Nat.primeCounting 11092009835083 : ℤ) + remaining 11092009835083 22301 3330467 = 22341888068 := by
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  have hr := sum_pi_sub_one 22301 3330467
  rw [hn, pi22301] at hr
  have hr' : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, Nat.primeCounting (p-1)) = 28541728892 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord1, hr', hn]
  change _ + _ + (Nat.primeCounting 3330466 : ℤ) - _ - _ = _
  rw [pi3330466]
  decide
theorem finish1 (h : remaining 11092009835083 22301 3330467 % 9 = 7) :
    Nat.primeCounting 11092009835083 % 9 = 7 := by
  have := identity1
  omega
end H2Target
end

section
open Finset H2Lmo H2EasyI H2Levels
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
end H2Finish
end

section
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2 H2Blocks
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (65534,16,13,65535), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
noncomputable def walkE (T M : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun a _ ih o r acc =>
      Bool.rec
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a))
theorem walkE_spec {T M N : ℕ} (hN : N ≤ 524286) :
    ∀ (qs : List ℕ) (o r acc : ℕ), r = cntBits (T % 2 ^ o) N → o ≤ N → (∀ a ∈ qs, a ≤ N) →
      walkE T M qs o r acc ≡ acc + (qs.map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
  intro qs
  induction qs with
  | nil => intro o r acc _ _ _; simp [walkE]; rfl
  | cons a t ih =>
    intro o r acc hr ho hq
    have ha : a ≤ N := hq a (by simp)
    have ht : ∀ b ∈ t, b ≤ N := fun b hb => hq b (by simp [hb])
    have hstep : ∀ r', r' = cntBits (T % 2 ^ a) N →
        walkE T M t a r' (Nat.mod (Nat.add acc r') M) ≡
          acc + ((a :: t).map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
      intro r' hr'
      refine (ih a r' _ hr' ha ht).trans ?_
      simp only [List.map_cons, List.sum_cons]
      rw [← hr', ← add_assoc]
      exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    show Bool.rec (motive := fun _ => ℕ)
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a) ≡ _ [MOD M]
    cases hb : Nat.ble o a with
    | false =>
      apply hstep
      exact ecnt_spec (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) ha
    | true =>
      have hoa : o ≤ a := Nat.le_of_ble_eq_true hb
      apply hstep
      show r + ecnt ((T >>> o) % 2 ^ (a - o)) (a - o) = _
      rw [ecnt_spec (N := N) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) (by omega), hr]
      have e := H2Query.cnt_split (T := T) (o := o) (t := a) (C := a - o) (N1 := N) (N2 := N)
        (N3 := N) hoa (by omega) ha ho (by omega)
      rw [Nat.mod_mod] at e
      exact e.symm
theorem Fc_exact {A S t k Y : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2)) (ht : t ≤ S) :
    Fc Y (A + t) = Fc Y A + cntBits (segTab A S PL % 2 ^ t) S := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) S le_rfl
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    rcases hcase with rfl | ⟨hkY, hA, hend⟩
    · rfl
    · apply filter_congr
      intro i hi
      simp only [mem_Ico] at hi
      exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit, ← hsame, ← hc]
  rfl
theorem terms_exact {x k A S kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2)) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => 1 + Nat.primeCounting (x / p))).sum =
      lp.length * (Fc k A + Nat.primeCounting (k - 1)) +
        (lp.map (fun p => cntBits (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) S)).sum := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_exact (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) hPL hkt hcase (by omega)
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    rw [iht, ← he, hf]
    ring
noncomputable def p2stepE (x Y K S M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (ecnt T S)) M,
   walkE T M (List.reverse (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))
     0 0 (Nat.mod (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c))) M))
theorem p2_stepE {x Y K S M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hS : S ≤ 524286)
    (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepE x Y K S M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hmem : ∀ p ∈ ps, s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < s * S + S ∧ x / p < Y ^ 2 ∧
      Y ≤ x / p + 1 := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
    have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
    obtain ⟨hYp, hpK, hidx⟩ := hseg
    have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
    have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
    rw [hidx] at hd1 hd2
    have hpp : p * p ≤ x := by
      have : p ≤ K - 1 := by omega
      nlinarith [Nat.pow_le_pow_left this 2]
    have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
    refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
    have : x / p * p ≤ x := Nat.div_mul_le_self x p
    have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
    by_contra hc'; push Not at hc'
    nlinarith [Nat.mul_le_mul_right p hc']
  have hterms := terms_exact (x := x) (A := s * S) (S := S) hPLt hY hkt hcase ps hmem
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  have hTlt : T < 2 ^ S := segTab_lt _ _ _
  constructor
  · -- base
    have hf := Fc_exact (A := s * S) (S := S) (t := S) (Y := Y) hPLt hkt hcase le_rfl
    rw [Nat.mod_eq_of_lt hTlt, show s * S + S = (s + 1) * S by ring] at hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (ecnt T S)) M : ℕ) : ℤ) [ZMOD M]
    rw [ecnt_spec hTlt hS le_rfl, hf]
    show _ ≡ (((v.1 + cntBits T S) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    push_cast
    exact hb.add_right _
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    have hw := walkE_spec (T := T) (M := M) (N := S) hS
      ((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse) 0 0
      ((v.2 + lsum (fun _ => 1) ps * (v.1 + c)) % M) (by simp [cntBits, Nat.mod_one]) (by omega) (by
        intro a ha
        rw [List.mem_reverse, lmapN_eq, List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        have := hmem p hp
        show (x / p + 1) / 2 - s * S ≤ S
        omega)
    have hsum : (((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse).map
        (fun a => cntBits (T % 2 ^ a) S)).sum =
        (ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum := by
      rw [List.map_reverse, List.sum_reverse, lmapN_eq, List.map_map]; rfl
    rw [hsum] at hw
    have hw' := (Int.natCast_modEq_iff).mpr hw
    refine Int.ModEq.trans ?_ hw'.symm
    have e1 : (ps.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum =
        (((ps.map (fun p => 1 + Nat.primeCounting (x / p))).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e1, hterms, lsum_one]
    have hl := ha.add ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have hr : ((((v.2 + ps.length * (v.1 + c)) % M : ℕ) : ℤ)) ≡
        (v.2 : ℤ) + ps.length * ((v.1 : ℤ) + c) [ZMOD M] := by
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    have key := (hl.add_right ((ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum : ℕ)).trans
      (hr.add_right _).symm
    rw [Nat.cast_add (((v.2 + ps.length * (v.1 + c)) % M)), Nat.cast_add, Nat.cast_mul, ← add_assoc]
    rw [hT] at key
    push_cast at key ⊢
    exact key
theorem blockE {x Y K M c kt kp s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList (kp-1) lp)
    (hkt : 3 ≤ kt) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y) (hK : K ≤ kp^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (p2stepE x Y K 262144 M kp c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj z hz
  apply p2_stepE (kt := kt) ht hkt (by omega) (by decide) (by decide) hp hkp hkpY hK hc hx hxK hz _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
end H1P2E
end

section
open Finset H2P2 H2Blocks H2TargetRank H2Rank H2WheelF H2FL
namespace W844Large3
abbrev C := Q 11092009835083 22302 3330467 262144 0
theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _
private theorem cut : (2498:ℤ) ≡ (Nat.primeCounting 22301 : ℤ) [ZMOD 0] := by rw [pi22301] <;> rfl
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 22302 ∨ (t ≤ 22302 ∧ 22302 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 11092009835083 22302 3330467 262144 0 2400 2498 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
def state4 : C 4 (153114,0) := advance 0 4 22302 (0,0) (153114,0) state0
def state8 : C 8 (293450,12221302035) := advance 4 4 2049 (153114,0) (293450,12221302035) state4
def state12 : C 12 (429005,33678723148) := advance 8 4 2509 (293450,12221302035) (429005,33678723148) state8
def state16 : C 16 (561666,48872604937) := advance 12 4 2897 (429005,33678723148) (561666,48872604937) state12
def state20 : C 20 (692219,60703107803) := advance 16 4 3239 (561666,48872604937) (692219,60703107803) state16
def state24 : C 24 (821252,70321292633) := advance 20 4 3548 (692219,60703107803) (821252,70321292633) state20
def state28 : C 28 (948854,78530663240) := advance 24 4 3832 (821252,70321292633) (948854,78530663240) state24
def state32 : C 32 (1075374,85616721748) := advance 28 4 4097 (948854,78530663240) (1075374,85616721748) state28
def state36 : C 36 (1201072,91854018345) := advance 32 4 4345 (1075374,85616721748) (1201072,91854018345) state32
def state40 : C 40 (1325733,97465002566) := advance 36 4 4580 (1201072,91854018345) (1325733,97465002566) state36
def state44 : C 44 (1449816,102561449939) := advance 40 4 4803 (1325733,97465002566) (1449816,102561449939) state40
def state48 : C 48 (1573164,107198792838) := advance 44 4 5017 (1449816,102561449939) (1573164,107198792838) state44
def state52 : C 52 (1695919,111513008912) := advance 48 4 5222 (1573164,107198792838) (1695919,111513008912) state48
def state56 : C 56 (1818148,115444828906) := advance 52 4 5419 (1695919,111513008912) (1818148,115444828906) state52
def state60 : C 60 (1939887,119097907758) := advance 56 4 5609 (1818148,115444828906) (1939887,119097907758) state56
def state64 : C 64 (2061192,122574570916) := advance 60 4 5793 (1939887,119097907758) (2061192,122574570916) state60
def state68 : C 68 (2181758,125890608130) := advance 64 4 5971 (2061192,122574570916) (2181758,125890608130) state64
def state72 : C 72 (2302158,128950383421) := advance 68 4 6145 (2181758,125890608130) (2302158,128950383421) state68
def state76 : C 76 (2422410,131822956452) := advance 72 4 6313 (2302158,128950383421) (2422410,131822956452) state72
def state80 : C 80 (2541904,134607956866) := advance 76 4 6477 (2422410,131822956452) (2541904,134607956866) state76
def state84 : C 84 (2661158,137198062731) := advance 80 4 6637 (2541904,134607956866) (2661158,137198062731) state80
def state88 : C 88 (2780308,139746267912) := advance 84 4 6793 (2661158,137198062731) (2780308,139746267912) state84
def state92 : C 92 (2898810,142081740246) := advance 88 4 6946 (2780308,139746267912) (2898810,142081740246) state88
def state96 : C 96 (3017318,144413468149) := advance 92 4 7095 (2898810,142081740246) (3017318,144413468149) state92
def state100 : C 100 (3135415,146588984025) := advance 96 4 7241 (3017318,144413468149) (3135415,146588984025) state96
def state104 : C 104 (3253105,148752060153) := advance 100 4 7385 (3135415,146588984025) (3253105,148752060153) state100
def state108 : C 108 (3370746,150790087175) := advance 104 4 7525 (3253105,148752060153) (3370746,150790087175) state104
def state112 : C 112 (3488157,152756439498) := advance 108 4 7663 (3370746,150790087175) (3488157,152756439498) state108
def state116 : C 116 (3605294,154697792256) := advance 112 4 7799 (3488157,152756439498) (3605294,154697792256) state112
def state120 : C 120 (3722081,156560435572) := advance 116 4 7932 (3605294,154697792256) (3722081,156560435572) state116
def state124 : C 124 (3838698,158327053079) := advance 120 4 8063 (3722081,156560435572) (3838698,158327053079) state120
def state128 : C 128 (3955312,160038632348) := advance 124 4 8193 (3838698,158327053079) (3955312,160038632348) state124
def state132 : C 132 (4071546,161665315010) := advance 128 4 8320 (3955312,160038632348) (4071546,161665315010) state128
def state136 : C 136 (4187654,163268327103) := advance 132 4 8445 (4071546,161665315010) (4187654,163268327103) state132
def state140 : C 140 (4303642,164874440644) := advance 136 4 8568 (4187654,163268327103) (4303642,164874440644) state136
def state144 : C 144 (4419321,166436581353) := advance 140 4 8689 (4303642,164874440644) (4419321,166436581353) state140
def state148 : C 148 (4534779,167887527911) := advance 144 4 8809 (4419321,166436581353) (4534779,167887527911) state144
def state152 : C 152 (4649991,169367264875) := advance 148 4 8928 (4534779,167887527911) (4649991,169367264875) state148
def state156 : C 156 (4765307,170790011991) := advance 152 4 9044 (4649991,169367264875) (4765307,170790011991) state152
def state160 : C 160 (4880309,172203784670) := advance 156 4 9159 (4765307,170790011991) (4880309,172203784670) state156
def state164 : C 164 (4995067,173513088090) := advance 160 4 9273 (4880309,172203784670) (4995067,173513088090) state160
def state168 : C 168 (5109781,174842002073) := advance 164 4 9386 (4995067,173513088090) (5109781,174842002073) state164
def state172 : C 172 (5224239,176134220634) := advance 168 4 9497 (5109781,174842002073) (5224239,176134220634) state168
def state176 : C 176 (5338699,177428698801) := advance 172 4 9606 (5224239,176134220634) (5338699,177428698801) state172
def state180 : C 180 (5452882,178664774644) := advance 176 4 9715 (5338699,177428698801) (5452882,178664774644) state176
def state184 : C 184 (5567131,179877564527) := advance 180 4 9822 (5452882,178664774644) (5567131,179877564527) state180
def state188 : C 188 (5681255,181036765000) := advance 184 4 9929 (5567131,179877564527) (5681255,181036765000) state184
def state192 : C 192 (5794909,182179058908) := advance 188 4 10034 (5681255,181036765000) (5794909,182179058908) state188
def state196 : C 196 (5908853,183326713418) := advance 192 4 10138 (5794909,182179058908) (5908853,183326713418) state192
def state200 : C 200 (6022512,184395085852) := advance 196 4 10241 (5908853,183326713418) (6022512,184395085852) state196
def state204 : C 204 (6135862,185489565590) := advance 200 4 10342 (6022512,184395085852) (6135862,185489565590) state200
def state208 : C 208 (6249486,186549314883) := advance 204 4 10443 (6135862,185489565590) (6249486,186549314883) state204
def state212 : C 212 (6362740,187589963266) := advance 208 4 10543 (6249486,186549314883) (6362740,187589963266) state208
def state216 : C 216 (6475895,188617135845) := advance 212 4 10642 (6362740,187589963266) (6475895,188617135845) state212
def state220 : C 220 (6588650,189603906693) := advance 216 4 10740 (6475895,188617135845) (6588650,189603906693) state216
def state224 : C 224 (6701598,190621026273) := advance 220 4 10837 (6588650,189603906693) (6701598,190621026273) state220
def state228 : C 228 (6814252,191608014786) := advance 224 4 10934 (6701598,190621026273) (6814252,191608014786) state224
def state232 : C 232 (6926930,192604201643) := advance 228 4 11029 (6814252,191608014786) (6926930,192604201643) state228
def state236 : C 236 (7039526,193568376248) := advance 232 4 11124 (6926930,192604201643) (7039526,193568376248) state232
def state240 : C 240 (7152135,194476374522) := advance 236 4 11218 (7039526,193568376248) (7152135,194476374522) state236
def state244 : C 244 (7264511,195392119116) := advance 240 4 11311 (7152135,194476374522) (7264511,195392119116) state240
def state248 : C 248 (7376917,196278208053) := advance 244 4 11403 (7264511,195392119116) (7376917,196278208053) state244
def state252 : C 252 (7489085,197155575199) := advance 248 4 11495 (7376917,196278208053) (7489085,197155575199) state248
def state256 : C 256 (7601056,197970635801) := advance 252 4 11586 (7489085,197155575199) (7601056,197970635801) state252
def state260 : C 260 (7712988,198866599901) := advance 256 4 11676 (7601056,197970635801) (7712988,198866599901) state256
def state264 : C 264 (7824919,199783703338) := advance 260 4 11765 (7712988,198866599901) (7824919,199783703338) state260
def state268 : C 268 (7936766,200579804668) := advance 264 4 11854 (7824919,199783703338) (7936766,200579804668) state264
def state272 : C 272 (8048536,201363096066) := advance 268 4 11942 (7936766,200579804668) (8048536,201363096066) state268
def state276 : C 276 (8160437,202221990784) := advance 272 4 12030 (8048536,201363096066) (8160437,202221990784) state272
def state280 : C 280 (8271931,203002779001) := advance 276 4 12117 (8160437,202221990784) (8271931,203002779001) state276
def state284 : C 284 (8383439,203810763437) := advance 280 4 12203 (8271931,203002779001) (8383439,203810763437) state280
def state288 : C 288 (8494624,204595780687) := advance 284 4 12289 (8383439,203810763437) (8494624,204595780687) state284
def state292 : C 292 (8605880,205348580878) := advance 288 4 12374 (8494624,204595780687) (8605880,205348580878) state288
def state296 : C 296 (8717127,206093686121) := advance 292 4 12458 (8605880,205348580878) (8717127,206093686121) state292
def state300 : C 300 (8828352,206909427339) := advance 296 4 12542 (8717127,206093686121) (8828352,206909427339) state296
def state304 : C 304 (8939303,207637767750) := advance 300 4 12625 (8828352,206909427339) (8939303,207637767750) state300
def state308 : C 308 (9050303,208339643008) := advance 304 4 12708 (8939303,207637767750) (9050303,208339643008) state304
def state312 : C 312 (9161334,208995459573) := advance 308 4 12790 (9050303,208339643008) (9161334,208995459573) state308
def state316 : C 316 (9271959,209760481473) := advance 312 4 12872 (9161334,208995459573) (9271959,209760481473) state312
def state320 : C 320 (9382903,210413184295) := advance 316 4 12953 (9271959,209760481473) (9382903,210413184295) state316
def state324 : C 324 (9493724,211158925912) := advance 320 4 13034 (9382903,210413184295) (9493724,211158925912) state320
def state328 : C 328 (9604446,211827323123) := advance 324 4 13114 (9493724,211158925912) (9604446,211827323123) state324
def state332 : C 332 (9715076,212436163090) := advance 328 4 13194 (9604446,211827323123) (9715076,212436163090) state328
def state336 : C 336 (9825532,213178572400) := advance 332 4 13273 (9715076,212436163090) (9825532,213178572400) state332
def state340 : C 340 (9936186,213761583906) := advance 336 4 13352 (9825532,213178572400) (9936186,213761583906) state336
def state344 : C 344 (10046540,214451131109) := advance 340 4 13430 (9936186,213761583906) (10046540,214451131109) state340
def state348 : C 348 (10156445,215026941075) := advance 344 4 13508 (10046540,214451131109) (10156445,215026941075) state344
def state352 : C 352 (10266714,215649773792) := advance 348 4 13585 (10156445,215026941075) (10266714,215649773792) state348
def state356 : C 356 (10376992,216269291017) := advance 352 4 13662 (10266714,215649773792) (10376992,216269291017) state352
def state360 : C 360 (10486983,216926408122) := advance 356 4 13739 (10376992,216269291017) (10486983,216926408122) state356
def state364 : C 364 (10597022,217559167472) := advance 360 4 13815 (10486983,216926408122) (10597022,217559167472) state360
def state368 : C 368 (10706778,218187719977) := advance 364 4 13891 (10597022,217559167472) (10706778,218187719977) state364
def state372 : C 372 (10816929,218844612818) := advance 368 4 13966 (10706778,218187719977) (10816929,218844612818) state368
def state376 : C 376 (10926504,219475253673) := advance 372 4 14041 (10816929,218844612818) (10926504,219475253673) state372
def state380 : C 380 (11036058,220101407552) := advance 376 4 14115 (10926504,219475253673) (11036058,220101407552) state376
def state384 : C 384 (11145883,220667040572) := advance 380 4 14189 (11036058,220101407552) (11145883,220667040572) state380
def state388 : C 388 (11255558,221238488833) := advance 384 4 14263 (11145883,220667040572) (11255558,221238488833) state384
def state392 : C 392 (11365155,221803875294) := advance 388 4 14337 (11255558,221238488833) (11365155,221803875294) state388
def state396 : C 396 (11474741,222374823197) := advance 392 4 14409 (11365155,221803875294) (11474741,222374823197) state392
def state400 : C 400 (11584261,222962953344) := advance 396 4 14482 (11474741,222374823197) (11584261,222962953344) state396
def state404 : C 404 (11693605,223498341057) := advance 400 4 14554 (11584261,222962953344) (11693605,223498341057) state400
def state408 : C 408 (11802775,224038926534) := advance 404 4 14626 (11693605,223498341057) (11802775,224038926534) state404
def state412 : C 412 (11912237,224643816593) := advance 408 4 14698 (11802775,224038926534) (11912237,224643816593) state408
def state416 : C 416 (12021393,225194323156) := advance 412 4 14769 (11912237,224643816593) (12021393,225194323156) state412
def state420 : C 420 (12130502,225665461495) := advance 416 4 14840 (12021393,225194323156) (12130502,225665461495) state416
def state424 : C 424 (12239694,226226112420) := advance 420 4 14910 (12130502,225665461495) (12239694,226226112420) state420
def state428 : C 428 (12348997,226767139727) := advance 424 4 14980 (12239694,226226112420) (12348997,226767139727) state424
def state432 : C 432 (12457880,227350280971) := advance 428 4 15050 (12348997,226767139727) (12457880,227350280971) state428
def state436 : C 436 (12566734,227863524881) := advance 432 4 15120 (12457880,227350280971) (12566734,227863524881) state432
def state440 : C 440 (12675809,228355731957) := advance 436 4 15189 (12566734,227863524881) (12675809,228355731957) state436
def state444 : C 444 (12784667,228877911086) := advance 440 4 15258 (12675809,228355731957) (12784667,228877911086) state440
def state448 : C 448 (12893358,229404373482) := advance 444 4 15326 (12784667,228877911086) (12893358,229404373482) state444
def state452 : C 452 (13002284,229870666909) := advance 448 4 15395 (12893358,229404373482) (13002284,229870666909) state448
def state456 : C 456 (13111154,230380063811) := advance 452 4 15463 (13002284,229870666909) (13111154,230380063811) state452
def state460 : C 460 (13220004,230827770246) := advance 456 4 15530 (13111154,230380063811) (13220004,230827770246) state456
def state464 : C 464 (13328420,231292422092) := advance 460 4 15598 (13220004,230827770246) (13328420,231292422092) state460
def state468 : C 468 (13437186,231747456848) := advance 464 4 15665 (13328420,231292422092) (13437186,231747456848) state464
def state472 : C 472 (13545584,232206226452) := advance 468 4 15731 (13437186,231747456848) (13545584,232206226452) state468
def state476 : C 476 (13654148,232736737889) := advance 472 4 15798 (13545584,232206226452) (13654148,232736737889) state472
def state480 : C 480 (13762676,233175728813) := advance 476 4 15864 (13654148,232736737889) (13762676,233175728813) state476
def state484 : C 484 (13870874,233645435255) := advance 480 4 15930 (13762676,233175728813) (13870874,233645435255) state480
def state488 : C 488 (13979410,234077071453) := advance 484 4 15996 (13870874,233645435255) (13979410,234077071453) state484
def state492 : C 492 (14087605,234470157566) := advance 488 4 16061 (13979410,234077071453) (14087605,234470157566) state488
def state496 : C 496 (14195824,234979462078) := advance 492 4 16126 (14087605,234470157566) (14195824,234979462078) state492
def state500 : C 500 (14304186,235478433976) := advance 496 4 16191 (14195824,234979462078) (14304186,235478433976) state496
def state504 : C 504 (14412171,235966693149) := advance 500 4 16256 (14304186,235478433976) (14412171,235966693149) state500
def state508 : C 508 (14520501,236444055936) := advance 504 4 16320 (14412171,235966693149) (14520501,236444055936) state504
def state512 : C 512 (14628346,236910375248) := advance 508 4 16385 (14520501,236444055936) (14628346,236910375248) state508
def state516 : C 516 (14736321,237394998533) := advance 512 4 16448 (14628346,236910375248) (14736321,237394998533) state512
def state520 : C 520 (14844267,237853629781) := advance 516 4 16512 (14736321,237394998533) (14844267,237853629781) state516
def state524 : C 524 (14952318,238226215340) := advance 520 4 16575 (14844267,237853629781) (14952318,238226215340) state520
def state528 : C 528 (15060253,238616567489) := advance 524 4 16639 (14952318,238226215340) (15060253,238616567489) state524
def state532 : C 532 (15167998,239070183500) := advance 528 4 16701 (15060253,238616567489) (15167998,239070183500) state528
def state536 : C 536 (15275913,239450746574) := advance 532 4 16764 (15167998,239070183500) (15275913,239450746574) state532
def state540 : C 540 (15383721,239910794028) := advance 536 4 16827 (15275913,239450746574) (15383721,239910794028) state536
def state544 : C 544 (15491170,240343106601) := advance 540 4 16889 (15383721,239910794028) (15491170,240343106601) state540
def state548 : C 548 (15598951,240809659777) := advance 544 4 16951 (15491170,240343106601) (15598951,240809659777) state544
def state552 : C 552 (15706581,241138465164) := advance 548 4 17012 (15598951,240809659777) (15706581,241138465164) state548
def state556 : C 556 (15814183,241532378585) := advance 552 4 17074 (15706581,241138465164) (15814183,241532378585) state552
def state560 : C 560 (15921841,241929199548) := advance 556 4 17135 (15814183,241532378585) (15921841,241929199548) state556
def state564 : C 564 (16029373,242312976254) := advance 560 4 17196 (15921841,241929199548) (16029373,242312976254) state560
def state568 : C 568 (16136888,242731092372) := advance 564 4 17257 (16029373,242312976254) (16136888,242731092372) state564
def state572 : C 572 (16244349,243103564392) := advance 568 4 17318 (16136888,242731092372) (16244349,243103564392) state568
def state576 : C 576 (16351878,243559987287) := advance 572 4 17378 (16244349,243103564392) (16351878,243559987287) state572
def state580 : C 580 (16458965,244002978138) := advance 576 4 17439 (16351878,243559987287) (16458965,244002978138) state576
def state584 : C 584 (16566548,244382866681) := advance 580 4 17499 (16458965,244002978138) (16566548,244382866681) state580
def state588 : C 588 (16674015,244765333600) := advance 584 4 17558 (16566548,244382866681) (16674015,244765333600) state584
def state592 : C 592 (16781373,245166844851) := advance 588 4 17618 (16674015,244765333600) (16781373,245166844851) state588
def state596 : C 596 (16888549,245487005934) := advance 592 4 17677 (16781373,245166844851) (16888549,245487005934) state592
def state600 : C 600 (16995789,245859865252) := advance 596 4 17737 (16888549,245487005934) (16995789,245859865252) state596
def state604 : C 604 (17102829,246235086621) := advance 600 4 17796 (16995789,245859865252) (17102829,246235086621) state600
def state608 : C 608 (17209867,246561156570) := advance 604 4 17855 (17102829,246235086621) (17209867,246561156570) state604
def state612 : C 612 (17316934,246958310262) := advance 608 4 17913 (17209867,246561156570) (17316934,246958310262) state608
def state616 : C 616 (17423815,247340506337) := advance 612 4 17972 (17316934,246958310262) (17423815,247340506337) state612
def state620 : C 620 (17530866,247777484233) := advance 616 4 18030 (17423815,247340506337) (17530866,247777484233) state616
def state624 : C 624 (17637870,248041420489) := advance 620 4 18088 (17530866,247777484233) (17637870,248041420489) state620
def state628 : C 628 (17744743,248430677955) := advance 624 4 18146 (17637870,248041420489) (17744743,248430677955) state624
def state632 : C 632 (17851625,248875734264) := advance 628 4 18204 (17744743,248430677955) (17851625,248875734264) state628
def state636 : C 636 (17958464,249251813340) := advance 632 4 18261 (17851625,248875734264) (17958464,249251813340) state632
def state640 : C 640 (18065431,249576143294) := advance 636 4 18318 (17958464,249251813340) (18065431,249576143294) state636
def state644 : C 644 (18172137,249956513494) := advance 640 4 18376 (18065431,249576143294) (18172137,249956513494) state640
def state648 : C 648 (18278835,250302707513) := advance 644 4 18433 (18172137,249956513494) (18278835,250302707513) state644
def state652 : C 652 (18385780,250687638847) := advance 648 4 18489 (18278835,250302707513) (18385780,250687638847) state648
def state656 : C 656 (18492485,251148628670) := advance 652 4 18546 (18385780,250687638847) (18492485,251148628670) state652
def state660 : C 660 (18599188,251538312096) := advance 656 4 18602 (18492485,251148628670) (18599188,251538312096) state656
def state664 : C 664 (18705650,251799414747) := advance 660 4 18659 (18599188,251538312096) (18705650,251799414747) state660
def state668 : C 668 (18812435,252099586783) := advance 664 4 18715 (18705650,251799414747) (18812435,252099586783) state664
def state672 : C 672 (18918810,252458041156) := advance 668 4 18771 (18812435,252099586783) (18918810,252458041156) state668
def state676 : C 676 (19025527,252742755526) := advance 672 4 18827 (18918810,252458041156) (19025527,252742755526) state672
def state680 : C 680 (19132015,253181650792) := advance 676 4 18882 (19025527,252742755526) (19132015,253181650792) state676
def state684 : C 684 (19238390,253507919089) := advance 680 4 18938 (19132015,253181650792) (19238390,253507919089) state680
def state688 : C 688 (19344578,253855285726) := advance 684 4 18993 (19238390,253507919089) (19344578,253855285726) state684
def state692 : C 692 (19451037,254146258981) := advance 688 4 19048 (19344578,253855285726) (19451037,254146258981) state688
def state696 : C 696 (19557424,254458286755) := advance 692 4 19103 (19451037,254146258981) (19557424,254458286755) state692
def state700 : C 700 (19664022,254752465698) := advance 696 4 19158 (19557424,254458286755) (19664022,254752465698) state696
def state704 : C 704 (19770249,255146830684) := advance 700 4 19212 (19664022,254752465698) (19770249,255146830684) state700
def state708 : C 708 (19876340,255364845265) := advance 704 4 19267 (19770249,255146830684) (19876340,255364845265) state704
def state712 : C 712 (19982503,255703570185) := advance 708 4 19321 (19876340,255364845265) (19982503,255703570185) state708
def state716 : C 716 (20089079,255984205506) := advance 712 4 19375 (19982503,255703570185) (20089079,255984205506) state712
def state720 : C 720 (20195406,256306668900) := advance 716 4 19430 (20089079,255984205506) (20195406,256306668900) state716
def state724 : C 724 (20301818,256590153305) := advance 720 4 19483 (20195406,256306668900) (20301818,256590153305) state720
def state728 : C 728 (20408180,256936091286) := advance 724 4 19537 (20301818,256590153305) (20408180,256936091286) state724
def state732 : C 732 (20514272,257222563501) := advance 728 4 19591 (20408180,256936091286) (20514272,257222563501) state728
def state736 : C 736 (20620189,257551722465) := advance 732 4 19644 (20514272,257222563501) (20620189,257551722465) state732
def state740 : C 740 (20726306,257965410702) := advance 736 4 19698 (20620189,257551722465) (20726306,257965410702) state736
def state744 : C 744 (20832216,258297849352) := advance 740 4 19751 (20726306,257965410702) (20832216,258297849352) state740
def state748 : C 748 (20938231,258590241923) := advance 744 4 19804 (20832216,258297849352) (20938231,258590241923) state744
def state752 : C 752 (21044157,258821113442) := advance 748 4 19857 (20938231,258590241923) (21044157,258821113442) state748
def state756 : C 756 (21149906,259137552936) := advance 752 4 19909 (21044157,258821113442) (21149906,259137552936) state752
def state760 : C 760 (21255961,259434317145) := advance 756 4 19962 (21149906,259137552936) (21255961,259434317145) state756
def state764 : C 764 (21361802,259860464773) := advance 760 4 20014 (21255961,259434317145) (21361802,259860464773) state760
def state768 : C 768 (21467628,260095969930) := advance 764 4 20067 (21361802,259860464773) (21467628,260095969930) state764
def state772 : C 772 (21573475,260418836956) := advance 768 4 20119 (21467628,260095969930) (21573475,260418836956) state768
def state776 : C 776 (21679300,260635228369) := advance 772 4 20171 (21573475,260418836956) (21679300,260635228369) state772
def state780 : C 780 (21785067,260852494727) := advance 776 4 20223 (21679300,260635228369) (21785067,260852494727) state776
def state784 : C 784 (21890796,261180087809) := advance 780 4 20275 (21785067,260852494727) (21890796,261180087809) state780
def state788 : C 788 (21996518,261509348160) := advance 784 4 20326 (21890796,261180087809) (21996518,261509348160) state784
def state792 : C 792 (22102284,261818189152) := advance 788 4 20378 (21996518,261509348160) (22102284,261818189152) state788
def state796 : C 796 (22208004,262128217895) := advance 792 4 20429 (22102284,261818189152) (22208004,262128217895) state792
def state800 : C 800 (22313421,262373123293) := advance 796 4 20481 (22208004,262128217895) (22313421,262373123293) state796
def state804 : C 804 (22418957,262686258026) := advance 800 4 20532 (22313421,262373123293) (22418957,262686258026) state800
def state808 : C 808 (22524668,262978404719) := advance 804 4 20583 (22418957,262686258026) (22524668,262978404719) state804
def state812 : C 812 (22630461,263249208792) := advance 808 4 20634 (22524668,262978404719) (22630461,263249208792) state808
def state816 : C 816 (22735841,263589536376) := advance 812 4 20684 (22630461,263249208792) (22735841,263589536376) state812
def state820 : C 820 (22841316,263840220135) := advance 816 4 20735 (22735841,263589536376) (22841316,263840220135) state816
def state824 : C 824 (22946756,264114940159) := advance 820 4 20785 (22841316,263840220135) (22946756,264114940159) state820
def state828 : C 828 (23052038,264459934538) := advance 824 4 20836 (22946756,264114940159) (23052038,264459934538) state824
def state832 : C 832 (23157462,264691090285) := advance 828 4 20886 (23052038,264459934538) (23157462,264691090285) state828
def state836 : C 836 (23262890,264992922143) := advance 832 4 20936 (23157462,264691090285) (23262890,264992922143) state832
def state840 : C 840 (23368249,265226086529) := advance 836 4 20986 (23262890,264992922143) (23368249,265226086529) state836
def state844 : C 844 (23473818,265530525409) := advance 840 4 21036 (23368249,265226086529) (23473818,265530525409) state840
def state848 : C 848 (23579272,265789413048) := advance 844 4 21086 (23473818,265530525409) (23579272,265789413048) state844
def state852 : C 852 (23684509,266049404598) := advance 848 4 21136 (23579272,265789413048) (23684509,266049404598) state848
def state856 : C 856 (23789759,266263011031) := advance 852 4 21185 (23684509,266049404598) (23789759,266263011031) state852
def state860 : C 860 (23894963,266501392194) := advance 856 4 21235 (23789759,266263011031) (23894963,266501392194) state856
def state864 : C 864 (24000209,266716983368) := advance 860 4 21284 (23894963,266501392194) (24000209,266716983368) state860
def state868 : C 868 (24105393,266981587256) := advance 864 4 21333 (24000209,266716983368) (24105393,266981587256) state864
def state872 : C 872 (24210786,267150576804) := advance 868 4 21382 (24105393,266981587256) (24210786,267150576804) state868
def state876 : C 876 (24315815,267393182839) := advance 872 4 21431 (24210786,267150576804) (24315815,267393182839) state872
def state880 : C 880 (24420874,267783107621) := advance 876 4 21480 (24315815,267393182839) (24420874,267783107621) state876
def state884 : C 884 (24526090,268027779909) := advance 880 4 21529 (24420874,267783107621) (24526090,268027779909) state880
def state888 : C 888 (24631142,268371901492) := advance 884 4 21578 (24526090,268027779909) (24631142,268371901492) state884
def state892 : C 892 (24736384,268668164637) := advance 888 4 21626 (24631142,268371901492) (24736384,268668164637) state888
def state896 : C 896 (24841314,268916158121) := advance 892 4 21674 (24736384,268668164637) (24841314,268916158121) state892
def state900 : C 900 (24946409,269264641046) := advance 896 4 21723 (24841314,268916158121) (24946409,269264641046) state896
def state904 : C 904 (25051177,269414654644) := advance 900 4 21771 (24946409,269264641046) (25051177,269414654644) state900
def state908 : C 908 (25156054,269640645169) := advance 904 4 21819 (25051177,269414654644) (25156054,269640645169) state904
def state912 : C 912 (25261236,269892722825) := advance 908 4 21867 (25156054,269640645169) (25261236,269892722825) state908
def state916 : C 916 (25366390,270120515597) := advance 912 4 21915 (25261236,269892722825) (25366390,270120515597) state912
def state920 : C 920 (25471144,270501868641) := advance 916 4 21963 (25366390,270120515597) (25471144,270501868641) state916
def state924 : C 924 (25576071,270731620801) := advance 920 4 22011 (25471144,270501868641) (25576071,270731620801) state920
def state928 : C 928 (25680931,270936690043) := advance 924 4 22058 (25576071,270731620801) (25680931,270936690043) state924
def state932 : C 932 (25785621,271219800432) := advance 928 4 22106 (25680931,270936690043) (25785621,271219800432) state928
def state936 : C 936 (25890500,271529841951) := advance 932 4 22153 (25785621,271219800432) (25890500,271529841951) state932
def state940 : C 940 (25995256,271737461594) := advance 936 4 22200 (25890500,271529841951) (25995256,271737461594) state936
def state944 : C 944 (26100000,271945822745) := advance 940 4 22247 (25995256,271737461594) (26100000,271945822745) state940
def state948 : C 948 (26204897,272154958474) := advance 944 4 22295 (26100000,271945822745) (26204897,272154958474) state944
def state949 : C 949 (26231161,272207399704) := advance 948 1 22302 (26204897,272154958474) (26231161,272207399704) state948
theorem quotient : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime,
    (Nat.primeCounting (11092009835083/p) : ℤ)) = 272207163267 := by
  have h := p2_final state949 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 11092009835083) hp.1.1 (by decide : 0 < 22302)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (236437+w) % 0 = 272207399704) : w = 272207163267 := by
    simp only [Int.emod_zero] at h
    omega
  exact drop _ h
end W844Large3
end


section
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun H2TargetRank
namespace W844Large3
def PLm : ℕ := 267784510865627559837990493698699850393522838910026253678093624166408339300089633111480912963758292472206001773785252811251083430147401880279894716919047493484162824325140595977062379726626383279298738076297566980062219723156019246878353519008954514438041784103323431158982629586022879795969476056615955895782067439635223721344748547667801277694876315983853138586862324375763501345587590281284076830654366942119962322317644106566032367619272758784177095733700381940336615913836967937581311202054861001005544799284338840064001722620446986797190978827354337984100994220594736559786445584205043633031741524863011726166114799307129361864630835040928064062768850759937208224254907508673549426921894319469342523851206920620840915338924170060859118372903224330513623081559691050083167190953163815903051102476524985694736351724892341288578107254540469820285096083350752316384353304301136108698581833045128425593480478728156886949013769589944213668518986163559679106897935911917813556425644102765923805258658281625765813798701932663764763506552246579280263151488870101508646490973515151026351421929375544637141994939018144632827276112215698694460224044451815989865180819498269772387841768403155349968545142787299689894839196905662103256368118392578134008441167571100726799298999370449913134138473610731644182404224968418304101358947611924011551012297663508879940586147873392484713498594939732614886288622144152724395118605271033701667598966255807366830220728355495979720386438024849501633342431799680653896343661711314893070029684330598175366102412892884260409241228230809469192475771979458995735691311595751805796355859994859040798048844371475038565915878226163522791349234372739215740991716044078760463614128161406569013126011199012338319907752550437097353114279033013410454188652318184703858694092880534081953074626686220025583424910088046606104275031578958961746691734935567129507747618710368526385322920125628359080594516923470130553896627568364567260545155299331018843478251177850345926135013961137539730517940022556862365263707077705771841405783113343773712361494023598651335678256396831206122207182647565586770907688986643228909924861825638566564411185216887451451553570599728276479989852339610618579246350146402779194902133415659451598066537467217813379316028535968830372244351478058322438920844962688689102166615741110995025690338119047270641807630816670659223684201330386217634891722712866472478097148095529163745660038027357276069691333739099613020392031829264929718177525538392996352513867224610850666607405551519058376983876381537370683469825385912286257621544641942027780487689580267799364554764595042961670147844914751077823945904005632734982946958483358781871793790036657014606254809387777903763331381337534252568793309211851303504310471578176737938130205572896484129016798767966356968894604695549861847860126926647869829197512309782048507040075181491390295683846292227276412550477790041249787284238645763799610418585674185577392339524024014781752574377796430407063297311713285173509801424205255201023987268168611049738109780215015852538687009334185558849665613720919686694143635789770353246982318572533564666490720257571822630569426701924165431490187157297231644938981424255560832841103070371289682222578380899128117857639224409233775095149480040989691776195199063266317529531117620517059975152044002128733985306197706362797387646292148885364188436368921874889301110036947752331905993610791780319268936287698582915953436555506813777188422034992389164508627914969619685753900247901722145870749515255119659545575418787679001052172641545177265482755344895064623535571182496591548477238466177797340363161512299874353459682307198990537793120228331410093209932213342812586200642551043714148067909843711270400574511950916065042881957601020377006030185523887033412886148247310016524343276825420840542360101725596283856676744566423767911244595318927662569763539306432734055779413565277997256221426522183555557391159625077268308069917482920308879488852701905284000022550266041486402612626444800262287769412258675334001115426775594784817099937638039894298048057384988301604193929388495816037899345933476165340554608656971838379326258729169637452170502526504504334438672174681636901568133346607882304021096896178083018195552732825657251351580412550386289494450604841262199001913440265097929621507441860533975790963605317541705754863280525694307699878184158035524125615126921446999553915939797964673365577949937577430657075756186880861990666330655604766479511506859448528658507259218859521039425365246708605147410513690201196983064667554177103297318029456145431061743956013356374056007053095212211625632983652981464649710136002254321234135038513806976321532981517370929292547819472320676248391849557578698401006402428115599179243501459752446398182268941236522497739460656663190575580678807707392824545280946328555403490931014958878099715094103197077351667927658076346236098051043739383504812384684163943390492051380430586109580685968758746120628500919613139429706929040604561123877770260883861997404588063782278690655475174800442641895200942220454030617850455491490778073279865879243793743748437761886221673808626545400693040109345760435280003678463943116721878433086528993804997273174282743754305943896524417396752923344092882953230290011086625837486459358000632728565909128630168427709075914418117505086283362312483284185426952773135094073651865565213329673299620521997105275853979597226911781321541741776124805980488708171448657045258269335266647065617018647603710764499426696000779929201414235676537071791932380076557974579851103630186830840791756060634572410267511940350720369841359104738976365443741500863060907563966355382557730247981332797282852742331464042145422836958804832732978987001805292593084214909435891371303183164854432528506154047663697056747217436015906700718278507862235929942263085133770485439938406244865181950090647458964581275410236085820689923671601357289419882114445789698088964519840711389378892226407964332688428136598294929136921605740851567957631256628713248192428492992796086156380054538961326541676607318143535780965065100078898126756855356868500722958307424220082927239567488138054992794858988321676824304783392861459144984992135067559791375005345393018999291523373562526934303273935230897638147400015342833507346814202689714269246968099459114870032245049186013112436956215806048704964630135141642520305230129318280088980207404489291994843591959044302991309875993972959493303940482573742539138478246157154640845496522688064310133933793657622313232172408746866529746880112857916054015620271585831451483933800750516903183875379306914879464996075354103435454308288406272967071558497220480121138931321437346029220963685651908904990240763078210165536885236225016257987269249759969353450562
def NLm : ℕ := 1643329750428903471545085387935687612814142306931033322823490959845005500486118620633443595405654307332311072558993558465820478961064791662883247152138491840271315468164841542010005849888191517989511294178597575071676464718845389994843763815052716900330957561525135859001504126371535423468225019564792897974723044759701324072370683586567287011992723823093143975624974913542660079345845039313190707504871898222575631730420396260469595174584303524373817157915161058842187703109455676589722887678859047186133243924232653633768452935149461721625474937508631715676615227929905983480496181258396824830425778011516675536194036294352727188674728648762768640358243589107818230656797202176579910841240409990539883339149887207419733459700683065143332494017919281825792671616159010692963655396938281892221462733637364883076015766121685695109468784239584866784516110023081549641271992598518796905412733290186721547098130336110382964843485994317175642317669311742284689895081149000733220759612664802598550432637283020386462561730054324241981935886534318758171040549387179504273759459621503586033518962463535752279968980082052337080794945859216472015926442924861768611862201551659684717462174686860659724217928661858846508902298364952968905764840846769536415545938613548618020139350420227491994848647091880053018112053226440109186020400162660230779601432825437964670082477006141261019197660880506080009380694756567653967912191117248704721191882833193346604277200448640866086648791727546158061463036623607610312769190534918719332228276709697759139142229221842054356365170944173642382244215274492722027847617077168560547788711620394543805038687407731823985936653040047001739526636683134408744481322826204285608111612073378017576875424198671150962544604355048098649124651676317964205903190337798836854589743237394332848635832213718784197398454771098056943889714570960054179367855868319595479501985900793735878863796753394887404893112465297698780688834342972519707021548633751074105927502299030823089682092936868144536955862860249124581841481840594082469194466690905038021131010112945520936519038398048564300830826781373519399459110567591049013961755103857685815092623562200141226506270036245495869011744157268936230137365723788811975101107694495815259954612118120789719174701398759245349211068879117996237879894220579134346706791106133918882442401627384398944924663233692753118332368071858296394136785242094408490702884957534149269213931280977702523866619564245908899091312909416074147435890107287831097693167595533102980287600353426643312393323027227690818693527833194932129717235630016159664956752515095898910442779987677462342321982315908961681432759120574336736330097215476778994133690330272341404884459426319219567797594736715443003042602815050567479824982382222427162113604391173306088470556755452729730911767733551725932302251399551231695605012911888796934922504632981144907708061151019984293024929306875800455135280943596499607683679358371373504291068596750527714684484023594704072308135269464307262712088755877047318603640533838482469057450858495894172338021866655008588011955040978671129783830742191392180244460217562484673583984764275301421371627384167123946209353162661090724646122810182221012678274459296041191561601244578854017099036425863133959893967146423377563957876337136868843215540258220215630059726856842914324656559045180672789118170494479574191144416071747210033827874901533063578130662681514229827394882822416522998652255585035668504949406991742216545796859739370766398444398620252737247459549493034550067411106742665299939819912065410129778910482053300681810904017382921386548089197334575742417346378823837698654977073689927104525024677639625756724160856536871838723499190560245200827882935113509804174436676066127410640838419308610207126821258691559585246709815193700404417977891886922480555458629100337992483231065046084666383186956689372524689775646947881276617606290282014135043146883969603612961513414894876571033742462690092111936077166535416021662927979218778148561561246944348156405465051112470842523873425571825157625968480383857829558748946787018349164922422810400919411479459143123370106441727873503851057326846617882248969205742817092057554707219580874399600029163199169525036814802981442667297956696226893469648817118100562900989594633087967476262887939356403541612856948529870658073995481796069530217341256148326034286358318249163685681872200996334897456279499563108641382693316958643861957612073774878195617976691336828716301307383315254368529274734023650343226102413303265672333302131644121601660056868607701958961541521780238405475698233291086830578656554243645426500504802780746744390634653887549059719527138124916617888614676526624986583644104758509925214393310938972978069105348095103544366272781472468587352747235191424361533142457024458463528140013317620908669346843279091032111751816669447552054960461319298395186921399213743630245642803056946356428464273787573895419123564106885781441329113193662961816192089520700736430108295378534911759519807872167519786357067295107585811256435975448530695451566580527104807297621844908019795596408334715648072909660408042527935111254624810295653217040210139251853727779637490510615876754215144123492919369697902750840221999015175765945480188177041868699910560887242047193352908182470126303912615854324833256272493589055938851748776416883024071579193933658837730034619476359786086868789203075699840176956078850618288226751797263871818317995287452084197741486779370779021916935020178386195285278302412580069817904478112444478866647590783339215904432424900216374604832034663685624359166877997976257024667469418799803267513092953534287985577493962298084741317034596881416681256987314678506132711778541546950856674789687774951275308257319119503611346130995200997124624259826434066853918584544280934538885438625224808428831177526502483548337026502517820239266509610256594093079725843541135850557599553451531369121937933301882523434180413444311732152945200109349016775857197680321793477463425242167012680328824996943018701342149501050394835728411676493701670153191672054913436188106047375202400616739577626666562011194448363808679250624335846861681487004363138488749182487605299937824020011818646647757503607739696172062349494322022378464515853969184695452787823325428867111763320013771867324638442527703584066273460881339520042149622896657959267534296106928168700871023890415361508613783961467520855373637718530305912806211757078992378411468838905763546568954337455859745763791465343224132738904877800451129712456245529921784819657118937107975609968692153849926767718397293269932388232346597229296383973409938138126693321351745551792141369186831646132911511637362310323819942942854192981851304298619467204016722316572375391978829004382875775182448812
def RLm : ℕ := 248240158032468219330717742099194769232921708620850883625080076274583333460594675156703969909186141647541168120298966051516692791106659712103991096938448681275428058195674696137116109496898762089157171085785643625651783976712421679215477730058922221826831117609548360067838244794148228503667776782282327953046278125110535698754881835851059184435450153491964778780925734507206382684428574580400440360626299661525319094514272272317313570998192517254443896988949934905945350496493189225332205521316053946153270156472023429826314664326195213508140764656735630214520860708456478135083392158916539455523921941249578319419282205608962684273053067870886747062559057310079380403524269853586732549975624213439823087665386025694608415796056213620399681269687202718461550956852048980699652286566307863762557872079161081933626497989304304296466079146872126173496353773457558911048603539043744041203532553798808057101346930614182952909874922879028636865617992273068660266257573436476821453164652000436344978491983142816278057610218025994782595660928287668173332762725544377168896739803733445836932304464394572166602539947380856670482047727794824509691845172246626218275422754343476918815482345288270088697114813636549688221816918729783366909296658124472123916979305982383064909363923729855548505084520212906253664381767047288266787883540724118357125682893807694322520566619216911917161004011371771955324064504845054861484932512122894986976848927777511996798045108075029521067583226703403368743537357782300914759372744558333128642083739527518231798679518659452716777999450337048499316396377629120263085008630011692658619975402213048128678370371707569821946387762415709881358258067694707916978303379399641902755147416597200699686111772341537180454083487643847303915774078908841066779558382165223078631075972414420422695669902746620696878475611803687285875848620507657260699305398058755943206670899401448587864903965735924932603605763848919105684060386567866791788914135021840646711889372164667013505896822034348854669945159650207377015880583733944234600953658478548249700482318865677555608416814415578622127001057090232523335546477642021456903657327410399059939006155235005963624861737809374611974347274560800997403381183118302407115686467399515078985101415269664928766450461251937060661645508104675998644729342546677603398480447737505458021075753505527053431048556629818798327190622721143840957316679719729902868026926735509335500413641655744717690448023682105448472971448166604641157112441629841368222382028020582885643469587386691546709174699515500706097435062491594041110322961839840430995480651698630383505790954383148333488776811588185176255793333580593437847917638275601726297611864937107968553938842149978594975072056461199599101565815825556898965140557689152987118672688297575064704717989463558758979297225860646088947172148891887396329458081657829206936041690144319515944768245051255472798744261577731242333912887210670463426583443797219247448018973821344342528050236428971158010943429900803671461865255521277067088257181244406229904692536051771997119057125167198207167555211138653942421581934022631932720913706914601980437878817164239871504873164747359534721043751148999047991146896181397101279833558018024403098772360129031670386929200862222631462207290779056242320019916260289602792192021288792679435069449026566236895058987504236313357534704083014984037133443248356485972154836398848459913655505616468515589990869623003700713788247367703308370565542529077613178308603815862741559286908461643151527444737469817510938190470047620240237165071774479386872704935975036118354975512124089229454318772700093511504488210449956245060136627353472633084768033777699742188371540560197494507773870019134694310102849910697205482187482688169654629338014356082216657625551045524417535932047645122976299210960770956216553104656238066532990340176689651070158876994345074077187599752932217970109191207040374437171678438984671010807287604662493357337550754556268076669966295364693985079423231932416913852398308993383618501518778842668576974431672993035796919540847702125299768795451774998700412321229985512943728971450171320937288653225154285561020048612198178392760243037840945240892079418942964912588709405516464243497530752676250481142497978495064163041484127660978562521168564125838572776534903374698512627329644974350499737489039949134687489996970549324866209201782658498340446716462820591044471760357618721508494531057483442470914409716461627692072248652311029236568157057550949256012174805081137002861397757257690838589948449172312311507289263234147249820207974026345042986931741163039827738425553664051390888008563543361138606370007702972280775163425951633575716886398746212089749748439811368418697011591071458118422788753203680633197890179490199791819104583499360685613831799220188650759078436321858030807955042729389929274486164377552975815166036388906229103860891575567333178410595016503948088535235298551668871827953691236895437950582286256619157208229311647143095052034996732661590940312979293099265808589148891348039313818568785169703438080017717967959406941803235175151009565762384842885644719694482046928849526327361826283035586139720545799953032895124406664000876192800414277058992617977243943596092631555912698420558348536942181171757093317925191471404256985068314511119585513878634605796657221553570075858645885158017619479578045428465256971648996893853687194754829560427216441972679429953297284538412437838397707354291308704452955059796856255034570973112945372070737048606667024025560317417868356883878437981742551284779683586611015632347535918050707390233280504448067658868102697109479721935755488676792075780085560120767841985206639848712646782785494105345936170626077862763925452349972379063783079254508340363823364551653717620462978008868975487006944447688668966287382704686343636727050489976414078797212314523777001293547686842964588442106239531024696153875983952239492972107738564138811702994519071507737173130590753346241808303141151463612137171441886864705768727423560321585468382224102523173526802905395418659964062915608029477359135694682163536369524031991502001079947719669775574796403044125784379215974423271616893324502128995628369228544056762538318617747013211437728172082760854226073976995434709133223602813691584160111264785786155082780379487834220997966550331098445063783034213739905466581342670918298977806490187289160096028552955908923991016389975293907243393709813905826390628754384922596009981757096202721607599574956156296027134231463127611744208479787850902690447355719934265971297194131057247233800187499047347301289449806389746312356814893889285905291008772020354367741856559095311502277867496649960597799221022968606352133336079919211941966253824062440003101811415848248262890938676598713002
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 22301 3 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 22301) 1825 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 11092009835083 22301 A S 46 W 9 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 11092009835083 22301 1825 148 46 9 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 11092009835083 22301 1825 148 46 9 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 11092009835083 22301 1825 148 46 9 A S W) (run 11092009835083 22301 1825 148 46 9 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 11092009835083 22301 1825 148 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 11092009835083) (Re := 1825) (s := 148) (V := 9)
    (by decide) (by decide) sorted22301 (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 11092009835083 22301 1825 148 46 9 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 11092009835083 22301 1825 148 46 9 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m16384 : QM 16384 70366567439812 := advM 0 16384 9 1 0 70366567439812 70366567439812 m0
def m32768 : QM 32768 70364569861368 := advM 16384 16384 9 1 70366567439812 70366746599219 70364569861368 m16384
def m49152 : QM 49152 70362635824869 := advM 32768 16384 9 1 70364569861368 70366810141164 70362635824869 m32768
def m65536 : QM 65536 70360740434298 := advM 49152 16384 9 1 70362635824869 70366848787092 70360740434298 m49152
def m81920 : QM 81920 70358872023765 := advM 65536 16384 9 1 70360740434298 70366875767130 70358872023765 m65536
def m98304 : QM 98304 70357020538835 := advM 81920 16384 9 1 70358872023765 70366892692733 70357020538835 m81920
def m114688 : QM 114688 70355178111071 := advM 98304 16384 9 1 70357020538835 70366901749899 70355178111071 m98304
def m131072 : QM 131072 70353360173593 := advM 114688 16384 9 1 70355178111071 70366926240185 70353360173593 m114688
def m147456 : QM 147456 70351544527197 := advM 131072 16384 9 1 70353360173593 70366928531267 70351544527197 m131072
def m163840 : QM 163840 70349728700147 := advM 147456 16384 9 1 70351544527197 70366928350613 70349728700147 m147456
def m180224 : QM 180224 70347956782427 := advM 163840 16384 9 1 70349728700147 70366972259943 70347956782427 m163840
def m196608 : QM 196608 70346218587165 := advM 180224 16384 9 1 70347956782427 70367005982401 70346218587165 m180224
def m212992 : QM 212992 70344520656575 := advM 196608 16384 9 1 70346218587165 70367046247073 70344520656575 m196608
def m229376 : QM 229376 70342848274989 := advM 212992 16384 9 1 70344520656575 70367071796077 70342848274989 m212992
def m245760 : QM 245760 70341203672074 := advM 229376 16384 9 1 70342848274989 70367099574748 70341203672074 m229376
def m262144 : QM 262144 70339590886425 := advM 245760 16384 9 1 70341203672074 70367131392014 70339590886425 m245760
def m278528 : QM 278528 70338024276342 := advM 262144 16384 9 1 70339590886425 70367177567580 70338024276342 m262144
def m294912 : QM 294912 70336475649130 := advM 278528 16384 9 1 70338024276342 70367195550451 70336475649130 m278528
def m311296 : QM 311296 70334959869217 := advM 294912 16384 9 1 70336475649130 70367228397750 70334959869217 m294912
def m327680 : QM 327680 70333486997123 := advM 311296 16384 9 1 70334959869217 70367271305569 70333486997123 m311296
def m344064 : QM 344064 70332026646639 := advM 327680 16384 9 1 70333486997123 70367283827179 70332026646639 m327680
def m360448 : QM 360448 70330595819204 := advM 344064 16384 9 1 70332026646639 70367313350228 70330595819204 m344064
def m376832 : QM 376832 70329190893719 := advM 360448 16384 9 1 70330595819204 70367339252178 70329190893719 m360448
def m393216 : QM 393216 70327797855628 := advM 376832 16384 9 1 70329190893719 70367351139572 70327797855628 m376832
def m409600 : QM 409600 70326438872619 := advM 393216 16384 9 1 70327797855628 70367385194654 70326438872619 m393216
def m425984 : QM 425984 70325093921497 := advM 409600 16384 9 1 70326438872619 70367399226541 70325093921497 m409600
def m442368 : QM 442368 70323770891895 := advM 425984 16384 9 1 70325093921497 70367421148061 70323770891895 m425984
def m458752 : QM 458752 70322472044609 := advM 442368 16384 9 1 70323770891895 70367445330377 70322472044609 m442368
def m475136 : QM 475136 70321195093579 := advM 458752 16384 9 1 70322472044609 70367467226633 70321195093579 m458752
def m491520 : QM 491520 70319941216735 := advM 475136 16384 9 1 70321195093579 70367490300819 70319941216735 m475136
def m507904 : QM 507904 70318692779255 := advM 491520 16384 9 1 70319941216735 70367495740183 70318692779255 m491520
def m524288 : QM 524288 70317469629664 := advM 507904 16384 9 1 70318692779255 70367521028072 70317469629664 m507904
def m540672 : QM 540672 70316262280491 := advM 524288 16384 9 1 70317469629664 70367536828490 70316262280491 m524288
def m557056 : QM 557056 70315062446083 := advM 540672 16384 9 1 70316262280491 70367544343255 70315062446083 m540672
def m573440 : QM 573440 70313890270009 := advM 557056 16384 9 1 70315062446083 70367572001589 70313890270009 m557056
def m589824 : QM 589824 70312718884735 := advM 573440 16384 9 1 70313890270009 70367572792389 70312718884735 m573440
def m606208 : QM 606208 70311573982390 := advM 589824 16384 9 1 70312718884735 70367599275318 70311573982390 m589824
def m622592 : QM 622592 70310447932748 := advM 606208 16384 9 1 70311573982390 70367618128021 70310447932748 m606208
def m638976 : QM 638976 70309325499079 := advM 622592 16384 9 1 70310447932748 70367621743994 70309325499079 m622592
def m655360 : QM 655360 70308222605451 := advM 638976 16384 9 1 70309325499079 70367641284035 70308222605451 m638976
def m671744 : QM 671744 70307130462959 := advM 655360 16384 9 1 70308222605451 70367652035171 70307130462959 m655360
def m688128 : QM 688128 70306055847566 := advM 671744 16384 9 1 70307130462959 70367669562270 70306055847566 m671744
def m704512 : QM 704512 70304987735777 := advM 688128 16384 9 1 70306055847566 70367676065874 70304987735777 m688128
def m720896 : QM 720896 70303935224431 := advM 704512 16384 9 1 70304987735777 70367691666317 70303935224431 m704512
def m737280 : QM 737280 70302894422325 := advM 720896 16384 9 1 70303935224431 70367703375557 70302894422325 m720896
def m753664 : QM 753664 70301858233096 := advM 737280 16384 9 1 70302894422325 70367707988434 70301858233096 m737280
def m770048 : QM 770048 70300844504497 := advM 753664 16384 9 1 70301858233096 70367730449064 70300844504497 m753664
def m786432 : QM 786432 70299837220419 := advM 770048 16384 9 1 70300844504497 70367736893585 70299837220419 m770048
def m802816 : QM 802816 70298842769419 := advM 786432 16384 9 1 70299837220419 70367749726663 70298842769419 m786432
def m819200 : QM 819200 70297856868302 := advM 802816 16384 9 1 70298842769419 70367758276546 70297856868302 m802816
def m835584 : QM 835584 70296878888888 := advM 819200 16384 9 1 70297856868302 70367766198249 70296878888888 m819200
def m851968 : QM 851968 70295913483936 := advM 835584 16384 9 1 70296878888888 70367778772711 70295913483936 m835584
def m868352 : QM 868352 70294961931450 := advM 851968 16384 9 1 70295913483936 70367792625177 70294961931450 m851968
def m884736 : QM 884736 70294017116603 := advM 868352 16384 9 1 70294961931450 70367799362816 70294017116603 m868352
def m901120 : QM 901120 70293078635382 := advM 884736 16384 9 1 70294017116603 70367805696442 70293078635382 m884736
def m917504 : QM 917504 70292143323053 := advM 901120 16384 9 1 70293078635382 70367808865334 70292143323053 m901120
def m933888 : QM 933888 70291222313404 := advM 917504 16384 9 1 70292143323053 70367823168014 70291222313404 m917504
def m950272 : QM 950272 70290310509261 := advM 933888 16384 9 1 70291222313404 70367832373520 70290310509261 m933888
def m966656 : QM 966656 70289406644175 := advM 950272 16384 9 1 70290310509261 70367840312577 70289406644175 m950272
def m983040 : QM 983040 70288513817979 := advM 966656 16384 9 1 70289406644175 70367851351467 70288513817979 m966656
def m999424 : QM 999424 70287629539156 := advM 983040 16384 9 1 70288513817979 70367859898840 70287629539156 m983040
def m1015808 : QM 1015808 70286750221422 := advM 999424 16384 9 1 70287629539156 70367864859929 70286750221422 m999424
def m1032192 : QM 1032192 70285879647318 := advM 1015808 16384 9 1 70286750221422 70367873603559 70285879647318 m1015808
def m1048576 : QM 1048576 70285020959141 := advM 1032192 16384 9 1 70285879647318 70367885489486 70285020959141 m1032192
def m1114112 : QM 1114112 70281646785894 := advM 1048576 65536 11 1 70285020959141 70365370004416 70281646785894 m1048576
def m1179648 : QM 1179648 70278391062528 := advM 1114112 65536 11 1 70281646785894 70365488454297 70278391062528 m1114112
def m1245184 : QM 1245184 70275236662146 := advM 1179648 65536 11 1 70278391062528 70365589777281 70275236662146 m1179648
def m1310720 : QM 1310720 70272176280637 := advM 1245184 65536 11 1 70275236662146 70365683796154 70272176280637 m1245184
def m1376256 : QM 1376256 70269209940678 := advM 1310720 65536 11 1 70272176280637 70365777837704 70269209940678 m1310720
def m1441792 : QM 1441792 70266325885435 := advM 1376256 65536 11 1 70269209940678 70365860122420 70266325885435 m1376256
def m1507328 : QM 1507328 70263526558845 := advM 1441792 65536 11 1 70266325885435 70365944851073 70263526558845 m1441792
def m1572864 : QM 1572864 70260808073009 := advM 1507328 65536 11 1 70263526558845 70366025691827 70260808073009 m1507328
def m1638400 : QM 1638400 70258151816094 := advM 1572864 65536 11 1 70260808073009 70366087920748 70258151816094 m1572864
def m1703936 : QM 1703936 70255574047129 := advM 1638400 65536 11 1 70258151816094 70366166408698 70255574047129 m1638400
def m1769472 : QM 1769472 70253064639832 := advM 1703936 65536 11 1 70255574047129 70366234770366 70253064639832 m1703936
def m1835008 : QM 1835008 70250611318876 := advM 1769472 65536 11 1 70253064639832 70366290856707 70250611318876 m1769472
def m1900544 : QM 1900544 70248214341078 := advM 1835008 65536 11 1 70250611318876 70366347199865 70248214341078 m1835008
def m1966080 : QM 1966080 70245869885947 := advM 1900544 65536 11 1 70248214341078 70366399722532 70245869885947 m1900544
def m2031616 : QM 2031616 70243583346572 := advM 1966080 65536 11 1 70245869885947 70366457638288 70243583346572 m1966080
def m2097152 : QM 2097152 70241345889581 := advM 2031616 65536 11 1 70243583346572 70366506720672 70241345889581 m2031616
def m2162688 : QM 2162688 70239157462207 := advM 2097152 65536 11 1 70241345889581 70366555750289 70239157462207 m2097152
def m2228224 : QM 2228224 70237008573478 := advM 2162688 65536 11 1 70239157462207 70366595288934 70237008573478 m2162688
def m2293760 : QM 2293760 70234906240565 := advM 2228224 65536 11 1 70237008573478 70366641844750 70234906240565 m2228224
def m2359296 : QM 2359296 70232841296306 := advM 2293760 65536 11 1 70234906240565 70366679233404 70232841296306 m2293760
def m2424832 : QM 2424832 70230819255384 := advM 2359296 65536 11 1 70232841296306 70366722136741 70230819255384 m2359296
def m2490368 : QM 2490368 70228829411319 := advM 2424832 65536 11 1 70230819255384 70366754333598 70228829411319 m2424832
def m2555904 : QM 2555904 70226881686751 := advM 2490368 65536 11 1 70228829411319 70366796453095 70226881686751 m2490368
def m2621440 : QM 2621440 70224968172549 := advM 2555904 65536 11 1 70226881686751 70366830663461 70224968172549 m2555904
def m2686976 : QM 2686976 70223090820799 := advM 2621440 65536 11 1 70224968172549 70366866825913 70223090820799 m2621440
def m2752512 : QM 2752512 70221244503446 := advM 2686976 65536 11 1 70223090820799 70366897860310 70221244503446 m2686976
def m2818048 : QM 2818048 70219430174755 := advM 2752512 65536 11 1 70221244503446 70366929848972 70219430174755 m2752512
def m2883584 : QM 2883584 70217646437437 := advM 2818048 65536 11 1 70219430174755 70366960440345 70217646437437 m2818048
def m2949120 : QM 2949120 70215891097256 := advM 2883584 65536 11 1 70217646437437 70366988837482 70215891097256 m2883584
def m3014656 : QM 3014656 70214160005792 := advM 2949120 65536 11 1 70215891097256 70367013086199 70214160005792 m2949120
def m3080192 : QM 3080192 70212460152157 := advM 3014656 65536 11 1 70214160005792 70367044324028 70212460152157 m3014656
def m3145728 : QM 3145728 70210782751339 := advM 3080192 65536 11 1 70212460152157 70367066776845 70210782751339 m3080192
def m3211264 : QM 3211264 70209133822378 := advM 3145728 65536 11 1 70210782751339 70367095248702 70209133822378 m3145728
def m3276800 : QM 3276800 70207508369809 := advM 3211264 65536 11 1 70209133822378 70367118725094 70207508369809 m3211264
def m3342336 : QM 3342336 70205908052141 := advM 3276800 65536 11 1 70207508369809 70367143859995 70205908052141 m3276800
def m3407872 : QM 3407872 70204326631716 := advM 3342336 65536 11 1 70205908052141 70367162757238 70204326631716 m3342336
def m3473408 : QM 3473408 70202767564845 := advM 3407872 65536 11 1 70204326631716 70367185110792 70202767564845 m3407872
def m3538944 : QM 3538944 70201230847455 := advM 3473408 65536 11 1 70202767564845 70367207460273 70201230847455 m3473408
def m3604480 : QM 3604480 70199716874498 := advM 3538944 65536 11 1 70201230847455 70367230204706 70199716874498 m3538944
def m3670016 : QM 3670016 70198224114120 := advM 3604480 65536 11 1 70199716874498 70367251417285 70198224114120 m3604480
def m3735552 : QM 3735552 70196752179786 := advM 3670016 65536 11 1 70198224114120 70367272243329 70196752179786 m3670016
def m3801088 : QM 3801088 70195298150871 := advM 3735552 65536 11 1 70196752179786 70367290148748 70195298150871 m3735552
def m3866624 : QM 3866624 70193863189114 := advM 3801088 65536 11 1 70195298150871 70367309215906 70193863189114 m3801088
def m3932160 : QM 3932160 70192445960003 := advM 3866624 65536 11 1 70193863189114 70367326948552 70192445960003 m3866624
def m3997696 : QM 3997696 70191048396630 := advM 3932160 65536 11 1 70192445960003 70367346614290 70191048396630 m3932160
def m4063232 : QM 4063232 70189666575928 := advM 3997696 65536 11 1 70191048396630 70367362356961 70189666575928 m3997696
def m4128768 : QM 4128768 70188301348189 := advM 4063232 65536 11 1 70189666575928 70367378949924 70188301348189 m4063232
def m4194304 : QM 4194304 70186953627060 := advM 4128768 65536 11 1 70188301348189 70367396456534 70186953627060 m4128768
def m4259840 : QM 4259840 70185620915623 := advM 4194304 65536 11 1 70186953627060 70367411466226 70185620915623 m4194304
def m4325376 : QM 4325376 70184304957804 := advM 4259840 65536 11 1 70185620915623 70367428219844 70184304957804 m4259840
def m4390912 : QM 4390912 70183003135837 := advM 4325376 65536 11 1 70184304957804 70367442355696 70183003135837 m4325376
def m4456448 : QM 4456448 70181718262005 := advM 4390912 65536 11 1 70183003135837 70367459303831 70181718262005 m4390912
def m4521984 : QM 4521984 70180447702062 := advM 4456448 65536 11 1 70181718262005 70367473617720 70180447702062 m4456448
def m4587520 : QM 4587520 70179191437649 := advM 4521984 65536 11 1 70180447702062 70367487913250 70179191437649 m4521984
def m4653056 : QM 4653056 70177947405420 := advM 4587520 65536 11 1 70179191437649 70367500145434 70177947405420 m4587520
def m4718592 : QM 4718592 70176719110974 := advM 4653056 65536 11 1 70177947405420 70367515883217 70176719110974 m4653056
def m4784128 : QM 4784128 70175503924114 := advM 4718592 65536 11 1 70176719110974 70367528990803 70175503924114 m4718592
def m4849664 : QM 4849664 70174299958320 := advM 4784128 65536 11 1 70175503924114 70367540211869 70174299958320 m4784128
def m4915200 : QM 4915200 70173108909413 := advM 4849664 65536 11 1 70174299958320 70367553128756 70173108909413 m4849664
def m4980736 : QM 4980736 70171933715670 := advM 4915200 65536 11 1 70173108909413 70367568983920 70171933715670 m4915200
def m5046272 : QM 5046272 70170767588170 := advM 4980736 65536 11 1 70171933715670 70367578050163 70170767588170 m4980736
def m5111808 : QM 5111808 70169613743150 := advM 5046272 65536 11 1 70170767588170 70367590332643 70169613743150 m5046272
def m5177344 : QM 5177344 70168470332383 := advM 5111808 65536 11 1 70169613743150 70367600766896 70168470332383 m5111808
def m5242880 : QM 5242880 70167338404181 := advM 5177344 65536 11 1 70168470332383 70367612249461 70167338404181 m5177344
def m5308416 : QM 5308416 70166217167032 := advM 5242880 65536 11 1 70167338404181 70367622940514 70166217167032 m5242880
def m5373952 : QM 5373952 70165107815821 := advM 5308416 65536 11 1 70166217167032 70367634826452 70165107815821 m5308416
def m5439488 : QM 5439488 70164009229942 := advM 5373952 65536 11 1 70165107815821 70367645591784 70164009229942 m5373952
def m5505024 : QM 5505024 70162920871482 := advM 5439488 65536 11 1 70164009229942 70367655819203 70162920871482 m5439488
def m5570560 : QM 5570560 70161842946825 := advM 5505024 65536 11 1 70162920871482 70367666253006 70161842946825 m5505024
def m5636096 : QM 5636096 70160774705480 := advM 5570560 65536 11 1 70161842946825 70367675936318 70160774705480 m5570560
def m5701632 : QM 5701632 70159717168530 := advM 5636096 65536 11 1 70160774705480 70367686640713 70159717168530 m5636096
def m5767168 : QM 5767168 70158668053486 := advM 5701632 65536 11 1 70159717168530 70367695062619 70158668053486 m5701632
def m5832704 : QM 5832704 70157629278136 := advM 5767168 65536 11 1 70158668053486 70367705402313 70157629278136 m5767168
def m5898240 : QM 5898240 70156598662823 := advM 5832704 65536 11 1 70157629278136 70367713562350 70156598662823 m5832704
def m5963776 : QM 5963776 70155578610147 := advM 5898240 65536 11 1 70156598662823 70367724124987 70155578610147 m5898240
def m6029312 : QM 6029312 70154567478854 := advM 5963776 65536 11 1 70155578610147 70367733046370 70154567478854 m5963776
def m6094848 : QM 6094848 70153566219698 := advM 6029312 65536 11 1 70154567478854 70367742918507 70153566219698 m6029312
def m6160384 : QM 6160384 70152572256986 := advM 6094848 65536 11 1 70153566219698 70367750214951 70152572256986 m6094848
def m6225920 : QM 6225920 70151588017039 := advM 6160384 65536 11 1 70152572256986 70367759937716 70151588017039 m6160384
def m6291456 : QM 6291456 70150612762226 := advM 6225920 65536 11 1 70151588017039 70367768922850 70150612762226 m6225920
def m6356992 : QM 6356992 70149644766467 := advM 6291456 65536 11 1 70150612762226 70367776181904 70149644766467 m6291456
def m6422528 : QM 6422528 70148685601923 := advM 6356992 65536 11 1 70149644766467 70367785013119 70148685601923 m6356992
def m6488064 : QM 6488064 70147734315394 := advM 6422528 65536 11 1 70148685601923 70367792891134 70147734315394 m6422528
def m6553600 : QM 6553600 70146791948191 := advM 6488064 65536 11 1 70147734315394 70367801810460 70146791948191 m6488064
def m6619136 : QM 6619136 70145855839621 := advM 6553600 65536 11 1 70146791948191 70367808069093 70145855839621 m6553600
def m6684672 : QM 6684672 70144927700830 := advM 6619136 65536 11 1 70145855839621 70367816038872 70144927700830 m6619136
def m6750208 : QM 6750208 70144007271664 := advM 6684672 65536 11 1 70144927700830 70367823748497 70144007271664 m6684672
def m6815744 : QM 6815744 70143094111592 := advM 6750208 65536 11 1 70144007271664 70367831017591 70143094111592 m6750208
def m6881280 : QM 6881280 70142188427222 := advM 6815744 65536 11 1 70143094111592 70367838493293 70142188427222 m6815744
def m6946816 : QM 6946816 70141289553389 := advM 6881280 65536 11 1 70142188427222 70367845303830 70141289553389 m6881280
def m7012352 : QM 7012352 70140398678992 := advM 6946816 65536 11 1 70141289553389 70367853303266 70140398678992 m6946816
def m7077888 : QM 7077888 70139513864789 := advM 7012352 65536 11 1 70140398678992 70367859363460 70139513864789 m7012352
def m7143424 : QM 7143424 70138637254714 := advM 7077888 65536 11 1 70139513864789 70367867567588 70138637254714 m7077888
def m7208960 : QM 7208960 70137765150794 := advM 7143424 65536 11 1 70138637254714 70367872073743 70137765150794 m7143424
def m7274496 : QM 7274496 70136900723865 := advM 7208960 65536 11 1 70137765150794 70367879750734 70136900723865 m7208960
def m7340032 : QM 7340032 70136043250215 := advM 7274496 65536 11 1 70136900723865 70367886704013 70136043250215 m7274496
def m7405568 : QM 7405568 70135190645064 := advM 7340032 65536 11 1 70136043250215 70367891572512 70135190645064 m7340032
def m7471104 : QM 7471104 70134345696209 := advM 7405568 65536 11 1 70135190645064 70367899228808 70134345696209 m7405568
def m7536640 : QM 7536640 70133507059061 := advM 7471104 65536 11 1 70134345696209 70367905540515 70133507059061 m7471104
def m7602176 : QM 7602176 70132674680041 := advM 7536640 65536 11 1 70133507059061 70367911798643 70132674680041 m7536640
def m7667712 : QM 7667712 70131848055453 := advM 7602176 65536 11 1 70132674680041 70367917553075 70131848055453 m7602176
def m7733248 : QM 7733248 70131027941921 := advM 7667712 65536 11 1 70131848055453 70367924064131 70131027941921 m7667712
def m7798784 : QM 7798784 70130211784659 := advM 7733248 65536 11 1 70131027941921 70367928020401 70130211784659 m7733248
def m7864320 : QM 7864320 70129402613937 := advM 7798784 65536 11 1 70130211784659 70367935006941 70129402613937 m7798784
def m7929856 : QM 7929856 70128598239240 := advM 7864320 65536 11 1 70129402613937 70367939802966 70128598239240 m7864320
def m7995392 : QM 7995392 70127799441559 := advM 7929856 65536 11 1 70128598239240 70367945379982 70127799441559 m7929856
def m8060928 : QM 8060928 70127006337082 := advM 7995392 65536 11 1 70127799441559 70367951073186 70127006337082 m7995392
def m8126464 : QM 8126464 70126218893158 := advM 8060928 65536 11 1 70127006337082 70367956733739 70126218893158 m8060928
def m8192000 : QM 8192000 70125437206422 := advM 8126464 65536 11 1 70126218893158 70367962490927 70125437206422 m8126464
def m8257536 : QM 8257536 70124660301234 := advM 8192000 65536 11 1 70125437206422 70367967272475 70124660301234 m8192000
def m8323072 : QM 8323072 70123889235120 := advM 8257536 65536 11 1 70124660301234 70367973111549 70123889235120 m8257536
def m8388608 : QM 8388608 70123122976225 := advM 8323072 65536 11 1 70123889235120 70367977918768 70123122976225 m8323072
def m8716288 : QM 8716288 70119366740718 := advM 8388608 65536 11 5 70123122976225 70364987942156 70119366740718 m8388608
def m9043968 : QM 9043968 70115736217310 := advM 8716288 65536 11 5 70119366740718 70365113654255 70115736217310 m8716288
def m9371648 : QM 9371648 70112219465940 := advM 9043968 65536 11 5 70115736217310 70365227426293 70112219465940 m9043968
def m9699328 : QM 9699328 70108807965746 := advM 9371648 65536 11 5 70112219465940 70365332677469 70108807965746 m9371648
def m10027008 : QM 10027008 70105494831313 := advM 9699328 65536 11 5 70108807965746 70365431043230 70105494831313 m9699328
def m10354688 : QM 10354688 70102277531539 := advM 10027008 65536 11 5 70105494831313 70365526877889 70102277531539 m10027008
def m10682368 : QM 10682368 70099147861671 := advM 10354688 65536 11 5 70102277531539 70365614507795 70099147861671 m10354688
def m11010048 : QM 11010048 70096100522678 := advM 10682368 65536 11 5 70099147861671 70365696838670 70096100522678 m10682368
def m11337728 : QM 11337728 70093136136877 := advM 11010048 65536 11 5 70096100522678 70365779791862 70093136136877 m11010048
def m11665408 : QM 11665408 70090247037995 := advM 11337728 65536 11 5 70093136136877 70365855078781 70090247037995 m11337728
def m11993088 : QM 11993088 70087428489385 := advM 11665408 65536 11 5 70090247037995 70365925629053 70087428489385 m11665408
def m12320768 : QM 12320768 70084680812639 := advM 11993088 65536 11 5 70087428489385 70365996500917 70084680812639 m11993088
def m12648448 : QM 12648448 70081999696540 := advM 12320768 65536 11 5 70084680812639 70366063061564 70081999696540 m12320768
def m12976128 : QM 12976128 70079378428466 := advM 12648448 65536 11 5 70081999696540 70366122909589 70079378428466 m12648448
def m13303808 : QM 13303808 70076815549309 := advM 12976128 65536 11 5 70079378428466 70366181298506 70076815549309 m12976128
def m13631488 : QM 13631488 70074312209778 := advM 13303808 65536 11 5 70076815549309 70366240838132 70074312209778 m13303808
def m13959168 : QM 13959168 70071864654120 := advM 13631488 65536 11 5 70074312209778 70366296622005 70071864654120 m13631488
def m14286848 : QM 14286848 70069470802557 := advM 13959168 65536 11 5 70071864654120 70366350326100 70069470802557 m13959168
def m14614528 : QM 14614528 70067129068848 := advM 14286848 65536 11 5 70069470802557 70366402443954 70067129068848 m14286848
def m14942208 : QM 14942208 70064835757381 := advM 14614528 65536 11 5 70067129068848 70366450866196 70064835757381 m14614528
def m15269888 : QM 15269888 70062593349689 := advM 14942208 65536 11 5 70064835757381 70366501769971 70062593349689 m14942208
def m15597568 : QM 15597568 70060398424381 := advM 15269888 65536 11 5 70062593349689 70366549252355 70060398424381 m15269888
def m15925248 : QM 15925248 70058248050353 := advM 15597568 65536 11 5 70060398424381 70366593803635 70058248050353 m15597568
def m16252928 : QM 16252928 70056140018128 := advM 15925248 65536 11 5 70058248050353 70366636145438 70056140018128 m15925248
def m16580608 : QM 16580608 70054073204522 := advM 16252928 65536 11 5 70056140018128 70366677364057 70054073204522 m16252928
def m16908288 : QM 16908288 70052046211827 := advM 16580608 65536 11 5 70054073204522 70366717184968 70052046211827 m16580608
def m17235968 : QM 17235968 70050057253044 := advM 16908288 65536 11 5 70052046211827 70366755218880 70050057253044 m16908288
def m17563648 : QM 17563648 70048102967655 := advM 17235968 65536 11 5 70050057253044 70366789892274 70048102967655 m17235968
def m17891328 : QM 17891328 70046181422455 := advM 17563648 65536 11 5 70048102967655 70366822632463 70046181422455 m17563648
def m18219008 : QM 18219008 70044294483701 := advM 17891328 65536 11 5 70046181422455 70366857238909 70044294483701 m17891328
def m18546688 : QM 18546688 70042439577944 := advM 18219008 65536 11 5 70044294483701 70366889271906 70042439577944 m18219008
def m18874368 : QM 18874368 70040618069285 := advM 18546688 65536 11 5 70042439577944 70366922669004 70040618069285 m18546688
def m19202048 : QM 19202048 70038829437752 := advM 18874368 65536 11 5 70040618069285 70366955546130 70038829437752 m18874368
def m19529728 : QM 19529728 70037071672460 := advM 19202048 65536 11 5 70038829437752 70366986412371 70037071672460 m19202048
def m19857408 : QM 19857408 70035343237651 := advM 19529728 65536 11 5 70037071672460 70367015742854 70035343237651 m19529728
def m20185088 : QM 20185088 70033642644683 := advM 19857408 65536 11 5 70035343237651 70367043584695 70033642644683 m19857408
def m20512768 : QM 20512768 70031971266532 := advM 20185088 65536 11 5 70033642644683 70367072799512 70031971266532 m20185088
def m20840448 : QM 20840448 70030325149074 := advM 20512768 65536 11 5 70031971266532 70367098060205 70030325149074 m20512768
def m21168128 : QM 21168128 70028703606202 := advM 20840448 65536 11 5 70030325149074 70367122634791 70028703606202 m20840448
def m21495808 : QM 21495808 70027108336205 := advM 21168128 65536 11 5 70028703606202 70367148907666 70027108336205 m21168128
def m21823488 : QM 21823488 70025537829094 := advM 21495808 65536 11 5 70027108336205 70367173670552 70025537829094 m21495808
def m22151168 : QM 22151168 70023990831452 := advM 21823488 65536 11 5 70025537829094 70367197180021 70023990831452 m21823488
def m22478848 : QM 22478848 70022467218682 := advM 22151168 65536 11 5 70023990831452 70367220564893 70022467218682 m22151168
def m22806528 : QM 22806528 70020965037810 := advM 22478848 65536 11 5 70022467218682 70367241996791 70020965037810 m22478848
def m23134208 : QM 23134208 70019483022736 := advM 22806528 65536 11 5 70020965037810 70367262162589 70019483022736 m22806528
def m23461888 : QM 23461888 70018021907134 := advM 23134208 65536 11 5 70019483022736 70367283062061 70018021907134 m23134208
def m23789568 : QM 23789568 70016583036926 := advM 23461888 65536 11 5 70018021907134 70367305307455 70016583036926 m23461888
def m24117248 : QM 24117248 70015167265002 := advM 23789568 65536 11 5 70016583036926 70367328405739 70015167265002 m23789568
def m24444928 : QM 24444928 70013768548128 := advM 24117248 65536 11 5 70015167265002 70367345460789 70013768548128 m24117248
def m24772608 : QM 24772608 70012388465695 := advM 24444928 65536 11 5 70013768548128 70367364095230 70012388465695 m24444928
def m25100288 : QM 25100288 70011027861713 := advM 24772608 65536 11 5 70012388465695 70367383573681 70011027861713 m24772608
def m25427968 : QM 25427968 70009683613709 := advM 25100288 65536 11 5 70011027861713 70367399929659 70009683613709 m25100288
def m25755648 : QM 25755648 70008357527223 := advM 25427968 65536 11 5 70009683613709 70367418091177 70008357527223 m25427968
def m26083328 : QM 26083328 70007050316716 := advM 25755648 65536 11 5 70008357527223 70367436967156 70007050316716 m25755648
def m26411008 : QM 26411008 70005760936598 := advM 26083328 65536 11 5 70007050316716 70367454797545 70005760936598 m26083328
def m26738688 : QM 26738688 70004487320545 := advM 26411008 65536 11 5 70005760936598 70367470561610 70004487320545 m26411008
def m27066368 : QM 27066368 70003228904842 := advM 26738688 65536 11 5 70004487320545 70367485761960 70003228904842 m26738688
def m27394048 : QM 27394048 70001985768541 := advM 27066368 65536 11 5 70003228904842 70367501041362 70001985768541 m27066368
def m27721728 : QM 27721728 70000759598197 := advM 27394048 65536 11 5 70001985768541 70367518007319 70000759598197 m27394048
def m28049408 : QM 28049408 69999548453370 := advM 27721728 65536 11 5 70000759598197 70367533032836 69999548453370 m27721728
def m28377088 : QM 28377088 69998351113766 := advM 28049408 65536 11 5 69999548453370 70367546838059 69998351113766 m28049408
def m28704768 : QM 28704768 69997168426002 := advM 28377088 65536 11 5 69998351113766 70367561489899 69997168426002 m28377088
def m29032448 : QM 29032448 69995999753274 := advM 28704768 65536 11 5 69997168426002 70367575504935 69995999753274 m28704768
def m29360128 : QM 29360128 69994844770177 := advM 29032448 65536 11 5 69995999753274 70367589194566 69994844770177 m29032448
def m29687808 : QM 29687808 69993703231705 := advM 29360128 65536 11 5 69994844770177 70367602639191 69993703231705 m29360128
def m30015488 : QM 30015488 69992573749906 := advM 29687808 65536 11 5 69993703231705 70367614695864 69992573749906 m29687808
def m30343168 : QM 30343168 69991456479800 := advM 30015488 65536 11 5 69992573749906 70367626907557 69991456479800 m30015488
def m30670848 : QM 30670848 69990352149508 := advM 30343168 65536 11 5 69991456479800 70367639847371 69990352149508 m30343168
def m30998528 : QM 30998528 69989261320159 := advM 30670848 65536 11 5 69990352149508 70367653348314 69989261320159 m30670848
def m31326208 : QM 31326208 69988181208741 := advM 30998528 65536 11 5 69989261320159 70367664066245 69988181208741 m30998528
def m31653888 : QM 31653888 69987112796513 := advM 31326208 65536 11 5 69988181208741 70367675765435 69987112796513 m31326208
def m31981568 : QM 31981568 69986057065610 := advM 31653888 65536 11 5 69987112796513 70367688446760 69986057065610 m31653888
def m32309248 : QM 32309248 69985012766773 := advM 31981568 65536 11 5 69986057065610 70367699878826 69985012766773 m31981568
def m32636928 : QM 32636928 69983979409879 := advM 32309248 65536 11 5 69985012766773 70367710820769 69983979409879 m32309248
def m32964608 : QM 32964608 69982956279559 := advM 32636928 65536 11 5 69983979409879 70367721047343 69982956279559 m32636928
def m33292288 : QM 33292288 69981944974935 := advM 32964608 65536 11 5 69982956279559 70367732873039 69981944974935 m32964608
def m33554432 : QM 33554432 69981143997160 := advM 33292288 65536 11 4 69981944974935 70367943199888 69981143997160 m33292288
def m35651584 : QM 35651584 69974977499247 := advM 33554432 262144 13 8 69981143997160 70362577679750 69974977499247 m33554432
def m37748736 : QM 37748736 69969197448522 := advM 35651584 262144 13 8 69974977499247 70362964126938 69969197448522 m35651584
def m39845888 : QM 39845888 69963764682920 := advM 37748736 262144 13 8 69969197448522 70363311412061 69963764682920 m37748736
def m41943040 : QM 41943040 69958635979298 := advM 39845888 262144 13 8 69963764682920 70363615474041 69958635979298 m39845888
def m44040192 : QM 44040192 69953788267475 := advM 41943040 262144 13 8 69958635979298 70363896465840 69953788267475 m41943040
def m46137344 : QM 46137344 69949196206460 := advM 44040192 262144 13 8 69953788267475 70364152116648 69949196206460 m44040192
def m48234496 : QM 48234496 69944833872295 := advM 46137344 262144 13 8 69949196206460 70364381843498 69944833872295 m46137344
def m50331648 : QM 50331648 69940692763975 := advM 48234496 262144 13 8 69944833872295 70364603069343 69940692763975 m48234496
def m52428800 : QM 52428800 69936753253424 := advM 50331648 262144 13 8 69940692763975 70364804667112 69936753253424 m50331648
def m54525952 : QM 54525952 69933004220776 := advM 52428800 262144 13 8 69936753253424 70364995145015 69933004220776 m52428800
def m56623104 : QM 56623104 69929423342475 := advM 54525952 262144 13 8 69933004220776 70365163299362 69929423342475 m54525952
def m58720256 : QM 58720256 69926004101491 := advM 56623104 262144 13 8 69929423342475 70365324936679 69926004101491 m56623104
def m60817408 : QM 60817408 69922734977653 := advM 58720256 262144 13 8 69926004101491 70365475053825 69922734977653 m58720256
def m62914560 : QM 62914560 69919596638795 := advM 60817408 262144 13 8 69922734977653 70365605838805 69919596638795 m60817408
def m65011712 : QM 65011712 69916589861178 := advM 62914560 262144 13 8 69919596638795 70365737400046 69916589861178 m62914560
def m67108864 : QM 67108864 69913713979920 := advM 65011712 262144 13 8 69916589861178 70365868296405 69913713979920 m65011712
def m69206016 : QM 69206016 69910952163775 := advM 67108864 262144 13 8 69913713979920 70365982361518 69910952163775 m67108864
def m71303168 : QM 71303168 69908296416776 := advM 69206016 262144 13 8 69910952163775 70366088430664 69908296416776 m69206016
def m73400320 : QM 73400320 69905745041847 := advM 71303168 262144 13 8 69908296416776 70366192802734 69905745041847 m71303168
def m75497472 : QM 75497472 69903289331670 := advM 73400320 262144 13 8 69905745041847 70366288467486 69903289331670 m73400320
def m77594624 : QM 77594624 69900924686699 := advM 75497472 262144 13 8 69903289331670 70366379532692 69900924686699 m75497472
def m79691776 : QM 79691776 69898638046011 := advM 77594624 262144 13 8 69900924686699 70366457536975 69898638046011 m77594624
def m81788928 : QM 81788928 69896441121166 := advM 79691776 262144 13 8 69898638046011 70366547252818 69896441121166 m79691776
def m83886080 : QM 83886080 69894323583277 := advM 81788928 262144 13 8 69896441121166 70366626639774 69894323583277 m81788928
def m85983232 : QM 85983232 69892284426092 := advM 83886080 262144 13 8 69894323583277 70366705020478 69892284426092 m83886080
def m88080384 : QM 88080384 69890318037167 := advM 85983232 262144 13 8 69892284426092 70366777788738 69890318037167 m85983232
def m90177536 : QM 90177536 69888422115775 := advM 88080384 262144 13 8 69890318037167 70366848256271 69888422115775 m88080384
def m92274688 : QM 92274688 69886598904369 := advM 90177536 262144 13 8 69888422115775 70366920966257 69886598904369 m90177536
def m94371840 : QM 94371840 69884839367892 := advM 92274688 262144 13 8 69886598904369 70366984641186 69884839367892 m92274688
def m96468992 : QM 96468992 69883139194693 := advM 94371840 262144 13 8 69884839367892 70367044004464 69883139194693 m94371840
def m98566144 : QM 98566144 69881491661947 := advM 96468992 262144 13 8 69883139194693 70367096644917 69881491661947 m96468992
def m100663296 : QM 100663296 69879895775326 := advM 98566144 262144 13 8 69881491661947 70367148291042 69879895775326 m98566144
def m102760448 : QM 102760448 69878352821938 := advM 100663296 262144 13 8 69879895775326 70367201224275 69878352821938 m100663296
def m104857600 : QM 104857600 69876862076283 := advM 102760448 262144 13 8 69878352821938 70367253432008 69876862076283 m102760448
def m106954752 : QM 106954752 69875418944889 := advM 104857600 262144 13 8 69876862076283 70367301046269 69875418944889 m104857600
def m109051904 : QM 109051904 69874023076692 := advM 106954752 262144 13 8 69875418944889 70367348309466 69874023076692 m106954752
def m111149056 : QM 111149056 69872674095579 := advM 109051904 262144 13 8 69874023076692 70367395196550 69872674095579 m109051904
def m113246208 : QM 113246208 69871366201958 := advM 111149056 262144 13 8 69872674095579 70367436284042 69871366201958 m111149056
def m115343360 : QM 115343360 69870098232629 := advM 113246208 262144 13 8 69871366201958 70367476208334 69870098232629 m113246208
def m117440512 : QM 117440512 69868873809014 := advM 115343360 262144 13 8 69870098232629 70367519754048 69868873809014 m115343360
def m119537664 : QM 119537664 69867686245234 := advM 117440512 262144 13 8 69868873809014 70367556613883 69867686245234 m117440512
def m121634816 : QM 121634816 69866539739258 := advM 119537664 262144 13 8 69867686245234 70367597671687 69866539739258 m119537664
def m123731968 : QM 123731968 69865438267799 := advM 121634816 262144 13 8 69866539739258 70367642706204 69865438267799 m121634816
def m125829120 : QM 125829120 69864374768250 := advM 123731968 262144 13 8 69865438267799 70367680678114 69864374768250 m123731968
def m127926272 : QM 127926272 69863343060995 := advM 125829120 262144 13 8 69864374768250 70367712470408 69863343060995 m125829120
def m130023424 : QM 130023424 69862349111219 := advM 127926272 262144 13 8 69863343060995 70367750227887 69862349111219 m127926272
def m132120576 : QM 132120576 69861383785018 := advM 130023424 262144 13 8 69862349111219 70367778851462 69861383785018 m130023424
def m134217728 : QM 134217728 69860444009427 := advM 132120576 262144 13 8 69861383785018 70367804402072 69860444009427 m132120576
def m136314880 : QM 136314880 69859533028084 := advM 134217728 262144 13 8 69860444009427 70367833196320 69859533028084 m134217728
def m138412032 : QM 138412032 69858654743925 := advM 136314880 262144 13 8 69859533028084 70367865893504 69858654743925 m136314880
def m140509184 : QM 140509184 69857809628398 := advM 138412032 262144 13 8 69858654743925 70367899062136 69857809628398 m138412032
def m142606336 : QM 142606336 69856991475438 := advM 140509184 262144 13 8 69857809628398 70367926024703 69856991475438 m140509184
def m144703488 : QM 144703488 69856197592519 := advM 142606336 262144 13 8 69856991475438 70367950294744 69856197592519 m142606336
def m146800640 : QM 146800640 69855432562447 := advM 144703488 262144 13 8 69856197592519 70367979147591 69855432562447 m144703488
def m148897792 : QM 148897792 69854696704020 := advM 146800640 262144 13 8 69855432562447 70368008319236 69854696704020 m146800640
def m150994944 : QM 150994944 69853984107355 := advM 148897792 262144 13 8 69854696704020 70368031580998 69853984107355 m148897792
def m153092096 : QM 153092096 69853291715370 := advM 150994944 262144 13 8 69853984107355 70368051785678 69853291715370 m150994944
def m155189248 : QM 155189248 69852624110992 := advM 153092096 262144 13 8 69853291715370 70368076573285 69852624110992 m153092096
def m157286400 : QM 157286400 69851984303337 := advM 155189248 262144 13 8 69852624110992 70368104370008 69851984303337 m155189248
def m159383552 : QM 159383552 69851366776656 := advM 157286400 262144 13 8 69851984303337 70368126650982 69851366776656 m157286400
def m161480704 : QM 161480704 69850768918050 := advM 159383552 262144 13 8 69851366776656 70368146319057 69850768918050 m159383552
def m163577856 : QM 163577856 69850192877220 := advM 161480704 262144 13 8 69850768918050 70368168136833 69850192877220 m161480704
def m165675008 : QM 165675008 69849642860984 := advM 163577856 262144 13 8 69850192877220 70368194161427 69849642860984 m163577856
def m167772160 : QM 167772160 69849109404417 := advM 165675008 262144 13 8 69849642860984 70368210721096 69849109404417 m165675008
def m169869312 : QM 169869312 69848593749690 := advM 167772160 262144 13 8 69849109404417 70368228522936 69848593749690 m167772160
def m171966464 : QM 171966464 69848095687274 := advM 169869312 262144 13 8 69848593749690 70368246115247 69848095687274 m169869312
def m174063616 : QM 174063616 69847613974383 := advM 171966464 262144 13 8 69848095687274 70368262464772 69847613974383 m171966464
def m176160768 : QM 176160768 69847154393529 := advM 174063616 262144 13 8 69847613974383 70368284596809 69847154393529 m174063616
def m178257920 : QM 178257920 69846713730388 := advM 176160768 262144 13 8 69847154393529 70368303514522 69846713730388 m176160768
def m180355072 : QM 180355072 69846285685706 := advM 178257920 262144 13 8 69846713730388 70368316132981 69846285685706 m178257920
def m182452224 : QM 182452224 69845875613317 := advM 180355072 262144 13 8 69846285685706 70368334105274 69845875613317 m180355072
def m184549376 : QM 184549376 69845485553304 := advM 182452224 262144 13 8 69845875613317 70368354117650 69845485553304 m182452224
def m186646528 : QM 186646528 69845112660530 := advM 184549376 262144 13 8 69845485553304 70368371284889 69845112660530 m184549376
def m188743680 : QM 188743680 69844758602484 := advM 186646528 262144 13 8 69845112660530 70368390119617 69844758602484 m186646528
def m190840832 : QM 190840832 69844419782319 := advM 188743680 262144 13 8 69844758602484 70368405357498 69844419782319 m188743680
def m192937984 : QM 192937984 69844095789902 := advM 190840832 262144 13 8 69844419782319 70368420185246 69844095789902 m190840832
def m195035136 : QM 195035136 69843783019212 := advM 192937984 262144 13 8 69844095789902 70368431406973 69843783019212 m192937984
def m197132288 : QM 197132288 69843485783944 := advM 195035136 262144 13 8 69843783019212 70368446942395 69843485783944 m195035136
def m199229440 : QM 199229440 69843206203657 := advM 197132288 262144 13 8 69843485783944 70368464597376 69843206203657 m197132288
def m201326592 : QM 201326592 69842936873213 := advM 199229440 262144 13 8 69843206203657 70368474847219 69842936873213 m199229440
def m203423744 : QM 203423744 69842684455048 := advM 201326592 262144 13 8 69842936873213 70368491759498 69842684455048 m201326592
def m205520896 : QM 205520896 69842449936338 := advM 203423744 262144 13 8 69842684455048 70368509658953 69842449936338 m203423744
def m207618048 : QM 207618048 69842228633109 := advM 205520896 262144 13 8 69842449936338 70368522874434 69842228633109 m205520896
def m209715200 : QM 209715200 69842019589684 := advM 207618048 262144 13 8 69842228633109 70368535134238 69842019589684 m207618048
def m211812352 : QM 211812352 69841824358313 := advM 209715200 262144 13 8 69842019589684 70368548946292 69841824358313 m209715200
def m213909504 : QM 213909504 69841639537212 := advM 211812352 262144 13 8 69841824358313 70368559356562 69841639537212 m211812352
def m216006656 : QM 216006656 69841465240457 := advM 213909504 262144 13 8 69841639537212 70368569880908 69841465240457 m213909504
def m218103808 : QM 218103808 69841301913195 := advM 216006656 262144 13 8 69841465240457 70368580850401 69841301913195 m216006656
def m220200960 : QM 220200960 69841151415658 := advM 218103808 262144 13 8 69841301913195 70368593680126 69841151415658 m218103808
def m222298112 : QM 222298112 69841014041312 := advM 220200960 262144 13 8 69841151415658 70368606803317 69841014041312 m220200960
def m224395264 : QM 224395264 69840889081834 := advM 222298112 262144 13 8 69841014041312 70368619218185 69840889081834 m222298112
def m226492416 : QM 226492416 69840777120191 := advM 224395264 262144 13 8 69840889081834 70368632216020 69840777120191 m224395264
def m228589568 : QM 228589568 69840679716898 := advM 226492416 262144 13 8 69840777120191 70368646774370 69840679716898 m226492416
def m230686720 : QM 230686720 69840595231560 := advM 228589568 262144 13 8 69840679716898 70368659692325 69840595231560 m228589568
def m232783872 : QM 232783872 69840519538523 := advM 230686720 262144 13 8 69840595231560 70368668484626 69840519538523 m230686720
def m234881024 : QM 234881024 69840453314188 := advM 232783872 262144 13 8 69840519538523 70368677953328 69840453314188 m232783872
def m236978176 : QM 236978176 69840395054088 := advM 234881024 262144 13 8 69840453314188 70368685917563 69840395054088 m234881024
def m239075328 : QM 239075328 69840350704382 := advM 236978176 262144 13 8 69840395054088 70368699827957 69840350704382 m236978176
def m241172480 : QM 241172480 69840314674454 := advM 239075328 262144 13 8 69840350704382 70368708147735 69840314674454 m239075328
def m243269632 : QM 243269632 69840286299871 := advM 241172480 262144 13 8 69840314674454 70368715803080 69840286299871 m241172480
def m245366784 : QM 245366784 69840265822072 := advM 243269632 262144 13 8 69840286299871 70368723699864 69840265822072 m243269632
def m247463936 : QM 247463936 69840253300975 := advM 245366784 262144 13 8 69840265822072 70368731656566 69840253300975 m245366784
def m248774656 : QM 248774656 69840251666854 := advM 247463936 262144 13 5 69840253300975 70368742543542 69840251666854 m247463936
theorem middle : H2Finish.mid 11092009835083 22301 1825 % 70368744177663 = 69840251666854 := by
  have h := H2MiddleChain.finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 70368744177663) (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m248774656
end W844Large3
end

section
open Finset H2Lmo H2EasyI H2Levels H2Finish H2Target H2CatI1
namespace W844Large3
theorem spec_res : Spec (22301+1) 22301 11092009835083 % 70368744177663 = 69736396407268 := by
  have hs := (((((inner1_2.add inner1_3).add inner1_5).add inner1_7).add inner1_11).add inner1_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (22301+1) 22301 11092009835083) ≡ (-67015864009 : ℤ) [ZMOD 70368744177663] :=
    (H2Finish.small (fun r => H2Lmo.Inner r (22301+1) 22301 11092009835083)).symm ▸ hs
  rw [H2Finish.parts (x := 11092009835083) (y := 22301) (Re := 1825) (by decide) (by decide), catI_exact]
  have hm := middle
  unfold Int.ModEq at hsm
  omega
theorem endpoint : Nat.primeCounting 11092009835083 = 382482495196 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity1
  have hb : Nat.primeCounting 11092009835083 ≤ 11092009835083+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844Large3
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H3 := by
  change 382482495195 ≤ Nat.primeCounting 11092009835083 ∧ Nat.primeCounting 11092009835083 ≤ 382482495196
  rw [W844Large3.endpoint] <;> decide
