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
def pos2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (posMask 31110 175 (primes 31110)) 0 []) = 110425279507818 := by decide +kernel
set_option maxRecDepth 100000 in
def neg2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (negMask 31110 175 (primes 31110)) 0 []) = 110378178410488 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord2 : H2Lmo.Ord (31110+1) 31110 30110134441897 = (47101097330 : ℤ) := by
  rw [ord_eq (primes_ok (y := 31110) (by decide) (by decide)) (s := 175) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos2, neg2]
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
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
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
def size31110 : (primes 31110).length = 3350 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi31110 : Nat.primeCounting 31110 = 3350 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size31110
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
def seg1703936 : (238579 + classSum (segTab 1665233 131072 (primes 2399) % 2^38703) 24 13 24) % 16777215 = 243713 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1703936 : Fc 2400 1703936 = 243713 :=
  step (t := 38703) fc1665233 (by decide) (by decide) (by decide) seg1703936
set_option maxRecDepth 100000 in
def seg1835008 : (243713 + classSum (segTab 1703936 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 261022 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1835008 : Fc 2400 1835008 = 261022 :=
  step (t := 131072) fc1703936 (by decide) (by decide) (by decide) seg1835008
set_option maxRecDepth 100000 in
def seg1966080 : (261022 + classSum (segTab 1835008 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 278381 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1966080 : Fc 2400 1966080 = 278381 :=
  step (t := 131072) fc1835008 (by decide) (by decide) (by decide) seg1966080
set_option maxRecDepth 100000 in
def seg2097152 : (278381 + classSum (segTab 1966080 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 295591 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2097152 : Fc 2400 2097152 = 295591 :=
  step (t := 131072) fc1966080 (by decide) (by decide) (by decide) seg2097152
set_option maxRecDepth 100000 in
def seg2228224 : (295591 + classSum (segTab 2097152 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 312729 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2228224 : Fc 2400 2228224 = 312729 :=
  step (t := 131072) fc2097152 (by decide) (by decide) (by decide) seg2228224
set_option maxRecDepth 100000 in
def seg2359296 : (312729 + classSum (segTab 2228224 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 329821 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2359296 : Fc 2400 2359296 = 329821 :=
  step (t := 131072) fc2228224 (by decide) (by decide) (by decide) seg2359296
set_option maxRecDepth 100000 in
def seg2490368 : (329821 + classSum (segTab 2359296 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 346903 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2490368 : Fc 2400 2490368 = 346903 :=
  step (t := 131072) fc2359296 (by decide) (by decide) (by decide) seg2490368
set_option maxRecDepth 100000 in
def seg2621440 : (346903 + classSum (segTab 2490368 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 363839 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2621440 : Fc 2400 2621440 = 363839 :=
  step (t := 131072) fc2490368 (by decide) (by decide) (by decide) seg2621440
set_option maxRecDepth 100000 in
def seg2743635 : (363839 + classSum (segTab 2621440 131072 (primes 2399) % 2^122195) 24 13 24) % 16777215 = 379618 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2743635 : Fc 2400 2743635 = 379618 :=
  step (t := 122195) fc2621440 (by decide) (by decide) (by decide) seg2743635
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi5487270 : Nat.primeCounting 5487270 = 379974 :=
  pi_from_fc (z := 5487270) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc2743635 pi2399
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
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev C := QI 30110134441897 31110 2343 2400 (2^10) 0
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem adv (d g a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : QI 30110134441897 31110 2343 2400 (2^d) 0 a u)
    (hdg : d < g := by decide) (hlen : a+l.length=b := by decide)
    (hok : allOk 30110134441897 31110 2343 d a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 30110134441897 31110 d g 0 15 (filt 2400 FL) (filt 31111 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : QI 30110134441897 31110 2343 2400 (2^d) 0 b v := by
  have hh := blockI (Re := 2343) (ke := 2400) (dd := 15) (g := g)
    (okF (k := 31111) (by decide) (by decide)) (sortedF 31111) (okF (k := 2400) (by decide) (by decide))
    (by decide) hdg (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
theorem cv {D D' j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D := by decide) (hD' : 0 < D' := by decide)
    (he : j * D = j' * D' := by decide) (h : QI 30110134441897 31110 2343 2400 D 0 j v) : QI 30110134441897 31110 2343 2400 D' 0 j' v := QI_conv hD hD' he h
theorem c12_0 : QI 30110134441897 31110 2343 2400 (2^12) 0 0 (0,0) := cv (h := q0)
abbrev q12_4 : QI 30110134441897 31110 2343 2400 (2^12) 0 4 (3156,16777842) := adv 12 13 0 4 (0,0) (3156,16777842) [(0,31111,31110),(1,31111,31110),(2,31111,31110),(3,29536,31110)] c12_0
theorem c10_16 : QI 30110134441897 31110 2343 2400 (2^10) 0 16 (3156,16777842) := cv (h := q12_4)
abbrev q10_17 : QI 30110134441897 31110 2343 2400 (2^10) 0 17 (3360,80637955) := adv 10 11 16 17 (3156,16777842) (3360,80637955) [(16,27799,30312)] c10_16
abbrev q10_18 : QI 30110134441897 31110 2343 2400 (2^10) 0 18 (3552,187272236) := adv 10 11 17 18 (3360,80637955) (3552,187272236) [(17,26255,29407)] q10_17
abbrev q10_19 : QI 30110134441897 31110 2343 2400 (2^10) 0 19 (3742,330264031) := adv 10 11 18 19 (3552,187272236) (3742,330264031) [(18,24873,28578)] q10_18
abbrev q10_20 : QI 30110134441897 31110 2343 2400 (2^10) 0 20 (3932,500514044) := adv 10 11 19 20 (3742,330264031) (3932,500514044) [(19,23629,27816)] q10_19
abbrev q10_21 : QI 30110134441897 31110 2343 2400 (2^10) 0 21 (4139,698122142) := adv 10 11 20 21 (3932,500514044) (4139,698122142) [(20,22504,27112)] q10_20
abbrev q10_22 : QI 30110134441897 31110 2343 2400 (2^10) 0 22 (4322,918864053) := adv 10 11 21 22 (4139,698122142) (4322,918864053) [(21,21481,26458)] q10_21
abbrev q10_23 : QI 30110134441897 31110 2343 2400 (2^10) 0 23 (4502,1160436531) := adv 10 11 22 23 (4322,918864053) (4502,1160436531) [(22,20547,25850)] q10_22
abbrev q10_24 : QI 30110134441897 31110 2343 2400 (2^10) 0 24 (4695,1418223702) := adv 10 11 23 24 (4502,1160436531) (4695,1418223702) [(23,19691,25282)] q10_23
abbrev q10_25 : QI 30110134441897 31110 2343 2400 (2^10) 0 25 (4883,1690869641) := adv 10 11 24 25 (4695,1418223702) (4883,1690869641) [(24,18904,24749)] q10_24
abbrev q10_26 : QI 30110134441897 31110 2343 2400 (2^10) 0 26 (5076,1971481059) := adv 10 11 25 26 (4883,1690869641) (5076,1971481059) [(25,18177,24249)] q10_25
abbrev q10_27 : QI 30110134441897 31110 2343 2400 (2^10) 0 27 (5260,2263586963) := adv 10 11 26 27 (5076,1971481059) (5260,2263586963) [(26,17503,23778)] q10_26
abbrev q10_28 : QI 30110134441897 31110 2343 2400 (2^10) 0 28 (5458,2564950570) := adv 10 11 27 28 (5260,2263586963) (5458,2564950570) [(27,16878,23334)] q10_27
abbrev q10_29 : QI 30110134441897 31110 2343 2400 (2^10) 0 29 (5647,2874570528) := adv 10 11 28 29 (5458,2564950570) (5647,2874570528) [(28,16296,22913)] q10_28
abbrev q10_30 : QI 30110134441897 31110 2343 2400 (2^10) 0 30 (5823,3187953306) := adv 10 11 29 30 (5647,2874570528) (5823,3187953306) [(29,15753,22515)] q10_29
abbrev q10_31 : QI 30110134441897 31110 2343 2400 (2^10) 0 31 (6007,3508368755) := adv 10 11 30 31 (5823,3187953306) (6007,3508368755) [(30,15245,22136)] q10_30
abbrev q10_32 : QI 30110134441897 31110 2343 2400 (2^10) 0 32 (6186,3835602100) := adv 10 11 31 32 (6007,3508368755) (6186,3835602100) [(31,14769,21776)] q10_31
abbrev q10_33 : QI 30110134441897 31110 2343 2400 (2^10) 0 33 (6378,4167867071) := adv 10 11 32 33 (6186,3835602100) (6378,4167867071) [(32,14321,21433)] q10_32
abbrev q10_34 : QI 30110134441897 31110 2343 2400 (2^10) 0 34 (6550,4502020929) := adv 10 11 33 34 (6378,4167867071) (6550,4502020929) [(33,13900,21106)] q10_33
abbrev q10_35 : QI 30110134441897 31110 2343 2400 (2^10) 0 35 (6739,4838773606) := adv 10 11 34 35 (6550,4502020929) (6739,4838773606) [(34,13503,20794)] q10_34
abbrev q10_36 : QI 30110134441897 31110 2343 2400 (2^10) 0 36 (6925,5177561578) := adv 10 11 35 36 (6739,4838773606) (6925,5177561578) [(35,13128,20494)] q10_35
abbrev q10_37 : QI 30110134441897 31110 2343 2400 (2^10) 0 37 (7109,5517793336) := adv 10 11 36 37 (6925,5177561578) (7109,5517793336) [(36,12773,20208)] q10_36
abbrev q10_38 : QI 30110134441897 31110 2343 2400 (2^10) 0 38 (7293,5861277885) := adv 10 11 37 38 (7109,5517793336) (7293,5861277885) [(37,12437,19933)] q10_37
abbrev q10_39 : QI 30110134441897 31110 2343 2400 (2^10) 0 39 (7468,6207077782) := adv 10 11 38 39 (7293,5861277885) (7468,6207077782) [(38,12118,19669)] q10_38
abbrev q10_40 : QI 30110134441897 31110 2343 2400 (2^10) 0 40 (7653,6553853772) := adv 10 11 39 40 (7468,6207077782) (7653,6553853772) [(39,11815,19415)] q10_39
abbrev q10_41 : QI 30110134441897 31110 2343 2400 (2^10) 0 41 (7831,6902660313) := adv 10 11 40 41 (7653,6553853772) (7831,6902660313) [(40,11527,19171)] q10_40
abbrev q10_42 : QI 30110134441897 31110 2343 2400 (2^10) 0 42 (8007,7250189868) := adv 10 11 41 42 (7831,6902660313) (8007,7250189868) [(41,11252,18935)] q10_41
abbrev q10_43 : QI 30110134441897 31110 2343 2400 (2^10) 0 43 (8192,7597161017) := adv 10 11 42 43 (8007,7250189868) (8192,7597161017) [(42,10991,18709)] q10_42
abbrev q10_44 : QI 30110134441897 31110 2343 2400 (2^10) 0 44 (8371,7943359333) := adv 10 11 43 44 (8192,7597161017) (8371,7943359333) [(43,10741,18490)] q10_43
abbrev q10_45 : QI 30110134441897 31110 2343 2400 (2^10) 0 45 (8543,8289472812) := adv 10 11 44 45 (8371,7943359333) (8543,8289472812) [(44,10502,18278)] q10_44
abbrev q10_46 : QI 30110134441897 31110 2343 2400 (2^10) 0 46 (8731,8632923515) := adv 10 11 45 46 (8543,8289472812) (8731,8632923515) [(45,10274,18074)] q10_45
abbrev q10_47 : QI 30110134441897 31110 2343 2400 (2^10) 0 47 (8915,8978439298) := adv 10 11 46 47 (8731,8632923515) (8915,8978439298) [(46,10055,17877)] q10_46
abbrev q10_48 : QI 30110134441897 31110 2343 2400 (2^10) 0 48 (9083,9322466371) := adv 10 11 47 48 (8915,8978439298) (9083,9322466371) [(47,9846,17685)] q10_47
abbrev q10_49 : QI 30110134441897 31110 2343 2400 (2^10) 0 49 (9262,9665823890) := adv 10 11 48 49 (9083,9322466371) (9262,9665823890) [(48,9645,17500)] q10_48
abbrev q10_50 : QI 30110134441897 31110 2343 2400 (2^10) 0 50 (9449,10009865475) := adv 10 11 49 50 (9262,9665823890) (9449,10009865475) [(49,9452,17321)] q10_49
abbrev q10_51 : QI 30110134441897 31110 2343 2400 (2^10) 0 51 (9615,10352146398) := adv 10 11 50 51 (9449,10009865475) (9615,10352146398) [(50,9267,17147)] q10_50
abbrev q10_52 : QI 30110134441897 31110 2343 2400 (2^10) 0 52 (9795,10695603342) := adv 10 11 51 52 (9615,10352146398) (9795,10695603342) [(51,9089,16978)] q10_51
abbrev q10_53 : QI 30110134441897 31110 2343 2400 (2^10) 0 53 (9968,11037192034) := adv 10 11 52 53 (9795,10695603342) (9968,11037192034) [(52,8917,16814)] q10_52
abbrev q10_54 : QI 30110134441897 31110 2343 2400 (2^10) 0 54 (10143,11377402153) := adv 10 11 53 54 (9968,11037192034) (10143,11377402153) [(53,8752,16654)] q10_53
abbrev q10_55 : QI 30110134441897 31110 2343 2400 (2^10) 0 55 (10318,11719604502) := adv 10 11 54 55 (10143,11377402153) (10318,11719604502) [(54,8593,16499)] q10_54
abbrev q10_56 : QI 30110134441897 31110 2343 2400 (2^10) 0 56 (10490,12060515332) := adv 10 11 55 56 (10318,11719604502) (10490,12060515332) [(55,8439,16349)] q10_55
abbrev q10_57 : QI 30110134441897 31110 2343 2400 (2^10) 0 57 (10665,12397612338) := adv 10 11 56 57 (10490,12060515332) (10665,12397612338) [(56,8291,16202)] q10_56
abbrev q10_58 : QI 30110134441897 31110 2343 2400 (2^10) 0 58 (10840,12733961049) := adv 10 11 57 58 (10665,12397612338) (10840,12733961049) [(57,8149,16059)] q10_57
abbrev q10_59 : QI 30110134441897 31110 2343 2400 (2^10) 0 59 (11015,13070255689) := adv 10 11 58 59 (10840,12733961049) (11015,13070255689) [(58,8010,15920)] q10_58
abbrev q10_60 : QI 30110134441897 31110 2343 2400 (2^10) 0 60 (11198,13403729590) := adv 10 11 59 60 (11015,13070255689) (11198,13403729590) [(59,7877,15785)] q10_59
abbrev q10_61 : QI 30110134441897 31110 2343 2400 (2^10) 0 61 (11373,13735978889) := adv 10 11 60 61 (11198,13403729590) (11373,13735978889) [(60,7748,15653)] q10_60
abbrev q10_62 : QI 30110134441897 31110 2343 2400 (2^10) 0 62 (11544,14065950636) := adv 10 11 61 62 (11373,13735978889) (11544,14065950636) [(61,7623,15524)] q10_61
abbrev q10_63 : QI 30110134441897 31110 2343 2400 (2^10) 0 63 (11723,14396065738) := adv 10 11 62 63 (11544,14065950636) (11723,14396065738) [(62,7502,15398)] q10_62
abbrev q10_64 : QI 30110134441897 31110 2343 2400 (2^10) 0 64 (11895,14726889353) := adv 10 11 63 64 (11723,14396065738) (11895,14726889353) [(63,7385,15275)] q10_63
abbrev q10_65 : QI 30110134441897 31110 2343 2400 (2^10) 0 65 (12069,15053827426) := adv 10 11 64 65 (11895,14726889353) (12069,15053827426) [(64,7271,15156)] q10_64
abbrev q10_66 : QI 30110134441897 31110 2343 2400 (2^10) 0 66 (12233,15379424761) := adv 10 11 65 66 (12069,15053827426) (12233,15379424761) [(65,7161,15038)] q10_65
abbrev q10_67 : QI 30110134441897 31110 2343 2400 (2^10) 0 67 (12421,15702905022) := adv 10 11 66 67 (12233,15379424761) (12421,15702905022) [(66,7054,14924)] q10_66
abbrev q10_68 : QI 30110134441897 31110 2343 2400 (2^10) 0 68 (12585,16025570105) := adv 10 11 67 68 (12421,15702905022) (12585,16025570105) [(67,6950,14812)] q10_67
abbrev q10_69 : QI 30110134441897 31110 2343 2400 (2^10) 0 69 (12769,16345899758) := adv 10 11 68 69 (12585,16025570105) (12769,16345899758) [(68,6850,14703)] q10_68
abbrev q10_70 : QI 30110134441897 31110 2343 2400 (2^10) 0 70 (12933,16666139703) := adv 10 11 69 70 (12769,16345899758) (12933,16666139703) [(69,6752,14596)] q10_69
abbrev q10_71 : QI 30110134441897 31110 2343 2400 (2^10) 0 71 (13096,16984949437) := adv 10 11 70 71 (12933,16666139703) (13096,16984949437) [(70,6657,14491)] q10_70
abbrev q10_72 : QI 30110134441897 31110 2343 2400 (2^10) 0 72 (13275,17301158342) := adv 10 11 71 72 (13096,16984949437) (13275,17301158342) [(71,6564,14389)] q10_71
abbrev q10_73 : QI 30110134441897 31110 2343 2400 (2^10) 0 73 (13451,17617793513) := adv 10 11 72 73 (13275,17301158342) (13451,17617793513) [(72,6474,14289)] q10_72
abbrev q10_74 : QI 30110134441897 31110 2343 2400 (2^10) 0 74 (13626,17931966284) := adv 10 11 73 74 (13451,17617793513) (13626,17931966284) [(73,6387,14191)] q10_73
abbrev q10_75 : QI 30110134441897 31110 2343 2400 (2^10) 0 75 (13803,18243806842) := adv 10 11 74 75 (13626,17931966284) (13803,18243806842) [(74,6302,14094)] q10_74
abbrev q10_76 : QI 30110134441897 31110 2343 2400 (2^10) 0 76 (13971,18555193857) := adv 10 11 75 76 (13803,18243806842) (13971,18555193857) [(75,6219,14000)] q10_75
abbrev q10_77 : QI 30110134441897 31110 2343 2400 (2^10) 0 77 (14141,18866414386) := adv 10 11 76 77 (13971,18555193857) (14141,18866414386) [(76,6138,13908)] q10_76
abbrev q10_78 : QI 30110134441897 31110 2343 2400 (2^10) 0 78 (14306,19175959822) := adv 10 11 77 78 (14141,18866414386) (14306,19175959822) [(77,6059,13817)] q10_77
abbrev q10_79 : QI 30110134441897 31110 2343 2400 (2^10) 0 79 (14479,19484535557) := adv 10 11 78 79 (14306,19175959822) (14479,19484535557) [(78,5983,13728)] q10_78
abbrev q10_80 : QI 30110134441897 31110 2343 2400 (2^10) 0 80 (14643,19788801529) := adv 10 11 79 80 (14479,19484535557) (14643,19788801529) [(79,5908,13641)] q10_79
abbrev q10_81 : QI 30110134441897 31110 2343 2400 (2^10) 0 81 (14811,20092733805) := adv 10 11 80 81 (14643,19788801529) (14811,20092733805) [(80,5835,13555)] q10_80
abbrev q10_82 : QI 30110134441897 31110 2343 2400 (2^10) 0 82 (14978,20396592702) := adv 10 11 81 82 (14811,20092733805) (14978,20396592702) [(81,5764,13471)] q10_81
abbrev q10_83 : QI 30110134441897 31110 2343 2400 (2^10) 0 83 (15139,20698085441) := adv 10 11 82 83 (14978,20396592702) (15139,20698085441) [(82,5694,13389)] q10_82
abbrev q10_84 : QI 30110134441897 31110 2343 2400 (2^10) 0 84 (15314,20998490397) := adv 10 11 83 84 (15139,20698085441) (15314,20998490397) [(83,5627,13308)] q10_83
abbrev q10_85 : QI 30110134441897 31110 2343 2400 (2^10) 0 85 (15487,21298618183) := adv 10 11 84 85 (15314,20998490397) (15487,21298618183) [(84,5560,13229)] q10_84
abbrev q10_86 : QI 30110134441897 31110 2343 2400 (2^10) 0 86 (15647,21596328583) := adv 10 11 85 86 (15487,21298618183) (15647,21596328583) [(85,5496,13151)] q10_85
abbrev q10_87 : QI 30110134441897 31110 2343 2400 (2^10) 0 87 (15817,21892361212) := adv 10 11 86 87 (15647,21596328583) (15817,21892361212) [(86,5433,13074)] q10_86
abbrev q10_88 : QI 30110134441897 31110 2343 2400 (2^10) 0 88 (16001,22189872130) := adv 10 11 87 88 (15817,21892361212) (16001,22189872130) [(87,5371,12999)] q10_87
abbrev q10_89 : QI 30110134441897 31110 2343 2400 (2^10) 0 89 (16163,22484865455) := adv 10 11 88 89 (16001,22189872130) (16163,22484865455) [(88,5310,12925)] q10_88
abbrev q10_90 : QI 30110134441897 31110 2343 2400 (2^10) 0 90 (16334,22778195547) := adv 10 11 89 90 (16163,22484865455) (16334,22778195547) [(89,5251,12852)] q10_89
abbrev q10_91 : QI 30110134441897 31110 2343 2400 (2^10) 0 91 (16513,23069737913) := adv 10 11 90 91 (16334,22778195547) (16513,23069737913) [(90,5194,12780)] q10_90
abbrev q10_92 : QI 30110134441897 31110 2343 2400 (2^10) 0 92 (16676,23360346080) := adv 10 11 91 92 (16513,23069737913) (16676,23360346080) [(91,5137,12710)] q10_91
abbrev q10_93 : QI 30110134441897 31110 2343 2400 (2^10) 0 93 (16844,23648910320) := adv 10 11 92 93 (16676,23360346080) (16844,23648910320) [(92,5082,12640)] q10_92
abbrev q10_94 : QI 30110134441897 31110 2343 2400 (2^10) 0 94 (17013,23937140514) := adv 10 11 93 94 (16844,23648910320) (17013,23937140514) [(93,5028,12572)] q10_93
abbrev q10_95 : QI 30110134441897 31110 2343 2400 (2^10) 0 95 (17180,24222350946) := adv 10 11 94 95 (17013,23937140514) (17180,24222350946) [(94,4975,12505)] q10_94
abbrev q10_96 : QI 30110134441897 31110 2343 2400 (2^10) 0 96 (17348,24507407996) := adv 10 11 95 96 (17180,24222350946) (17348,24507407996) [(95,4923,12439)] q10_95
abbrev q10_97 : QI 30110134441897 31110 2343 2400 (2^10) 0 97 (17521,24792615570) := adv 10 11 96 97 (17348,24507407996) (17521,24792615570) [(96,4873,12374)] q10_96
abbrev q10_98 : QI 30110134441897 31110 2343 2400 (2^10) 0 98 (17682,25077256858) := adv 10 11 97 98 (17521,24792615570) (17682,25077256858) [(97,4823,12310)] q10_97
abbrev q10_99 : QI 30110134441897 31110 2343 2400 (2^10) 0 99 (17849,25358637612) := adv 10 11 98 99 (17682,25077256858) (17849,25358637612) [(98,4774,12247)] q10_98
abbrev q10_100 : QI 30110134441897 31110 2343 2400 (2^10) 0 100 (18011,25638246784) := adv 10 11 99 100 (17849,25358637612) (18011,25638246784) [(99,4726,12185)] q10_99
abbrev q10_101 : QI 30110134441897 31110 2343 2400 (2^10) 0 101 (18179,25916257604) := adv 10 11 100 101 (18011,25638246784) (18179,25916257604) [(100,4680,12124)] q10_100
abbrev q10_102 : QI 30110134441897 31110 2343 2400 (2^10) 0 102 (18354,26195506734) := adv 10 11 101 102 (18179,25916257604) (18354,26195506734) [(101,4634,12064)] q10_101
abbrev q10_104 : QI 30110134441897 31110 2343 2400 (2^10) 0 104 (18689,26745071249) := adv 10 11 102 104 (18354,26195506734) (18689,26745071249) [(102,4589,12005),(103,4545,11946)] q10_102
abbrev q10_106 : QI 30110134441897 31110 2343 2400 (2^10) 0 106 (19014,27292640072) := adv 10 11 104 106 (18689,26745071249) (19014,27292640072) [(104,4501,11889),(105,4459,11832)] q10_104
abbrev q10_108 : QI 30110134441897 31110 2343 2400 (2^10) 0 108 (19353,27835597117) := adv 10 11 106 108 (19014,27292640072) (19353,27835597117) [(106,4417,11776),(107,4376,11721)] q10_106
abbrev q10_110 : QI 30110134441897 31110 2343 2400 (2^10) 0 110 (19687,28372418443) := adv 10 11 108 110 (19353,27835597117) (19687,28372418443) [(108,4336,11667),(109,4297,11613)] q10_108
abbrev q10_112 : QI 30110134441897 31110 2343 2400 (2^10) 0 112 (20023,28904642781) := adv 10 11 110 112 (19687,28372418443) (20023,28904642781) [(110,4258,11560),(111,4220,11508)] q10_110
abbrev q10_114 : QI 30110134441897 31110 2343 2400 (2^10) 0 114 (20353,29432584883) := adv 10 11 112 114 (20023,28904642781) (20353,29432584883) [(112,4183,11456),(113,4146,11405)] q10_112
abbrev q10_116 : QI 30110134441897 31110 2343 2400 (2^10) 0 116 (20666,29957024696) := adv 10 11 114 116 (20353,29432584883) (20666,29957024696) [(114,4110,11355),(115,4075,11306)] q10_114
abbrev q10_118 : QI 30110134441897 31110 2343 2400 (2^10) 0 118 (21003,30474943838) := adv 10 11 116 118 (20666,29957024696) (21003,30474943838) [(116,4040,11257),(117,4005,11209)] q10_116
abbrev q10_120 : QI 30110134441897 31110 2343 2400 (2^10) 0 120 (21339,30989270008) := adv 10 11 118 120 (21003,30474943838) (21339,30989270008) [(118,3972,11161),(119,3939,11114)] q10_118
abbrev q10_122 : QI 30110134441897 31110 2343 2400 (2^10) 0 122 (21675,31502450992) := adv 10 11 120 122 (21339,30989270008) (21675,31502450992) [(120,3906,11068),(121,3874,11022)] q10_120
abbrev q10_124 : QI 30110134441897 31110 2343 2400 (2^10) 0 124 (22002,32010300046) := adv 10 11 122 124 (21675,31502450992) (22002,32010300046) [(122,3843,10977),(123,3812,10932)] q10_122
abbrev q10_126 : QI 30110134441897 31110 2343 2400 (2^10) 0 126 (22322,32514061367) := adv 10 11 124 126 (22002,32010300046) (22322,32514061367) [(124,3781,10888),(125,3751,10844)] q10_124
abbrev q10_128 : QI 30110134441897 31110 2343 2400 (2^10) 0 128 (22644,33011139339) := adv 10 11 126 128 (22322,32514061367) (22644,33011139339) [(126,3722,10801),(127,3693,10758)] q10_126
abbrev q10_130 : QI 30110134441897 31110 2343 2400 (2^10) 0 130 (22976,33508436997) := adv 10 11 128 130 (22644,33011139339) (22976,33508436997) [(128,3664,10716),(129,3636,10675)] q10_128
abbrev q10_132 : QI 30110134441897 31110 2343 2400 (2^10) 0 132 (23316,34001397860) := adv 10 11 130 132 (22976,33508436997) (23316,34001397860) [(130,3608,10634),(131,3581,10593)] q10_130
abbrev q10_134 : QI 30110134441897 31110 2343 2400 (2^10) 0 134 (23636,34490558737) := adv 10 11 132 134 (23316,34001397860) (23636,34490558737) [(132,3554,10553),(133,3527,10513)] q10_132
abbrev q10_136 : QI 30110134441897 31110 2343 2400 (2^10) 0 136 (23962,34976771079) := adv 10 11 134 136 (23636,34490558737) (23962,34976771079) [(134,3501,10474),(135,3475,10435)] q10_134
abbrev q10_139 : QI 30110134441897 31110 2343 2400 (2^10) 0 139 (24456,35700696522) := adv 10 11 136 139 (23962,34976771079) (24456,35700696522) [(136,3450,10396),(137,3425,10358),(138,3400,10321)] q10_136
abbrev q10_142 : QI 30110134441897 31110 2343 2400 (2^10) 0 142 (24937,36415634504) := adv 10 11 139 142 (24456,35700696522) (24937,36415634504) [(139,3376,10284),(140,3352,10247),(141,3329,10210)] q10_139
abbrev q10_145 : QI 30110134441897 31110 2343 2400 (2^10) 0 145 (25412,37124115079) := adv 10 11 142 145 (24937,36415634504) (25412,37124115079) [(142,3305,10174),(143,3282,10139),(144,3260,10103)] q10_142
abbrev q10_148 : QI 30110134441897 31110 2343 2400 (2^10) 0 148 (25892,37824189894) := adv 10 11 145 148 (25412,37124115079) (25892,37824189894) [(145,3237,10068),(146,3215,10034),(147,3194,10000)] q10_145
abbrev q10_151 : QI 30110134441897 31110 2343 2400 (2^10) 0 151 (26385,38516656017) := adv 10 11 148 151 (25892,37824189894) (26385,38516656017) [(148,3172,9966),(149,3151,9932),(150,3130,9899)] q10_148
abbrev q10_154 : QI 30110134441897 31110 2343 2400 (2^10) 0 154 (26867,39201070097) := adv 10 11 151 154 (26385,38516656017) (26867,39201070097) [(151,3110,9866),(152,3089,9834),(153,3069,9802)] q10_151
abbrev q10_157 : QI 30110134441897 31110 2343 2400 (2^10) 0 157 (27374,39874673776) := adv 10 11 154 157 (26867,39201070097) (27374,39874673776) [(154,3049,9770),(155,3030,9738),(156,3011,9707)] q10_154
abbrev q10_160 : QI 30110134441897 31110 2343 2400 (2^10) 0 160 (27867,40543255910) := adv 10 11 157 160 (27374,39874673776) (27867,40543255910) [(157,2992,9676),(158,2973,9645),(159,2954,9615)] q10_157
abbrev q10_163 : QI 30110134441897 31110 2343 2400 (2^10) 0 163 (28353,41204568958) := adv 10 11 160 163 (27867,40543255910) (28353,41204568958) [(160,2936,9585),(161,2918,9555),(162,2900,9525)] q10_160
abbrev q10_166 : QI 30110134441897 31110 2343 2400 (2^10) 0 166 (28825,41857106920) := adv 10 11 163 166 (28353,41204568958) (28825,41857106920) [(163,2882,9496),(164,2865,9467),(165,2847,9438)] q10_163
abbrev q10_170 : QI 30110134441897 31110 2343 2400 (2^10) 0 170 (29472,42716447649) := adv 10 11 166 170 (28825,41857106920) (29472,42716447649) [(166,2830,9410),(167,2814,9382),(168,2797,9354),(169,2780,9326)] q10_166
abbrev q10_174 : QI 30110134441897 31110 2343 2400 (2^10) 0 174 (30124,43570030659) := adv 10 11 170 174 (29472,42716447649) (30124,43570030659) [(170,2764,9299),(171,2748,9271),(172,2732,9244),(173,2717,9218)] q10_170
abbrev q10_178 : QI 30110134441897 31110 2343 2400 (2^10) 0 178 (30751,44413342185) := adv 10 11 174 178 (30124,43570030659) (30751,44413342185) [(174,2701,9191),(175,2686,9165),(176,2670,9139),(177,2655,9113)] q10_174
abbrev q10_182 : QI 30110134441897 31110 2343 2400 (2^10) 0 182 (31369,45251098590) := adv 10 11 178 182 (30751,44413342185) (31369,45251098590) [(178,2641,9087),(179,2626,9062),(180,2611,9037),(181,2597,9012)] q10_178
abbrev q10_186 : QI 30110134441897 31110 2343 2400 (2^10) 0 186 (32010,46074478983) := adv 10 11 182 186 (31369,45251098590) (32010,46074478983) [(182,2583,8987),(183,2569,8962),(184,2555,8938),(185,2541,8914)] q10_182
abbrev q10_190 : QI 30110134441897 31110 2343 2400 (2^10) 0 190 (32639,46889019971) := adv 10 11 186 190 (32010,46074478983) (32639,46889019971) [(186,2528,8890),(187,2514,8866),(188,2501,8842),(189,2488,8819)] q10_186
abbrev q10_194 : QI 30110134441897 31110 2343 2400 (2^10) 0 194 (33291,47690990549) := adv 10 11 190 194 (32639,46889019971) (33291,47690990549) [(190,2475,8796),(191,2462,8773),(192,2449,8750),(193,2437,8727)] q10_190
abbrev q10_199 : QI 30110134441897 31110 2343 2400 (2^10) 0 199 (34058,48676090145) := adv 10 11 194 199 (33291,47690990549) (34058,48676090145) [(194,2424,8704),(195,2412,8682),(196,2399,8660),(197,2387,8638),(198,2375,8616)] q10_194
abbrev q10_204 : QI 30110134441897 31110 2343 2400 (2^10) 0 204 (34857,49648921217) := adv 10 11 199 204 (34058,48676090145) (34857,49648921217) [(199,2363,8594),(200,2352,8573),(201,2343,8551),(202,2343,8530),(203,2343,8509)] q10_199
abbrev q10_208 : QI 30110134441897 31110 2343 2400 (2^10) 0 208 (35495,50409789609) := adv 10 11 204 208 (34857,49648921217) (35495,50409789609) [(204,2343,8488),(205,2343,8468),(206,2343,8447),(207,2343,8427)] q10_204
theorem c12_52 : QI 30110134441897 31110 2343 2400 (2^12) 0 52 (35495,50409789609) := cv (h := q10_208)
abbrev q12_53 : QI 30110134441897 31110 2343 2400 (2^12) 0 53 (36137,51148644953) := adv 12 13 52 53 (35495,50409789609) (36137,51148644953) [(52,2343,8406)] c12_52
abbrev q12_54 : QI 30110134441897 31110 2343 2400 (2^12) 0 54 (36770,51872713397) := adv 12 13 53 54 (36137,51148644953) (36770,51872713397) [(53,2343,8327)] q12_53
abbrev q12_55 : QI 30110134441897 31110 2343 2400 (2^12) 0 55 (37401,52574121437) := adv 12 13 54 55 (36770,51872713397) (37401,52574121437) [(54,2343,8249)] q12_54
abbrev q12_56 : QI 30110134441897 31110 2343 2400 (2^12) 0 56 (38012,53258283582) := adv 12 13 55 56 (37401,52574121437) (38012,53258283582) [(55,2343,8174)] q12_55
abbrev q12_57 : QI 30110134441897 31110 2343 2400 (2^12) 0 57 (38624,53930078377) := adv 12 13 56 57 (38012,53258283582) (38624,53930078377) [(56,2343,8101)] q12_56
abbrev q12_58 : QI 30110134441897 31110 2343 2400 (2^12) 0 58 (39271,54582552999) := adv 12 13 57 58 (38624,53930078377) (39271,54582552999) [(57,2343,8029)] q12_57
abbrev q12_59 : QI 30110134441897 31110 2343 2400 (2^12) 0 59 (39908,55220400683) := adv 12 13 58 59 (39271,54582552999) (39908,55220400683) [(58,2343,7960)] q12_58
abbrev q12_60 : QI 30110134441897 31110 2343 2400 (2^12) 0 60 (40527,55846454357) := adv 12 13 59 60 (39908,55220400683) (40527,55846454357) [(59,2343,7892)] q12_59
abbrev q12_62 : QI 30110134441897 31110 2343 2400 (2^12) 0 62 (41776,57049270912) := adv 12 13 60 62 (40527,55846454357) (41776,57049270912) [(60,2343,7826),(61,2343,7761)] q12_60
abbrev q12_64 : QI 30110134441897 31110 2343 2400 (2^12) 0 64 (43034,58204690964) := adv 12 13 62 64 (41776,57049270912) (43034,58204690964) [(62,2343,7699),(63,2343,7637)] q12_62
abbrev q12_66 : QI 30110134441897 31110 2343 2400 (2^12) 0 66 (44266,59307121500) := adv 12 13 64 66 (43034,58204690964) (44266,59307121500) [(64,2343,7577),(65,2343,7519)] q12_64
abbrev q12_68 : QI 30110134441897 31110 2343 2400 (2^12) 0 68 (45502,60367261921) := adv 12 13 66 68 (44266,59307121500) (45502,60367261921) [(66,2343,7462),(67,2343,7406)] q12_66
abbrev q12_70 : QI 30110134441897 31110 2343 2400 (2^12) 0 70 (46732,61381027843) := adv 12 13 68 70 (45502,60367261921) (46732,61381027843) [(68,2343,7351),(69,2343,7298)] q12_68
abbrev q12_72 : QI 30110134441897 31110 2343 2400 (2^12) 0 72 (47984,62357393895) := adv 12 13 70 72 (46732,61381027843) (47984,62357393895) [(70,2343,7245),(71,2343,7194)] q12_70
abbrev q12_75 : QI 30110134441897 31110 2343 2400 (2^12) 0 75 (49829,63746076054) := adv 12 13 72 75 (47984,62357393895) (49829,63746076054) [(72,2343,7144),(73,2343,7095),(74,2343,7047)] q12_72
abbrev q12_78 : QI 30110134441897 31110 2343 2400 (2^12) 0 78 (51643,65060961781) := adv 12 13 75 78 (49829,63746076054) (51643,65060961781) [(75,2343,7000),(76,2343,6953),(77,2343,6908)] q12_75
abbrev q12_81 : QI 30110134441897 31110 2343 2400 (2^12) 0 81 (53472,66302407558) := adv 12 13 78 81 (51643,65060961781) (53472,66302407558) [(78,2343,6864),(79,2343,6820),(80,2343,6777)] q12_78
abbrev q12_85 : QI 30110134441897 31110 2343 2400 (2^12) 0 85 (55921,67857079881) := adv 12 13 81 85 (53472,66302407558) (55921,67857079881) [(81,2343,6735),(82,2343,6694),(83,2343,6654),(84,2343,6614)] q12_81
abbrev q12_89 : QI 30110134441897 31110 2343 2400 (2^12) 0 89 (58364,69313481802) := adv 12 13 85 89 (55921,67857079881) (58364,69313481802) [(85,2343,6575),(86,2343,6537),(87,2343,6499),(88,2343,6462)] q12_85
abbrev q12_94 : QI 30110134441897 31110 2343 2400 (2^12) 0 94 (61381,71004887174) := adv 12 13 89 94 (58364,69313481802) (61381,71004887174) [(89,2343,6425),(90,2343,6390),(91,2343,6354),(92,2343,6320),(93,2343,6286)] q12_89
abbrev q12_100 : QI 30110134441897 31110 2343 2400 (2^12) 0 100 (64992,72866984505) := adv 12 13 94 100 (61381,71004887174) (64992,72866984505) [(94,2343,6252),(95,2343,6219),(96,2343,6187),(97,2343,6155),(98,2343,6123),(99,2343,6092)] q12_94
abbrev q12_107 : QI 30110134441897 31110 2343 2400 (2^12) 0 107 (69215,74836495072) := adv 12 13 100 107 (64992,72866984505) (69215,74836495072) [(100,2343,6062),(101,2343,6032),(102,2343,6002),(103,2343,5973),(104,2343,5944),(105,2343,5916),(106,2343,5888)] q12_100
abbrev q12_108 : QI 30110134441897 31110 2343 2400 (2^12) 0 108 (69813,75105158897) := adv 12 13 107 108 (69215,74836495072) (69813,75105158897) [(107,2343,5860)] q12_107
theorem c13_54 : QI 30110134441897 31110 2343 2400 (2^13) 0 54 (69813,75105158897) := cv (h := q12_108)
abbrev q13_58 : QI 30110134441897 31110 2343 2400 (2^13) 0 58 (74572,77102397888) := adv 13 14 54 58 (69813,75105158897) (74572,77102397888) [(54,2343,5833),(55,2343,5779),(56,2343,5728),(57,2343,5677)] c13_54
abbrev q13_63 : QI 30110134441897 31110 2343 2400 (2^13) 0 63 (80488,79321173955) := adv 13 14 58 63 (74572,77102397888) (80488,79321173955) [(58,2343,5628),(59,2343,5580),(60,2343,5533),(61,2343,5488),(62,2343,5443)] q13_58
abbrev q13_69 : QI 30110134441897 31110 2343 2400 (2^13) 0 69 (87561,81637131544) := adv 13 14 63 69 (80488,79321173955) (87561,81637131544) [(63,2343,5400),(64,2343,5358),(65,2343,5316),(66,2343,5276),(67,2343,5236),(68,2343,5198)] q13_63
abbrev q13_77 : QI 30110134441897 31110 2343 2400 (2^13) 0 77 (96935,84282287594) := adv 13 14 69 77 (87561,81637131544) (96935,84282287594) [(69,2343,5160),(70,2343,5123),(71,2343,5087),(72,2343,5051),(73,2343,5016),(74,2343,4982),(75,2343,4949),(76,2343,4916)] q13_69
abbrev q13_85 : QI 30110134441897 31110 2343 2400 (2^13) 0 85 (106209,86512303415) := adv 13 14 77 85 (96935,84282287594) (106209,86512303415) [(77,2343,4884),(78,2343,4853),(79,2343,4822),(80,2343,4792),(81,2343,4762),(82,2343,4733),(83,2343,4705),(84,2343,4676)] q13_77
abbrev q13_93 : QI 30110134441897 31110 2343 2400 (2^13) 0 93 (115486,88403037556) := adv 13 14 85 93 (106209,86512303415) (115486,88403037556) [(85,2343,4649),(86,2343,4622),(87,2343,4595),(88,2343,4569),(89,2343,4543),(90,2343,4518),(91,2343,4493),(92,2343,4468)] q13_85
abbrev q13_101 : QI 30110134441897 31110 2343 2400 (2^13) 0 101 (124616,90030986833) := adv 13 14 93 101 (115486,88403037556) (124616,90030986833) [(93,2343,4444),(94,2343,4421),(95,2343,4397),(96,2343,4374),(97,2343,4352),(98,2343,4329),(99,2343,4308),(100,2343,4286)] q13_93
abbrev q13_109 : QI 30110134441897 31110 2343 2400 (2^13) 0 109 (133729,91442599449) := adv 13 14 101 109 (124616,90030986833) (133729,91442599449) [(101,2343,4265),(102,2343,4244),(103,2343,4223),(104,2343,4203),(105,2343,4183),(106,2343,4163),(107,2343,4143),(108,2343,4124)] q13_101
abbrev q13_117 : QI 30110134441897 31110 2343 2400 (2^13) 0 117 (142854,92682612469) := adv 13 14 109 117 (133729,91442599449) (142854,92682612469) [(109,2343,4105),(110,2343,4086),(111,2343,4068),(112,2343,4050),(113,2343,4032),(114,2343,4014),(115,2343,3997),(116,2343,3979)] q13_109
abbrev q13_125 : QI 30110134441897 31110 2343 2400 (2^13) 0 125 (151896,93773012064) := adv 13 14 117 125 (142854,92682612469) (151896,93773012064) [(117,2343,3962),(118,2343,3945),(119,2343,3929),(120,2343,3912),(121,2343,3896),(122,2343,3880),(123,2343,3864),(124,2343,3849)] q13_117
abbrev q13_133 : QI 30110134441897 31110 2343 2400 (2^13) 0 133 (160905,94724214209) := adv 13 14 125 133 (151896,93773012064) (160905,94724214209) [(125,2343,3833),(126,2343,3818),(127,2343,3803),(128,2343,3788),(129,2343,3773),(130,2343,3759),(131,2343,3745),(132,2343,3730)] q13_125
abbrev q13_134 : QI 30110134441897 31110 2343 2400 (2^13) 0 134 (162017,94837714418) := adv 13 14 133 134 (160905,94724214209) (162017,94837714418) [(133,2343,3716)] q13_133
theorem c14_67 : QI 30110134441897 31110 2343 2400 (2^14) 0 67 (162017,94837714418) := cv (h := q13_134)
abbrev q14_75 : QI 30110134441897 31110 2343 2400 (2^14) 0 75 (179841,96400544020) := adv 14 15 67 75 (162017,94837714418) (179841,96400544020) [(67,2343,3702),(68,2343,3675),(69,2343,3648),(70,2343,3622),(71,2343,3597),(72,2343,3571),(73,2343,3547),(74,2343,3523)] c14_67
abbrev q14_83 : QI 30110134441897 31110 2343 2400 (2^14) 0 83 (197651,97639186163) := adv 14 15 75 83 (179841,96400544020) (197651,97639186163) [(75,2343,3499),(76,2343,3476),(77,2343,3454),(78,2343,3431),(79,2343,3409),(80,2343,3388),(81,2343,3367),(82,2343,3347)] q14_75
abbrev q14_91 : QI 30110134441897 31110 2343 2400 (2^14) 0 91 (215238,98627191740) := adv 14 15 83 91 (197651,97639186163) (215238,98627191740) [(83,2343,3326),(84,2343,3306),(85,2343,3287),(86,2343,3268),(87,2343,3249),(88,2343,3230),(89,2343,3212),(90,2343,3194)] q14_83
abbrev q14_99 : QI 30110134441897 31110 2343 2400 (2^14) 0 99 (232826,99424413824) := adv 14 15 91 99 (215238,98627191740) (232826,99424413824) [(91,2343,3177),(92,2343,3159),(93,2343,3142),(94,2343,3126),(95,2343,3109),(96,2343,3093),(97,2343,3077),(98,2343,3061)] q14_91
abbrev q14_107 : QI 30110134441897 31110 2343 2400 (2^14) 0 107 (250206,100050045860) := adv 14 15 99 107 (232826,99424413824) (250206,100050045860) [(99,2343,3046),(100,2343,3030),(101,2343,3015),(102,2343,3000),(103,2343,2986),(104,2343,2971),(105,2343,2957),(106,2343,2943)] q14_99
abbrev q14_115 : QI 30110134441897 31110 2343 2400 (2^14) 0 115 (267552,100533877025) := adv 14 15 107 115 (250206,100050045860) (267552,100533877025) [(107,2343,2929),(108,2343,2916),(109,2343,2902),(110,2343,2889),(111,2343,2876),(112,2343,2863),(113,2343,2851),(114,2343,2838)] q14_107
abbrev q14_123 : QI 30110134441897 31110 2343 2400 (2^14) 0 123 (284806,100908475649) := adv 14 15 115 123 (267552,100533877025) (284806,100908475649) [(115,2343,2826),(116,2343,2814),(117,2343,2801),(118,2343,2790),(119,2343,2778),(120,2343,2766),(121,2343,2755),(122,2343,2743)] q14_115
abbrev q14_131 : QI 30110134441897 31110 2343 2400 (2^14) 0 131 (301995,101200569904) := adv 14 15 123 131 (284806,100908475649) (301995,101200569904) [(123,2343,2732),(124,2343,2721),(125,2343,2710),(126,2343,2700),(127,2343,2689),(128,2343,2678),(129,2343,2668),(130,2343,2658)] q14_123
abbrev q14_139 : QI 30110134441897 31110 2343 2400 (2^14) 0 139 (319137,101418870228) := adv 14 15 131 139 (301995,101200569904) (319137,101418870228) [(131,2343,2647),(132,2343,2637),(133,2343,2627),(134,2343,2618),(135,2343,2608),(136,2343,2598),(137,2343,2589),(138,2343,2579)] q14_131
abbrev q14_147 : QI 30110134441897 31110 2343 2400 (2^14) 0 147 (336180,101578372709) := adv 14 15 139 147 (319137,101418870228) (336180,101578372709) [(139,2343,2570),(140,2343,2561),(141,2343,2552),(142,2343,2543),(143,2343,2534),(144,2343,2525),(145,2343,2516),(146,2343,2508)] q14_139
abbrev q14_155 : QI 30110134441897 31110 2343 2400 (2^14) 0 155 (353254,101659853171) := adv 14 15 147 155 (336180,101578372709) (353254,101659853171) [(147,2343,2499),(148,2343,2491),(149,2343,2482),(150,2343,2474),(151,2343,2466),(152,2343,2458),(153,2343,2450),(154,2343,2442)] q14_147
abbrev q14_163 : QI 30110134441897 31110 2343 2400 (2^14) 0 163 (370208,101709302349) := adv 14 15 155 163 (353254,101659853171) (370208,101709302349) [(155,2343,2434),(156,2343,2426),(157,2343,2418),(158,2343,2411),(159,2343,2403),(160,2343,2395),(161,2343,2388),(162,2343,2381)] q14_155
abbrev q14_168 : QI 30110134441897 31110 2343 2400 (2^14) 0 168 (380757,101717506390) := adv 14 15 163 168 (370208,101709302349) (380757,101717506390) [(163,2343,2373),(164,2343,2366),(165,2343,2359),(166,2343,2352),(167,2343,2345)] q14_163
theorem qfin : C 2688 (380757,101717506390) := cv (h := q14_168)
end H2EI2
end


section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI2
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size2342 : (primes 2342).length = 347 := by decide +kernel
theorem pi2342 : Nat.primeCounting 2342 = 347 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2342
theorem card_S : (Sset 2343 31110).card = 3003 := by
  have h1 : Sset 2343 31110 = Nat.primesLE 31110 \ Nat.primesLE 2342 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 2342 ⊆ Nat.primesLE 31110 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi31110, pi2342]
theorem catI_exact : (∑ r ∈ Sset 2343 31110, Inner r (31110 + 1) 31110 30110134441897) = (-97253575919 : ℤ) := by
  have hU := QI_final H2EI2.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 30110134441897 / r / p ≤ 30110134441897 / 2343 / 2343 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (30110134441897 / r / p + 1) / 2 ≤ 2742446 := by
      have h2 : 30110134441897 / 2343 / 2343 = 5484892 := by decide
      omega
    omega)
  have hc := catI (x := 30110134441897) (y := 31110) (Re := 2343) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi31110] at hc
  have hq := sq_sum 3003 357 3350
  have hU' := (Int.natCast_modEq_iff (n := 0)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 3003, (k : ℤ) * ((k : ℤ) + 357 + 1 - 3350)) = Q at hc hq
  generalize (∑ r ∈ Sset 2343 31110, ∑ p ∈ Pset r 31110, (Fc 2400 (tt 30110134441897 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI2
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
def v2P2 : leafSum 30110134441897 31110 175 2 f2 (posMask 31110 175 (primes 31110)) = 2130071573672 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N2 : leafSum 30110134441897 31110 175 2 f2 (negMask 31110 175 (primes 31110)) = 2100768481309 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_2 : Inner 2 (31110+1) 31110 30110134441897 ≡ 29303092363 [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [v2P2, v2N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P3 : leafSum 30110134441897 31110 175 3 f3 (posMask 31110 175 (primes 31110)) = 839147010056 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N3 : leafSum 30110134441897 31110 175 3 f3 (negMask 31110 175 (primes 31110)) = 836658260140 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_3 : Inner 3 (31110+1) 31110 30110134441897 ≡ 2488749916 [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [v2P3, v2N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P5 : leafSum 30110134441897 31110 175 5 f5 (posMask 31110 175 (primes 31110)) = 400871524750 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N5 : leafSum 30110134441897 31110 175 5 f5 (negMask 31110 175 (primes 31110)) = 417337049747 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_5 : Inner 5 (31110+1) 31110 30110134441897 ≡ (-16465524997 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [v2P5, v2N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P7 : leafSum 30110134441897 31110 175 7 f7 (posMask 31110 175 (primes 31110)) = 232818124934 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N7 : leafSum 30110134441897 31110 175 7 f7 (negMask 31110 175 (primes 31110)) = 261284915806 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_7 : Inner 7 (31110+1) 31110 30110134441897 ≡ (-28466790872 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [v2P7, v2N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P11 : leafSum 30110134441897 31110 175 11 f11 (posMask 31110 175 (primes 31110)) = 135317555420 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N11 : leafSum 30110134441897 31110 175 11 f11 (negMask 31110 175 (primes 31110)) = 169784252949 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_11 : Inner 11 (31110+1) 31110 30110134441897 ≡ (-34466697529 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [v2P11, v2N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P13 : leafSum 30110134441897 31110 175 13 f13 (posMask 31110 175 (primes 31110)) = 95701765408 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N13 : leafSum 30110134441897 31110 175 13 f13 (negMask 31110 175 (primes 31110)) = 137458830122 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_13 : Inner 13 (31110+1) 31110 30110134441897 ≡ (-41757064714 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [v2P13, v2N13] at h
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
theorem identity2 : (Nat.primeCounting 30110134441897 : ℤ) + remaining 30110134441897 31110 5487271 = 119285421455 := by
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  have hr := sum_pi_sub_one 31110 5487271
  rw [hn, pi31110] at hr
  have hr' : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, Nat.primeCounting (p-1)) = 72184320776 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord2, hr', hn]
  change _ + _ + (Nat.primeCounting 5487270 : ℤ) - _ - _ = _
  rw [pi5487270]
  decide
theorem finish2 (h : remaining 30110134441897 31110 5487271 % 5 = 2) :
    Nat.primeCounting 30110134441897 % 5 = 3 := by
  have := identity2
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
namespace W844Large4
abbrev C := Q 30110134441897 31111 5487271 262144 0
theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _
private theorem cut : (3350:ℤ) ≡ (Nat.primeCounting 31110 : ℤ) [ZMOD 0] := by rw [pi31110] <;> rfl
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 31111 ∨ (t ≤ 31111 ∧ 31111 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 30110134441897 31111 5487271 262144 0 2400 3350 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
def state4 : C 4 (152262,0) := advance 0 4 31111 (0,0) (152262,0) state0
def state8 : C 8 (292598,0) := advance 4 4 2049 (152262,0) (292598,0) state4
def state12 : C 12 (428153,18388094295) := advance 8 4 2509 (292598,0) (428153,18388094295) state8
def state16 : C 16 (560814,57011961503) := advance 12 4 2897 (428153,18388094295) (560814,57011961503) state12
def state20 : C 20 (691367,86889270476) := advance 16 4 3239 (560814,57011961503) (691367,86889270476) state16
def state24 : C 24 (820400,111367363758) := advance 20 4 3548 (691367,86889270476) (820400,111367363758) state20
def state28 : C 28 (948002,132026867589) := advance 24 4 3832 (820400,111367363758) (948002,132026867589) state24
def state32 : C 32 (1074522,150004879589) := advance 28 4 4097 (948002,132026867589) (1074522,150004879589) state28
def state36 : C 36 (1200220,165815556518) := advance 32 4 4345 (1074522,150004879589) (1200220,165815556518) state32
def state40 : C 40 (1324881,179947703759) := advance 36 4 4580 (1200220,165815556518) (1324881,179947703759) state36
def state44 : C 44 (1448964,192770196357) := advance 40 4 4803 (1324881,179947703759) (1448964,192770196357) state40
def state48 : C 48 (1572312,204430441961) := advance 44 4 5017 (1448964,192770196357) (1572312,204430441961) state44
def state52 : C 52 (1695067,215297570581) := advance 48 4 5222 (1572312,204430441961) (1695067,215297570581) state48
def state56 : C 56 (1817296,225238016153) := advance 52 4 5419 (1695067,215297570581) (1817296,225238016153) state52
def state60 : C 60 (1939035,234570186625) := advance 56 4 5609 (1817296,225238016153) (1939035,234570186625) state56
def state64 : C 64 (2060340,243232864453) := advance 60 4 5793 (1939035,234570186625) (2060340,243232864453) state60
def state68 : C 68 (2180906,251428283557) := advance 64 4 5971 (2060340,243232864453) (2180906,251428283557) state64
def state72 : C 72 (2301306,259153861559) := advance 68 4 6145 (2180906,251428283557) (2301306,259153861559) state68
def state76 : C 76 (2421558,266525546772) := advance 72 4 6313 (2301306,259153861559) (2421558,266525546772) state72
def state80 : C 80 (2541052,273448043596) := advance 76 4 6477 (2421558,266525546772) (2541052,273448043596) state76
def state84 : C 84 (2660306,280086764495) := advance 80 4 6637 (2541052,273448043596) (2660306,280086764495) state80
def state88 : C 88 (2779456,286383810714) := advance 84 4 6793 (2660306,280086764495) (2779456,286383810714) state84
def state92 : C 92 (2897958,292318304969) := advance 88 4 6946 (2779456,286383810714) (2897958,292318304969) state88
def state96 : C 96 (3016466,298110454196) := advance 92 4 7095 (2897958,292318304969) (3016466,298110454196) state92
def state100 : C 100 (3134563,303700291051) := advance 96 4 7241 (3016466,298110454196) (3134563,303700291051) state96
def state104 : C 104 (3252253,309014718332) := advance 100 4 7385 (3134563,303700291051) (3252253,309014718332) state100
def state108 : C 108 (3369894,314111187687) := advance 104 4 7525 (3252253,309014718332) (3369894,314111187687) state104
def state112 : C 112 (3487305,319111402496) := advance 108 4 7663 (3369894,314111187687) (3487305,319111402496) state108
def state116 : C 116 (3604442,323874270267) := advance 112 4 7799 (3487305,319111402496) (3604442,323874270267) state112
def state120 : C 120 (3721229,328489063366) := advance 116 4 7932 (3604442,323874270267) (3721229,328489063366) state116
def state124 : C 124 (3837846,333077624679) := advance 120 4 8063 (3721229,328489063366) (3837846,333077624679) state120
def state128 : C 128 (3954460,337301662580) := advance 124 4 8193 (3837846,333077624679) (3954460,337301662580) state124
def state132 : C 132 (4070694,341442413945) := advance 128 4 8320 (3954460,337301662580) (4070694,341442413945) state128
def state136 : C 136 (4186802,345602260711) := advance 132 4 8445 (4070694,341442413945) (4186802,345602260711) state132
def state140 : C 140 (4302790,349573993180) := advance 136 4 8568 (4186802,345602260711) (4302790,349573993180) state136
def state144 : C 144 (4418469,353326018133) := advance 140 4 8689 (4302790,349573993180) (4418469,353326018133) state140
def state148 : C 148 (4533927,357169613695) := advance 144 4 8809 (4418469,353326018133) (4533927,357169613695) state144
def state152 : C 152 (4649139,360739627320) := advance 148 4 8928 (4533927,357169613695) (4649139,360739627320) state148
def state156 : C 156 (4764455,364209354920) := advance 152 4 9044 (4649139,360739627320) (4764455,364209354920) state152
def state160 : C 160 (4879457,367658155316) := advance 156 4 9159 (4764455,364209354920) (4879457,367658155316) state156
def state164 : C 164 (4994215,371071597402) := advance 160 4 9273 (4879457,367658155316) (4994215,371071597402) state160
def state168 : C 168 (5108929,374397378166) := advance 164 4 9386 (4994215,371071597402) (5108929,374397378166) state164
def state172 : C 172 (5223387,377602334450) := advance 168 4 9497 (5108929,374397378166) (5223387,377602334450) state168
def state176 : C 176 (5337847,380761959605) := advance 172 4 9606 (5223387,377602334450) (5337847,380761959605) state172
def state180 : C 180 (5452030,383919828955) := advance 176 4 9715 (5337847,380761959605) (5452030,383919828955) state176
def state184 : C 184 (5566279,387045120885) := advance 180 4 9822 (5452030,383919828955) (5566279,387045120885) state180
def state188 : C 188 (5680403,389920398435) := advance 184 4 9929 (5566279,387045120885) (5680403,389920398435) state184
def state192 : C 192 (5794057,392904624329) := advance 188 4 10034 (5680403,389920398435) (5794057,392904624329) state188
def state196 : C 196 (5908001,395638350714) := advance 192 4 10138 (5794057,392904624329) (5908001,395638350714) state192
def state200 : C 200 (6021660,398383357479) := advance 196 4 10241 (5908001,395638350714) (6021660,398383357479) state196
def state204 : C 204 (6135010,401108559601) := advance 200 4 10342 (6021660,398383357479) (6135010,401108559601) state200
def state208 : C 208 (6248634,403728964774) := advance 204 4 10443 (6135010,401108559601) (6248634,403728964774) state204
def state212 : C 212 (6361888,406346687323) := advance 208 4 10543 (6248634,403728964774) (6361888,406346687323) state208
def state216 : C 216 (6475043,409011786844) := advance 212 4 10642 (6361888,406346687323) (6475043,409011786844) state212
def state220 : C 220 (6587798,411514009309) := advance 216 4 10740 (6475043,409011786844) (6587798,411514009309) state216
def state224 : C 224 (6700746,413940046921) := advance 220 4 10837 (6587798,411514009309) (6700746,413940046921) state220
def state228 : C 228 (6813400,416380190412) := advance 224 4 10934 (6700746,413940046921) (6813400,416380190412) state224
def state232 : C 232 (6926078,418841006864) := advance 228 4 11029 (6813400,416380190412) (6926078,418841006864) state228
def state236 : C 236 (7038674,421230300956) := advance 232 4 11124 (6926078,418841006864) (7038674,421230300956) state232
def state240 : C 240 (7151283,423565765493) := advance 236 4 11218 (7038674,421230300956) (7151283,423565765493) state236
def state244 : C 244 (7263659,425750109203) := advance 240 4 11311 (7151283,423565765493) (7263659,425750109203) state240
def state248 : C 248 (7376065,427895325840) := advance 244 4 11403 (7263659,425750109203) (7376065,427895325840) state244
def state252 : C 252 (7488233,430222506359) := advance 248 4 11495 (7376065,427895325840) (7488233,430222506359) state248
def state256 : C 256 (7600204,432388553831) := advance 252 4 11586 (7488233,430222506359) (7600204,432388553831) state252
def state260 : C 260 (7712136,434548452788) := advance 256 4 11676 (7600204,432388553831) (7712136,434548452788) state256
def state264 : C 264 (7824067,436693034221) := advance 260 4 11765 (7712136,434548452788) (7824067,436693034221) state260
def state268 : C 268 (7935914,438718831343) := advance 264 4 11854 (7824067,436693034221) (7935914,438718831343) state264
def state272 : C 272 (8047684,440725553358) := advance 268 4 11942 (7935914,438718831343) (8047684,440725553358) state268
def state276 : C 276 (8159585,442833421357) := advance 272 4 12030 (8047684,440725553358) (8159585,442833421357) state272
def state280 : C 280 (8271079,444904411141) := advance 276 4 12117 (8159585,442833421357) (8271079,444904411141) state276
def state284 : C 284 (8382587,446778556197) := advance 280 4 12203 (8271079,444904411141) (8382587,446778556197) state280
def state288 : C 288 (8493772,448719850334) := advance 284 4 12289 (8382587,446778556197) (8493772,448719850334) state284
def state292 : C 292 (8605028,450652921840) := advance 288 4 12374 (8493772,448719850334) (8605028,450652921840) state288
def state296 : C 296 (8716275,452454807660) := advance 292 4 12458 (8605028,450652921840) (8716275,452454807660) state292
def state300 : C 300 (8827500,454446980352) := advance 296 4 12542 (8716275,452454807660) (8827500,454446980352) state296
def state304 : C 304 (8938451,456224688670) := advance 300 4 12625 (8827500,454446980352) (8938451,456224688670) state300
def state308 : C 308 (9049451,458006106168) := advance 304 4 12708 (8938451,456224688670) (9049451,458006106168) state304
def state312 : C 312 (9160482,459891232522) := advance 308 4 12790 (9049451,458006106168) (9160482,459891232522) state308
def state316 : C 316 (9271107,461735347213) := advance 312 4 12872 (9160482,459891232522) (9271107,461735347213) state312
def state320 : C 320 (9382051,463415403670) := advance 316 4 12953 (9271107,461735347213) (9382051,463415403670) state316
def state324 : C 324 (9492872,465161409877) := advance 320 4 13034 (9382051,463415403670) (9492872,465161409877) state320
def state328 : C 328 (9603594,466880207275) := advance 324 4 13114 (9492872,465161409877) (9603594,466880207275) state324
def state332 : C 332 (9714224,468551653564) := advance 328 4 13194 (9603594,466880207275) (9714224,468551653564) state328
def state336 : C 336 (9824680,470222549983) := advance 332 4 13273 (9714224,468551653564) (9824680,470222549983) state332
def state340 : C 340 (9935334,471941903091) := advance 336 4 13352 (9824680,470222549983) (9935334,471941903091) state336
def state344 : C 344 (10045688,473501292147) := advance 340 4 13430 (9935334,471941903091) (10045688,473501292147) state340
def state348 : C 348 (10155593,475077455686) := advance 344 4 13508 (10045688,473501292147) (10155593,475077455686) state344
def state352 : C 352 (10265862,476599641419) := advance 348 4 13585 (10155593,475077455686) (10265862,476599641419) state348
def state356 : C 356 (10376140,478168823343) := advance 352 4 13662 (10265862,476599641419) (10376140,478168823343) state352
def state360 : C 360 (10486131,479755103609) := advance 356 4 13739 (10376140,478168823343) (10486131,479755103609) state356
def state364 : C 364 (10596170,481210169935) := advance 360 4 13815 (10486131,479755103609) (10596170,481210169935) state360
def state368 : C 368 (10705926,482701481350) := advance 364 4 13891 (10596170,481210169935) (10705926,482701481350) state364
def state372 : C 372 (10816077,484208367944) := advance 368 4 13966 (10705926,482701481350) (10816077,484208367944) state368
def state376 : C 376 (10925652,485708986704) := advance 372 4 14041 (10816077,484208367944) (10925652,485708986704) state372
def state380 : C 380 (11035206,487279987517) := advance 376 4 14115 (10925652,485708986704) (11035206,487279987517) state376
def state384 : C 384 (11145031,488711060091) := advance 380 4 14189 (11035206,487279987517) (11145031,488711060091) state380
def state388 : C 388 (11254706,490256639643) := advance 384 4 14263 (11145031,488711060091) (11254706,490256639643) state384
def state392 : C 392 (11364303,491682188462) := advance 388 4 14337 (11254706,490256639643) (11364303,491682188462) state388
def state396 : C 396 (11473889,493098542703) := advance 392 4 14409 (11364303,491682188462) (11473889,493098542703) state392
def state400 : C 400 (11583409,494424540870) := advance 396 4 14482 (11473889,493098542703) (11583409,494424540870) state396
def state404 : C 404 (11692753,495739873034) := advance 400 4 14554 (11583409,494424540870) (11692753,495739873034) state400
def state408 : C 408 (11801923,497149838891) := advance 404 4 14626 (11692753,495739873034) (11801923,497149838891) state404
def state412 : C 412 (11911385,498572794251) := advance 408 4 14698 (11801923,497149838891) (11911385,498572794251) state408
def state416 : C 416 (12020541,499925477822) := advance 412 4 14769 (11911385,498572794251) (12020541,499925477822) state412
def state420 : C 420 (12129650,501217917045) := advance 416 4 14840 (12020541,499925477822) (12129650,501217917045) state416
def state424 : C 424 (12238842,502680236882) := advance 420 4 14910 (12129650,501217917045) (12238842,502680236882) state420
def state428 : C 428 (12348145,503983576826) := advance 424 4 14980 (12238842,502680236882) (12348145,503983576826) state424
def state432 : C 432 (12457028,505273977140) := advance 428 4 15050 (12348145,503983576826) (12457028,505273977140) state428
def state436 : C 436 (12565882,506575463864) := advance 432 4 15120 (12457028,505273977140) (12565882,506575463864) state432
def state440 : C 440 (12674957,507774611289) := advance 436 4 15189 (12565882,506575463864) (12674957,507774611289) state436
def state444 : C 444 (12783815,509073205128) := advance 440 4 15258 (12674957,507774611289) (12783815,509073205128) state440
def state448 : C 448 (12892506,510434502897) := advance 444 4 15326 (12783815,509073205128) (12892506,510434502897) state444
def state452 : C 452 (13001432,511664810582) := advance 448 4 15395 (12892506,510434502897) (13001432,511664810582) state448
def state456 : C 456 (13110302,512827268801) := advance 452 4 15463 (13001432,511664810582) (13110302,512827268801) state452
def state460 : C 460 (13219152,514038483564) := advance 456 4 15530 (13110302,512827268801) (13219152,514038483564) state456
def state464 : C 464 (13327568,515273025606) := advance 460 4 15598 (13219152,514038483564) (13327568,515273025606) state460
def state468 : C 468 (13436334,516504310825) := advance 464 4 15665 (13327568,515273025606) (13436334,516504310825) state464
def state472 : C 472 (13544732,517678146766) := advance 468 4 15731 (13436334,516504310825) (13544732,517678146766) state468
def state476 : C 476 (13653296,519024831887) := advance 472 4 15798 (13544732,517678146766) (13653296,519024831887) state472
def state480 : C 480 (13761824,520231720254) := advance 476 4 15864 (13653296,519024831887) (13761824,520231720254) state476
def state484 : C 484 (13870022,521351319603) := advance 480 4 15930 (13761824,520231720254) (13870022,521351319603) state480
def state488 : C 488 (13978558,522493746791) := advance 484 4 15996 (13870022,521351319603) (13978558,522493746791) state484
def state492 : C 492 (14086753,523644759617) := advance 488 4 16061 (13978558,522493746791) (14086753,523644759617) state488
def state496 : C 496 (14194972,524762468968) := advance 492 4 16126 (14086753,523644759617) (14194972,524762468968) state492
def state500 : C 500 (14303334,525873827550) := advance 496 4 16191 (14194972,524762468968) (14303334,525873827550) state496
def state504 : C 504 (14411319,527008228106) := advance 500 4 16256 (14303334,525873827550) (14411319,527008228106) state500
def state508 : C 508 (14519649,528093672962) := advance 504 4 16320 (14411319,527008228106) (14519649,528093672962) state504
def state512 : C 512 (14627494,529186889750) := advance 508 4 16385 (14519649,528093672962) (14627494,529186889750) state508
def state516 : C 516 (14735469,530288168418) := advance 512 4 16448 (14627494,529186889750) (14735469,530288168418) state512
def state520 : C 520 (14843415,531412577251) := advance 516 4 16512 (14735469,530288168418) (14843415,531412577251) state516
def state524 : C 524 (14951466,532351445957) := advance 520 4 16575 (14843415,531412577251) (14951466,532351445957) state520
def state528 : C 528 (15059401,533552157011) := advance 524 4 16639 (14951466,532351445957) (15059401,533552157011) state524
def state532 : C 532 (15167146,534595317191) := advance 528 4 16701 (15059401,533552157011) (15167146,534595317191) state528
def state536 : C 536 (15275061,535508515867) := advance 532 4 16764 (15167146,534595317191) (15275061,535508515867) state532
def state540 : C 540 (15382869,536643102121) := advance 536 4 16827 (15275061,535508515867) (15382869,536643102121) state536
def state544 : C 544 (15490318,537630979496) := advance 540 4 16889 (15382869,536643102121) (15490318,537630979496) state540
def state548 : C 548 (15598099,538672464393) := advance 544 4 16951 (15490318,537630979496) (15598099,538672464393) state544
def state552 : C 552 (15705729,539752545512) := advance 548 4 17012 (15598099,538672464393) (15705729,539752545512) state548
def state556 : C 556 (15813331,540745436268) := advance 552 4 17074 (15705729,539752545512) (15813331,540745436268) state552
def state560 : C 560 (15920989,541602559474) := advance 556 4 17135 (15813331,540745436268) (15920989,541602559474) state556
def state564 : C 564 (16028521,542737119236) := advance 560 4 17196 (15920989,541602559474) (16028521,542737119236) state560
def state568 : C 568 (16136036,543831153833) := advance 564 4 17257 (16028521,542737119236) (16136036,543831153833) state564
def state572 : C 572 (16243497,544738025965) := advance 568 4 17318 (16136036,543831153833) (16243497,544738025965) state568
def state576 : C 576 (16351026,545732445767) := advance 572 4 17378 (16243497,544738025965) (16351026,545732445767) state572
def state580 : C 580 (16458113,546667763949) := advance 576 4 17439 (16351026,545732445767) (16458113,546667763949) state576
def state584 : C 584 (16565696,547724585403) := advance 580 4 17499 (16458113,546667763949) (16565696,547724585403) state580
def state588 : C 588 (16673163,548588946180) := advance 584 4 17558 (16565696,547724585403) (16673163,548588946180) state584
def state592 : C 592 (16780521,549458722749) := advance 588 4 17618 (16673163,548588946180) (16780521,549458722749) state588
def state596 : C 596 (16887697,550418236082) := advance 592 4 17677 (16780521,549458722749) (16887697,550418236082) state592
def state600 : C 600 (16994937,551384123713) := advance 596 4 17737 (16887697,550418236082) (16994937,551384123713) state596
def state604 : C 604 (17101977,552424444455) := advance 600 4 17796 (16994937,551384123713) (17101977,552424444455) state600
def state608 : C 608 (17209015,553351073779) := advance 604 4 17855 (17101977,552424444455) (17209015,553351073779) state604
def state612 : C 612 (17316082,554335230957) := advance 608 4 17913 (17209015,553351073779) (17316082,554335230957) state608
def state616 : C 616 (17422963,555204202116) := advance 612 4 17972 (17316082,554335230957) (17422963,555204202116) state612
def state620 : C 620 (17530014,556218300390) := advance 616 4 18030 (17422963,555204202116) (17530014,556218300390) state616
def state624 : C 624 (17637018,557185561647) := advance 620 4 18088 (17530014,556218300390) (17637018,557185561647) state620
def state628 : C 628 (17743891,558034836499) := advance 624 4 18146 (17637018,557185561647) (17743891,558034836499) state624
def state632 : C 632 (17850773,558942595697) := advance 628 4 18204 (17743891,558034836499) (17850773,558942595697) state628
def state636 : C 636 (17957612,559766309204) := advance 632 4 18261 (17850773,558942595697) (17957612,559766309204) state632
def state640 : C 640 (18064579,560793105525) := advance 636 4 18318 (17957612,559766309204) (18064579,560793105525) state636
def state644 : C 644 (18171285,561717302708) := advance 640 4 18376 (18064579,560793105525) (18171285,561717302708) state640
def state648 : C 648 (18277983,562683406038) := advance 644 4 18433 (18171285,561717302708) (18277983,562683406038) state644
def state652 : C 652 (18384928,563306715972) := advance 648 4 18489 (18277983,562683406038) (18384928,563306715972) state648
def state656 : C 656 (18491633,564265919314) := advance 652 4 18546 (18384928,563306715972) (18491633,564265919314) state652
def state660 : C 660 (18598336,565119039884) := advance 656 4 18602 (18491633,564265919314) (18598336,565119039884) state656
def state664 : C 664 (18704798,565883804384) := advance 660 4 18659 (18598336,565119039884) (18704798,565883804384) state660
def state668 : C 668 (18811583,566840480468) := advance 664 4 18715 (18704798,565883804384) (18811583,566840480468) state664
def state672 : C 672 (18917958,567614199730) := advance 668 4 18771 (18811583,566840480468) (18917958,567614199730) state668
def state676 : C 676 (19024675,568506063920) := advance 672 4 18827 (18917958,567614199730) (19024675,568506063920) state672
def state680 : C 680 (19131163,569269512519) := advance 676 4 18882 (19024675,568506063920) (19131163,569269512519) state676
def state684 : C 684 (19237538,570132845459) := advance 680 4 18938 (19131163,569269512519) (19237538,570132845459) state680
def state688 : C 688 (19343726,570846708879) := advance 684 4 18993 (19237538,570132845459) (19343726,570846708879) state684
def state692 : C 692 (19450185,571719596397) := advance 688 4 19048 (19343726,570846708879) (19450185,571719596397) state688
def state696 : C 696 (19556572,572480546529) := advance 692 4 19103 (19450185,571719596397) (19556572,572480546529) state692
def state700 : C 700 (19663170,573284575707) := advance 696 4 19158 (19556572,572480546529) (19663170,573284575707) state696
def state704 : C 704 (19769397,574171719930) := advance 700 4 19212 (19663170,573284575707) (19769397,574171719930) state700
def state708 : C 708 (19875488,574964679489) := advance 704 4 19267 (19769397,574171719930) (19875488,574964679489) state704
def state712 : C 712 (19981651,575921457700) := advance 708 4 19321 (19875488,574964679489) (19981651,575921457700) state708
def state716 : C 716 (20088227,576682945897) := advance 712 4 19375 (19981651,575921457700) (20088227,576682945897) state712
def state720 : C 720 (20194554,577549240121) := advance 716 4 19430 (20088227,576682945897) (20194554,577549240121) state716
def state724 : C 724 (20300966,578318893479) := advance 720 4 19483 (20194554,577549240121) (20300966,578318893479) state720
def state728 : C 728 (20407328,579051652304) := advance 724 4 19537 (20300966,578318893479) (20407328,579051652304) state724
def state732 : C 732 (20513420,579849760498) := advance 728 4 19591 (20407328,579051652304) (20513420,579849760498) state728
def state736 : C 736 (20619337,580549273368) := advance 732 4 19644 (20513420,579849760498) (20619337,580549273368) state732
def state740 : C 740 (20725454,581335149018) := advance 736 4 19698 (20619337,580549273368) (20725454,581335149018) state736
def state744 : C 744 (20831364,582228700731) := advance 740 4 19751 (20725454,581335149018) (20831364,582228700731) state740
def state748 : C 748 (20937379,582938905894) := advance 744 4 19804 (20831364,582228700731) (20937379,582938905894) state744
def state752 : C 752 (21043305,583673681259) := advance 748 4 19857 (20937379,582938905894) (21043305,583673681259) state748
def state756 : C 756 (21149054,584433406137) := advance 752 4 19909 (21043305,583673681259) (21149054,584433406137) state752
def state760 : C 760 (21255109,585154613222) := advance 756 4 19962 (21149054,584433406137) (21255109,585154613222) state756
def state764 : C 764 (21360950,585943126968) := advance 760 4 20014 (21255109,585154613222) (21360950,585943126968) state760
def state768 : C 768 (21466776,586628518263) := advance 764 4 20067 (21360950,585943126968) (21466776,586628518263) state764
def state772 : C 772 (21572623,587403206225) := advance 768 4 20119 (21466776,586628518263) (21572623,587403206225) state768
def state776 : C 776 (21678448,588225071629) := advance 772 4 20171 (21572623,587403206225) (21678448,588225071629) state772
def state780 : C 780 (21784215,588898958565) := advance 776 4 20223 (21678448,588225071629) (21784215,588898958565) state776
def state784 : C 784 (21889944,589641436838) := advance 780 4 20275 (21784215,588898958565) (21889944,589641436838) state780
def state788 : C 788 (21995666,590366057744) := advance 784 4 20326 (21889944,589641436838) (21995666,590366057744) state784
def state792 : C 792 (22101432,591027639020) := advance 788 4 20378 (21995666,590366057744) (22101432,591027639020) state788
def state796 : C 796 (22207152,591736738498) := advance 792 4 20429 (22101432,591027639020) (22207152,591736738498) state792
def state800 : C 800 (22312569,592560559638) := advance 796 4 20481 (22207152,591736738498) (22312569,592560559638) state796
def state804 : C 804 (22418105,593209341190) := advance 800 4 20532 (22312569,592560559638) (22418105,593209341190) state800
def state808 : C 808 (22523816,594040680546) := advance 804 4 20583 (22418105,593209341190) (22523816,594040680546) state804
def state812 : C 812 (22629609,594785714853) := advance 808 4 20634 (22523816,594040680546) (22629609,594785714853) state808
def state816 : C 816 (22734989,595489005108) := advance 812 4 20684 (22629609,594785714853) (22734989,595489005108) state812
def state820 : C 820 (22840464,596286778660) := advance 816 4 20735 (22734989,595489005108) (22840464,596286778660) state816
def state824 : C 824 (22945904,596927842139) := advance 820 4 20785 (22840464,596286778660) (22945904,596927842139) state820
def state828 : C 828 (23051186,597549092223) := advance 824 4 20836 (22945904,596927842139) (23051186,597549092223) state824
def state832 : C 832 (23156610,598173051032) := advance 828 4 20886 (23051186,597549092223) (23156610,598173051032) state828
def state836 : C 836 (23262038,598869531923) := advance 832 4 20936 (23156610,598173051032) (23262038,598869531923) state832
def state840 : C 840 (23367397,599522474405) := advance 836 4 20986 (23262038,598869531923) (23367397,599522474405) state836
def state844 : C 844 (23472966,600061357619) := advance 840 4 21036 (23367397,599522474405) (23472966,600061357619) state840
def state848 : C 848 (23578420,600814416761) := advance 844 4 21086 (23472966,600061357619) (23578420,600814416761) state844
def state852 : C 852 (23683657,601570975929) := advance 848 4 21136 (23578420,600814416761) (23683657,601570975929) state848
def state856 : C 856 (23788907,602235811731) := advance 852 4 21185 (23683657,601570975929) (23788907,602235811731) state852
def state860 : C 860 (23894111,602927285216) := advance 856 4 21235 (23788907,602235811731) (23894111,602927285216) state856
def state864 : C 864 (23999357,603573932279) := advance 860 4 21284 (23894111,602927285216) (23999357,603573932279) state860
def state868 : C 868 (24104541,604151126822) := advance 864 4 21333 (23999357,603573932279) (24104541,604151126822) state864
def state872 : C 872 (24209934,604755134289) := advance 868 4 21382 (24104541,604151126822) (24209934,604755134289) state868
def state876 : C 876 (24314963,605531682984) := advance 872 4 21431 (24209934,604755134289) (24314963,605531682984) state872
def state880 : C 880 (24420022,606214007097) := advance 876 4 21480 (24314963,605531682984) (24420022,606214007097) state876
def state884 : C 884 (24525238,606899366876) := advance 880 4 21529 (24420022,606214007097) (24525238,606899366876) state880
def state888 : C 888 (24630290,607464659038) := advance 884 4 21578 (24525238,606899366876) (24630290,607464659038) state884
def state892 : C 892 (24735532,608056972205) := advance 888 4 21626 (24630290,607464659038) (24735532,608056972205) state888
def state896 : C 896 (24840462,608602369322) := advance 892 4 21674 (24735532,608056972205) (24840462,608602369322) state892
def state900 : C 900 (24945557,609150062046) := advance 896 4 21723 (24840462,608602369322) (24945557,609150062046) state896
def state904 : C 904 (25050325,609975047408) := advance 900 4 21771 (24945557,609150062046) (25050325,609975047408) state900
def state908 : C 908 (25155202,610703039974) := advance 904 4 21819 (25050325,609975047408) (25155202,610703039974) state904
def state912 : C 912 (25260384,611257744895) := advance 908 4 21867 (25155202,610703039974) (25260384,611257744895) state908
def state916 : C 916 (25365538,611839964813) := advance 912 4 21915 (25260384,611257744895) (25365538,611839964813) state912
def state920 : C 920 (25470292,612450011376) := advance 916 4 21963 (25365538,611839964813) (25470292,612450011376) state916
def state924 : C 924 (25575219,612986056807) := advance 920 4 22011 (25470292,612450011376) (25575219,612986056807) state920
def state928 : C 928 (25680079,613652329031) := advance 924 4 22058 (25575219,612986056807) (25680079,613652329031) state924
def state932 : C 932 (25784769,614270162568) := advance 928 4 22106 (25680079,613652329031) (25784769,614270162568) state928
def state936 : C 936 (25889648,614916118342) := advance 932 4 22153 (25784769,614270162568) (25889648,614916118342) state932
def state940 : C 940 (25994404,615434952865) := advance 936 4 22200 (25889648,614916118342) (25994404,615434952865) state936
def state944 : C 944 (26099148,616008131535) := advance 940 4 22247 (25994404,615434952865) (26099148,616008131535) state940
def state948 : C 948 (26204045,616714464528) := advance 944 4 22295 (26099148,616008131535) (26204045,616714464528) state944
def state952 : C 952 (26308702,617187291533) := advance 948 4 22342 (26204045,616714464528) (26308702,617187291533) state948
def state956 : C 956 (26413321,617820250431) := advance 952 4 22388 (26308702,617187291533) (26413321,617820250431) state952
def state960 : C 960 (26517672,618243695719) := advance 956 4 22435 (26413321,617820250431) (26517672,618243695719) state956
def state964 : C 964 (26622153,618881473121) := advance 960 4 22482 (26517672,618243695719) (26622153,618881473121) state960
def state968 : C 968 (26726764,619601927409) := advance 964 4 22529 (26622153,618881473121) (26726764,619601927409) state964
def state972 : C 972 (26831518,620164531892) := advance 968 4 22575 (26726764,619601927409) (26831518,620164531892) state968
def state976 : C 976 (26935635,620836483507) := advance 972 4 22621 (26831518,620164531892) (26935635,620836483507) state972
def state980 : C 980 (27040281,621349404377) := advance 976 4 22668 (26935635,620836483507) (27040281,621349404377) state976
def state984 : C 984 (27144601,621972763234) := advance 980 4 22714 (27040281,621349404377) (27144601,621972763234) state980
def state988 : C 988 (27249454,622571358722) := advance 984 4 22760 (27144601,621972763234) (27249454,622571358722) state984
def state992 : C 992 (27354010,623144771205) := advance 988 4 22806 (27249454,622571358722) (27354010,623144771205) state988
def state996 : C 996 (27458289,623802683209) := advance 992 4 22852 (27354010,623144771205) (27458289,623802683209) state992
def state1000 : C 1000 (27562797,624270313528) := advance 996 4 22898 (27458289,623802683209) (27562797,624270313528) state996
def state1004 : C 1004 (27667170,624877934094) := advance 1000 4 22944 (27562797,624270313528) (27667170,624877934094) state1000
def state1008 : C 1008 (27771809,625515492331) := advance 1004 4 22989 (27667170,624877934094) (27771809,625515492331) state1004
def state1012 : C 1012 (27876251,626183278768) := advance 1008 4 23035 (27771809,625515492331) (27876251,626183278768) state1008
def state1016 : C 1016 (27980500,626797759177) := advance 1012 4 23080 (27876251,626183278768) (27980500,626797759177) state1012
def state1020 : C 1020 (28084852,627414368083) := advance 1016 4 23126 (27980500,626797759177) (28084852,627414368083) state1016
def state1024 : C 1024 (28189401,628005429239) := advance 1020 4 23171 (28084852,627414368083) (28189401,628005429239) state1020
def state1028 : C 1028 (28293637,628542192404) := advance 1024 4 23216 (28189401,628005429239) (28293637,628542192404) state1024
def state1032 : C 1032 (28398047,629222571359) := advance 1028 4 23261 (28293637,628542192404) (28398047,629222571359) state1028
def state1036 : C 1036 (28502123,629763116812) := advance 1032 4 23306 (28398047,629222571359) (28502123,629763116812) state1032
def state1040 : C 1040 (28606230,630220069434) := advance 1036 4 23351 (28502123,629763116812) (28606230,630220069434) state1036
def state1044 : C 1044 (28710544,630764550025) := advance 1040 4 23396 (28606230,630220069434) (28710544,630764550025) state1040
def state1048 : C 1048 (28814806,631253427508) := advance 1044 4 23441 (28710544,630764550025) (28814806,631253427508) state1044
def state1052 : C 1052 (28919225,631801929112) := advance 1048 4 23486 (28814806,631253427508) (28919225,631801929112) state1048
def state1056 : C 1056 (29023640,632497290859) := advance 1052 4 23530 (28919225,631801929112) (29023640,632497290859) state1052
def state1060 : C 1060 (29127664,632991492971) := advance 1056 4 23575 (29023640,632497290859) (29127664,632991492971) state1056
def state1064 : C 1064 (29231718,633487616364) := advance 1060 4 23619 (29127664,632991492971) (29231718,633487616364) state1060
def state1068 : C 1068 (29335830,634073383207) := advance 1064 4 23664 (29231718,633487616364) (29335830,634073383207) state1064
def state1072 : C 1072 (29439944,634661333831) := advance 1068 4 23708 (29335830,634073383207) (29439944,634661333831) state1068
def state1076 : C 1076 (29544073,635133346061) := advance 1072 4 23752 (29439944,634661333831) (29544073,635133346061) state1072
def state1080 : C 1080 (29648044,635606960376) := advance 1076 4 23796 (29544073,635133346061) (29648044,635606960376) state1076
def state1084 : C 1084 (29752156,636200916824) := advance 1080 4 23840 (29648044,635606960376) (29752156,636200916824) state1080
def state1088 : C 1088 (29856052,636737329558) := advance 1084 4 23884 (29752156,636200916824) (29856052,636737329558) state1084
def state1092 : C 1092 (29960059,637245723284) := advance 1088 4 23928 (29856052,636737329558) (29960059,637245723284) state1088
def state1096 : C 1096 (30063963,637725725067) := advance 1092 4 23972 (29960059,637245723284) (30063963,637725725067) state1092
def state1100 : C 1100 (30168051,638237714703) := advance 1096 4 24015 (30063963,637725725067) (30168051,638237714703) state1096
def state1104 : C 1104 (30271918,638781707879) := advance 1100 4 24059 (30168051,638237714703) (30271918,638781707879) state1100
def state1108 : C 1108 (30375981,639297330871) := advance 1104 4 24103 (30271918,638781707879) (30375981,639297330871) state1104
def state1112 : C 1112 (30479989,639845080542) := advance 1108 4 24146 (30375981,639297330871) (30479989,639845080542) state1108
def state1116 : C 1116 (30583772,640425280411) := advance 1112 4 24189 (30479989,639845080542) (30583772,640425280411) state1112
def state1120 : C 1120 (30687560,641037917837) := advance 1116 4 24233 (30583772,640425280411) (30687560,641037917837) state1116
def state1124 : C 1124 (30791373,641560507923) := advance 1120 4 24276 (30687560,641037917837) (30791373,641560507923) state1120
def state1128 : C 1128 (30895562,642023247835) := advance 1124 4 24319 (30791373,641560507923) (30895562,642023247835) state1124
def state1132 : C 1132 (30999204,642518428814) := advance 1128 4 24362 (30895562,642023247835) (30999204,642518428814) state1128
def state1136 : C 1136 (31103236,642891125377) := advance 1132 4 24405 (30999204,642518428814) (31103236,642891125377) state1132
def state1140 : C 1140 (31207184,643389579908) := advance 1136 4 24448 (31103236,642891125377) (31207184,643389579908) state1136
def state1144 : C 1144 (31310734,643920996105) := advance 1140 4 24491 (31207184,643389579908) (31310734,643920996105) state1140
def state1148 : C 1148 (31414657,644485698687) := advance 1144 4 24534 (31310734,643920996105) (31414657,644485698687) state1144
def state1152 : C 1152 (31518650,644989200785) := advance 1148 4 24577 (31414657,644485698687) (31518650,644989200785) state1148
def state1156 : C 1156 (31622182,645525930155) := advance 1152 4 24619 (31518650,644989200785) (31622182,645525930155) state1152
def state1160 : C 1160 (31725954,646032785850) := advance 1156 4 24662 (31622182,645525930155) (31725954,646032785850) state1156
def state1164 : C 1164 (31829508,646573097384) := advance 1160 4 24704 (31725954,646032785850) (31829508,646573097384) state1160
def state1168 : C 1168 (31933202,647083343662) := advance 1164 4 24747 (31829508,646573097384) (31933202,647083343662) state1164
def state1172 : C 1172 (32036829,647659213750) := advance 1168 4 24789 (31933202,647083343662) (32036829,647659213750) state1168
def state1176 : C 1176 (32140483,648076477788) := advance 1172 4 24831 (32036829,647659213750) (32140483,648076477788) state1172
def state1180 : C 1180 (32243860,648623706199) := advance 1176 4 24873 (32140483,648076477788) (32243860,648623706199) state1176
def state1184 : C 1184 (32347441,649108206374) := advance 1180 4 24915 (32243860,648623706199) (32347441,649108206374) state1180
def state1188 : C 1188 (32450907,649626514093) := advance 1184 4 24958 (32347441,649108206374) (32450907,649626514093) state1184
def state1192 : C 1192 (32554623,650081572057) := advance 1188 4 25000 (32450907,649626514093) (32554623,650081572057) state1188
def state1196 : C 1196 (32658034,650505476562) := advance 1192 4 25041 (32554623,650081572057) (32658034,650505476562) state1192
def state1200 : C 1200 (32761792,650963452733) := advance 1196 4 25083 (32658034,650505476562) (32761792,650963452733) state1196
def state1204 : C 1204 (32865181,651521382403) := advance 1200 4 25125 (32761792,650963452733) (32865181,651521382403) state1200
def state1208 : C 1208 (32968554,652015196769) := advance 1204 4 25167 (32865181,651521382403) (32968554,652015196769) state1204
def state1212 : C 1212 (33071954,652543555937) := advance 1208 4 25208 (32968554,652015196769) (33071954,652543555937) state1208
def state1216 : C 1216 (33175692,653040445893) := advance 1212 4 25250 (33071954,652543555937) (33175692,653040445893) state1212
def state1220 : C 1220 (33278950,653505745260) := advance 1216 4 25291 (33175692,653040445893) (33278950,653505745260) state1216
def state1224 : C 1224 (33382536,653805664519) := advance 1220 4 25333 (33278950,653505745260) (33382536,653805664519) state1220
def state1228 : C 1228 (33485761,654307251379) := advance 1224 4 25374 (33382536,653805664519) (33485761,654307251379) state1224
def state1232 : C 1232 (33589073,654843950949) := advance 1228 4 25416 (33485761,654307251379) (33589073,654843950949) state1228
def state1236 : C 1236 (33692508,655315007493) := advance 1232 4 25457 (33589073,654843950949) (33692508,655315007493) state1232
def state1240 : C 1240 (33795908,655719900250) := advance 1236 4 25498 (33692508,655315007493) (33795908,655719900250) state1236
def state1244 : C 1244 (33899220,656227664012) := advance 1240 4 25539 (33795908,655719900250) (33899220,656227664012) state1240
def state1248 : C 1248 (34002690,656703054865) := advance 1244 4 25580 (33899220,656227664012) (34002690,656703054865) state1244
def state1252 : C 1252 (34105837,657009556614) := advance 1248 4 25621 (34002690,656703054865) (34105837,657009556614) state1248
def state1256 : C 1256 (34209154,657521875890) := advance 1252 4 25662 (34105837,657009556614) (34209154,657521875890) state1252
def state1260 : C 1260 (34312503,657967345276) := advance 1256 4 25703 (34209154,657521875890) (34312503,657967345276) state1256
def state1264 : C 1264 (34415944,658345314557) := advance 1260 4 25743 (34312503,657967345276) (34415944,658345314557) state1260
def state1268 : C 1268 (34519096,658862427125) := advance 1264 4 25784 (34415944,658345314557) (34519096,658862427125) state1264
def state1272 : C 1272 (34622272,659242704611) := advance 1268 4 25825 (34519096,658862427125) (34622272,659242704611) state1268
def state1276 : C 1276 (34725400,659624013624) := advance 1272 4 25865 (34622272,659242704611) (34725400,659624013624) state1272
def state1280 : C 1280 (34828678,660110906232) := advance 1276 4 25906 (34725400,659624013624) (34828678,660110906232) state1276
def state1284 : C 1284 (34931856,660599282043) := advance 1280 4 25946 (34828678,660110906232) (34931856,660599282043) state1280
def state1288 : C 1288 (35034834,661054099341) := advance 1284 4 25987 (34931856,660599282043) (35034834,661054099341) state1284
def state1292 : C 1292 (35137784,661580387906) := advance 1288 4 26027 (35034834,661054099341) (35137784,661580387906) state1288
def state1296 : C 1296 (35241057,661861899337) := advance 1292 4 26067 (35137784,661580387906) (35241057,661861899337) state1292
def state1300 : C 1300 (35344047,662391375649) := advance 1296 4 26107 (35241057,661861899337) (35344047,662391375649) state1296
def state1304 : C 1304 (35446931,662851574963) := advance 1300 4 26148 (35344047,662391375649) (35446931,662851574963) state1300
def state1308 : C 1308 (35550214,663419508993) := advance 1304 4 26188 (35446931,662851574963) (35550214,663419508993) state1304
def state1312 : C 1312 (35653419,663811344070) := advance 1308 4 26228 (35550214,663419508993) (35653419,663811344070) state1308
def state1316 : C 1316 (35756574,664168493192) := advance 1312 4 26268 (35653419,663811344070) (35756574,664168493192) state1312
def state1320 : C 1320 (35859686,664633931129) := advance 1316 4 26308 (35756574,664168493192) (35859686,664633931129) state1316
def state1324 : C 1324 (35962626,665064953369) := advance 1320 4 26347 (35859686,664633931129) (35962626,665064953369) state1320
def state1328 : C 1328 (36065935,665353172511) := advance 1324 4 26387 (35962626,665064953369) (36065935,665353172511) state1324
def state1332 : C 1332 (36168614,665714390492) := advance 1328 4 26427 (36065935,665353172511) (36168614,665714390492) state1328
def state1336 : C 1336 (36271609,666112911321) := advance 1332 4 26466 (36168614,665714390492) (36271609,666112911321) state1332
def state1340 : C 1340 (36374707,666548795734) := advance 1336 4 26506 (36271609,666112911321) (36374707,666548795734) state1336
def state1344 : C 1344 (36477742,667022379835) := advance 1340 4 26546 (36374707,666548795734) (36477742,667022379835) state1340
def state1348 : C 1348 (36580507,667533695497) := advance 1344 4 26585 (36477742,667022379835) (36580507,667533695497) state1344
def state1352 : C 1352 (36683489,667900073189) := advance 1348 4 26625 (36580507,667533695497) (36683489,667900073189) state1348
def state1356 : C 1356 (36786252,668524509113) := advance 1352 4 26664 (36683489,667900073189) (36786252,668524509113) state1352
def state1360 : C 1360 (36889278,668929676283) := advance 1356 4 26703 (36786252,668524509113) (36889278,668929676283) state1356
def state1364 : C 1364 (36991906,669409740597) := advance 1360 4 26742 (36889278,668929676283) (36991906,669409740597) state1360
def state1368 : C 1368 (37094692,669891331957) := advance 1364 4 26782 (36991906,669409740597) (37094692,669891331957) state1364
def state1372 : C 1372 (37197596,670448519261) := advance 1368 4 26821 (37094692,669891331957) (37197596,670448519261) state1368
def state1376 : C 1376 (37300400,670820997650) := advance 1372 4 26860 (37197596,670448519261) (37300400,670820997650) state1372
def state1380 : C 1380 (37403382,671306712028) := advance 1376 4 26899 (37300400,670820997650) (37403382,671306712028) state1376
def state1384 : C 1384 (37506220,671793622613) := advance 1380 4 26938 (37403382,671306712028) (37506220,671793622613) state1380
def state1388 : C 1388 (37609042,672206865833) := advance 1384 4 26977 (37506220,671793622613) (37609042,672206865833) state1384
def state1392 : C 1392 (37711495,672508210779) := advance 1388 4 27015 (37609042,672206865833) (37711495,672508210779) state1388
def state1396 : C 1396 (37814206,673150254333) := advance 1392 4 27054 (37711495,672508210779) (37814206,673150254333) state1392
def state1400 : C 1400 (37916900,673529003655) := advance 1396 4 27093 (37814206,673150254333) (37916900,673529003655) state1396
def state1404 : C 1404 (38019600,673870718242) := advance 1400 4 27132 (37916900,673529003655) (38019600,673870718242) state1400
def state1408 : C 1408 (38122239,674403713711) := advance 1404 4 27170 (38019600,673870718242) (38122239,674403713711) state1404
def state1412 : C 1412 (38225069,674785430851) := advance 1408 4 27209 (38122239,674403713711) (38225069,674785430851) state1408
def state1416 : C 1416 (38328031,675130059398) := advance 1412 4 27247 (38225069,674785430851) (38328031,675130059398) state1412
def state1420 : C 1420 (38430479,675552259679) := advance 1416 4 27286 (38328031,675130059398) (38430479,675552259679) state1416
def state1424 : C 1424 (38532946,675898601628) := advance 1420 4 27324 (38430479,675552259679) (38532946,675898601628) state1420
def state1428 : C 1428 (38635398,676168810778) := advance 1424 4 27363 (38532946,675898601628) (38635398,676168810778) state1424
def state1432 : C 1432 (38737981,676633124192) := advance 1428 4 27401 (38635398,676168810778) (38737981,676633124192) state1428
def state1436 : C 1436 (38840631,676982231760) := advance 1432 4 27439 (38737981,676633124192) (38840631,676982231760) state1432
def state1440 : C 1440 (38943006,677371151485) := advance 1436 4 27477 (38840631,676982231760) (38943006,677371151485) state1436
def state1444 : C 1444 (39045903,677878042368) := advance 1440 4 27515 (38943006,677371151485) (39045903,677878042368) state1440
def state1448 : C 1448 (39148211,678308144856) := advance 1444 4 27554 (39045903,677878042368) (39148211,678308144856) state1444
def state1452 : C 1452 (39250748,678621773559) := advance 1448 4 27592 (39148211,678308144856) (39250748,678621773559) state1448
def state1456 : C 1456 (39353423,678975464367) := advance 1452 4 27630 (39250748,678621773559) (39353423,678975464367) state1452
def state1460 : C 1460 (39455527,679448392016) := advance 1456 4 27667 (39353423,678975464367) (39455527,679448392016) state1456
def state1464 : C 1464 (39558052,679843571537) := advance 1460 4 27705 (39455527,679448392016) (39558052,679843571537) state1460
def state1468 : C 1468 (39660737,680279261597) := advance 1464 4 27743 (39558052,679843571537) (39660737,680279261597) state1464
def state1472 : C 1472 (39763340,680755789559) := advance 1468 4 27781 (39660737,680279261597) (39763340,680755789559) state1468
def state1476 : C 1476 (39865745,681114262184) := advance 1472 4 27819 (39763340,680755789559) (39865745,681114262184) state1472
def state1480 : C 1480 (39968130,681473519713) := advance 1476 4 27856 (39865745,681114262184) (39968130,681473519713) state1476
def state1484 : C 1484 (40070646,681953855787) := advance 1480 4 27894 (39968130,681473519713) (40070646,681953855787) state1480
def state1488 : C 1488 (40172959,682435326673) := advance 1484 4 27931 (40070646,681953855787) (40172959,682435326673) state1484
def state1492 : C 1492 (40275451,682716837443) := advance 1488 4 27969 (40172959,682435326673) (40275451,682716837443) state1488
def state1496 : C 1496 (40378007,682999140972) := advance 1492 4 28006 (40275451,682716837443) (40378007,682999140972) state1492
def state1500 : C 1500 (40480651,683403520848) := advance 1496 4 28044 (40378007,682999140972) (40480651,683403520848) state1496
def state1504 : C 1504 (40582740,683849388161) := advance 1500 4 28081 (40480651,683403520848) (40582740,683849388161) state1500
def state1508 : C 1508 (40685552,684133729851) := advance 1504 4 28119 (40582740,683849388161) (40685552,684133729851) state1504
def state1512 : C 1512 (40787807,684541196145) := advance 1508 4 28156 (40685552,684133729851) (40787807,684541196145) state1508
def state1516 : C 1516 (40890054,684827092755) := advance 1512 4 28193 (40787807,684541196145) (40890054,684827092755) state1512
def state1520 : C 1520 (40992499,685195524544) := advance 1516 4 28230 (40890054,684827092755) (40992499,685195524544) state1516
def state1524 : C 1524 (41095096,685482880246) := advance 1520 4 28267 (40992499,685195524544) (41095096,685482880246) state1520
def state1528 : C 1528 (41197085,685853287851) := advance 1524 4 28304 (41095096,685482880246) (41197085,685853287851) state1524
def state1532 : C 1532 (41299310,686472077258) := advance 1528 4 28341 (41197085,685853287851) (41299310,686472077258) state1528
def state1536 : C 1536 (41401790,686761560598) := advance 1532 4 28378 (41299310,686472077258) (41401790,686761560598) state1532
def state1540 : C 1540 (41504278,687217577358) := advance 1536 4 28415 (41401790,686761560598) (41504278,687217577358) state1536
def state1544 : C 1544 (41606572,687550118190) := advance 1540 4 28452 (41504278,687217577358) (41606572,687550118190) state1540
def state1548 : C 1548 (41708712,687841698186) := advance 1544 4 28489 (41606572,687550118190) (41708712,687841698186) state1544
def state1552 : C 1552 (41810815,688217592322) := advance 1548 4 28526 (41708712,687841698186) (41810815,688217592322) state1548
def state1556 : C 1556 (41913104,688678180288) := advance 1552 4 28563 (41810815,688217592322) (41913104,688678180288) state1552
def state1560 : C 1560 (42015439,689055848330) := advance 1556 4 28599 (41913104,688678180288) (42015439,689055848330) state1556
def state1564 : C 1564 (42117480,689518576254) := advance 1560 4 28636 (42015439,689055848330) (42117480,689518576254) state1560
def state1568 : C 1568 (42219559,689982472422) := advance 1564 4 28673 (42117480,689518576254) (42219559,689982472422) state1564
def state1572 : C 1572 (42321833,690363003528) := advance 1568 4 28709 (42219559,689982472422) (42321833,690363003528) state1568
def state1576 : C 1576 (42423806,690829132062) := advance 1572 4 28746 (42321833,690363003528) (42423806,690829132062) state1572
def state1580 : C 1580 (42525937,691041569363) := advance 1576 4 28782 (42423806,690829132062) (42525937,691041569363) state1576
def state1584 : C 1584 (42628082,691467374386) := advance 1580 4 28818 (42525937,691041569363) (42628082,691467374386) state1580
def state1588 : C 1588 (42730113,691766097598) := advance 1584 4 28855 (42628082,691467374386) (42730113,691766097598) state1584
def state1592 : C 1592 (42832394,692108354867) := advance 1588 4 28891 (42730113,691766097598) (42832394,692108354867) state1588
def state1596 : C 1596 (42934481,692537238261) := advance 1592 4 28927 (42832394,692108354867) (42934481,692537238261) state1592
def state1600 : C 1600 (43036581,692967108892) := advance 1596 4 28964 (42934481,692537238261) (43036581,692967108892) state1596
def state1604 : C 1604 (43138697,693311854978) := advance 1600 4 29000 (43036581,692967108892) (43138697,693311854978) state1600
def state1608 : C 1608 (43240780,693700533762) := advance 1604 4 29036 (43138697,693311854978) (43240780,693700533762) state1604
def state1612 : C 1612 (43342816,693787117632) := advance 1608 4 29072 (43240780,693700533762) (43342816,693787117632) state1608
def state1616 : C 1616 (43444637,694134266616) := advance 1612 4 29108 (43342816,693787117632) (43444637,694134266616) state1612
def state1620 : C 1620 (43546733,694525566813) := advance 1616 4 29144 (43444637,694134266616) (43546733,694525566813) state1616
def state1624 : C 1624 (43648717,694917869444) := advance 1620 4 29180 (43546733,694525566813) (43648717,694917869444) state1620
def state1628 : C 1628 (43750680,695354919941) := advance 1624 4 29216 (43648717,694917869444) (43750680,695354919941) state1624
def state1632 : C 1632 (43852730,695617722903) := advance 1628 4 29252 (43750680,695354919941) (43852730,695617722903) state1628
def state1636 : C 1636 (43954571,696012990202) := advance 1632 4 29288 (43852730,695617722903) (43954571,696012990202) state1632
def state1640 : C 1640 (44056365,696453055475) := advance 1636 4 29323 (43954571,696012990202) (44056365,696453055475) state1636
def state1644 : C 1644 (44158096,696673712160) := advance 1640 4 29359 (44056365,696453055475) (44158096,696673712160) state1640
def state1648 : C 1648 (44260087,696983232935) := advance 1644 4 29395 (44158096,696673712160) (44260087,696983232935) state1644
def state1652 : C 1652 (44362054,697248999482) := advance 1648 4 29430 (44260087,696983232935) (44362054,697248999482) state1648
def state1656 : C 1656 (44464060,697693071349) := advance 1652 4 29466 (44362054,697248999482) (44464060,697693071349) state1652
def state1660 : C 1660 (44566007,698093704018) := advance 1656 4 29502 (44464060,697693071349) (44566007,698093704018) state1656
def state1664 : C 1664 (44667804,698406014577) := advance 1660 4 29537 (44566007,698093704018) (44667804,698406014577) state1660
def state1668 : C 1668 (44769699,698853101765) := advance 1664 4 29573 (44667804,698406014577) (44769699,698853101765) state1664
def state1672 : C 1672 (44871379,699211735654) := advance 1668 4 29608 (44769699,698853101765) (44871379,699211735654) state1668
def state1676 : C 1676 (44973090,699661057639) := advance 1672 4 29643 (44871379,699211735654) (44973090,699661057639) state1672
def state1680 : C 1680 (45074803,699976167613) := advance 1676 4 29679 (44973090,699661057639) (45074803,699976167613) state1676
def state1684 : C 1684 (45176786,700382280348) := advance 1680 4 29714 (45074803,699976167613) (45176786,700382280348) state1680
def state1688 : C 1688 (45278426,700608554900) := advance 1684 4 29749 (45176786,700382280348) (45278426,700608554900) state1684
def state1692 : C 1692 (45380120,700789867983) := advance 1688 4 29785 (45278426,700608554900) (45380120,700789867983) state1688
def state1696 : C 1696 (45481959,701198729361) := advance 1692 4 29820 (45380120,700789867983) (45481959,701198729361) state1692
def state1700 : C 1700 (45583584,701563028604) := advance 1696 4 29855 (45481959,701198729361) (45583584,701563028604) state1696
def state1704 : C 1704 (45685464,701973701189) := advance 1700 4 29890 (45583584,701563028604) (45685464,701973701189) state1700
def state1708 : C 1708 (45787033,702248199708) := advance 1704 4 29925 (45685464,701973701189) (45787033,702248199708) state1704
def state1712 : C 1712 (45888649,702844033843) := advance 1708 4 29960 (45787033,702248199708) (45888649,702844033843) state1708
def state1716 : C 1716 (45990322,703211628559) := advance 1712 4 29995 (45888649,702844033843) (45990322,703211628559) state1712
def state1720 : C 1720 (46092207,703533993073) := advance 1716 4 30030 (45990322,703211628559) (46092207,703533993073) state1716
def state1724 : C 1724 (46193704,703949380294) := advance 1720 4 30065 (46092207,703533993073) (46193704,703949380294) state1720
def state1728 : C 1728 (46295399,704180532598) := advance 1724 4 30100 (46193704,703949380294) (46295399,704180532598) state1724
def state1732 : C 1732 (46397269,704551365509) := advance 1728 4 30135 (46295399,704180532598) (46397269,704551365509) state1728
def state1736 : C 1736 (46499204,704876564523) := advance 1732 4 30169 (46397269,704551365509) (46499204,704876564523) state1732
def state1740 : C 1740 (46600992,705248997384) := advance 1736 4 30204 (46499204,704876564523) (46600992,705248997384) state1736
def state1744 : C 1744 (46702605,705715562151) := advance 1740 4 30239 (46600992,705248997384) (46702605,705715562151) state1740
def state1748 : C 1748 (46804484,705949306209) := advance 1744 4 30274 (46702605,705715562151) (46804484,705949306209) state1744
def state1752 : C 1752 (46905906,706371084176) := advance 1748 4 30308 (46804484,705949306209) (46905906,706371084176) state1748
def state1756 : C 1756 (47007742,706699864501) := advance 1752 4 30343 (46905906,706371084176) (47007742,706699864501) state1752
def state1760 : C 1760 (47109193,706935211891) := advance 1756 4 30377 (47007742,706699864501) (47109193,706935211891) state1756
def state1764 : C 1764 (47210778,707406932545) := advance 1760 4 30412 (47109193,706935211891) (47210778,707406932545) state1760
def state1768 : C 1768 (47312382,707737844837) := advance 1764 4 30446 (47210778,707406932545) (47312382,707737844837) state1764
def state1772 : C 1772 (47413640,708116868814) := advance 1768 4 30481 (47312382,707737844837) (47413640,708116868814) state1768
def state1776 : C 1776 (47515078,708544142243) := advance 1772 4 30515 (47413640,708116868814) (47515078,708544142243) state1772
def state1780 : C 1780 (47616733,708877022871) := advance 1776 4 30549 (47515078,708544142243) (47616733,708877022871) state1776
def state1784 : C 1784 (47718372,709210637549) := advance 1780 4 30584 (47616733,708877022871) (47718372,709210637549) state1780
def state1788 : C 1788 (47819830,709544922249) := advance 1784 4 30618 (47718372,709210637549) (47819830,709544922249) state1784
def state1792 : C 1792 (47921222,710071594699) := advance 1788 4 30652 (47819830,709544922249) (47921222,710071594699) state1788
def state1796 : C 1796 (48022727,710359496367) := advance 1792 4 30686 (47921222,710071594699) (48022727,710359496367) state1792
def state1800 : C 1800 (48124020,710551753804) := advance 1796 4 30721 (48022727,710359496367) (48124020,710551753804) state1796
def state1804 : C 1804 (48225541,710840852582) := advance 1800 4 30755 (48124020,710551753804) (48225541,710840852582) state1800
def state1808 : C 1808 (48327202,711082323706) := advance 1804 4 30789 (48225541,710840852582) (48327202,711082323706) state1804
def state1812 : C 1812 (48428585,711421015616) := advance 1808 4 30823 (48327202,711082323706) (48428585,711421015616) state1808
def state1816 : C 1816 (48529900,711760428829) := advance 1812 4 30857 (48428585,711421015616) (48529900,711760428829) state1812
def state1820 : C 1820 (48631461,712003376147) := advance 1816 4 30891 (48529900,711760428829) (48631461,712003376147) state1816
def state1824 : C 1824 (48732802,712392820657) := advance 1820 4 30925 (48631461,712003376147) (48732802,712392820657) state1820
def state1828 : C 1828 (48834344,712539074747) := advance 1824 4 30959 (48732802,712392820657) (48834344,712539074747) state1824
def state1832 : C 1832 (48936114,712832395551) := advance 1828 4 30992 (48834344,712539074747) (48936114,712832395551) state1828
def state1836 : C 1836 (49037422,713126250456) := advance 1832 4 31026 (48936114,712832395551) (49037422,713126250456) state1832
def state1840 : C 1840 (49138884,713666220505) := advance 1836 4 31060 (49037422,713126250456) (49138884,713666220505) state1836
def state1844 : C 1844 (49240154,714109064366) := advance 1840 4 31094 (49138884,713666220505) (49240154,714109064366) state1840
def state1846 : C 1846 (49290820,714256870649) := advance 1844 2 31111 (49240154,714109064366) (49290820,714256870649) state1844
theorem quotient : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime,
    (Nat.primeCounting (30110134441897/p) : ℤ)) = 714256494025 := by
  have h := p2_final state1846 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 30110134441897) hp.1.1 (by decide : 0 < 31111)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (376624+w) % 0 = 714256870649) : w = 714256494025 := by
    simp only [Int.emod_zero] at h
    omega
  exact drop _ h
end W844Large4
end


section
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun H2TargetRank
namespace W844Large4
def PLm : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NLm : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RLm : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 30110134441897 31110 A S 46 W 10 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 30110134441897 31110 2343 175 46 10 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 30110134441897 31110 2343 175 46 10 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 30110134441897 31110 2343 175 46 10 A S W) (run 30110134441897 31110 2343 175 46 10 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 30110134441897) (Re := 2343) (s := 175) (V := 10)
    (by decide) (by decide) sorted31110 (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 30110134441897 31110 2343 175 46 10 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 30110134441897 31110 2343 175 46 10 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m65536 : QM 65536 70355528314003 := advM 0 32768 10 2 0 70355528314003 70355528314003 m0
def m131072 : QM 131072 70343403720150 := advM 65536 32768 10 2 70355528314003 70356619583810 70343403720150 m65536
def m196608 : QM 196608 70331545100962 := advM 131072 32768 10 2 70343403720150 70356885558475 70331545100962 m131072
def m262144 : QM 262144 70319918483501 := advM 196608 32768 10 2 70331545100962 70357117560202 70319918483501 m196608
def m327680 : QM 327680 70308794489330 := advM 262144 32768 10 2 70319918483501 70357620183492 70308794489330 m262144
def m393216 : QM 393216 70298218869868 := advM 327680 32768 10 2 70308794489330 70358168558201 70298218869868 m327680
def m458752 : QM 458752 70288189222049 := advM 393216 32768 10 2 70298218869868 70358714529844 70288189222049 m393216
def m524288 : QM 524288 70278672287517 := advM 458752 32768 10 2 70288189222049 70359227243131 70278672287517 m458752
def m589824 : QM 589824 70269555115988 := advM 524288 32768 10 2 70278672287517 70359627006134 70269555115988 m524288
def m655360 : QM 655360 70260859603526 := advM 589824 32768 10 2 70269555115988 70360048665201 70260859603526 m589824
def m720896 : QM 720896 70252503882955 := advM 655360 32768 10 2 70260859603526 70360388457092 70252503882955 m655360
def m786432 : QM 786432 70244460380159 := advM 720896 32768 10 2 70252503882955 70360700674867 70244460380159 m720896
def m851968 : QM 851968 70236713047496 := advM 786432 32768 10 2 70244460380159 70360996845000 70236713047496 m786432
def m917504 : QM 917504 70229231365232 := advM 851968 32768 10 2 70236713047496 70361262495399 70229231365232 m851968
def m983040 : QM 983040 70221986983116 := advM 917504 32768 10 2 70229231365232 70361499795547 70221986983116 m917504
def m1048576 : QM 1048576 70214981261045 := advM 983040 32768 10 2 70221986983116 70361738455592 70214981261045 m983040
def m1310720 : QM 1310720 70188915893344 := advM 1048576 65536 11 4 70214981261045 70342678809962 70188915893344 m1048576
def m1572864 : QM 1572864 70165466654895 := advM 1310720 65536 11 4 70188915893344 70345294939214 70165466654895 m1310720
def m1835008 : QM 1835008 70144104175520 := advM 1572864 65536 11 4 70165466654895 70347381698288 70144104175520 m1572864
def m2097152 : QM 2097152 70124432080616 := advM 1835008 65536 11 4 70144104175520 70349072082759 70124432080616 m1835008
def m2359296 : QM 2359296 70106223307170 := advM 2097152 65536 11 4 70124432080616 70350535404217 70106223307170 m2097152
def m2621440 : QM 2621440 70089237388858 := advM 2359296 65536 11 4 70106223307170 70351758259351 70089237388858 m2359296
def m2883584 : QM 2883584 70073343357601 := advM 2621440 65536 11 4 70089237388858 70352850146406 70073343357601 m2621440
def m3145728 : QM 3145728 70058376079583 := advM 2883584 65536 11 4 70073343357601 70353776899645 70058376079583 m2883584
def m3407872 : QM 3407872 70044241828966 := advM 3145728 65536 11 4 70058376079583 70354609927046 70044241828966 m3145728
def m3670016 : QM 3670016 70030825134064 := advM 3407872 65536 11 4 70044241828966 70355327482761 70030825134064 m3407872
def m3932160 : QM 3932160 70018076391214 := advM 3670016 65536 11 4 70030825134064 70355995434813 70018076391214 m3670016
def m4194304 : QM 4194304 70005915262745 := advM 3932160 65536 11 4 70018076391214 70356583049194 70005915262745 m3932160
def m4456448 : QM 4456448 69994264043458 := advM 4194304 65536 11 4 70005915262745 70357092958376 69994264043458 m4194304
def m4718592 : QM 4718592 69983089991485 := advM 4456448 65536 11 4 69994264043458 70357570125690 69983089991485 m4456448
def m4980736 : QM 4980736 69972358566100 := advM 4718592 65536 11 4 69983089991485 70358012752278 69972358566100 m4718592
def m5242880 : QM 5242880 69962029864903 := advM 4980736 65536 11 4 69972358566100 70358415476466 69962029864903 m4980736
def m5505024 : QM 5505024 69952071166704 := advM 5242880 65536 11 4 69962029864903 70358785479464 69952071166704 m5242880
def m5767168 : QM 5767168 69942460334029 := advM 5505024 65536 11 4 69952071166704 70359133344988 69942460334029 m5505024
def m6029312 : QM 6029312 69933162649235 := advM 5767168 65536 11 4 69942460334029 70359446492869 69933162649235 m5767168
def m6291456 : QM 6291456 69924163682251 := advM 6029312 65536 11 4 69933162649235 70359745210679 69924163682251 m6029312
def m6553600 : QM 6553600 69915443981914 := advM 6291456 65536 11 4 69924163682251 70360024477326 69915443981914 m6291456
def m6815744 : QM 6815744 69906979115082 := advM 6553600 65536 11 4 69915443981914 70360279310831 69906979115082 m6553600
def m7077888 : QM 7077888 69898758174278 := advM 6815744 65536 11 4 69906979115082 70360523236859 69898758174278 m6815744
def m7340032 : QM 7340032 69890769881282 := advM 7077888 65536 11 4 69898758174278 70360755884667 69890769881282 m7077888
def m7602176 : QM 7602176 69882998722459 := advM 7340032 65536 11 4 69890769881282 70360973018840 69882998722459 m7340032
def m7864320 : QM 7864320 69875430065932 := advM 7602176 65536 11 4 69882998722459 70361175521136 69875430065932 m7602176
def m8126464 : QM 8126464 69868053444926 := advM 7864320 65536 11 4 69875430065932 70361367556657 69868053444926 m7864320
def m8388608 : QM 8388608 69860862651191 := advM 8126464 65536 11 4 69868053444926 70361553383928 69860862651191 m8126464
def m9437184 : QM 9437184 69833759841165 := advM 8388608 131072 12 8 69860862651191 70341641367637 69833759841165 m8388608
def m10485760 : QM 10485760 69808969275975 := advM 9437184 131072 12 8 69833759841165 70343953612473 69808969275975 m9437184
def m11534336 : QM 11534336 69786088233359 := advM 10485760 131072 12 8 69808969275975 70345863135047 69786088233359 m10485760
def m12582912 : QM 12582912 69764857681695 := advM 11534336 131072 12 8 69786088233359 70347513625999 69764857681695 m11534336
def m13631488 : QM 13631488 69745057160273 := advM 12582912 131072 12 8 69764857681695 70348943656241 69745057160273 m12582912
def m14680064 : QM 14680064 69726501205861 := advM 13631488 131072 12 8 69745057160273 70350188223251 69726501205861 m13631488
def m15728640 : QM 15728640 69709035206391 := advM 14680064 131072 12 8 69726501205861 70351278178193 69709035206391 m14680064
def m16777216 : QM 16777216 69692543042606 := advM 15728640 131072 12 8 69709035206391 70352252013878 69692543042606 m15728640
def m17825792 : QM 17825792 69676934147139 := advM 16777216 131072 12 8 69692543042606 70353135282196 69676934147139 m16777216
def m18874368 : QM 18874368 69662115262730 := advM 17825792 131072 12 8 69676934147139 70353925293254 69662115262730 m17825792
def m19922944 : QM 19922944 69648002746482 := advM 18874368 131072 12 8 69662115262730 70354631661415 69648002746482 m18874368
def m20971520 : QM 20971520 69634530017036 := advM 19922944 131072 12 8 69648002746482 70355271448217 69634530017036 m19922944
def m22020096 : QM 22020096 69621642922330 := advM 20971520 131072 12 8 69634530017036 70355857082957 69621642922330 m20971520
def m23068672 : QM 23068672 69609296731767 := advM 22020096 131072 12 8 69621642922330 70356397987100 69609296731767 m22020096
def m24117248 : QM 24117248 69597457892501 := advM 23068672 131072 12 8 69609296731767 70356905338397 69597457892501 m23068672
def m25165824 : QM 25165824 69586081192074 := advM 24117248 131072 12 8 69597457892501 70357367477236 69586081192074 m24117248
def m26214400 : QM 26214400 69575126480385 := advM 25165824 131072 12 8 69586081192074 70357789465974 69575126480385 m25165824
def m27262976 : QM 27262976 69564566234776 := advM 26214400 131072 12 8 69575126480385 70358183932054 69564566234776 m26214400
def m28311552 : QM 28311552 69554382982194 := advM 27262976 131072 12 8 69564566234776 70358560925081 69554382982194 m27262976
def m29360128 : QM 29360128 69544552249107 := advM 28311552 131072 12 8 69554382982194 70358913444576 69544552249107 m28311552
def m30408704 : QM 30408704 69535051837302 := advM 29360128 131072 12 8 69544552249107 70359243765858 69535051837302 m29360128
def m31457280 : QM 31457280 69525865665833 := advM 30408704 131072 12 8 69535051837302 70359558006194 69525865665833 m30408704
def m32505856 : QM 32505856 69516967260746 := advM 31457280 131072 12 8 69525865665833 70359845772576 69516967260746 m31457280
def m33554432 : QM 33554432 69508342902864 := advM 32505856 131072 12 8 69516967260746 70360119819781 69508342902864 m32505856
def m41943040 : QM 41943040 69447640086733 := advM 33554432 524288 14 16 69508342902864 70308041361532 69447640086733 m33554432
def m50331648 : QM 50331648 69398085295353 := advM 41943040 524288 14 16 69447640086733 70319189386283 69398085295353 m41943040
def m58720256 : QM 58720256 69356366160576 := advM 50331648 524288 14 16 69398085295353 70327025042886 69356366160576 m50331648
def m67108864 : QM 67108864 69320509297871 := advM 58720256 524288 14 16 69356366160576 70332887314958 69320509297871 m58720256
def m75497472 : QM 75497472 69289200367575 := advM 67108864 524288 14 16 69320509297871 70337435247367 69289200367575 m67108864
def m83886080 : QM 83886080 69261508828156 := advM 75497472 524288 14 16 69289200367575 70341052638244 69261508828156 m75497472
def m92274688 : QM 92274688 69236762092349 := advM 83886080 524288 14 16 69261508828156 70343997441856 69236762092349 m83886080
def m100663296 : QM 100663296 69214543009174 := advM 92274688 524288 14 16 69236762092349 70346525094488 69214543009174 m92274688
def m109051904 : QM 109051904 69194434555864 := advM 100663296 524288 14 16 69214543009174 70348635724353 69194434555864 m100663296
def m117440512 : QM 117440512 69176104179814 := advM 109051904 524288 14 16 69194434555864 70350413801613 69176104179814 m109051904
def m125829120 : QM 125829120 69159341119147 := advM 117440512 524288 14 16 69176104179814 70351981116996 69159341119147 m117440512
def m134217728 : QM 134217728 69143940415717 := advM 125829120 524288 14 16 69159341119147 70353343474233 69143940415717 m125829120
def m142606336 : QM 142606336 69129772936429 := advM 134217728 524288 14 16 69143940415717 70354576698375 69129772936429 m134217728
def m150994944 : QM 150994944 69116711827910 := advM 142606336 524288 14 16 69129772936429 70355683069144 69116711827910 m142606336
def m159383552 : QM 159383552 69104622860095 := advM 150994944 524288 14 16 69116711827910 70356655209848 69104622860095 m150994944
def m167772160 : QM 167772160 69093412309645 := advM 159383552 524288 14 16 69104622860095 70357533627213 69093412309645 m159383552
def m176160768 : QM 176160768 69082968926097 := advM 167772160 524288 14 16 69093412309645 70358300794115 69082968926097 m167772160
def m184549376 : QM 184549376 69073287783957 := advM 176160768 524288 14 16 69082968926097 70359063035523 69073287783957 m176160768
def m192937984 : QM 192937984 69064260786738 := advM 184549376 524288 14 16 69073287783957 70359717180444 69064260786738 m184549376
def m201326592 : QM 201326592 69055846040486 := advM 192937984 524288 14 16 69064260786738 70360329431411 69055846040486 m192937984
def m209715200 : QM 209715200 69047985019134 := advM 201326592 524288 14 16 69055846040486 70360883156311 69047985019134 m201326592
def m218103808 : QM 218103808 69040611088529 := advM 209715200 524288 14 16 69047985019134 70361370247058 69040611088529 m209715200
def m226492416 : QM 226492416 69033740187814 := advM 218103808 524288 14 16 69040611088529 70361873276948 69033740187814 m218103808
def m234881024 : QM 234881024 69027330501141 := advM 226492416 524288 14 16 69033740187814 70362334490990 69027330501141 m226492416
def m243269632 : QM 243269632 69021344274558 := advM 234881024 524288 14 16 69027330501141 70362757951080 69021344274558 m234881024
def m251658240 : QM 251658240 69015783885917 := advM 243269632 524288 14 16 69021344274558 70363183789022 69015783885917 m243269632
def m260046848 : QM 260046848 69010592119791 := advM 251658240 524288 14 16 69015783885917 70363552411537 69010592119791 m251658240
def m268435456 : QM 268435456 69005726551359 := advM 260046848 524288 14 16 69010592119791 70363878609231 69005726551359 m260046848
def m276824064 : QM 276824064 69001166999963 := advM 268435456 524288 14 16 69005726551359 70364184626267 69001166999963 m268435456
def m285212672 : QM 285212672 68996915936670 := advM 276824064 524288 14 16 69001166999963 70364493114370 68996915936670 m276824064
def m293601280 : QM 293601280 68992949204052 := advM 285212672 524288 14 16 68996915936670 70364777445045 68992949204052 m285212672
def m301989888 : QM 301989888 68989258046402 := advM 293601280 524288 14 16 68992949204052 70365053020013 68989258046402 m293601280
def m310378496 : QM 310378496 68985811423788 := advM 301989888 524288 14 16 68989258046402 70365297555049 68985811423788 m301989888
def m318767104 : QM 318767104 68982613439779 := advM 310378496 524288 14 16 68985811423788 70365546193654 68982613439779 m310378496
def m327155712 : QM 327155712 68979642197246 := advM 318767104 524288 14 16 68982613439779 70365772935130 68979642197246 m318767104
def m335544320 : QM 335544320 68976923923545 := advM 327155712 524288 14 16 68979642197246 70366025903962 68976923923545 m327155712
def m343932928 : QM 343932928 68974432584557 := advM 335544320 524288 14 16 68976923923545 70366252838675 68974432584557 m335544320
def m352321536 : QM 352321536 68972145390517 := advM 343932928 524288 14 16 68974432584557 70366456983623 68972145390517 m343932928
def m360710144 : QM 360710144 68970037456264 := advM 352321536 524288 14 16 68972145390517 70366636243410 68970037456264 m352321536
def m369098752 : QM 369098752 68968088915324 := advM 360710144 524288 14 16 68970037456264 70366795636723 68968088915324 m360710144
def m377487360 : QM 377487360 68966326335222 := advM 369098752 524288 14 16 68968088915324 70366981597561 68966326335222 m369098752
def m385875968 : QM 385875968 68964747721799 := advM 377487360 524288 14 16 68966326335222 70367165564240 68964747721799 m377487360
def m394264576 : QM 394264576 68963317061199 := advM 385875968 524288 14 16 68964747721799 70367313517063 68963317061199 m385875968
def m402653184 : QM 402653184 68962058430239 := advM 394264576 524288 14 16 68963317061199 70367485546703 68962058430239 m394264576
def m411041792 : QM 411041792 68960946031209 := advM 402653184 524288 14 16 68962058430239 70367631778633 68960946031209 m402653184
def m419430400 : QM 419430400 68959960761131 := advM 411041792 524288 14 16 68960946031209 70367758907585 68959960761131 m411041792
def m427819008 : QM 427819008 68959130932064 := advM 419430400 524288 14 16 68959960761131 70367914348596 68959130932064 m419430400
def m436207616 : QM 436207616 68958433707433 := advM 427819008 524288 14 16 68959130932064 70368046953032 68958433707433 m427819008
def m444596224 : QM 444596224 68957858685660 := advM 436207616 524288 14 16 68958433707433 70368169155890 68957858685660 m436207616
def m452984832 : QM 452984832 68957421879022 := advM 444596224 524288 14 16 68957858685660 70368307371025 68957421879022 m444596224
def m461373440 : QM 461373440 68957087993756 := advM 452984832 524288 14 16 68957421879022 70368410292397 68957087993756 m452984832
def m469762048 : QM 469762048 68956855489211 := advM 461373440 524288 14 16 68957087993756 70368511673118 68956855489211 m461373440
def m478150656 : QM 478150656 68956735007803 := advM 469762048 524288 14 16 68956855489211 70368623696255 68956735007803 m469762048
def m483917824 : QM 483917824 68956720395337 := advM 478150656 524288 14 11 68956735007803 70368729565197 68956720395337 m478150656
theorem middle : H2Finish.mid 30110134441897 31110 2343 % 70368744177663 = 68956720395337 := by
  have h := H2MiddleChain.finish (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175) (d := 15) (A := 483917824) (M := 70368744177663) (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m483917824
end W844Large4
end

section
open Finset H2Lmo H2EasyI H2Levels H2Finish H2Target H2CatI2
namespace W844Large4
theorem spec_res : Spec (31110+1) 31110 30110134441897 % 70368744177663 = 68770102583585 := by
  have hs := (((((inner2_2.add inner2_3).add inner2_5).add inner2_7).add inner2_11).add inner2_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (31110+1) 31110 30110134441897) ≡ (-89364235833 : ℤ) [ZMOD 70368744177663] :=
    (H2Finish.small (fun r => H2Lmo.Inner r (31110+1) 31110 30110134441897)).symm ▸ hs
  rw [H2Finish.parts (x := 30110134441897) (y := 31110) (Re := 2343) (by decide) (by decide), catI_exact]
  have hm := middle
  unfold Int.ModEq at hsm
  omega
theorem endpoint : Nat.primeCounting 30110134441897 = 1003670521508 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity2
  have hb : Nat.primeCounting 30110134441897 ≤ 30110134441897+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844Large4
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H4 := by
  change Nat.primeCounting 30110134441897 ≤ 1003670521508
  rw [W844Large4.endpoint] <;> decide
