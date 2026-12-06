import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! The 465 strict prime ranks certify the registered bounds for slopes 18 and 19.
The segmented sieve and popcount are due to @tushargupta-hy, the forward reduction
to @Wrosoly. Khai-Hoan Nguyen-Dang found the counterexample to Zhi-Wei Sun’s conjecture. -/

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
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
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
open Finset H2Seg H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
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
open Finset H2Phi H2Seg H2Pop
namespace H2Count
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
open Finset H2Phi H2Seg H2Pop H2Count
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
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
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
open Finset H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
namespace H2Primes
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
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
namespace H2SegT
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
end H2TargetOrd
end

section
open Finset H2Pop
namespace H2Query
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
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
end H2TargetRank
end

section
open H2Glue H2Pop H2Demo H2Primes H2Enum H2Masks
namespace H2WheelF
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
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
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
end H1P2E
end

/-!
# Simultaneous exact ranks within an odd-prime sieve segment

One segmented sieve supplies all query points in its interval. The first
query counts the initial bits and each subsequent query counts only the bits
between consecutive cutoffs. The final endpoint also certifies the starting
rank of the next segment. The underlying prime sieve and exact bit counter
are due to @tushargupta-hy (upstream PR #188865).
-/

namespace ForwardRanks854
open H2Masks H2SegT H1P2E

/-- Count the bits of a segment between two offsets. -/
noncomputable def intervalCount (mask o t : ℕ) : ℕ :=
  ecnt ((mask >>> o) &&& (2 ^ (t-o) - 1)) (t-o)

theorem step {A S o t k Y : ℕ} {PL : List ℕ}
    (primes : PrimeList (k-1) PL) (cut : 3 ≤ k)
    (valid : k = Y ∨ (k ≤ Y ∧ Y ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (cap : S ≤ 524286) (hot : o ≤ t) (ht : t ≤ S) :
    Fc Y (A+t) = Fc Y (A+o) + intervalCount (segTab A S PL) o t := by
  have rt := Fc_exact (A := A) primes cut valid ht
  have ro := Fc_exact (A := A) primes cut valid (hot.trans ht)
  have divided := H2Query.cnt_split (T := segTab A S PL) (N1 := S) (N2 := S)
    (N3 := t-o) (C := t-o) hot (by omega) ht (hot.trans ht) (le_refl _)
  rw [Nat.mod_mod] at divided
  unfold intervalCount
  rw [Nat.and_two_pow_sub_one_eq_mod,
    ecnt_spec (N := t-o) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) (le_refl _)]
  omega

/-- Validate absolute survivor counts using differences inside a single mask. -/
noncomputable def verify (mask S o c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (t,d) :: rest =>
    decide (o ≤ t ∧ t ≤ S ∧ c + intervalCount mask o t = d) && verify mask S t d rest

theorem verify_correct {A S k Y : ℕ} {PL : List ℕ}
    (primes : PrimeList (k-1) PL) (cut : 3 ≤ k)
    (valid : k = Y ∨ (k ≤ Y ∧ Y ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (cap : S ≤ 524286) {o c : ℕ} (rows : List (ℕ × ℕ))
    (start : Fc Y (A+o) = c)
    (ok : verify (segTab A S PL) S o c rows = true) :
    ∀ p ∈ rows, Fc Y (A+p.1) = p.2 := by
  induction rows generalizing o c with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨t,d⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hot, ht, hc⟩, tail⟩ := ok
    have hnow : Fc Y (A+t) = d := by
      rw [step primes cut valid cap hot ht, start, hc]
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      exact hnow
    · exact ih hnow tail q hq

/-- A physical prime-count query before Y squared is recovered by adding back
the primes below the cutoff and removing the survivor 1. -/
theorem prime_equation {arg Y c p : ℕ} (positive : 0 < arg) (cut : 3 ≤ Y)
    (small : arg - 1 < Y^2) (begun : Y ≤ arg)
    (hc : Fc Y (arg/2) = c) (hp : Nat.primeCounting (Y-1) = p) :
    Nat.primeCounting' arg = c+p-1 := by
  rw [← Nat.primeCounting_sub_one]
  exact H2TargetRank.pi_from_fc (z := arg-1) cut small (by omega)
    (by omega) rfl hc hp

end ForwardRanks854

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Bands
open H2Masks H2WheelF H2TargetOrd

set_option maxRecDepth 250000 in
def p1536 : List ℕ := [1531,1523,1511,1499,1493,1489,1487,1483,1481,1471,1459,1453,1451,1447,1439,1433,1429,1427,1423,1409,1399,1381,1373,1367,1361,1327,1321,1319,1307,1303,1301,1297,1291,1289,1283,1279,1277,1259,1249,1237,1231,1229,1223,1217,1213,1201,1193,1187,1181,1171,1163,1153,1151,1129,1123,1117,1109,1103,1097,1093,1091,1087,1069,1063,1061,1051,1049,1039,1033,1031,1021,1019,1013,1009,997,991,983,977,971,967,953,947,941,937,929,919,911,907,887,883,881,877,863,859,857,853,839,829,827,823,821,811,809,797,787,773,769,761,757,751,743,739,733,727,719,709,701,691,683,677,673,661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]

set_option maxRecDepth 250000 in
def p2048 : List ℕ := [2039,2029,2027,2017,2011,2003,1999,1997,1993,1987,1979,1973,1951,1949,1933,1931,1913,1907,1901,1889,1879,1877,1873,1871,1867,1861,1847,1831,1823,1811,1801,1789,1787,1783,1777,1759,1753,1747,1741,1733,1723,1721,1709,1699,1697,1693,1669,1667,1663,1657,1637,1627,1621,1619,1613,1609,1607,1601,1597,1583,1579,1571,1567,1559,1553,1549,1543] ++ p1536

set_option maxRecDepth 250000 in
def p2560 : List ℕ := [2557,2551,2549,2543,2539,2531,2521,2503,2477,2473,2467,2459,2447,2441,2437,2423,2417,2411,2399,2393,2389,2383,2381,2377,2371,2357,2351,2347,2341,2339,2333,2311,2309,2297,2293,2287,2281,2273,2269,2267,2251,2243,2239,2237,2221,2213,2207,2203,2179,2161,2153,2143,2141,2137,2131,2129,2113,2111,2099,2089,2087,2083,2081,2069,2063,2053] ++ p2048

set_option maxRecDepth 250000 in
def p3072 : List ℕ := [3067,3061,3049,3041,3037,3023,3019,3011,3001,2999,2971,2969,2963,2957,2953,2939,2927,2917,2909,2903,2897,2887,2879,2861,2857,2851,2843,2837,2833,2819,2803,2801,2797,2791,2789,2777,2767,2753,2749,2741,2731,2729,2719,2713,2711,2707,2699,2693,2689,2687,2683,2677,2671,2663,2659,2657,2647,2633,2621,2617,2609,2593,2591,2579] ++ p2560

set_option maxRecDepth 250000 in
def p3584 : List ℕ := [3583,3581,3571,3559,3557,3547,3541,3539,3533,3529,3527,3517,3511,3499,3491,3469,3467,3463,3461,3457,3449,3433,3413,3407,3391,3389,3373,3371,3361,3359,3347,3343,3331,3329,3323,3319,3313,3307,3301,3299,3271,3259,3257,3253,3251,3229,3221,3217,3209,3203,3191,3187,3181,3169,3167,3163,3137,3121,3119,3109,3089,3083,3079] ++ p3072

set_option maxRecDepth 250000 in
def p4096 : List ℕ := [4093,4091,4079,4073,4057,4051,4049,4027,4021,4019,4013,4007,4003,4001,3989,3967,3947,3943,3931,3929,3923,3919,3917,3911,3907,3889,3881,3877,3863,3853,3851,3847,3833,3823,3821,3803,3797,3793,3779,3769,3767,3761,3739,3733,3727,3719,3709,3701,3697,3691,3677,3673,3671,3659,3643,3637,3631,3623,3617,3613,3607,3593] ++ p3584

set_option maxRecDepth 250000 in
def p4608 : List ℕ := [4603,4597,4591,4583,4567,4561,4549,4547,4523,4519,4517,4513,4507,4493,4483,4481,4463,4457,4451,4447,4441,4423,4421,4409,4397,4391,4373,4363,4357,4349,4339,4337,4327,4297,4289,4283,4273,4271,4261,4259,4253,4243,4241,4231,4229,4219,4217,4211,4201,4177,4159,4157,4153,4139,4133,4129,4127,4111,4099] ++ p4096

set_option maxRecDepth 250000 in
def p5120 : List ℕ := [5119,5113,5107,5101,5099,5087,5081,5077,5059,5051,5039,5023,5021,5011,5009,5003,4999,4993,4987,4973,4969,4967,4957,4951,4943,4937,4933,4931,4919,4909,4903,4889,4877,4871,4861,4831,4817,4813,4801,4799,4793,4789,4787,4783,4759,4751,4733,4729,4723,4721,4703,4691,4679,4673,4663,4657,4651,4649,4643,4639,4637,4621] ++ p4608

set_option maxRecDepth 250000 in
def p5632 : List ℕ := [5623,5591,5581,5573,5569,5563,5557,5531,5527,5521,5519,5507,5503,5501,5483,5479,5477,5471,5449,5443,5441,5437,5431,5419,5417,5413,5407,5399,5393,5387,5381,5351,5347,5333,5323,5309,5303,5297,5281,5279,5273,5261,5237,5233,5231,5227,5209,5197,5189,5179,5171,5167,5153,5147] ++ p5120

set_option maxRecDepth 250000 in
def p6144 : List ℕ := [6143,6133,6131,6121,6113,6101,6091,6089,6079,6073,6067,6053,6047,6043,6037,6029,6011,6007,5987,5981,5953,5939,5927,5923,5903,5897,5881,5879,5869,5867,5861,5857,5851,5849,5843,5839,5827,5821,5813,5807,5801,5791,5783,5779,5749,5743,5741,5737,5717,5711,5701,5693,5689,5683,5669,5659,5657,5653,5651,5647,5641,5639] ++ p5632

set_option maxRecDepth 250000 in
def p6656 : List ℕ := [6653,6637,6619,6607,6599,6581,6577,6571,6569,6563,6553,6551,6547,6529,6521,6491,6481,6473,6469,6451,6449,6427,6421,6397,6389,6379,6373,6367,6361,6359,6353,6343,6337,6329,6323,6317,6311,6301,6299,6287,6277,6271,6269,6263,6257,6247,6229,6221,6217,6211,6203,6199,6197,6173,6163,6151] ++ p6144

set_option maxRecDepth 250000 in
def p7168 : List ℕ := [7159,7151,7129,7127,7121,7109,7103,7079,7069,7057,7043,7039,7027,7019,7013,7001,6997,6991,6983,6977,6971,6967,6961,6959,6949,6947,6917,6911,6907,6899,6883,6871,6869,6863,6857,6841,6833,6829,6827,6823,6803,6793,6791,6781,6779,6763,6761,6737,6733,6719,6709,6703,6701,6691,6689,6679,6673,6661,6659] ++ p6656

set_option maxRecDepth 250000 in
def p7680 : List ℕ := [7673,7669,7649,7643,7639,7621,7607,7603,7591,7589,7583,7577,7573,7561,7559,7549,7547,7541,7537,7529,7523,7517,7507,7499,7489,7487,7481,7477,7459,7457,7451,7433,7417,7411,7393,7369,7351,7349,7333,7331,7321,7309,7307,7297,7283,7253,7247,7243,7237,7229,7219,7213,7211,7207,7193,7187,7177] ++ p7168

set_option maxRecDepth 250000 in
def p8192 : List ℕ := [8191,8179,8171,8167,8161,8147,8123,8117,8111,8101,8093,8089,8087,8081,8069,8059,8053,8039,8017,8011,8009,7993,7963,7951,7949,7937,7933,7927,7919,7907,7901,7883,7879,7877,7873,7867,7853,7841,7829,7823,7817,7793,7789,7759,7757,7753,7741,7727,7723,7717,7703,7699,7691,7687,7681] ++ p7680

set_option maxRecDepth 250000 in
def p8704 : List ℕ := [8699,8693,8689,8681,8677,8669,8663,8647,8641,8629,8627,8623,8609,8599,8597,8581,8573,8563,8543,8539,8537,8527,8521,8513,8501,8467,8461,8447,8443,8431,8429,8423,8419,8389,8387,8377,8369,8363,8353,8329,8317,8311,8297,8293,8291,8287,8273,8269,8263,8243,8237,8233,8231,8221,8219,8209] ++ p8192

set_option maxRecDepth 250000 in
def p9216 : List ℕ := [9209,9203,9199,9187,9181,9173,9161,9157,9151,9137,9133,9127,9109,9103,9091,9067,9059,9049,9043,9041,9029,9013,9011,9007,9001,8999,8971,8969,8963,8951,8941,8933,8929,8923,8893,8887,8867,8863,8861,8849,8839,8837,8831,8821,8819,8807,8803,8783,8779,8761,8753,8747,8741,8737,8731,8719,8713,8707] ++ p8704

set_option maxRecDepth 250000 in
def p9728 : List ℕ := [9721,9719,9697,9689,9679,9677,9661,9649,9643,9631,9629,9623,9619,9613,9601,9587,9551,9547,9539,9533,9521,9511,9497,9491,9479,9473,9467,9463,9461,9439,9437,9433,9431,9421,9419,9413,9403,9397,9391,9377,9371,9349,9343,9341,9337,9323,9319,9311,9293,9283,9281,9277,9257,9241,9239,9227,9221] ++ p9216

set_option maxRecDepth 250000 in
def p10240 : List ℕ := [10223,10211,10193,10181,10177,10169,10163,10159,10151,10141,10139,10133,10111,10103,10099,10093,10091,10079,10069,10067,10061,10039,10037,10009,10007,9973,9967,9949,9941,9931,9929,9923,9907,9901,9887,9883,9871,9859,9857,9851,9839,9833,9829,9817,9811,9803,9791,9787,9781,9769,9767,9749,9743,9739,9733] ++ p9728

set_option maxRecDepth 250000 in
def p10752 : List ℕ := [10739,10733,10729,10723,10711,10709,10691,10687,10667,10663,10657,10651,10639,10631,10627,10613,10607,10601,10597,10589,10567,10559,10531,10529,10513,10501,10499,10487,10477,10463,10459,10457,10453,10433,10429,10427,10399,10391,10369,10357,10343,10337,10333,10331,10321,10313,10303,10301,10289,10273,10271,10267,10259,10253,10247,10243] ++ p10240

set_option maxRecDepth 250000 in
def p11264 : List ℕ := [11261,11257,11251,11243,11239,11213,11197,11177,11173,11171,11161,11159,11149,11131,11119,11117,11113,11093,11087,11083,11071,11069,11059,11057,11047,11027,11003,10993,10987,10979,10973,10957,10949,10939,10937,10909,10903,10891,10889,10883,10867,10861,10859,10853,10847,10837,10831,10799,10789,10781,10771,10753] ++ p10752

set_option maxRecDepth 250000 in
def p11776 : List ℕ := [11743,11731,11719,11717,11701,11699,11689,11681,11677,11657,11633,11621,11617,11597,11593,11587,11579,11551,11549,11527,11519,11503,11497,11491,11489,11483,11471,11467,11447,11443,11437,11423,11411,11399,11393,11383,11369,11353,11351,11329,11321,11317,11311,11299,11287,11279,11273] ++ p11264

set_option maxRecDepth 250000 in
def p12288 : List ℕ := [12281,12277,12269,12263,12253,12251,12241,12239,12227,12211,12203,12197,12163,12161,12157,12149,12143,12119,12113,12109,12107,12101,12097,12073,12071,12049,12043,12041,12037,12011,12007,11987,11981,11971,11969,11959,11953,11941,11939,11933,11927,11923,11909,11903,11897,11887,11867,11863,11839,11833,11831,11827,11821,11813,11807,11801,11789,11783,11779,11777] ++ p11776

set_option maxRecDepth 250000 in
def p12800 : List ℕ := [12799,12791,12781,12763,12757,12743,12739,12721,12713,12703,12697,12689,12671,12659,12653,12647,12641,12637,12619,12613,12611,12601,12589,12583,12577,12569,12553,12547,12541,12539,12527,12517,12511,12503,12497,12491,12487,12479,12473,12457,12451,12437,12433,12421,12413,12409,12401,12391,12379,12377,12373,12347,12343,12329,12323,12301,12289] ++ p12288

set_option maxRecDepth 250000 in
def p13312 : List ℕ := [13309,13297,13291,13267,13259,13249,13241,13229,13219,13217,13187,13183,13177,13171,13163,13159,13151,13147,13127,13121,13109,13103,13099,13093,13063,13049,13043,13037,13033,13009,13007,13003,13001,12983,12979,12973,12967,12959,12953,12941,12923,12919,12917,12911,12907,12899,12893,12889,12853,12841,12829,12823,12821,12809] ++ p12800

set_option maxRecDepth 250000 in
def p13824 : List ℕ := [13807,13799,13789,13781,13763,13759,13757,13751,13729,13723,13721,13711,13709,13697,13693,13691,13687,13681,13679,13669,13649,13633,13627,13619,13613,13597,13591,13577,13567,13553,13537,13523,13513,13499,13487,13477,13469,13463,13457,13451,13441,13421,13417,13411,13399,13397,13381,13367,13339,13337,13331,13327,13313] ++ p13312

set_option maxRecDepth 250000 in
def p14336 : List ℕ := [14327,14323,14321,14303,14293,14281,14251,14249,14243,14221,14207,14197,14177,14173,14159,14153,14149,14143,14107,14087,14083,14081,14071,14057,14051,14033,14029,14011,14009,13999,13997,13967,13963,13933,13931,13921,13913,13907,13903,13901,13883,13879,13877,13873,13859,13841,13831,13829] ++ p13824

set_option maxRecDepth 250000 in
def p14848 : List ℕ := [14843,14831,14827,14821,14813,14797,14783,14779,14771,14767,14759,14753,14747,14741,14737,14731,14723,14717,14713,14699,14683,14669,14657,14653,14639,14633,14629,14627,14621,14593,14591,14563,14561,14557,14551,14549,14543,14537,14533,14519,14503,14489,14479,14461,14449,14447,14437,14431,14423,14419,14411,14407,14401,14389,14387,14369,14347,14341] ++ p14336

set_option maxRecDepth 250000 in
def p15360 : List ℕ := [15359,15349,15331,15329,15319,15313,15307,15299,15289,15287,15277,15271,15269,15263,15259,15241,15233,15227,15217,15199,15193,15187,15173,15161,15149,15139,15137,15131,15121,15107,15101,15091,15083,15077,15073,15061,15053,15031,15017,15013,14983,14969,14957,14951,14947,14939,14929,14923,14897,14891,14887,14879,14869,14867,14851] ++ p14848

set_option maxRecDepth 250000 in
def p15872 : List ℕ := [15859,15823,15817,15809,15803,15797,15791,15787,15773,15767,15761,15749,15739,15737,15733,15731,15727,15683,15679,15671,15667,15661,15649,15647,15643,15641,15629,15619,15607,15601,15583,15581,15569,15559,15551,15541,15527,15511,15497,15493,15473,15467,15461,15451,15443,15439,15427,15413,15401,15391,15383,15377,15373,15361] ++ p15360

set_option maxRecDepth 250000 in
def p16384 : List ℕ := [16381,16369,16363,16361,16349,16339,16333,16319,16301,16273,16267,16253,16249,16231,16229,16223,16217,16193,16189,16187,16183,16141,16139,16127,16111,16103,16097,16091,16087,16073,16069,16067,16063,16061,16057,16033,16007,16001,15991,15973,15971,15959,15937,15923,15919,15913,15907,15901,15889,15887,15881,15877] ++ p15872

set_option maxRecDepth 250000 in
def p16896 : List ℕ := [16889,16883,16879,16871,16843,16831,16829,16823,16811,16787,16763,16759,16747,16741,16729,16703,16699,16693,16691,16673,16661,16657,16651,16649,16633,16631,16619,16607,16603,16573,16567,16561,16553,16547,16529,16519,16493,16487,16481,16477,16453,16451,16447,16433,16427,16421,16417,16411] ++ p16384

set_option maxRecDepth 250000 in
def p17408 : List ℕ := [17401,17393,17389,17387,17383,17377,17359,17351,17341,17333,17327,17321,17317,17299,17293,17291,17257,17239,17231,17209,17207,17203,17191,17189,17183,17167,17159,17137,17123,17117,17107,17099,17093,17077,17053,17047,17041,17033,17029,17027,17021,17011,16993,16987,16981,16979,16963,16943,16937,16931,16927,16921,16903,16901] ++ p16896

set_option maxRecDepth 250000 in
def p17920 : List ℕ := [17911,17909,17903,17891,17881,17863,17851,17839,17837,17827,17807,17791,17789,17783,17761,17749,17747,17737,17729,17713,17707,17683,17681,17669,17659,17657,17627,17623,17609,17599,17597,17581,17579,17573,17569,17551,17539,17519,17509,17497,17491,17489,17483,17477,17471,17467,17449,17443,17431,17419,17417] ++ p17408

set_option maxRecDepth 250000 in
def p18432 : List ℕ := [18427,18413,18401,18397,18379,18371,18367,18353,18341,18329,18313,18311,18307,18301,18289,18287,18269,18257,18253,18251,18233,18229,18223,18217,18211,18199,18191,18181,18169,18149,18143,18133,18131,18127,18121,18119,18097,18089,18077,18061,18059,18049,18047,18043,18041,18013,17989,17987,17981,17977,17971,17959,17957,17939,17929,17923,17921] ++ p17920

set_option maxRecDepth 250000 in
def p18944 : List ℕ := [18919,18917,18913,18911,18899,18869,18859,18839,18803,18797,18793,18787,18773,18757,18749,18743,18731,18719,18713,18701,18691,18679,18671,18661,18637,18617,18593,18587,18583,18553,18541,18539,18523,18521,18517,18503,18493,18481,18461,18457,18451,18443,18439,18433] ++ p18432

set_option maxRecDepth 250000 in
def p19456 : List ℕ := [19447,19441,19433,19429,19427,19423,19421,19417,19403,19391,19387,19381,19379,19373,19333,19319,19309,19301,19289,19273,19267,19259,19249,19237,19231,19219,19213,19211,19207,19183,19181,19163,19157,19141,19139,19121,19087,19081,19079,19073,19069,19051,19037,19031,19013,19009,19001,18979,18973,18959,18947] ++ p18944

set_option maxRecDepth 250000 in
def p19968 : List ℕ := [19963,19961,19949,19937,19927,19919,19913,19891,19889,19867,19861,19853,19843,19841,19819,19813,19801,19793,19777,19763,19759,19753,19751,19739,19727,19717,19709,19699,19697,19687,19681,19661,19609,19603,19597,19583,19577,19571,19559,19553,19543,19541,19531,19507,19501,19489,19483,19477,19471,19469,19463,19457] ++ p19456

set_option maxRecDepth 250000 in
def p20480 : List ℕ := [20479,20477,20443,20441,20431,20411,20407,20399,20393,20389,20369,20359,20357,20353,20347,20341,20333,20327,20323,20297,20287,20269,20261,20249,20233,20231,20219,20201,20183,20177,20173,20161,20149,20147,20143,20129,20123,20117,20113,20107,20101,20089,20071,20063,20051,20047,20029,20023,20021,20011,19997,19993,19991,19979,19973] ++ p19968

set_option maxRecDepth 250000 in
def p20992 : List ℕ := [20983,20981,20963,20959,20947,20939,20929,20921,20903,20899,20897,20887,20879,20873,20857,20849,20809,20807,20789,20773,20771,20759,20753,20749,20747,20743,20731,20719,20717,20707,20693,20681,20663,20641,20639,20627,20611,20599,20593,20563,20551,20549,20543,20533,20521,20509,20507,20483] ++ p20480

set_option maxRecDepth 250000 in
def p21504 : List ℕ := [21503,21499,21493,21491,21487,21481,21467,21433,21419,21407,21401,21397,21391,21383,21379,21377,21347,21341,21323,21319,21317,21313,21283,21277,21269,21247,21227,21221,21211,21193,21191,21187,21179,21169,21163,21157,21149,21143,21139,21121,21107,21101,21089,21067,21061,21059,21031,21023,21019,21017,21013,21011,21001] ++ p20992

set_option maxRecDepth 250000 in
def p22016 : List ℕ := [22013,22003,21997,21991,21977,21961,21943,21937,21929,21911,21893,21881,21871,21863,21859,21851,21841,21839,21821,21817,21803,21799,21787,21773,21767,21757,21751,21739,21737,21727,21713,21701,21683,21673,21661,21649,21647,21617,21613,21611,21601,21599,21589,21587,21577,21569,21563,21559,21557,21529,21523,21521,21517] ++ p21504

set_option maxRecDepth 250000 in
def p22528 : List ℕ := [22511,22501,22483,22481,22469,22453,22447,22441,22433,22409,22397,22391,22381,22369,22367,22349,22343,22307,22303,22291,22283,22279,22277,22273,22271,22259,22247,22229,22193,22189,22171,22159,22157,22153,22147,22133,22129,22123,22111,22109,22093,22091,22079,22073,22067,22063,22051,22039,22037,22031,22027] ++ p22016

set_option maxRecDepth 250000 in
def p23040 : List ℕ := [23039,23029,23027,23021,23017,23011,23003,22993,22973,22963,22961,22943,22937,22921,22907,22901,22877,22871,22861,22859,22853,22817,22811,22807,22787,22783,22777,22769,22751,22741,22739,22727,22721,22717,22709,22699,22697,22691,22679,22669,22651,22643,22639,22637,22621,22619,22613,22573,22571,22567,22549,22543,22541,22531] ++ p22528

set_option maxRecDepth 250000 in
def p23552 : List ℕ := [23549,23539,23537,23531,23509,23497,23473,23459,23447,23431,23417,23399,23371,23369,23357,23339,23333,23327,23321,23311,23297,23293,23291,23279,23269,23251,23227,23209,23203,23201,23197,23189,23173,23167,23159,23143,23131,23117,23099,23087,23081,23071,23063,23059,23057,23053,23041] ++ p23040

set_option maxRecDepth 250000 in
def p24064 : List ℕ := [24061,24049,24043,24029,24023,24019,24007,24001,23993,23981,23977,23971,23957,23929,23917,23911,23909,23899,23893,23887,23879,23873,23869,23857,23833,23831,23827,23819,23813,23801,23789,23773,23767,23761,23753,23747,23743,23741,23719,23689,23687,23677,23671,23669,23663,23633,23629,23627,23623,23609,23603,23599,23593,23581,23567,23563,23561,23557] ++ p23552

set_option maxRecDepth 250000 in
def p24301 : List ℕ := [24281,24251,24247,24239,24229,24223,24203,24197,24181,24179,24169,24151,24137,24133,24121,24113,24109,24107,24103,24097,24091,24083,24077,24071] ++ p24064

set_option maxRecDepth 250000 in
theorem ok24301 : PrimeList 24300 p24301 := by
  rw [show p24301 = (primes 24300).reverse from by decide +kernel]
  have h : PrimeList 24300 (primes 24300) := primes_ok (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · simpa using h.nodup
  · intro p
    simpa using h.mem p

set_option maxRecDepth 250000 in
theorem ok1536 : PrimeList 1535 p1536 := by
  rw [show p1536 = filt 1536 p24301 from by decide +kernel]
  exact filt_ok (k := 1536) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok2048 : PrimeList 2047 p2048 := by
  rw [show p2048 = filt 2048 p24301 from by decide +kernel]
  exact filt_ok (k := 2048) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok2560 : PrimeList 2559 p2560 := by
  rw [show p2560 = filt 2560 p24301 from by decide +kernel]
  exact filt_ok (k := 2560) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok3072 : PrimeList 3071 p3072 := by
  rw [show p3072 = filt 3072 p24301 from by decide +kernel]
  exact filt_ok (k := 3072) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok3584 : PrimeList 3583 p3584 := by
  rw [show p3584 = filt 3584 p24301 from by decide +kernel]
  exact filt_ok (k := 3584) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok4096 : PrimeList 4095 p4096 := by
  rw [show p4096 = filt 4096 p24301 from by decide +kernel]
  exact filt_ok (k := 4096) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok4608 : PrimeList 4607 p4608 := by
  rw [show p4608 = filt 4608 p24301 from by decide +kernel]
  exact filt_ok (k := 4608) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok5120 : PrimeList 5119 p5120 := by
  rw [show p5120 = filt 5120 p24301 from by decide +kernel]
  exact filt_ok (k := 5120) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok5632 : PrimeList 5631 p5632 := by
  rw [show p5632 = filt 5632 p24301 from by decide +kernel]
  exact filt_ok (k := 5632) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok6144 : PrimeList 6143 p6144 := by
  rw [show p6144 = filt 6144 p24301 from by decide +kernel]
  exact filt_ok (k := 6144) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok6656 : PrimeList 6655 p6656 := by
  rw [show p6656 = filt 6656 p24301 from by decide +kernel]
  exact filt_ok (k := 6656) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok7168 : PrimeList 7167 p7168 := by
  rw [show p7168 = filt 7168 p24301 from by decide +kernel]
  exact filt_ok (k := 7168) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok7680 : PrimeList 7679 p7680 := by
  rw [show p7680 = filt 7680 p24301 from by decide +kernel]
  exact filt_ok (k := 7680) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok8192 : PrimeList 8191 p8192 := by
  rw [show p8192 = filt 8192 p24301 from by decide +kernel]
  exact filt_ok (k := 8192) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok8704 : PrimeList 8703 p8704 := by
  rw [show p8704 = filt 8704 p24301 from by decide +kernel]
  exact filt_ok (k := 8704) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok9216 : PrimeList 9215 p9216 := by
  rw [show p9216 = filt 9216 p24301 from by decide +kernel]
  exact filt_ok (k := 9216) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok9728 : PrimeList 9727 p9728 := by
  rw [show p9728 = filt 9728 p24301 from by decide +kernel]
  exact filt_ok (k := 9728) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok10240 : PrimeList 10239 p10240 := by
  rw [show p10240 = filt 10240 p24301 from by decide +kernel]
  exact filt_ok (k := 10240) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok10752 : PrimeList 10751 p10752 := by
  rw [show p10752 = filt 10752 p24301 from by decide +kernel]
  exact filt_ok (k := 10752) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok11264 : PrimeList 11263 p11264 := by
  rw [show p11264 = filt 11264 p24301 from by decide +kernel]
  exact filt_ok (k := 11264) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok11776 : PrimeList 11775 p11776 := by
  rw [show p11776 = filt 11776 p24301 from by decide +kernel]
  exact filt_ok (k := 11776) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok12288 : PrimeList 12287 p12288 := by
  rw [show p12288 = filt 12288 p24301 from by decide +kernel]
  exact filt_ok (k := 12288) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok12800 : PrimeList 12799 p12800 := by
  rw [show p12800 = filt 12800 p24301 from by decide +kernel]
  exact filt_ok (k := 12800) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok13312 : PrimeList 13311 p13312 := by
  rw [show p13312 = filt 13312 p24301 from by decide +kernel]
  exact filt_ok (k := 13312) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok13824 : PrimeList 13823 p13824 := by
  rw [show p13824 = filt 13824 p24301 from by decide +kernel]
  exact filt_ok (k := 13824) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok14336 : PrimeList 14335 p14336 := by
  rw [show p14336 = filt 14336 p24301 from by decide +kernel]
  exact filt_ok (k := 14336) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok14848 : PrimeList 14847 p14848 := by
  rw [show p14848 = filt 14848 p24301 from by decide +kernel]
  exact filt_ok (k := 14848) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok15360 : PrimeList 15359 p15360 := by
  rw [show p15360 = filt 15360 p24301 from by decide +kernel]
  exact filt_ok (k := 15360) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok15872 : PrimeList 15871 p15872 := by
  rw [show p15872 = filt 15872 p24301 from by decide +kernel]
  exact filt_ok (k := 15872) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok16384 : PrimeList 16383 p16384 := by
  rw [show p16384 = filt 16384 p24301 from by decide +kernel]
  exact filt_ok (k := 16384) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok16896 : PrimeList 16895 p16896 := by
  rw [show p16896 = filt 16896 p24301 from by decide +kernel]
  exact filt_ok (k := 16896) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok17408 : PrimeList 17407 p17408 := by
  rw [show p17408 = filt 17408 p24301 from by decide +kernel]
  exact filt_ok (k := 17408) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok17920 : PrimeList 17919 p17920 := by
  rw [show p17920 = filt 17920 p24301 from by decide +kernel]
  exact filt_ok (k := 17920) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok18432 : PrimeList 18431 p18432 := by
  rw [show p18432 = filt 18432 p24301 from by decide +kernel]
  exact filt_ok (k := 18432) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok18944 : PrimeList 18943 p18944 := by
  rw [show p18944 = filt 18944 p24301 from by decide +kernel]
  exact filt_ok (k := 18944) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok19456 : PrimeList 19455 p19456 := by
  rw [show p19456 = filt 19456 p24301 from by decide +kernel]
  exact filt_ok (k := 19456) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok19968 : PrimeList 19967 p19968 := by
  rw [show p19968 = filt 19968 p24301 from by decide +kernel]
  exact filt_ok (k := 19968) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok20480 : PrimeList 20479 p20480 := by
  rw [show p20480 = filt 20480 p24301 from by decide +kernel]
  exact filt_ok (k := 20480) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok20992 : PrimeList 20991 p20992 := by
  rw [show p20992 = filt 20992 p24301 from by decide +kernel]
  exact filt_ok (k := 20992) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok21504 : PrimeList 21503 p21504 := by
  rw [show p21504 = filt 21504 p24301 from by decide +kernel]
  exact filt_ok (k := 21504) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok22016 : PrimeList 22015 p22016 := by
  rw [show p22016 = filt 22016 p24301 from by decide +kernel]
  exact filt_ok (k := 22016) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok22528 : PrimeList 22527 p22528 := by
  rw [show p22528 = filt 22528 p24301 from by decide +kernel]
  exact filt_ok (k := 22528) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok23040 : PrimeList 23039 p23040 := by
  rw [show p23040 = filt 23040 p24301 from by decide +kernel]
  exact filt_ok (k := 23040) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok23552 : PrimeList 23551 p23552 := by
  rw [show p23552 = filt 23552 p24301 from by decide +kernel]
  exact filt_ok (k := 23552) ok24301 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem ok24064 : PrimeList 24063 p24064 := by
  rw [show p24064 = filt 24064 p24301 from by decide +kernel]
  exact filt_ok (k := 24064) ok24301 (by decide) (by decide)

end ForwardRanks854.Bands


namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2Masks ForwardRanks854.Bands


abbrev F := Fc 24301
abbrev Good (A : ℕ) (rows : List (ℕ × ℕ)) := ∀ p ∈ rows, F (A+p.1) = p.2
set_option maxRecDepth 250000 in
theorem certifyBlock (A S k c : ℕ) (rows : List (ℕ × ℕ)) {PL : List ℕ}
    (primes : PrimeList (k-1) PL)
    (bounds : 3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S PL) S 0 c rows = true) : Good A rows :=
  verify_correct (o := 0) (c := c) primes bounds.1 bounds.2.2.2
    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok

set_option maxRecDepth 250000 in
theorem primeCut : Nat.primeCounting 24300 = 2700 :=
  (H2TargetRank.primeCount_list ok24301).trans (by decide +kernel)
set_option maxRecDepth 250000 in
theorem read {n i c : ℕ} (h : F i = c) (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = i) :
    Nat.primeCounting' n = c+2700-1 :=
  prime_equation (by omega) (by decide) bounds.2.1 bounds.1 (bounds.2.2.symm ▸ h) primeCut

set_option maxRecDepth 250000 in
theorem initial : F 0 = 0 := by simp [F, Fc]

end ForwardRanks854.Table

namespace ForwardRanks854.Table
open ForwardRanks854 ForwardRanks854.Bands H2SegT

private theorem atStop {A off stop value : ℕ} {rows : List (ℕ × ℕ)}
    (h : Good A rows) (mem : (off,value) ∈ rows) (position : A+off=stop) : F stop=value := by
  rw [← position]
  exact h (off,value) mem

private theorem atRank {A n off val : ℕ} {rows : List (ℕ × ℕ)}
    (h : Good A rows) (mem : (off,val) ∈ rows)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2=A+off) :
    Nat.primeCounting' n=val+2700-1 :=
  read (n := n) (i := A+off) (h (off,val) mem) bounds

private def r0 : List (ℕ × ℕ) := [(524286,79325)]
set_option maxRecDepth 250000 in
private noncomputable def m0 : PLift (verify (segTab 0 524286 p24301) 524286 0 0 r0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b0 : Good 0 r0 := certifyBlock 0 524286 24301 0 r0 ok24301 (by decide) initial m0.down
set_option maxRecDepth 250000 in
private theorem e0 : F 524286 = 79325 := atStop (off := 524286) b0 (by decide) (by decide)

private def r1 : List (ℕ × ℕ) := [(524286,152912)]
set_option maxRecDepth 250000 in
private noncomputable def m1 : PLift (verify (segTab 524286 524286 p1536) 524286 0 79325 r1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b1 : Good 524286 r1 := certifyBlock 524286 524286 1536 79325 r1 ok1536 (by decide) e0 m1.down
set_option maxRecDepth 250000 in
private theorem e1 : F 1048572 = 152912 := atStop (off := 524286) b1 (by decide) (by decide)

private def r2 : List (ℕ × ℕ) := [(416676,209459),(524286,223849)]
set_option maxRecDepth 250000 in
private noncomputable def m2 : PLift (verify (segTab 1048572 524286 p2048) 524286 0 152912 r2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b2 : Good 1048572 r2 := certifyBlock 1048572 524286 2048 152912 r2 ok2048 (by decide) e1 m2.down
set_option maxRecDepth 250000 in
private theorem e2 : F 1572858 = 223849 := atStop (off := 524286) b2 (by decide) (by decide)

private def r3 : List (ℕ × ℕ) := [(524286,293247)]
set_option maxRecDepth 250000 in
private noncomputable def m3 : PLift (verify (segTab 1572858 524286 p2048) 524286 0 223849 r3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b3 : Good 1572858 r3 := certifyBlock 1572858 524286 2048 223849 r3 ok2048 (by decide) e2 m3.down
set_option maxRecDepth 250000 in
private theorem e3 : F 2097144 = 293247 := atStop (off := 524286) b3 (by decide) (by decide)

private def r4 : List (ℕ × ℕ) := [(29187,297063),(524286,361495)]
set_option maxRecDepth 250000 in
private noncomputable def m4 : PLift (verify (segTab 2097144 524286 p2560) 524286 0 293247 r4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b4 : Good 2097144 r4 := certifyBlock 2097144 524286 2560 293247 r4 ok2560 (by decide) e3 m4.down
set_option maxRecDepth 250000 in
private theorem e4 : F 2621430 = 361495 := atStop (off := 524286) b4 (by decide) (by decide)

private def r5 : List (ℕ × ℕ) := [(524286,428801)]
set_option maxRecDepth 250000 in
private noncomputable def m5 : PLift (verify (segTab 2621430 524286 p2560) 524286 0 361495 r5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b5 : Good 2621430 r5 := certifyBlock 2621430 524286 2560 361495 r5 ok2560 (by decide) e4 m5.down
set_option maxRecDepth 250000 in
private theorem e5 : F 3145716 = 428801 := atStop (off := 524286) b5 (by decide) (by decide)

private def r6 : List (ℕ × ℕ) := [(228954,457971),(524286,495477)]
set_option maxRecDepth 250000 in
private noncomputable def m6 : PLift (verify (segTab 3145716 524286 p3072) 524286 0 428801 r6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b6 : Good 3145716 r6 := certifyBlock 3145716 524286 3072 428801 r6 ok3072 (by decide) e5 m6.down
set_option maxRecDepth 250000 in
private theorem e6 : F 3670002 = 495477 := atStop (off := 524286) b6 (by decide) (by decide)

private def r7 : List (ℕ × ℕ) := [(524286,561461)]
set_option maxRecDepth 250000 in
private noncomputable def m7 : PLift (verify (segTab 3670002 524286 p3072) 524286 0 495477 r7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b7 : Good 3670002 r7 := certifyBlock 3670002 524286 3072 495477 r7 ok3072 (by decide) e6 m7.down
set_option maxRecDepth 250000 in
private theorem e7 : F 4194288 = 561461 := atStop (off := 524286) b7 (by decide) (by decide)

private def r8 : List (ℕ × ℕ) := [(524286,626984)]
set_option maxRecDepth 250000 in
private noncomputable def m8 : PLift (verify (segTab 4194288 524286 p3072) 524286 0 561461 r8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b8 : Good 4194288 r8 := certifyBlock 4194288 524286 3072 561461 r8 ok3072 (by decide) e7 m8.down
set_option maxRecDepth 250000 in
private theorem e8 : F 4718574 = 626984 := atStop (off := 524286) b8 (by decide) (by decide)

private def r9 : List (ℕ × ℕ) := [(255496,658710),(524286,692014)]
set_option maxRecDepth 250000 in
private noncomputable def m9 : PLift (verify (segTab 4718574 524286 p3584) 524286 0 626984 r9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b9 : Good 4718574 r9 := certifyBlock 4718574 524286 3584 626984 r9 ok3584 (by decide) e8 m9.down
set_option maxRecDepth 250000 in
private theorem e9 : F 5242860 = 692014 := atStop (off := 524286) b9 (by decide) (by decide)

private def r10 : List (ℕ × ℕ) := [(368418,737558),(524286,756700)]
set_option maxRecDepth 250000 in
private noncomputable def m10 : PLift (verify (segTab 5242860 524286 p3584) 524286 0 692014 r10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b10 : Good 5242860 r10 := certifyBlock 5242860 524286 3584 692014 r10 ok3584 (by decide) e9 m10.down
set_option maxRecDepth 250000 in
private theorem e10 : F 5767146 = 756700 := atStop (off := 524286) b10 (by decide) (by decide)

private def r11 : List (ℕ × ℕ) := [(524286,821049)]
set_option maxRecDepth 250000 in
private noncomputable def m11 : PLift (verify (segTab 5767146 524286 p3584) 524286 0 756700 r11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b11 : Good 5767146 r11 := certifyBlock 5767146 524286 3584 756700 r11 ok3584 (by decide) e10 m11.down
set_option maxRecDepth 250000 in
private theorem e11 : F 6291432 = 821049 := atStop (off := 524286) b11 (by decide) (by decide)

private def r12 : List (ℕ × ℕ) := [(524286,884941)]
set_option maxRecDepth 250000 in
private noncomputable def m12 : PLift (verify (segTab 6291432 524286 p4096) 524286 0 821049 r12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b12 : Good 6291432 r12 := certifyBlock 6291432 524286 4096 821049 r12 ok4096 (by decide) e11 m12.down
set_option maxRecDepth 250000 in
private theorem e12 : F 6815718 = 884941 := atStop (off := 524286) b12 (by decide) (by decide)

private def r13 : List (ℕ × ℕ) := [(524286,948650)]
set_option maxRecDepth 250000 in
private noncomputable def m13 : PLift (verify (segTab 6815718 524286 p4096) 524286 0 884941 r13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b13 : Good 6815718 r13 := certifyBlock 6815718 524286 4096 884941 r13 ok4096 (by decide) e12 m13.down
set_option maxRecDepth 250000 in
private theorem e13 : F 7340004 = 948650 := atStop (off := 524286) b13 (by decide) (by decide)

private def r14 : List (ℕ × ℕ) := [(524286,1012032)]
set_option maxRecDepth 250000 in
private noncomputable def m14 : PLift (verify (segTab 7340004 524286 p4096) 524286 0 948650 r14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b14 : Good 7340004 r14 := certifyBlock 7340004 524286 4096 948650 r14 ok4096 (by decide) e13 m14.down
set_option maxRecDepth 250000 in
private theorem e14 : F 7864290 = 1012032 := atStop (off := 524286) b14 (by decide) (by decide)

private def r15 : List (ℕ × ℕ) := [(263271,1043763),(524286,1075168)]
set_option maxRecDepth 250000 in
private noncomputable def m15 : PLift (verify (segTab 7864290 524286 p4096) 524286 0 1012032 r15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b15 : Good 7864290 r15 := certifyBlock 7864290 524286 4096 1012032 r15 ok4096 (by decide) e14 m15.down
set_option maxRecDepth 250000 in
private theorem e15 : F 8388576 = 1075168 := atStop (off := 524286) b15 (by decide) (by decide)

private def r16 : List (ℕ × ℕ) := [(21140,1077750),(524286,1138175)]
set_option maxRecDepth 250000 in
private noncomputable def m16 : PLift (verify (segTab 8388576 524286 p4608) 524286 0 1075168 r16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b16 : Good 8388576 r16 := certifyBlock 8388576 524286 4608 1075168 r16 ok4608 (by decide) e15 m16.down
set_option maxRecDepth 250000 in
private theorem e16 : F 8912862 = 1138175 := atStop (off := 524286) b16 (by decide) (by decide)

private def r17 : List (ℕ × ℕ) := [(524286,1200863)]
set_option maxRecDepth 250000 in
private noncomputable def m17 : PLift (verify (segTab 8912862 524286 p4608) 524286 0 1138175 r17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b17 : Good 8912862 r17 := certifyBlock 8912862 524286 4608 1138175 r17 ok4608 (by decide) e16 m17.down
set_option maxRecDepth 250000 in
private theorem e17 : F 9437148 = 1200863 := atStop (off := 524286) b17 (by decide) (by decide)

private def r18 : List (ℕ × ℕ) := [(524286,1263309)]
set_option maxRecDepth 250000 in
private noncomputable def m18 : PLift (verify (segTab 9437148 524286 p4608) 524286 0 1200863 r18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b18 : Good 9437148 r18 := certifyBlock 9437148 524286 4608 1200863 r18 ok4608 (by decide) e17 m18.down
set_option maxRecDepth 250000 in
private theorem e18 : F 9961434 = 1263309 := atStop (off := 524286) b18 (by decide) (by decide)

private def r19 : List (ℕ × ℕ) := [(524286,1325528)]
set_option maxRecDepth 250000 in
private noncomputable def m19 : PLift (verify (segTab 9961434 524286 p4608) 524286 0 1263309 r19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b19 : Good 9961434 r19 := certifyBlock 9961434 524286 4608 1263309 r19 ok4608 (by decide) e18 m19.down
set_option maxRecDepth 250000 in
private theorem e19 : F 10485720 = 1325528 := atStop (off := 524286) b19 (by decide) (by decide)

private def r20 : List (ℕ × ℕ) := [(397686,1372714),(524286,1387735)]
set_option maxRecDepth 250000 in
private noncomputable def m20 : PLift (verify (segTab 10485720 524286 p5120) 524286 0 1325528 r20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b20 : Good 10485720 r20 := certifyBlock 10485720 524286 5120 1325528 r20 ok5120 (by decide) e19 m20.down
set_option maxRecDepth 250000 in
private theorem e20 : F 11010006 = 1387735 := atStop (off := 524286) b20 (by decide) (by decide)

private def r21 : List (ℕ × ℕ) := [(524286,1449611)]
set_option maxRecDepth 250000 in
private noncomputable def m21 : PLift (verify (segTab 11010006 524286 p5120) 524286 0 1387735 r21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b21 : Good 11010006 r21 := certifyBlock 11010006 524286 5120 1387735 r21 ok5120 (by decide) e20 m21.down
set_option maxRecDepth 250000 in
private theorem e21 : F 11534292 = 1449611 := atStop (off := 524286) b21 (by decide) (by decide)

private def r22 : List (ℕ × ℕ) := [(524286,1511319)]
set_option maxRecDepth 250000 in
private noncomputable def m22 : PLift (verify (segTab 11534292 524286 p5120) 524286 0 1449611 r22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b22 : Good 11534292 r22 := certifyBlock 11534292 524286 5120 1449611 r22 ok5120 (by decide) e21 m22.down
set_option maxRecDepth 250000 in
private theorem e22 : F 12058578 = 1511319 := atStop (off := 524286) b22 (by decide) (by decide)

private def r23 : List (ℕ × ℕ) := [(332018,1550468),(524286,1572957)]
set_option maxRecDepth 250000 in
private noncomputable def m23 : PLift (verify (segTab 12058578 524286 p5120) 524286 0 1511319 r23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b23 : Good 12058578 r23 := certifyBlock 12058578 524286 5120 1511319 r23 ok5120 (by decide) e22 m23.down
set_option maxRecDepth 250000 in
private theorem e23 : F 12582864 = 1572957 := atStop (off := 524286) b23 (by decide) (by decide)

private def r24 : List (ℕ × ℕ) := [(524286,1634349)]
set_option maxRecDepth 250000 in
private noncomputable def m24 : PLift (verify (segTab 12582864 524286 p5120) 524286 0 1572957 r24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b24 : Good 12582864 r24 := certifyBlock 12582864 524286 5120 1572957 r24 ok5120 (by decide) e23 m24.down
set_option maxRecDepth 250000 in
private theorem e24 : F 13107150 = 1634349 := atStop (off := 524286) b24 (by decide) (by decide)

private def r25 : List (ℕ × ℕ) := [(524286,1695715)]
set_option maxRecDepth 250000 in
private noncomputable def m25 : PLift (verify (segTab 13107150 524286 p5632) 524286 0 1634349 r25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b25 : Good 13107150 r25 := certifyBlock 13107150 524286 5632 1634349 r25 ok5632 (by decide) e24 m25.down
set_option maxRecDepth 250000 in
private theorem e25 : F 13631436 = 1695715 := atStop (off := 524286) b25 (by decide) (by decide)

private def r26 : List (ℕ × ℕ) := [(212529,1720515),(524286,1756945)]
set_option maxRecDepth 250000 in
private noncomputable def m26 : PLift (verify (segTab 13631436 524286 p5632) 524286 0 1695715 r26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b26 : Good 13631436 r26 := certifyBlock 13631436 524286 5632 1695715 r26 ok5632 (by decide) e25 m26.down
set_option maxRecDepth 250000 in
private theorem e26 : F 14155722 = 1756945 := atStop (off := 524286) b26 (by decide) (by decide)

private def r27 : List (ℕ × ℕ) := [(524286,1817940)]
set_option maxRecDepth 250000 in
private noncomputable def m27 : PLift (verify (segTab 14155722 524286 p5632) 524286 0 1756945 r27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b27 : Good 14155722 r27 := certifyBlock 14155722 524286 5632 1756945 r27 ok5632 (by decide) e26 m27.down
set_option maxRecDepth 250000 in
private theorem e27 : F 14680008 = 1817940 := atStop (off := 524286) b27 (by decide) (by decide)

private def r28 : List (ℕ × ℕ) := [(524286,1879012)]
set_option maxRecDepth 250000 in
private noncomputable def m28 : PLift (verify (segTab 14680008 524286 p5632) 524286 0 1817940 r28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b28 : Good 14680008 r28 := certifyBlock 14680008 524286 5632 1817940 r28 ok5632 (by decide) e27 m28.down
set_option maxRecDepth 250000 in
private theorem e28 : F 15204294 = 1879012 := atStop (off := 524286) b28 (by decide) (by decide)

private def r29 : List (ℕ × ℕ) := [(524286,1939679)]
set_option maxRecDepth 250000 in
private noncomputable def m29 : PLift (verify (segTab 15204294 524286 p5632) 524286 0 1879012 r29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b29 : Good 15204294 r29 := certifyBlock 15204294 524286 5632 1879012 r29 ok5632 (by decide) e28 m29.down
set_option maxRecDepth 250000 in
private theorem e29 : F 15728580 = 1939679 := atStop (off := 524286) b29 (by decide) (by decide)

private def r30 : List (ℕ × ℕ) := [(524286,2000385)]
set_option maxRecDepth 250000 in
private noncomputable def m30 : PLift (verify (segTab 15728580 524286 p6144) 524286 0 1939679 r30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b30 : Good 15728580 r30 := certifyBlock 15728580 524286 6144 1939679 r30 ok6144 (by decide) e29 m30.down
set_option maxRecDepth 250000 in
private theorem e30 : F 16252866 = 2000385 := atStop (off := 524286) b30 (by decide) (by decide)

private def r31 : List (ℕ × ℕ) := [(524286,2060984)]
set_option maxRecDepth 250000 in
private noncomputable def m31 : PLift (verify (segTab 16252866 524286 p6144) 524286 0 2000385 r31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b31 : Good 16252866 r31 := certifyBlock 16252866 524286 6144 2000385 r31 ok6144 (by decide) e30 m31.down
set_option maxRecDepth 250000 in
private theorem e31 : F 16777152 = 2060984 := atStop (off := 524286) b31 (by decide) (by decide)

private def r32 : List (ℕ × ℕ) := [(104265,2073026),(197022,2083732),(524286,2121262)]
set_option maxRecDepth 250000 in
private noncomputable def m32 : PLift (verify (segTab 16777152 524286 p6144) 524286 0 2060984 r32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b32 : Good 16777152 r32 := certifyBlock 16777152 524286 6144 2060984 r32 ok6144 (by decide) e31 m32.down
set_option maxRecDepth 250000 in
private theorem e32 : F 17301438 = 2121262 := atStop (off := 524286) b32 (by decide) (by decide)

private def r33 : List (ℕ × ℕ) := [(524286,2181545)]
set_option maxRecDepth 250000 in
private noncomputable def m33 : PLift (verify (segTab 17301438 524286 p6144) 524286 0 2121262 r33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b33 : Good 17301438 r33 := certifyBlock 17301438 524286 6144 2121262 r33 ok6144 (by decide) e32 m33.down
set_option maxRecDepth 250000 in
private theorem e33 : F 17825724 = 2181545 := atStop (off := 524286) b33 (by decide) (by decide)

private def r34 : List (ℕ × ℕ) := [(524286,2241774)]
set_option maxRecDepth 250000 in
private noncomputable def m34 : PLift (verify (segTab 17825724 524286 p6144) 524286 0 2181545 r34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b34 : Good 17825724 r34 := certifyBlock 17825724 524286 6144 2181545 r34 ok6144 (by decide) e33 m34.down
set_option maxRecDepth 250000 in
private theorem e34 : F 18350010 = 2241774 := atStop (off := 524286) b34 (by decide) (by decide)

private def r35 : List (ℕ × ℕ) := [(524286,2301947)]
set_option maxRecDepth 250000 in
private noncomputable def m35 : PLift (verify (segTab 18350010 524286 p6144) 524286 0 2241774 r35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b35 : Good 18350010 r35 := certifyBlock 18350010 524286 6144 2241774 r35 ok6144 (by decide) e34 m35.down
set_option maxRecDepth 250000 in
private theorem e35 : F 18874296 = 2301947 := atStop (off := 524286) b35 (by decide) (by decide)

private def r36 : List (ℕ × ℕ) := [(524286,2362082)]
set_option maxRecDepth 250000 in
private noncomputable def m36 : PLift (verify (segTab 18874296 524286 p6656) 524286 0 2301947 r36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b36 : Good 18874296 r36 := certifyBlock 18874296 524286 6656 2301947 r36 ok6656 (by decide) e35 m36.down
set_option maxRecDepth 250000 in
private theorem e36 : F 19398582 = 2362082 := atStop (off := 524286) b36 (by decide) (by decide)

private def r37 : List (ℕ × ℕ) := [(524286,2422195)]
set_option maxRecDepth 250000 in
private noncomputable def m37 : PLift (verify (segTab 19398582 524286 p6656) 524286 0 2362082 r37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b37 : Good 19398582 r37 := certifyBlock 19398582 524286 6656 2362082 r37 ok6656 (by decide) e36 m37.down
set_option maxRecDepth 250000 in
private theorem e37 : F 19922868 = 2422195 := atStop (off := 524286) b37 (by decide) (by decide)

private def r38 : List (ℕ × ℕ) := [(320259,2458763),(524286,2482062)]
set_option maxRecDepth 250000 in
private noncomputable def m38 : PLift (verify (segTab 19922868 524286 p6656) 524286 0 2422195 r38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b38 : Good 19922868 r38 := certifyBlock 19922868 524286 6656 2422195 r38 ok6656 (by decide) e37 m38.down
set_option maxRecDepth 250000 in
private theorem e38 : F 20447154 = 2482062 := atStop (off := 524286) b38 (by decide) (by decide)

private def r39 : List (ℕ × ℕ) := [(524286,2541694)]
set_option maxRecDepth 250000 in
private noncomputable def m39 : PLift (verify (segTab 20447154 524286 p6656) 524286 0 2482062 r39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b39 : Good 20447154 r39 := certifyBlock 20447154 524286 6656 2482062 r39 ok6656 (by decide) e38 m39.down
set_option maxRecDepth 250000 in
private theorem e39 : F 20971440 = 2541694 := atStop (off := 524286) b39 (by decide) (by decide)

private def r40 : List (ℕ × ℕ) := [(524286,2601343)]
set_option maxRecDepth 250000 in
private noncomputable def m40 : PLift (verify (segTab 20971440 524286 p6656) 524286 0 2541694 r40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b40 : Good 20971440 r40 := certifyBlock 20971440 524286 6656 2541694 r40 ok6656 (by decide) e39 m40.down
set_option maxRecDepth 250000 in
private theorem e40 : F 21495726 = 2601343 := atStop (off := 524286) b40 (by decide) (by decide)

private def r41 : List (ℕ × ℕ) := [(349992,2641125),(524286,2660947)]
set_option maxRecDepth 250000 in
private noncomputable def m41 : PLift (verify (segTab 21495726 524286 p6656) 524286 0 2601343 r41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b41 : Good 21495726 r41 := certifyBlock 21495726 524286 6656 2601343 r41 ok6656 (by decide) e40 m41.down
set_option maxRecDepth 250000 in
private theorem e41 : F 22020012 = 2660947 := atStop (off := 524286) b41 (by decide) (by decide)

private def r42 : List (ℕ × ℕ) := [(524286,2720557)]
set_option maxRecDepth 250000 in
private noncomputable def m42 : PLift (verify (segTab 22020012 524286 p7168) 524286 0 2660947 r42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b42 : Good 22020012 r42 := certifyBlock 22020012 524286 7168 2660947 r42 ok7168 (by decide) e41 m42.down
set_option maxRecDepth 250000 in
private theorem e42 : F 22544298 = 2720557 := atStop (off := 524286) b42 (by decide) (by decide)

private def r43 : List (ℕ × ℕ) := [(524286,2780095)]
set_option maxRecDepth 250000 in
private noncomputable def m43 : PLift (verify (segTab 22544298 524286 p7168) 524286 0 2720557 r43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b43 : Good 22544298 r43 := certifyBlock 22544298 524286 7168 2720557 r43 ok7168 (by decide) e42 m43.down
set_option maxRecDepth 250000 in
private theorem e43 : F 23068584 = 2780095 := atStop (off := 524286) b43 (by decide) (by decide)

private def r44 : List (ℕ × ℕ) := [(524286,2839484)]
set_option maxRecDepth 250000 in
private noncomputable def m44 : PLift (verify (segTab 23068584 524286 p7168) 524286 0 2780095 r44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b44 : Good 23068584 r44 := certifyBlock 23068584 524286 7168 2780095 r44 ok7168 (by decide) e43 m44.down
set_option maxRecDepth 250000 in
private theorem e44 : F 23592870 = 2839484 := atStop (off := 524286) b44 (by decide) (by decide)

private def r45 : List (ℕ × ℕ) := [(25536,2842361),(524286,2898602)]
set_option maxRecDepth 250000 in
private noncomputable def m45 : PLift (verify (segTab 23592870 524286 p7168) 524286 0 2839484 r45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b45 : Good 23592870 r45 := certifyBlock 23592870 524286 7168 2839484 r45 ok7168 (by decide) e44 m45.down
set_option maxRecDepth 250000 in
private theorem e45 : F 24117156 = 2898602 := atStop (off := 524286) b45 (by decide) (by decide)

private def r46 : List (ℕ × ℕ) := [(524286,2957829)]
set_option maxRecDepth 250000 in
private noncomputable def m46 : PLift (verify (segTab 24117156 524286 p7168) 524286 0 2898602 r46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b46 : Good 24117156 r46 := certifyBlock 24117156 524286 7168 2898602 r46 ok7168 (by decide) e45 m46.down
set_option maxRecDepth 250000 in
private theorem e46 : F 24641442 = 2957829 := atStop (off := 524286) b46 (by decide) (by decide)

private def r47 : List (ℕ × ℕ) := [(524286,3017109)]
set_option maxRecDepth 250000 in
private noncomputable def m47 : PLift (verify (segTab 24641442 524286 p7168) 524286 0 2957829 r47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b47 : Good 24641442 r47 := certifyBlock 24641442 524286 7168 2957829 r47 ok7168 (by decide) e46 m47.down
set_option maxRecDepth 250000 in
private theorem e47 : F 25165728 = 3017109 := atStop (off := 524286) b47 (by decide) (by decide)

private def r48 : List (ℕ × ℕ) := [(524286,3076191)]
set_option maxRecDepth 250000 in
private noncomputable def m48 : PLift (verify (segTab 25165728 524286 p7168) 524286 0 3017109 r48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b48 : Good 25165728 r48 := certifyBlock 25165728 524286 7168 3017109 r48 ok7168 (by decide) e47 m48.down
set_option maxRecDepth 250000 in
private theorem e48 : F 25690014 = 3076191 := atStop (off := 524286) b48 (by decide) (by decide)

private def r49 : List (ℕ × ℕ) := [(524286,3135202)]
set_option maxRecDepth 250000 in
private noncomputable def m49 : PLift (verify (segTab 25690014 524286 p7680) 524286 0 3076191 r49 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b49 : Good 25690014 r49 := certifyBlock 25690014 524286 7680 3076191 r49 ok7680 (by decide) e48 m49.down
set_option maxRecDepth 250000 in
private theorem e49 : F 26214300 = 3135202 := atStop (off := 524286) b49 (by decide) (by decide)

private def r50 : List (ℕ × ℕ) := [(524286,3194166)]
set_option maxRecDepth 250000 in
private noncomputable def m50 : PLift (verify (segTab 26214300 524286 p7680) 524286 0 3135202 r50 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b50 : Good 26214300 r50 := certifyBlock 26214300 524286 7680 3135202 r50 ok7680 (by decide) e49 m50.down
set_option maxRecDepth 250000 in
private theorem e50 : F 26738586 = 3194166 := atStop (off := 524286) b50 (by decide) (by decide)

private def r51 : List (ℕ × ℕ) := [(332202,3231448),(504073,3250630),(524286,3252896)]
set_option maxRecDepth 250000 in
private noncomputable def m51 : PLift (verify (segTab 26738586 524286 p7680) 524286 0 3194166 r51 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b51 : Good 26738586 r51 := certifyBlock 26738586 524286 7680 3194166 r51 ok7680 (by decide) e50 m51.down
set_option maxRecDepth 250000 in
private theorem e51 : F 27262872 = 3252896 := atStop (off := 524286) b51 (by decide) (by decide)

private def r52 : List (ℕ × ℕ) := [(524286,3311699)]
set_option maxRecDepth 250000 in
private noncomputable def m52 : PLift (verify (segTab 27262872 524286 p7680) 524286 0 3252896 r52 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b52 : Good 27262872 r52 := certifyBlock 27262872 524286 7680 3252896 r52 ok7680 (by decide) e51 m52.down
set_option maxRecDepth 250000 in
private theorem e52 : F 27787158 = 3311699 := atStop (off := 524286) b52 (by decide) (by decide)

private def r53 : List (ℕ × ℕ) := [(524286,3370533)]
set_option maxRecDepth 250000 in
private noncomputable def m53 : PLift (verify (segTab 27787158 524286 p7680) 524286 0 3311699 r53 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b53 : Good 27787158 r53 := certifyBlock 27787158 524286 7680 3311699 r53 ok7680 (by decide) e52 m53.down
set_option maxRecDepth 250000 in
private theorem e53 : F 28311444 = 3370533 := atStop (off := 524286) b53 (by decide) (by decide)

private def r54 : List (ℕ × ℕ) := [(524286,3429368)]
set_option maxRecDepth 250000 in
private noncomputable def m54 : PLift (verify (segTab 28311444 524286 p7680) 524286 0 3370533 r54 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b54 : Good 28311444 r54 := certifyBlock 28311444 524286 7680 3370533 r54 ok7680 (by decide) e53 m54.down
set_option maxRecDepth 250000 in
private theorem e54 : F 28835730 = 3429368 := atStop (off := 524286) b54 (by decide) (by decide)

private def r55 : List (ℕ × ℕ) := [(524286,3487941)]
set_option maxRecDepth 250000 in
private noncomputable def m55 : PLift (verify (segTab 28835730 524286 p7680) 524286 0 3429368 r55 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b55 : Good 28835730 r55 := certifyBlock 28835730 524286 7680 3429368 r55 ok7680 (by decide) e54 m55.down
set_option maxRecDepth 250000 in
private theorem e55 : F 29360016 = 3487941 := atStop (off := 524286) b55 (by decide) (by decide)

private def r56 : List (ℕ × ℕ) := [(524286,3546473)]
set_option maxRecDepth 250000 in
private noncomputable def m56 : PLift (verify (segTab 29360016 524286 p8192) 524286 0 3487941 r56 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b56 : Good 29360016 r56 := certifyBlock 29360016 524286 8192 3487941 r56 ok8192 (by decide) e55 m56.down
set_option maxRecDepth 250000 in
private theorem e56 : F 29884302 = 3546473 := atStop (off := 524286) b56 (by decide) (by decide)

private def r57 : List (ℕ × ℕ) := [(524286,3605076)]
set_option maxRecDepth 250000 in
private noncomputable def m57 : PLift (verify (segTab 29884302 524286 p8192) 524286 0 3546473 r57 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b57 : Good 29884302 r57 := certifyBlock 29884302 524286 8192 3546473 r57 ok8192 (by decide) e56 m57.down
set_option maxRecDepth 250000 in
private theorem e57 : F 30408588 = 3605076 := atStop (off := 524286) b57 (by decide) (by decide)

private def r58 : List (ℕ × ℕ) := [(163983,3623389),(524286,3663427)]
set_option maxRecDepth 250000 in
private noncomputable def m58 : PLift (verify (segTab 30408588 524286 p8192) 524286 0 3605076 r58 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b58 : Good 30408588 r58 := certifyBlock 30408588 524286 8192 3605076 r58 ok8192 (by decide) e57 m58.down
set_option maxRecDepth 250000 in
private theorem e58 : F 30932874 = 3663427 := atStop (off := 524286) b58 (by decide) (by decide)

private def r59 : List (ℕ × ℕ) := [(524286,3721869)]
set_option maxRecDepth 250000 in
private noncomputable def m59 : PLift (verify (segTab 30932874 524286 p8192) 524286 0 3663427 r59 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b59 : Good 30932874 r59 := certifyBlock 30932874 524286 8192 3663427 r59 ok8192 (by decide) e58 m59.down
set_option maxRecDepth 250000 in
private theorem e59 : F 31457160 = 3721869 := atStop (off := 524286) b59 (by decide) (by decide)

private def r60 : List (ℕ × ℕ) := [(524286,3780329)]
set_option maxRecDepth 250000 in
private noncomputable def m60 : PLift (verify (segTab 31457160 524286 p8192) 524286 0 3721869 r60 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b60 : Good 31457160 r60 := certifyBlock 31457160 524286 8192 3721869 r60 ok8192 (by decide) e59 m60.down
set_option maxRecDepth 250000 in
private theorem e60 : F 31981446 = 3780329 := atStop (off := 524286) b60 (by decide) (by decide)

private def r61 : List (ℕ × ℕ) := [(524286,3838484)]
set_option maxRecDepth 250000 in
private noncomputable def m61 : PLift (verify (segTab 31981446 524286 p8192) 524286 0 3780329 r61 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b61 : Good 31981446 r61 := certifyBlock 31981446 524286 8192 3780329 r61 ok8192 (by decide) e60 m61.down
set_option maxRecDepth 250000 in
private theorem e61 : F 32505732 = 3838484 := atStop (off := 524286) b61 (by decide) (by decide)

private def r62 : List (ℕ × ℕ) := [(524286,3896796)]
set_option maxRecDepth 250000 in
private noncomputable def m62 : PLift (verify (segTab 32505732 524286 p8192) 524286 0 3838484 r62 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b62 : Good 32505732 r62 := certifyBlock 32505732 524286 8192 3838484 r62 ok8192 (by decide) e61 m62.down
set_option maxRecDepth 250000 in
private theorem e62 : F 33030018 = 3896796 := atStop (off := 524286) b62 (by decide) (by decide)

private def r63 : List (ℕ × ℕ) := [(2938,3897142),(524286,3955092)]
set_option maxRecDepth 250000 in
private noncomputable def m63 : PLift (verify (segTab 33030018 524286 p8192) 524286 0 3896796 r63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b63 : Good 33030018 r63 := certifyBlock 33030018 524286 8192 3896796 r63 ok8192 (by decide) e62 m63.down
set_option maxRecDepth 250000 in
private theorem e63 : F 33554304 = 3955092 := atStop (off := 524286) b63 (by decide) (by decide)

private def r64 : List (ℕ × ℕ) := [(524286,4013328)]
set_option maxRecDepth 250000 in
private noncomputable def m64 : PLift (verify (segTab 33554304 524286 p8704) 524286 0 3955092 r64 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b64 : Good 33554304 r64 := certifyBlock 33554304 524286 8704 3955092 r64 ok8704 (by decide) e63 m64.down
set_option maxRecDepth 250000 in
private theorem e64 : F 34078590 = 4013328 := atStop (off := 524286) b64 (by decide) (by decide)

private def r65 : List (ℕ × ℕ) := [(21450,4015700),(524286,4071329)]
set_option maxRecDepth 250000 in
private noncomputable def m65 : PLift (verify (segTab 34078590 524286 p8704) 524286 0 4013328 r65 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b65 : Good 34078590 r65 := certifyBlock 34078590 524286 8704 4013328 r65 ok8704 (by decide) e64 m65.down
set_option maxRecDepth 250000 in
private theorem e65 : F 34602876 = 4071329 := atStop (off := 524286) b65 (by decide) (by decide)

private def r66 : List (ℕ × ℕ) := [(524286,4129445)]
set_option maxRecDepth 250000 in
private noncomputable def m66 : PLift (verify (segTab 34602876 524286 p8704) 524286 0 4071329 r66 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b66 : Good 34602876 r66 := certifyBlock 34602876 524286 8704 4071329 r66 ok8704 (by decide) e65 m66.down
set_option maxRecDepth 250000 in
private theorem e66 : F 35127162 = 4129445 := atStop (off := 524286) b66 (by decide) (by decide)

private def r67 : List (ℕ × ℕ) := [(524286,4187438)]
set_option maxRecDepth 250000 in
private noncomputable def m67 : PLift (verify (segTab 35127162 524286 p8704) 524286 0 4129445 r67 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b67 : Good 35127162 r67 := certifyBlock 35127162 524286 8704 4129445 r67 ok8704 (by decide) e66 m67.down
set_option maxRecDepth 250000 in
private theorem e67 : F 35651448 = 4187438 := atStop (off := 524286) b67 (by decide) (by decide)

private def r68 : List (ℕ × ℕ) := [(524286,4245556)]
set_option maxRecDepth 250000 in
private noncomputable def m68 : PLift (verify (segTab 35651448 524286 p8704) 524286 0 4187438 r68 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b68 : Good 35651448 r68 := certifyBlock 35651448 524286 8704 4187438 r68 ok8704 (by decide) e67 m68.down
set_option maxRecDepth 250000 in
private theorem e68 : F 36175734 = 4245556 := atStop (off := 524286) b68 (by decide) (by decide)

private def r69 : List (ℕ × ℕ) := [(524286,4303427)]
set_option maxRecDepth 250000 in
private noncomputable def m69 : PLift (verify (segTab 36175734 524286 p8704) 524286 0 4245556 r69 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b69 : Good 36175734 r69 := certifyBlock 36175734 524286 8704 4245556 r69 ok8704 (by decide) e68 m69.down
set_option maxRecDepth 250000 in
private theorem e69 : F 36700020 = 4303427 := atStop (off := 524286) b69 (by decide) (by decide)

private def r70 : List (ℕ × ℕ) := [(524286,4361229)]
set_option maxRecDepth 250000 in
private noncomputable def m70 : PLift (verify (segTab 36700020 524286 p8704) 524286 0 4303427 r70 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b70 : Good 36700020 r70 := certifyBlock 36700020 524286 8704 4303427 r70 ok8704 (by decide) e69 m70.down
set_option maxRecDepth 250000 in
private theorem e70 : F 37224306 = 4361229 := atStop (off := 524286) b70 (by decide) (by decide)

private def r71 : List (ℕ × ℕ) := [(406533,4406072),(524286,4419102)]
set_option maxRecDepth 250000 in
private noncomputable def m71 : PLift (verify (segTab 37224306 524286 p8704) 524286 0 4361229 r71 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b71 : Good 37224306 r71 := certifyBlock 37224306 524286 8704 4361229 r71 ok8704 (by decide) e70 m71.down
set_option maxRecDepth 250000 in
private theorem e71 : F 37748592 = 4419102 := atStop (off := 524286) b71 (by decide) (by decide)

private def r72 : List (ℕ × ℕ) := [(524286,4476865)]
set_option maxRecDepth 250000 in
private noncomputable def m72 : PLift (verify (segTab 37748592 524286 p9216) 524286 0 4419102 r72 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b72 : Good 37748592 r72 := certifyBlock 37748592 524286 9216 4419102 r72 ok9216 (by decide) e71 m72.down
set_option maxRecDepth 250000 in
private theorem e72 : F 38272878 = 4476865 := atStop (off := 524286) b72 (by decide) (by decide)

private def r73 : List (ℕ × ℕ) := [(524286,4534562)]
set_option maxRecDepth 250000 in
private noncomputable def m73 : PLift (verify (segTab 38272878 524286 p9216) 524286 0 4476865 r73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b73 : Good 38272878 r73 := certifyBlock 38272878 524286 9216 4476865 r73 ok9216 (by decide) e72 m73.down
set_option maxRecDepth 250000 in
private theorem e73 : F 38797164 = 4534562 := atStop (off := 524286) b73 (by decide) (by decide)

private def r74 : List (ℕ × ℕ) := [(377656,4576011),(524286,4592117)]
set_option maxRecDepth 250000 in
private noncomputable def m74 : PLift (verify (segTab 38797164 524286 p9216) 524286 0 4534562 r74 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b74 : Good 38797164 r74 := certifyBlock 38797164 524286 9216 4534562 r74 ok9216 (by decide) e73 m74.down
set_option maxRecDepth 250000 in
private theorem e74 : F 39321450 = 4592117 := atStop (off := 524286) b74 (by decide) (by decide)

private def r75 : List (ℕ × ℕ) := [(524286,4649771)]
set_option maxRecDepth 250000 in
private noncomputable def m75 : PLift (verify (segTab 39321450 524286 p9216) 524286 0 4592117 r75 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b75 : Good 39321450 r75 := certifyBlock 39321450 524286 9216 4592117 r75 ok9216 (by decide) e74 m75.down
set_option maxRecDepth 250000 in
private theorem e75 : F 39845736 = 4649771 := atStop (off := 524286) b75 (by decide) (by decide)

private def r76 : List (ℕ × ℕ) := [(524286,4707349)]
set_option maxRecDepth 250000 in
private noncomputable def m76 : PLift (verify (segTab 39845736 524286 p9216) 524286 0 4649771 r76 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b76 : Good 39845736 r76 := certifyBlock 39845736 524286 9216 4649771 r76 ok9216 (by decide) e75 m76.down
set_option maxRecDepth 250000 in
private theorem e76 : F 40370022 = 4707349 := atStop (off := 524286) b76 (by decide) (by decide)

private def r77 : List (ℕ × ℕ) := [(524286,4765088)]
set_option maxRecDepth 250000 in
private noncomputable def m77 : PLift (verify (segTab 40370022 524286 p9216) 524286 0 4707349 r77 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b77 : Good 40370022 r77 := certifyBlock 40370022 524286 9216 4707349 r77 ok9216 (by decide) e76 m77.down
set_option maxRecDepth 250000 in
private theorem e77 : F 40894308 = 4765088 := atStop (off := 524286) b77 (by decide) (by decide)

private def r78 : List (ℕ × ℕ) := [(249879,4792474),(524286,4822660)]
set_option maxRecDepth 250000 in
private noncomputable def m78 : PLift (verify (segTab 40894308 524286 p9216) 524286 0 4765088 r78 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b78 : Good 40894308 r78 := certifyBlock 40894308 524286 9216 4765088 r78 ok9216 (by decide) e77 m78.down
set_option maxRecDepth 250000 in
private theorem e78 : F 41418594 = 4822660 := atStop (off := 524286) b78 (by decide) (by decide)

private def r79 : List (ℕ × ℕ) := [(524286,4880089)]
set_option maxRecDepth 250000 in
private noncomputable def m79 : PLift (verify (segTab 41418594 524286 p9216) 524286 0 4822660 r79 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b79 : Good 41418594 r79 := certifyBlock 41418594 524286 9216 4822660 r79 ok9216 (by decide) e78 m79.down
set_option maxRecDepth 250000 in
private theorem e79 : F 41942880 = 4880089 := atStop (off := 524286) b79 (by decide) (by decide)

private def r80 : List (ℕ × ℕ) := [(524286,4937398)]
set_option maxRecDepth 250000 in
private noncomputable def m80 : PLift (verify (segTab 41942880 524286 p9216) 524286 0 4880089 r80 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b80 : Good 41942880 r80 := certifyBlock 41942880 524286 9216 4880089 r80 ok9216 (by decide) e79 m80.down
set_option maxRecDepth 250000 in
private theorem e80 : F 42467166 = 4937398 := atStop (off := 524286) b80 (by decide) (by decide)

private def r81 : List (ℕ × ℕ) := [(524286,4994851)]
set_option maxRecDepth 250000 in
private noncomputable def m81 : PLift (verify (segTab 42467166 524286 p9728) 524286 0 4937398 r81 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b81 : Good 42467166 r81 := certifyBlock 42467166 524286 9728 4937398 r81 ok9728 (by decide) e80 m81.down
set_option maxRecDepth 250000 in
private theorem e81 : F 42991452 = 4994851 := atStop (off := 524286) b81 (by decide) (by decide)

private def r82 : List (ℕ × ℕ) := [(524286,5052244)]
set_option maxRecDepth 250000 in
private noncomputable def m82 : PLift (verify (segTab 42991452 524286 p9728) 524286 0 4994851 r82 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b82 : Good 42991452 r82 := certifyBlock 42991452 524286 9728 4994851 r82 ok9728 (by decide) e81 m82.down
set_option maxRecDepth 250000 in
private theorem e82 : F 43515738 = 5052244 := atStop (off := 524286) b82 (by decide) (by decide)

private def r83 : List (ℕ × ℕ) := [(524286,5109559)]
set_option maxRecDepth 250000 in
private noncomputable def m83 : PLift (verify (segTab 43515738 524286 p9728) 524286 0 5052244 r83 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b83 : Good 43515738 r83 := certifyBlock 43515738 524286 9728 5052244 r83 ok9728 (by decide) e82 m83.down
set_option maxRecDepth 250000 in
private theorem e83 : F 44040024 = 5109559 := atStop (off := 524286) b83 (by decide) (by decide)

private def r84 : List (ℕ × ℕ) := [(524286,5166863)]
set_option maxRecDepth 250000 in
private noncomputable def m84 : PLift (verify (segTab 44040024 524286 p9728) 524286 0 5109559 r84 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b84 : Good 44040024 r84 := certifyBlock 44040024 524286 9728 5109559 r84 ok9728 (by decide) e83 m84.down
set_option maxRecDepth 250000 in
private theorem e84 : F 44564310 = 5166863 := atStop (off := 524286) b84 (by decide) (by decide)

private def r85 : List (ℕ × ℕ) := [(57495,5173194),(524286,5224021)]
set_option maxRecDepth 250000 in
private noncomputable def m85 : PLift (verify (segTab 44564310 524286 p9728) 524286 0 5166863 r85 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b85 : Good 44564310 r85 := certifyBlock 44564310 524286 9728 5166863 r85 ok9728 (by decide) e84 m85.down
set_option maxRecDepth 250000 in
private theorem e85 : F 45088596 = 5224021 := atStop (off := 524286) b85 (by decide) (by decide)

private def r86 : List (ℕ × ℕ) := [(524286,5281322)]
set_option maxRecDepth 250000 in
private noncomputable def m86 : PLift (verify (segTab 45088596 524286 p9728) 524286 0 5224021 r86 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b86 : Good 45088596 r86 := certifyBlock 45088596 524286 9728 5224021 r86 ok9728 (by decide) e85 m86.down
set_option maxRecDepth 250000 in
private theorem e86 : F 45612882 = 5281322 := atStop (off := 524286) b86 (by decide) (by decide)

private def r87 : List (ℕ × ℕ) := [(11194,5282543),(524286,5338482)]
set_option maxRecDepth 250000 in
private noncomputable def m87 : PLift (verify (segTab 45612882 524286 p9728) 524286 0 5281322 r87 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b87 : Good 45612882 r87 := certifyBlock 45612882 524286 9728 5281322 r87 ok9728 (by decide) e86 m87.down
set_option maxRecDepth 250000 in
private theorem e87 : F 46137168 = 5338482 := atStop (off := 524286) b87 (by decide) (by decide)

private def r88 : List (ℕ × ℕ) := [(524286,5395526)]
set_option maxRecDepth 250000 in
private noncomputable def m88 : PLift (verify (segTab 46137168 524286 p9728) 524286 0 5338482 r88 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b88 : Good 46137168 r88 := certifyBlock 46137168 524286 9728 5338482 r88 ok9728 (by decide) e87 m88.down
set_option maxRecDepth 250000 in
private theorem e88 : F 46661454 = 5395526 := atStop (off := 524286) b88 (by decide) (by decide)

private def r89 : List (ℕ × ℕ) := [(524286,5452661)]
set_option maxRecDepth 250000 in
private noncomputable def m89 : PLift (verify (segTab 46661454 524286 p9728) 524286 0 5395526 r89 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b89 : Good 46661454 r89 := certifyBlock 46661454 524286 9728 5395526 r89 ok9728 (by decide) e88 m89.down
set_option maxRecDepth 250000 in
private theorem e89 : F 47185740 = 5452661 := atStop (off := 524286) b89 (by decide) (by decide)

private def r90 : List (ℕ × ℕ) := [(524286,5509882)]
set_option maxRecDepth 250000 in
private noncomputable def m90 : PLift (verify (segTab 47185740 524286 p10240) 524286 0 5452661 r90 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b90 : Good 47185740 r90 := certifyBlock 47185740 524286 10240 5452661 r90 ok10240 (by decide) e89 m90.down
set_option maxRecDepth 250000 in
private theorem e90 : F 47710026 = 5509882 := atStop (off := 524286) b90 (by decide) (by decide)

private def r91 : List (ℕ × ℕ) := [(338259,5546699),(524286,5566912)]
set_option maxRecDepth 250000 in
private noncomputable def m91 : PLift (verify (segTab 47710026 524286 p10240) 524286 0 5509882 r91 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b91 : Good 47710026 r91 := certifyBlock 47710026 524286 10240 5509882 r91 ok10240 (by decide) e90 m91.down
set_option maxRecDepth 250000 in
private theorem e91 : F 48234312 = 5566912 := atStop (off := 524286) b91 (by decide) (by decide)

private def r92 : List (ℕ × ℕ) := [(524286,5623986)]
set_option maxRecDepth 250000 in
private noncomputable def m92 : PLift (verify (segTab 48234312 524286 p10240) 524286 0 5566912 r92 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b92 : Good 48234312 r92 := certifyBlock 48234312 524286 10240 5566912 r92 ok10240 (by decide) e91 m92.down
set_option maxRecDepth 250000 in
private theorem e92 : F 48758598 = 5623986 := atStop (off := 524286) b92 (by decide) (by decide)

private def r93 : List (ℕ × ℕ) := [(524286,5681030)]
set_option maxRecDepth 250000 in
private noncomputable def m93 : PLift (verify (segTab 48758598 524286 p10240) 524286 0 5623986 r93 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b93 : Good 48758598 r93 := certifyBlock 48758598 524286 10240 5623986 r93 ok10240 (by decide) e92 m93.down
set_option maxRecDepth 250000 in
private theorem e93 : F 49282884 = 5681030 := atStop (off := 524286) b93 (by decide) (by decide)

private def r94 : List (ℕ × ℕ) := [(524286,5737830)]
set_option maxRecDepth 250000 in
private noncomputable def m94 : PLift (verify (segTab 49282884 524286 p10240) 524286 0 5681030 r94 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b94 : Good 49282884 r94 := certifyBlock 49282884 524286 10240 5681030 r94 ok10240 (by decide) e93 m94.down
set_option maxRecDepth 250000 in
private theorem e94 : F 49807170 = 5737830 := atStop (off := 524286) b94 (by decide) (by decide)

private def r95 : List (ℕ × ℕ) := [(524286,5794685)]
set_option maxRecDepth 250000 in
private noncomputable def m95 : PLift (verify (segTab 49807170 524286 p10240) 524286 0 5737830 r95 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b95 : Good 49807170 r95 := certifyBlock 49807170 524286 10240 5737830 r95 ok10240 (by decide) e94 m95.down
set_option maxRecDepth 250000 in
private theorem e95 : F 50331456 = 5794685 := atStop (off := 524286) b95 (by decide) (by decide)

private def r96 : List (ℕ × ℕ) := [(524286,5851586)]
set_option maxRecDepth 250000 in
private noncomputable def m96 : PLift (verify (segTab 50331456 524286 p10240) 524286 0 5794685 r96 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b96 : Good 50331456 r96 := certifyBlock 50331456 524286 10240 5794685 r96 ok10240 (by decide) e95 m96.down
set_option maxRecDepth 250000 in
private theorem e96 : F 50855742 = 5851586 := atStop (off := 524286) b96 (by decide) (by decide)

private def r97 : List (ℕ × ℕ) := [(524286,5908635)]
set_option maxRecDepth 250000 in
private noncomputable def m97 : PLift (verify (segTab 50855742 524286 p10240) 524286 0 5851586 r97 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b97 : Good 50855742 r97 := certifyBlock 50855742 524286 10240 5851586 r97 ok10240 (by decide) e96 m97.down
set_option maxRecDepth 250000 in
private theorem e97 : F 51380028 = 5908635 := atStop (off := 524286) b97 (by decide) (by decide)

private def r98 : List (ℕ × ℕ) := [(29802,5911813),(524286,5965377)]
set_option maxRecDepth 250000 in
private noncomputable def m98 : PLift (verify (segTab 51380028 524286 p10240) 524286 0 5908635 r98 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b98 : Good 51380028 r98 := certifyBlock 51380028 524286 10240 5908635 r98 ok10240 (by decide) e97 m98.down
set_option maxRecDepth 250000 in
private theorem e98 : F 51904314 = 5965377 := atStop (off := 524286) b98 (by decide) (by decide)

private def r99 : List (ℕ × ℕ) := [(431816,6012268),(524286,6022289)]
set_option maxRecDepth 250000 in
private noncomputable def m99 : PLift (verify (segTab 51904314 524286 p10240) 524286 0 5965377 r99 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b99 : Good 51904314 r99 := certifyBlock 51904314 524286 10240 5965377 r99 ok10240 (by decide) e98 m99.down
set_option maxRecDepth 250000 in
private theorem e99 : F 52428600 = 6022289 := atStop (off := 524286) b99 (by decide) (by decide)

private def r100 : List (ℕ × ℕ) := [(524286,6079010)]
set_option maxRecDepth 250000 in
private noncomputable def m100 : PLift (verify (segTab 52428600 524286 p10752) 524286 0 6022289 r100 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b100 : Good 52428600 r100 := certifyBlock 52428600 524286 10752 6022289 r100 ok10752 (by decide) e99 m100.down
set_option maxRecDepth 250000 in
private theorem e100 : F 52952886 = 6079010 := atStop (off := 524286) b100 (by decide) (by decide)

private def r101 : List (ℕ × ℕ) := [(524286,6135637)]
set_option maxRecDepth 250000 in
private noncomputable def m101 : PLift (verify (segTab 52952886 524286 p10752) 524286 0 6079010 r101 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b101 : Good 52952886 r101 := certifyBlock 52952886 524286 10752 6079010 r101 ok10752 (by decide) e100 m101.down
set_option maxRecDepth 250000 in
private theorem e101 : F 53477172 = 6135637 := atStop (off := 524286) b101 (by decide) (by decide)

private def r102 : List (ℕ × ℕ) := [(524286,6192425)]
set_option maxRecDepth 250000 in
private noncomputable def m102 : PLift (verify (segTab 53477172 524286 p10752) 524286 0 6135637 r102 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b102 : Good 53477172 r102 := certifyBlock 53477172 524286 10752 6135637 r102 ok10752 (by decide) e101 m102.down
set_option maxRecDepth 250000 in
private theorem e102 : F 54001458 = 6192425 := atStop (off := 524286) b102 (by decide) (by decide)

private def r103 : List (ℕ × ℕ) := [(524286,6249261)]
set_option maxRecDepth 250000 in
private noncomputable def m103 : PLift (verify (segTab 54001458 524286 p10752) 524286 0 6192425 r103 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b103 : Good 54001458 r103 := certifyBlock 54001458 524286 10752 6192425 r103 ok10752 (by decide) e102 m103.down
set_option maxRecDepth 250000 in
private theorem e103 : F 54525744 = 6249261 := atStop (off := 524286) b103 (by decide) (by decide)

private def r104 : List (ℕ × ℕ) := [(170112,6267631),(524286,6306116)]
set_option maxRecDepth 250000 in
private noncomputable def m104 : PLift (verify (segTab 54525744 524286 p10752) 524286 0 6249261 r104 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b104 : Good 54525744 r104 := certifyBlock 54525744 524286 10752 6249261 r104 ok10752 (by decide) e103 m104.down
set_option maxRecDepth 250000 in
private theorem e104 : F 55050030 = 6306116 := atStop (off := 524286) b104 (by decide) (by decide)

private def r105 : List (ℕ × ℕ) := [(524286,6362519)]
set_option maxRecDepth 250000 in
private noncomputable def m105 : PLift (verify (segTab 55050030 524286 p10752) 524286 0 6306116 r105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b105 : Good 55050030 r105 := certifyBlock 55050030 524286 10752 6306116 r105 ok10752 (by decide) e104 m105.down
set_option maxRecDepth 250000 in
private theorem e105 : F 55574316 = 6362519 := atStop (off := 524286) b105 (by decide) (by decide)

private def r106 : List (ℕ × ℕ) := [(524286,6419141)]
set_option maxRecDepth 250000 in
private noncomputable def m106 : PLift (verify (segTab 55574316 524286 p10752) 524286 0 6362519 r106 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b106 : Good 55574316 r106 := certifyBlock 55574316 524286 10752 6362519 r106 ok10752 (by decide) e105 m106.down
set_option maxRecDepth 250000 in
private theorem e106 : F 56098602 = 6419141 := atStop (off := 524286) b106 (by decide) (by decide)

private def r107 : List (ℕ × ℕ) := [(524286,6475671)]
set_option maxRecDepth 250000 in
private noncomputable def m107 : PLift (verify (segTab 56098602 524286 p10752) 524286 0 6419141 r107 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b107 : Good 56098602 r107 := certifyBlock 56098602 524286 10752 6419141 r107 ok10752 (by decide) e106 m107.down
set_option maxRecDepth 250000 in
private theorem e107 : F 56622888 = 6475671 := atStop (off := 524286) b107 (by decide) (by decide)

private def r108 : List (ℕ × ℕ) := [(524286,6532038)]
set_option maxRecDepth 250000 in
private noncomputable def m108 : PLift (verify (segTab 56622888 524286 p10752) 524286 0 6475671 r108 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b108 : Good 56622888 r108 := certifyBlock 56622888 524286 10752 6475671 r108 ok10752 (by decide) e107 m108.down
set_option maxRecDepth 250000 in
private theorem e108 : F 57147174 = 6532038 := atStop (off := 524286) b108 (by decide) (by decide)

private def r109 : List (ℕ × ℕ) := [(524286,6588424)]
set_option maxRecDepth 250000 in
private noncomputable def m109 : PLift (verify (segTab 57147174 524286 p10752) 524286 0 6532038 r109 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b109 : Good 57147174 r109 := certifyBlock 57147174 524286 10752 6532038 r109 ok10752 (by decide) e108 m109.down
set_option maxRecDepth 250000 in
private theorem e109 : F 57671460 = 6588424 := atStop (off := 524286) b109 (by decide) (by decide)

private def r110 : List (ℕ × ℕ) := [(226758,6612841),(524286,6645017)]
set_option maxRecDepth 250000 in
private noncomputable def m110 : PLift (verify (segTab 57671460 524286 p11264) 524286 0 6588424 r110 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b110 : Good 57671460 r110 := certifyBlock 57671460 524286 11264 6588424 r110 ok11264 (by decide) e109 m110.down
set_option maxRecDepth 250000 in
private theorem e110 : F 58195746 = 6645017 := atStop (off := 524286) b110 (by decide) (by decide)

private def r111 : List (ℕ × ℕ) := [(524286,6701370)]
set_option maxRecDepth 250000 in
private noncomputable def m111 : PLift (verify (segTab 58195746 524286 p11264) 524286 0 6645017 r111 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b111 : Good 58195746 r111 := certifyBlock 58195746 524286 11264 6645017 r111 ok11264 (by decide) e110 m111.down
set_option maxRecDepth 250000 in
private theorem e111 : F 58720032 = 6701370 := atStop (off := 524286) b111 (by decide) (by decide)

private def r112 : List (ℕ × ℕ) := [(524286,6757832)]
set_option maxRecDepth 250000 in
private noncomputable def m112 : PLift (verify (segTab 58720032 524286 p11264) 524286 0 6701370 r112 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b112 : Good 58720032 r112 := certifyBlock 58720032 524286 11264 6701370 r112 ok11264 (by decide) e111 m112.down
set_option maxRecDepth 250000 in
private theorem e112 : F 59244318 = 6757832 := atStop (off := 524286) b112 (by decide) (by decide)

private def r113 : List (ℕ × ℕ) := [(24199,6760431),(524286,6814027)]
set_option maxRecDepth 250000 in
private noncomputable def m113 : PLift (verify (segTab 59244318 524286 p11264) 524286 0 6757832 r113 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b113 : Good 59244318 r113 := certifyBlock 59244318 524286 11264 6757832 r113 ok11264 (by decide) e112 m113.down
set_option maxRecDepth 250000 in
private theorem e113 : F 59768604 = 6814027 := atStop (off := 524286) b113 (by decide) (by decide)

private def r114 : List (ℕ × ℕ) := [(524286,6870381)]
set_option maxRecDepth 250000 in
private noncomputable def m114 : PLift (verify (segTab 59768604 524286 p11264) 524286 0 6814027 r114 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b114 : Good 59768604 r114 := certifyBlock 59768604 524286 11264 6814027 r114 ok11264 (by decide) e113 m114.down
set_option maxRecDepth 250000 in
private theorem e114 : F 60292890 = 6870381 := atStop (off := 524286) b114 (by decide) (by decide)

private def r115 : List (ℕ × ℕ) := [(524286,6926703)]
set_option maxRecDepth 250000 in
private noncomputable def m115 : PLift (verify (segTab 60292890 524286 p11264) 524286 0 6870381 r115 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b115 : Good 60292890 r115 := certifyBlock 60292890 524286 11264 6870381 r115 ok11264 (by decide) e114 m115.down
set_option maxRecDepth 250000 in
private theorem e115 : F 60817176 = 6926703 := atStop (off := 524286) b115 (by decide) (by decide)

private def r116 : List (ℕ × ℕ) := [(187932,6946893),(524286,6982901)]
set_option maxRecDepth 250000 in
private noncomputable def m116 : PLift (verify (segTab 60817176 524286 p11264) 524286 0 6926703 r116 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b116 : Good 60817176 r116 := certifyBlock 60817176 524286 11264 6926703 r116 ok11264 (by decide) e115 m116.down
set_option maxRecDepth 250000 in
private theorem e116 : F 61341462 = 6982901 := atStop (off := 524286) b116 (by decide) (by decide)

private def r117 : List (ℕ × ℕ) := [(524286,7039293)]
set_option maxRecDepth 250000 in
private noncomputable def m117 : PLift (verify (segTab 61341462 524286 p11264) 524286 0 6982901 r117 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b117 : Good 61341462 r117 := certifyBlock 61341462 524286 11264 6982901 r117 ok11264 (by decide) e116 m117.down
set_option maxRecDepth 250000 in
private theorem e117 : F 61865748 = 7039293 := atStop (off := 524286) b117 (by decide) (by decide)

private def r118 : List (ℕ × ℕ) := [(524286,7095649)]
set_option maxRecDepth 250000 in
private noncomputable def m118 : PLift (verify (segTab 61865748 524286 p11264) 524286 0 7039293 r118 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b118 : Good 61865748 r118 := certifyBlock 61865748 524286 11264 7039293 r118 ok11264 (by decide) e117 m118.down
set_option maxRecDepth 250000 in
private theorem e118 : F 62390034 = 7095649 := atStop (off := 524286) b118 (by decide) (by decide)

private def r119 : List (ℕ × ℕ) := [(524286,7151904)]
set_option maxRecDepth 250000 in
private noncomputable def m119 : PLift (verify (segTab 62390034 524286 p11264) 524286 0 7095649 r119 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b119 : Good 62390034 r119 := certifyBlock 62390034 524286 11264 7095649 r119 ok11264 (by decide) e118 m119.down
set_option maxRecDepth 250000 in
private theorem e119 : F 62914320 = 7151904 := atStop (off := 524286) b119 (by decide) (by decide)

private def r120 : List (ℕ × ℕ) := [(524286,7208153)]
set_option maxRecDepth 250000 in
private noncomputable def m120 : PLift (verify (segTab 62914320 524286 p11264) 524286 0 7151904 r120 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b120 : Good 62914320 r120 := certifyBlock 62914320 524286 11264 7151904 r120 ok11264 (by decide) e119 m120.down
set_option maxRecDepth 250000 in
private theorem e120 : F 63438606 = 7208153 := atStop (off := 524286) b120 (by decide) (by decide)

private def r121 : List (ℕ × ℕ) := [(524286,7264276)]
set_option maxRecDepth 250000 in
private noncomputable def m121 : PLift (verify (segTab 63438606 524286 p11776) 524286 0 7208153 r121 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b121 : Good 63438606 r121 := certifyBlock 63438606 524286 11776 7208153 r121 ok11776 (by decide) e120 m121.down
set_option maxRecDepth 250000 in
private theorem e121 : F 63962892 = 7264276 := atStop (off := 524286) b121 (by decide) (by decide)

private def r122 : List (ℕ × ℕ) := [(48684,7269584),(524286,7320623)]
set_option maxRecDepth 250000 in
private noncomputable def m122 : PLift (verify (segTab 63962892 524286 p11776) 524286 0 7264276 r122 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b122 : Good 63962892 r122 := certifyBlock 63962892 524286 11776 7264276 r122 ok11776 (by decide) e121 m122.down
set_option maxRecDepth 250000 in
private theorem e122 : F 64487178 = 7320623 := atStop (off := 524286) b122 (by decide) (by decide)

private def r123 : List (ℕ × ℕ) := [(524286,7376681)]
set_option maxRecDepth 250000 in
private noncomputable def m123 : PLift (verify (segTab 64487178 524286 p11776) 524286 0 7320623 r123 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b123 : Good 64487178 r123 := certifyBlock 64487178 524286 11776 7320623 r123 ok11776 (by decide) e122 m123.down
set_option maxRecDepth 250000 in
private theorem e123 : F 65011464 = 7376681 := atStop (off := 524286) b123 (by decide) (by decide)

private def r124 : List (ℕ × ℕ) := [(524286,7432876)]
set_option maxRecDepth 250000 in
private noncomputable def m124 : PLift (verify (segTab 65011464 524286 p11776) 524286 0 7376681 r124 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b124 : Good 65011464 r124 := certifyBlock 65011464 524286 11776 7376681 r124 ok11776 (by decide) e123 m124.down
set_option maxRecDepth 250000 in
private theorem e124 : F 65535750 = 7432876 := atStop (off := 524286) b124 (by decide) (by decide)

private def r125 : List (ℕ × ℕ) := [(524286,7488859)]
set_option maxRecDepth 250000 in
private noncomputable def m125 : PLift (verify (segTab 65535750 524286 p11776) 524286 0 7432876 r125 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b125 : Good 65535750 r125 := certifyBlock 65535750 524286 11776 7432876 r125 ok11776 (by decide) e124 m125.down
set_option maxRecDepth 250000 in
private theorem e125 : F 66060036 = 7488859 := atStop (off := 524286) b125 (by decide) (by decide)

private def r126 : List (ℕ × ℕ) := [(316030,7522641),(524286,7544974)]
set_option maxRecDepth 250000 in
private noncomputable def m126 : PLift (verify (segTab 66060036 524286 p11776) 524286 0 7488859 r126 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b126 : Good 66060036 r126 := certifyBlock 66060036 524286 11776 7488859 r126 ok11776 (by decide) e125 m126.down
set_option maxRecDepth 250000 in
private theorem e126 : F 66584322 = 7544974 := atStop (off := 524286) b126 (by decide) (by decide)

private def r127 : List (ℕ × ℕ) := [(331473,7580265),(524286,7600828)]
set_option maxRecDepth 250000 in
private noncomputable def m127 : PLift (verify (segTab 66584322 524286 p11776) 524286 0 7544974 r127 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b127 : Good 66584322 r127 := certifyBlock 66584322 524286 11776 7544974 r127 ok11776 (by decide) e126 m127.down
set_option maxRecDepth 250000 in
private theorem e127 : F 67108608 = 7600828 := atStop (off := 524286) b127 (by decide) (by decide)

private def r128 : List (ℕ × ℕ) := [(524286,7656979)]
set_option maxRecDepth 250000 in
private noncomputable def m128 : PLift (verify (segTab 67108608 524286 p11776) 524286 0 7600828 r128 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b128 : Good 67108608 r128 := certifyBlock 67108608 524286 11776 7600828 r128 ok11776 (by decide) e127 m128.down
set_option maxRecDepth 250000 in
private theorem e128 : F 67632894 = 7656979 := atStop (off := 524286) b128 (by decide) (by decide)

private def r129 : List (ℕ × ℕ) := [(524286,7712763)]
set_option maxRecDepth 250000 in
private noncomputable def m129 : PLift (verify (segTab 67632894 524286 p11776) 524286 0 7656979 r129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b129 : Good 67632894 r129 := certifyBlock 67632894 524286 11776 7656979 r129 ok11776 (by decide) e128 m129.down
set_option maxRecDepth 250000 in
private theorem e129 : F 68157180 = 7712763 := atStop (off := 524286) b129 (by decide) (by decide)

private def r130 : List (ℕ × ℕ) := [(524286,7768837)]
set_option maxRecDepth 250000 in
private noncomputable def m130 : PLift (verify (segTab 68157180 524286 p11776) 524286 0 7712763 r130 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b130 : Good 68157180 r130 := certifyBlock 68157180 524286 11776 7712763 r130 ok11776 (by decide) e129 m130.down
set_option maxRecDepth 250000 in
private theorem e130 : F 68681466 = 7768837 := atStop (off := 524286) b130 (by decide) (by decide)

private def r131 : List (ℕ × ℕ) := [(524286,7824689)]
set_option maxRecDepth 250000 in
private noncomputable def m131 : PLift (verify (segTab 68681466 524286 p11776) 524286 0 7768837 r131 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b131 : Good 68681466 r131 := certifyBlock 68681466 524286 11776 7768837 r131 ok11776 (by decide) e130 m131.down
set_option maxRecDepth 250000 in
private theorem e131 : F 69205752 = 7824689 := atStop (off := 524286) b131 (by decide) (by decide)

private def r132 : List (ℕ × ℕ) := [(506172,7878721),(524286,7880642)]
set_option maxRecDepth 250000 in
private noncomputable def m132 : PLift (verify (segTab 69205752 524286 p12288) 524286 0 7824689 r132 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b132 : Good 69205752 r132 := certifyBlock 69205752 524286 12288 7824689 r132 ok12288 (by decide) e131 m132.down
set_option maxRecDepth 250000 in
private theorem e132 : F 69730038 = 7880642 := atStop (off := 524286) b132 (by decide) (by decide)

private def r133 : List (ℕ × ℕ) := [(524286,7936534)]
set_option maxRecDepth 250000 in
private noncomputable def m133 : PLift (verify (segTab 69730038 524286 p12288) 524286 0 7880642 r133 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b133 : Good 69730038 r133 := certifyBlock 69730038 524286 12288 7880642 r133 ok12288 (by decide) e132 m133.down
set_option maxRecDepth 250000 in
private theorem e133 : F 70254324 = 7936534 := atStop (off := 524286) b133 (by decide) (by decide)

private def r134 : List (ℕ × ℕ) := [(524286,7992299)]
set_option maxRecDepth 250000 in
private noncomputable def m134 : PLift (verify (segTab 70254324 524286 p12288) 524286 0 7936534 r134 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b134 : Good 70254324 r134 := certifyBlock 70254324 524286 12288 7936534 r134 ok12288 (by decide) e133 m134.down
set_option maxRecDepth 250000 in
private theorem e134 : F 70778610 = 7992299 := atStop (off := 524286) b134 (by decide) (by decide)

private def r135 : List (ℕ × ℕ) := [(524286,8048308)]
set_option maxRecDepth 250000 in
private noncomputable def m135 : PLift (verify (segTab 70778610 524286 p12288) 524286 0 7992299 r135 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b135 : Good 70778610 r135 := certifyBlock 70778610 524286 12288 7992299 r135 ok12288 (by decide) e134 m135.down
set_option maxRecDepth 250000 in
private theorem e135 : F 71302896 = 8048308 := atStop (off := 524286) b135 (by decide) (by decide)

private def r136 : List (ℕ × ℕ) := [(524286,8104287)]
set_option maxRecDepth 250000 in
private noncomputable def m136 : PLift (verify (segTab 71302896 524286 p12288) 524286 0 8048308 r136 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b136 : Good 71302896 r136 := certifyBlock 71302896 524286 12288 8048308 r136 ok12288 (by decide) e135 m136.down
set_option maxRecDepth 250000 in
private theorem e136 : F 71827182 = 8104287 := atStop (off := 524286) b136 (by decide) (by decide)

private def r137 : List (ℕ × ℕ) := [(524286,8160198)]
set_option maxRecDepth 250000 in
private noncomputable def m137 : PLift (verify (segTab 71827182 524286 p12288) 524286 0 8104287 r137 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b137 : Good 71827182 r137 := certifyBlock 71827182 524286 12288 8104287 r137 ok12288 (by decide) e136 m137.down
set_option maxRecDepth 250000 in
private theorem e137 : F 72351468 = 8160198 := atStop (off := 524286) b137 (by decide) (by decide)

private def r138 : List (ℕ × ℕ) := [(46560,8165104),(524286,8215860)]
set_option maxRecDepth 250000 in
private noncomputable def m138 : PLift (verify (segTab 72351468 524286 p12288) 524286 0 8160198 r138 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b138 : Good 72351468 r138 := certifyBlock 72351468 524286 12288 8160198 r138 ok12288 (by decide) e137 m138.down
set_option maxRecDepth 250000 in
private theorem e138 : F 72875754 = 8215860 := atStop (off := 524286) b138 (by decide) (by decide)

private def r139 : List (ℕ × ℕ) := [(524286,8271700)]
set_option maxRecDepth 250000 in
private noncomputable def m139 : PLift (verify (segTab 72875754 524286 p12288) 524286 0 8215860 r139 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b139 : Good 72875754 r139 := certifyBlock 72875754 524286 12288 8215860 r139 ok12288 (by decide) e138 m139.down
set_option maxRecDepth 250000 in
private theorem e139 : F 73400040 = 8271700 := atStop (off := 524286) b139 (by decide) (by decide)

private def r140 : List (ℕ × ℕ) := [(217021,8294860),(524286,8327438)]
set_option maxRecDepth 250000 in
private noncomputable def m140 : PLift (verify (segTab 73400040 524286 p12288) 524286 0 8271700 r140 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b140 : Good 73400040 r140 := certifyBlock 73400040 524286 12288 8271700 r140 ok12288 (by decide) e139 m140.down
set_option maxRecDepth 250000 in
private theorem e140 : F 73924326 = 8327438 := atStop (off := 524286) b140 (by decide) (by decide)

private def r141 : List (ℕ × ℕ) := [(524286,8383211)]
set_option maxRecDepth 250000 in
private noncomputable def m141 : PLift (verify (segTab 73924326 524286 p12288) 524286 0 8327438 r141 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b141 : Good 73924326 r141 := certifyBlock 73924326 524286 12288 8327438 r141 ok12288 (by decide) e140 m141.down
set_option maxRecDepth 250000 in
private theorem e141 : F 74448612 = 8383211 := atStop (off := 524286) b141 (by decide) (by decide)

private def r142 : List (ℕ × ℕ) := [(524286,8438857)]
set_option maxRecDepth 250000 in
private noncomputable def m142 : PLift (verify (segTab 74448612 524286 p12288) 524286 0 8383211 r142 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b142 : Good 74448612 r142 := certifyBlock 74448612 524286 12288 8383211 r142 ok12288 (by decide) e141 m142.down
set_option maxRecDepth 250000 in
private theorem e142 : F 74972898 = 8438857 := atStop (off := 524286) b142 (by decide) (by decide)

private def r143 : List (ℕ × ℕ) := [(2577,8439145),(524286,8494397)]
set_option maxRecDepth 250000 in
private noncomputable def m143 : PLift (verify (segTab 74972898 524286 p12288) 524286 0 8438857 r143 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b143 : Good 74972898 r143 := certifyBlock 74972898 524286 12288 8438857 r143 ok12288 (by decide) e142 m143.down
set_option maxRecDepth 250000 in
private theorem e143 : F 75497184 = 8494397 := atStop (off := 524286) b143 (by decide) (by decide)

private def r144 : List (ℕ × ℕ) := [(524286,8550012)]
set_option maxRecDepth 250000 in
private noncomputable def m144 : PLift (verify (segTab 75497184 524286 p12800) 524286 0 8494397 r144 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b144 : Good 75497184 r144 := certifyBlock 75497184 524286 12800 8494397 r144 ok12800 (by decide) e143 m144.down
set_option maxRecDepth 250000 in
private theorem e144 : F 76021470 = 8550012 := atStop (off := 524286) b144 (by decide) (by decide)

private def r145 : List (ℕ × ℕ) := [(524286,8605646)]
set_option maxRecDepth 250000 in
private noncomputable def m145 : PLift (verify (segTab 76021470 524286 p12800) 524286 0 8550012 r145 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b145 : Good 76021470 r145 := certifyBlock 76021470 524286 12800 8550012 r145 ok12800 (by decide) e144 m145.down
set_option maxRecDepth 250000 in
private theorem e145 : F 76545756 = 8605646 := atStop (off := 524286) b145 (by decide) (by decide)

private def r146 : List (ℕ × ℕ) := [(524286,8661253)]
set_option maxRecDepth 250000 in
private noncomputable def m146 : PLift (verify (segTab 76545756 524286 p12800) 524286 0 8605646 r146 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b146 : Good 76545756 r146 := certifyBlock 76545756 524286 12800 8605646 r146 ok12800 (by decide) e145 m146.down
set_option maxRecDepth 250000 in
private theorem e146 : F 77070042 = 8661253 := atStop (off := 524286) b146 (by decide) (by decide)

private def r147 : List (ℕ × ℕ) := [(371802,8700695),(524286,8716891)]
set_option maxRecDepth 250000 in
private noncomputable def m147 : PLift (verify (segTab 77070042 524286 p12800) 524286 0 8661253 r147 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b147 : Good 77070042 r147 := certifyBlock 77070042 524286 12800 8661253 r147 ok12800 (by decide) e146 m147.down
set_option maxRecDepth 250000 in
private theorem e147 : F 77594328 = 8716891 := atStop (off := 524286) b147 (by decide) (by decide)

private def r148 : List (ℕ × ℕ) := [(524286,8772516)]
set_option maxRecDepth 250000 in
private noncomputable def m148 : PLift (verify (segTab 77594328 524286 p12800) 524286 0 8716891 r148 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b148 : Good 77594328 r148 := certifyBlock 77594328 524286 12800 8716891 r148 ok12800 (by decide) e147 m148.down
set_option maxRecDepth 250000 in
private theorem e148 : F 78118614 = 8772516 := atStop (off := 524286) b148 (by decide) (by decide)

private def r149 : List (ℕ × ℕ) := [(524286,8828116)]
set_option maxRecDepth 250000 in
private noncomputable def m149 : PLift (verify (segTab 78118614 524286 p12800) 524286 0 8772516 r149 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b149 : Good 78118614 r149 := certifyBlock 78118614 524286 12800 8772516 r149 ok12800 (by decide) e148 m149.down
set_option maxRecDepth 250000 in
private theorem e149 : F 78642900 = 8828116 := atStop (off := 524286) b149 (by decide) (by decide)

private def r150 : List (ℕ × ℕ) := [(524286,8883626)]
set_option maxRecDepth 250000 in
private noncomputable def m150 : PLift (verify (segTab 78642900 524286 p12800) 524286 0 8828116 r150 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b150 : Good 78642900 r150 := certifyBlock 78642900 524286 12800 8828116 r150 ok12800 (by decide) e149 m150.down
set_option maxRecDepth 250000 in
private theorem e150 : F 79167186 = 8883626 := atStop (off := 524286) b150 (by decide) (by decide)

private def r151 : List (ℕ × ℕ) := [(524286,8939071)]
set_option maxRecDepth 250000 in
private noncomputable def m151 : PLift (verify (segTab 79167186 524286 p12800) 524286 0 8883626 r151 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b151 : Good 79167186 r151 := certifyBlock 79167186 524286 12800 8883626 r151 ok12800 (by decide) e150 m151.down
set_option maxRecDepth 250000 in
private theorem e151 : F 79691472 = 8939071 := atStop (off := 524286) b151 (by decide) (by decide)

private def r152 : List (ℕ × ℕ) := [(104322,8950090),(524286,8994588)]
set_option maxRecDepth 250000 in
private noncomputable def m152 : PLift (verify (segTab 79691472 524286 p12800) 524286 0 8939071 r152 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b152 : Good 79691472 r152 := certifyBlock 79691472 524286 12800 8939071 r152 ok12800 (by decide) e151 m152.down
set_option maxRecDepth 250000 in
private theorem e152 : F 80215758 = 8994588 := atStop (off := 524286) b152 (by decide) (by decide)

private def r153 : List (ℕ × ℕ) := [(524286,9050065)]
set_option maxRecDepth 250000 in
private noncomputable def m153 : PLift (verify (segTab 80215758 524286 p12800) 524286 0 8994588 r153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b153 : Good 80215758 r153 := certifyBlock 80215758 524286 12800 8994588 r153 ok12800 (by decide) e152 m153.down
set_option maxRecDepth 250000 in
private theorem e153 : F 80740044 = 9050065 := atStop (off := 524286) b153 (by decide) (by decide)

private def r154 : List (ℕ × ℕ) := [(213097,9072581),(524286,9105494)]
set_option maxRecDepth 250000 in
private noncomputable def m154 : PLift (verify (segTab 80740044 524286 p12800) 524286 0 9050065 r154 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b154 : Good 80740044 r154 := certifyBlock 80740044 524286 12800 9050065 r154 ok12800 (by decide) e153 m154.down
set_option maxRecDepth 250000 in
private theorem e154 : F 81264330 = 9105494 := atStop (off := 524286) b154 (by decide) (by decide)

private def r155 : List (ℕ × ℕ) := [(524286,9161089)]
set_option maxRecDepth 250000 in
private noncomputable def m155 : PLift (verify (segTab 81264330 524286 p12800) 524286 0 9105494 r155 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b155 : Good 81264330 r155 := certifyBlock 81264330 524286 12800 9105494 r155 ok12800 (by decide) e154 m155.down
set_option maxRecDepth 250000 in
private theorem e155 : F 81788616 = 9161089 := atStop (off := 524286) b155 (by decide) (by decide)

private def r156 : List (ℕ × ℕ) := [(251733,9187710),(524286,9216537)]
set_option maxRecDepth 250000 in
private noncomputable def m156 : PLift (verify (segTab 81788616 524286 p13312) 524286 0 9161089 r156 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b156 : Good 81788616 r156 := certifyBlock 81788616 524286 13312 9161089 r156 ok13312 (by decide) e155 m156.down
set_option maxRecDepth 250000 in
private theorem e156 : F 82312902 = 9216537 := atStop (off := 524286) b156 (by decide) (by decide)

private def r157 : List (ℕ × ℕ) := [(524286,9271724)]
set_option maxRecDepth 250000 in
private noncomputable def m157 : PLift (verify (segTab 82312902 524286 p13312) 524286 0 9216537 r157 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b157 : Good 82312902 r157 := certifyBlock 82312902 524286 13312 9216537 r157 ok13312 (by decide) e156 m157.down
set_option maxRecDepth 250000 in
private theorem e157 : F 82837188 = 9271724 := atStop (off := 524286) b157 (by decide) (by decide)

private def r158 : List (ℕ × ℕ) := [(524286,9327234)]
set_option maxRecDepth 250000 in
private noncomputable def m158 : PLift (verify (segTab 82837188 524286 p13312) 524286 0 9271724 r158 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b158 : Good 82837188 r158 := certifyBlock 82837188 524286 13312 9271724 r158 ok13312 (by decide) e157 m158.down
set_option maxRecDepth 250000 in
private theorem e158 : F 83361474 = 9327234 := atStop (off := 524286) b158 (by decide) (by decide)

private def r159 : List (ℕ × ℕ) := [(524286,9382664)]
set_option maxRecDepth 250000 in
private noncomputable def m159 : PLift (verify (segTab 83361474 524286 p13312) 524286 0 9327234 r159 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b159 : Good 83361474 r159 := certifyBlock 83361474 524286 13312 9327234 r159 ok13312 (by decide) e158 m159.down
set_option maxRecDepth 250000 in
private theorem e159 : F 83885760 = 9382664 := atStop (off := 524286) b159 (by decide) (by decide)

private def r160 : List (ℕ × ℕ) := [(293169,9413625),(524286,9438001)]
set_option maxRecDepth 250000 in
private noncomputable def m160 : PLift (verify (segTab 83885760 524286 p13312) 524286 0 9382664 r160 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b160 : Good 83885760 r160 := certifyBlock 83885760 524286 13312 9382664 r160 ok13312 (by decide) e159 m160.down
set_option maxRecDepth 250000 in
private theorem e160 : F 84410046 = 9438001 := atStop (off := 524286) b160 (by decide) (by decide)

private def r161 : List (ℕ × ℕ) := [(524286,9493486)]
set_option maxRecDepth 250000 in
private noncomputable def m161 : PLift (verify (segTab 84410046 524286 p13312) 524286 0 9438001 r161 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b161 : Good 84410046 r161 := certifyBlock 84410046 524286 13312 9438001 r161 ok13312 (by decide) e160 m161.down
set_option maxRecDepth 250000 in
private theorem e161 : F 84934332 = 9493486 := atStop (off := 524286) b161 (by decide) (by decide)

private def r162 : List (ℕ × ℕ) := [(524286,9548763)]
set_option maxRecDepth 250000 in
private noncomputable def m162 : PLift (verify (segTab 84934332 524286 p13312) 524286 0 9493486 r162 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b162 : Good 84934332 r162 := certifyBlock 84934332 524286 13312 9493486 r162 ok13312 (by decide) e161 m162.down
set_option maxRecDepth 250000 in
private theorem e162 : F 85458618 = 9548763 := atStop (off := 524286) b162 (by decide) (by decide)

private def r163 : List (ℕ × ℕ) := [(524286,9604212)]
set_option maxRecDepth 250000 in
private noncomputable def m163 : PLift (verify (segTab 85458618 524286 p13312) 524286 0 9548763 r163 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b163 : Good 85458618 r163 := certifyBlock 85458618 524286 13312 9548763 r163 ok13312 (by decide) e162 m163.down
set_option maxRecDepth 250000 in
private theorem e163 : F 85982904 = 9604212 := atStop (off := 524286) b163 (by decide) (by decide)

private def r164 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461)]
set_option maxRecDepth 250000 in
private noncomputable def m164 : PLift (verify (segTab 85982904 524286 p13312) 524286 0 9604212 r164 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b164 : Good 85982904 r164 := certifyBlock 85982904 524286 13312 9604212 r164 ok13312 (by decide) e163 m164.down
set_option maxRecDepth 250000 in
private theorem e164 : F 86507190 = 9659461 := atStop (off := 524286) b164 (by decide) (by decide)

private def r165 : List (ℕ × ℕ) := [(524286,9714833)]
set_option maxRecDepth 250000 in
private noncomputable def m165 : PLift (verify (segTab 86507190 524286 p13312) 524286 0 9659461 r165 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b165 : Good 86507190 r165 := certifyBlock 86507190 524286 13312 9659461 r165 ok13312 (by decide) e164 m165.down
set_option maxRecDepth 250000 in
private theorem e165 : F 87031476 = 9714833 := atStop (off := 524286) b165 (by decide) (by decide)

private def r166 : List (ℕ × ℕ) := [(524286,9769949)]
set_option maxRecDepth 250000 in
private noncomputable def m166 : PLift (verify (segTab 87031476 524286 p13312) 524286 0 9714833 r166 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b166 : Good 87031476 r166 := certifyBlock 87031476 524286 13312 9714833 r166 ok13312 (by decide) e165 m166.down
set_option maxRecDepth 250000 in
private theorem e166 : F 87555762 = 9769949 := atStop (off := 524286) b166 (by decide) (by decide)

private def r167 : List (ℕ × ℕ) := [(524286,9825296)]
set_option maxRecDepth 250000 in
private noncomputable def m167 : PLift (verify (segTab 87555762 524286 p13312) 524286 0 9769949 r167 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b167 : Good 87555762 r167 := certifyBlock 87555762 524286 13312 9769949 r167 ok13312 (by decide) e166 m167.down
set_option maxRecDepth 250000 in
private theorem e167 : F 88080048 = 9825296 := atStop (off := 524286) b167 (by decide) (by decide)

private def r168 : List (ℕ × ℕ) := [(64902,9832119),(261443,9852785),(524286,9880625)]
set_option maxRecDepth 250000 in
private noncomputable def m168 : PLift (verify (segTab 88080048 524286 p13312) 524286 0 9825296 r168 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b168 : Good 88080048 r168 := certifyBlock 88080048 524286 13312 9825296 r168 ok13312 (by decide) e167 m168.down
set_option maxRecDepth 250000 in
private theorem e168 : F 88604334 = 9880625 := atStop (off := 524286) b168 (by decide) (by decide)

private def r169 : List (ℕ × ℕ) := [(524286,9935956)]
set_option maxRecDepth 250000 in
private noncomputable def m169 : PLift (verify (segTab 88604334 524286 p13824) 524286 0 9880625 r169 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b169 : Good 88604334 r169 := certifyBlock 88604334 524286 13824 9880625 r169 ok13824 (by decide) e168 m169.down
set_option maxRecDepth 250000 in
private theorem e169 : F 89128620 = 9935956 := atStop (off := 524286) b169 (by decide) (by decide)

private def r170 : List (ℕ × ℕ) := [(524286,9991005)]
set_option maxRecDepth 250000 in
private noncomputable def m170 : PLift (verify (segTab 89128620 524286 p13824) 524286 0 9935956 r170 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b170 : Good 89128620 r170 := certifyBlock 89128620 524286 13824 9935956 r170 ok13824 (by decide) e169 m170.down
set_option maxRecDepth 250000 in
private theorem e170 : F 89652906 = 9991005 := atStop (off := 524286) b170 (by decide) (by decide)

private def r171 : List (ℕ × ℕ) := [(325704,10025401),(524286,10046297)]
set_option maxRecDepth 250000 in
private noncomputable def m171 : PLift (verify (segTab 89652906 524286 p13824) 524286 0 9991005 r171 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b171 : Good 89652906 r171 := certifyBlock 89652906 524286 13824 9991005 r171 ok13824 (by decide) e170 m171.down
set_option maxRecDepth 250000 in
private theorem e171 : F 90177192 = 10046297 := atStop (off := 524286) b171 (by decide) (by decide)

private def r172 : List (ℕ × ℕ) := [(524286,10101240)]
set_option maxRecDepth 250000 in
private noncomputable def m172 : PLift (verify (segTab 90177192 524286 p13824) 524286 0 10046297 r172 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b172 : Good 90177192 r172 := certifyBlock 90177192 524286 13824 10046297 r172 ok13824 (by decide) e171 m172.down
set_option maxRecDepth 250000 in
private theorem e172 : F 90701478 = 10101240 := atStop (off := 524286) b172 (by decide) (by decide)

private def r173 : List (ℕ × ℕ) := [(524286,10156206)]
set_option maxRecDepth 250000 in
private noncomputable def m173 : PLift (verify (segTab 90701478 524286 p13824) 524286 0 10101240 r173 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b173 : Good 90701478 r173 := certifyBlock 90701478 524286 13824 10101240 r173 ok13824 (by decide) e172 m173.down
set_option maxRecDepth 250000 in
private theorem e173 : F 91225764 = 10156206 := atStop (off := 524286) b173 (by decide) (by decide)

private def r174 : List (ℕ × ℕ) := [(492384,10207845),(524286,10211199)]
set_option maxRecDepth 250000 in
private noncomputable def m174 : PLift (verify (segTab 91225764 524286 p13824) 524286 0 10156206 r174 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b174 : Good 91225764 r174 := certifyBlock 91225764 524286 13824 10156206 r174 ok13824 (by decide) e173 m174.down
set_option maxRecDepth 250000 in
private theorem e174 : F 91750050 = 10211199 := atStop (off := 524286) b174 (by decide) (by decide)

private def r175 : List (ℕ × ℕ) := [(524286,10266474)]
set_option maxRecDepth 250000 in
private noncomputable def m175 : PLift (verify (segTab 91750050 524286 p13824) 524286 0 10211199 r175 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b175 : Good 91750050 r175 := certifyBlock 91750050 524286 13824 10211199 r175 ok13824 (by decide) e174 m175.down
set_option maxRecDepth 250000 in
private theorem e175 : F 92274336 = 10266474 := atStop (off := 524286) b175 (by decide) (by decide)

private def r176 : List (ℕ × ℕ) := [(524286,10321691)]
set_option maxRecDepth 250000 in
private noncomputable def m176 : PLift (verify (segTab 92274336 524286 p13824) 524286 0 10266474 r176 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b176 : Good 92274336 r176 := certifyBlock 92274336 524286 13824 10266474 r176 ok13824 (by decide) e175 m176.down
set_option maxRecDepth 250000 in
private theorem e176 : F 92798622 = 10321691 := atStop (off := 524286) b176 (by decide) (by decide)

private def r177 : List (ℕ × ℕ) := [(524286,10376752)]
set_option maxRecDepth 250000 in
private noncomputable def m177 : PLift (verify (segTab 92798622 524286 p13824) 524286 0 10321691 r177 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b177 : Good 92798622 r177 := certifyBlock 92798622 524286 13824 10321691 r177 ok13824 (by decide) e176 m177.down
set_option maxRecDepth 250000 in
private theorem e177 : F 93322908 = 10376752 := atStop (off := 524286) b177 (by decide) (by decide)

private def r178 : List (ℕ × ℕ) := [(37236,10380687),(524286,10431776)]
set_option maxRecDepth 250000 in
private noncomputable def m178 : PLift (verify (segTab 93322908 524286 p13824) 524286 0 10376752 r178 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b178 : Good 93322908 r178 := certifyBlock 93322908 524286 13824 10376752 r178 ok13824 (by decide) e177 m178.down
set_option maxRecDepth 250000 in
private theorem e178 : F 93847194 = 10431776 := atStop (off := 524286) b178 (by decide) (by decide)

private def r179 : List (ℕ × ℕ) := [(524286,10486745)]
set_option maxRecDepth 250000 in
private noncomputable def m179 : PLift (verify (segTab 93847194 524286 p13824) 524286 0 10431776 r179 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b179 : Good 93847194 r179 := certifyBlock 93847194 524286 13824 10431776 r179 ok13824 (by decide) e178 m179.down
set_option maxRecDepth 250000 in
private theorem e179 : F 94371480 = 10486745 := atStop (off := 524286) b179 (by decide) (by decide)

private def r180 : List (ℕ × ℕ) := [(524286,10541774)]
set_option maxRecDepth 250000 in
private noncomputable def m180 : PLift (verify (segTab 94371480 524286 p13824) 524286 0 10486745 r180 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b180 : Good 94371480 r180 := certifyBlock 94371480 524286 13824 10486745 r180 ok13824 (by decide) e179 m180.down
set_option maxRecDepth 250000 in
private theorem e180 : F 94895766 = 10541774 := atStop (off := 524286) b180 (by decide) (by decide)

private def r181 : List (ℕ × ℕ) := [(19956,10543867),(524286,10596785)]
set_option maxRecDepth 250000 in
private noncomputable def m181 : PLift (verify (segTab 94895766 524286 p13824) 524286 0 10541774 r181 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b181 : Good 94895766 r181 := certifyBlock 94895766 524286 13824 10541774 r181 ok13824 (by decide) e180 m181.down
set_option maxRecDepth 250000 in
private theorem e181 : F 95420052 = 10596785 := atStop (off := 524286) b181 (by decide) (by decide)

private def r182 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494)]
set_option maxRecDepth 250000 in
private noncomputable def m182 : PLift (verify (segTab 95420052 524286 p14336) 524286 0 10596785 r182 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b182 : Good 95420052 r182 := certifyBlock 95420052 524286 14336 10596785 r182 ok14336 (by decide) e181 m182.down
set_option maxRecDepth 250000 in
private theorem e182 : F 95944338 = 10651494 := atStop (off := 524286) b182 (by decide) (by decide)

private def r183 : List (ℕ × ℕ) := [(440004,10697708),(524286,10706542)]
set_option maxRecDepth 250000 in
private noncomputable def m183 : PLift (verify (segTab 95944338 524286 p14336) 524286 0 10651494 r183 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b183 : Good 95944338 r183 := certifyBlock 95944338 524286 14336 10651494 r183 ok14336 (by decide) e182 m183.down
set_option maxRecDepth 250000 in
private theorem e183 : F 96468624 = 10706542 := atStop (off := 524286) b183 (by decide) (by decide)

private def r184 : List (ℕ × ℕ) := [(524286,10761605)]
set_option maxRecDepth 250000 in
private noncomputable def m184 : PLift (verify (segTab 96468624 524286 p14336) 524286 0 10706542 r184 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b184 : Good 96468624 r184 := certifyBlock 96468624 524286 14336 10706542 r184 ok14336 (by decide) e183 m184.down
set_option maxRecDepth 250000 in
private theorem e184 : F 96992910 = 10761605 := atStop (off := 524286) b184 (by decide) (by decide)

private def r185 : List (ℕ × ℕ) := [(524286,10816683)]
set_option maxRecDepth 250000 in
private noncomputable def m185 : PLift (verify (segTab 96992910 524286 p14336) 524286 0 10761605 r185 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b185 : Good 96992910 r185 := certifyBlock 96992910 524286 14336 10761605 r185 ok14336 (by decide) e184 m185.down
set_option maxRecDepth 250000 in
private theorem e185 : F 97517196 = 10816683 := atStop (off := 524286) b185 (by decide) (by decide)

private def r186 : List (ℕ × ℕ) := [(251715,10842942),(524286,10871545)]
set_option maxRecDepth 250000 in
private noncomputable def m186 : PLift (verify (segTab 97517196 524286 p14336) 524286 0 10816683 r186 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b186 : Good 97517196 r186 := certifyBlock 97517196 524286 14336 10816683 r186 ok14336 (by decide) e185 m186.down
set_option maxRecDepth 250000 in
private theorem e186 : F 98041482 = 10871545 := atStop (off := 524286) b186 (by decide) (by decide)

private def r187 : List (ℕ × ℕ) := [(524286,10926258)]
set_option maxRecDepth 250000 in
private noncomputable def m187 : PLift (verify (segTab 98041482 524286 p14336) 524286 0 10871545 r187 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b187 : Good 98041482 r187 := certifyBlock 98041482 524286 14336 10871545 r187 ok14336 (by decide) e186 m187.down
set_option maxRecDepth 250000 in
private theorem e187 : F 98565768 = 10926258 := atStop (off := 524286) b187 (by decide) (by decide)

private def r188 : List (ℕ × ℕ) := [(510249,10979465),(524286,10980895)]
set_option maxRecDepth 250000 in
private noncomputable def m188 : PLift (verify (segTab 98565768 524286 p14336) 524286 0 10926258 r188 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b188 : Good 98565768 r188 := certifyBlock 98565768 524286 14336 10926258 r188 ok14336 (by decide) e187 m188.down
set_option maxRecDepth 250000 in
private theorem e188 : F 99090054 = 10980895 := atStop (off := 524286) b188 (by decide) (by decide)

private def r189 : List (ℕ × ℕ) := [(524286,11035806)]
set_option maxRecDepth 250000 in
private noncomputable def m189 : PLift (verify (segTab 99090054 524286 p14336) 524286 0 10980895 r189 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b189 : Good 99090054 r189 := certifyBlock 99090054 524286 14336 10980895 r189 ok14336 (by decide) e188 m189.down
set_option maxRecDepth 250000 in
private theorem e189 : F 99614340 = 11035806 := atStop (off := 524286) b189 (by decide) (by decide)

private def r190 : List (ℕ × ℕ) := [(524286,11090891)]
set_option maxRecDepth 250000 in
private noncomputable def m190 : PLift (verify (segTab 99614340 524286 p14336) 524286 0 11035806 r190 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b190 : Good 99614340 r190 := certifyBlock 99614340 524286 14336 11035806 r190 ok14336 (by decide) e189 m190.down
set_option maxRecDepth 250000 in
private theorem e190 : F 100138626 = 11090891 := atStop (off := 524286) b190 (by decide) (by decide)

private def r191 : List (ℕ × ℕ) := [(166098,11108192),(524286,11145640)]
set_option maxRecDepth 250000 in
private noncomputable def m191 : PLift (verify (segTab 100138626 524286 p14336) 524286 0 11090891 r191 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b191 : Good 100138626 r191 := certifyBlock 100138626 524286 14336 11090891 r191 ok14336 (by decide) e190 m191.down
set_option maxRecDepth 250000 in
private theorem e191 : F 100662912 = 11145640 := atStop (off := 524286) b191 (by decide) (by decide)

private def r192 : List (ℕ × ℕ) := [(524286,11200488)]
set_option maxRecDepth 250000 in
private noncomputable def m192 : PLift (verify (segTab 100662912 524286 p14336) 524286 0 11145640 r192 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b192 : Good 100662912 r192 := certifyBlock 100662912 524286 14336 11145640 r192 ok14336 (by decide) e191 m192.down
set_option maxRecDepth 250000 in
private theorem e192 : F 101187198 = 11200488 := atStop (off := 524286) b192 (by decide) (by decide)

private def r193 : List (ℕ × ℕ) := [(276069,11229265),(524286,11255319)]
set_option maxRecDepth 250000 in
private noncomputable def m193 : PLift (verify (segTab 101187198 524286 p14336) 524286 0 11200488 r193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b193 : Good 101187198 r193 := certifyBlock 101187198 524286 14336 11200488 r193 ok14336 (by decide) e192 m193.down
set_option maxRecDepth 250000 in
private theorem e193 : F 101711484 = 11255319 := atStop (off := 524286) b193 (by decide) (by decide)

private def r194 : List (ℕ × ℕ) := [(524286,11310080)]
set_option maxRecDepth 250000 in
private noncomputable def m194 : PLift (verify (segTab 101711484 524286 p14336) 524286 0 11255319 r194 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b194 : Good 101711484 r194 := certifyBlock 101711484 524286 14336 11255319 r194 ok14336 (by decide) e193 m194.down
set_option maxRecDepth 250000 in
private theorem e194 : F 102235770 = 11310080 := atStop (off := 524286) b194 (by decide) (by decide)

private def r195 : List (ℕ × ℕ) := [(317154,11343268),(524286,11364911)]
set_option maxRecDepth 250000 in
private noncomputable def m195 : PLift (verify (segTab 102235770 524286 p14336) 524286 0 11310080 r195 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b195 : Good 102235770 r195 := certifyBlock 102235770 524286 14336 11310080 r195 ok14336 (by decide) e194 m195.down
set_option maxRecDepth 250000 in
private theorem e195 : F 102760056 = 11364911 := atStop (off := 524286) b195 (by decide) (by decide)

private def r196 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643)]
set_option maxRecDepth 250000 in
private noncomputable def m196 : PLift (verify (segTab 102760056 524286 p14848) 524286 0 11364911 r196 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b196 : Good 102760056 r196 := certifyBlock 102760056 524286 14848 11364911 r196 ok14848 (by decide) e195 m196.down
set_option maxRecDepth 250000 in
private theorem e196 : F 103284342 = 11419643 := atStop (off := 524286) b196 (by decide) (by decide)

private def r197 : List (ℕ × ℕ) := [(294609,11450429),(524286,11474493)]
set_option maxRecDepth 250000 in
private noncomputable def m197 : PLift (verify (segTab 103284342 524286 p14848) 524286 0 11419643 r197 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b197 : Good 103284342 r197 := certifyBlock 103284342 524286 14848 11419643 r197 ok14848 (by decide) e196 m197.down
set_option maxRecDepth 250000 in
private theorem e197 : F 103808628 = 11474493 := atStop (off := 524286) b197 (by decide) (by decide)

private def r198 : List (ℕ × ℕ) := [(524286,11529141)]
set_option maxRecDepth 250000 in
private noncomputable def m198 : PLift (verify (segTab 103808628 524286 p14848) 524286 0 11474493 r198 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b198 : Good 103808628 r198 := certifyBlock 103808628 524286 14848 11474493 r198 ok14848 (by decide) e197 m198.down
set_option maxRecDepth 250000 in
private theorem e198 : F 104332914 = 11529141 := atStop (off := 524286) b198 (by decide) (by decide)

private def r199 : List (ℕ × ℕ) := [(210486,11551059),(524286,11584003)]
set_option maxRecDepth 250000 in
private noncomputable def m199 : PLift (verify (segTab 104332914 524286 p14848) 524286 0 11529141 r199 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b199 : Good 104332914 r199 := certifyBlock 104332914 524286 14848 11529141 r199 ok14848 (by decide) e198 m199.down
set_option maxRecDepth 250000 in
private theorem e199 : F 104857200 = 11584003 := atStop (off := 524286) b199 (by decide) (by decide)

private def r200 : List (ℕ × ℕ) := [(524286,11638597)]
set_option maxRecDepth 250000 in
private noncomputable def m200 : PLift (verify (segTab 104857200 524286 p14848) 524286 0 11584003 r200 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b200 : Good 104857200 r200 := certifyBlock 104857200 524286 14848 11584003 r200 ok14848 (by decide) e199 m200.down
set_option maxRecDepth 250000 in
private theorem e200 : F 105381486 = 11638597 := atStop (off := 524286) b200 (by decide) (by decide)

private def r201 : List (ℕ × ℕ) := [(67584,11645656),(524286,11693363)]
set_option maxRecDepth 250000 in
private noncomputable def m201 : PLift (verify (segTab 105381486 524286 p14848) 524286 0 11638597 r201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b201 : Good 105381486 r201 := certifyBlock 105381486 524286 14848 11638597 r201 ok14848 (by decide) e200 m201.down
set_option maxRecDepth 250000 in
private theorem e201 : F 105905772 = 11693363 := atStop (off := 524286) b201 (by decide) (by decide)

private def r202 : List (ℕ × ℕ) := [(394671,11734473),(524286,11747921)]
set_option maxRecDepth 250000 in
private noncomputable def m202 : PLift (verify (segTab 105905772 524286 p14848) 524286 0 11693363 r202 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b202 : Good 105905772 r202 := certifyBlock 105905772 524286 14848 11693363 r202 ok14848 (by decide) e201 m202.down
set_option maxRecDepth 250000 in
private theorem e202 : F 106430058 = 11747921 := atStop (off := 524286) b202 (by decide) (by decide)

private def r203 : List (ℕ × ℕ) := [(524286,11802524)]
set_option maxRecDepth 250000 in
private noncomputable def m203 : PLift (verify (segTab 106430058 524286 p14848) 524286 0 11747921 r203 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b203 : Good 106430058 r203 := certifyBlock 106430058 524286 14848 11747921 r203 ok14848 (by decide) e202 m203.down
set_option maxRecDepth 250000 in
private theorem e203 : F 106954344 = 11802524 := atStop (off := 524286) b203 (by decide) (by decide)

private def r204 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351)]
set_option maxRecDepth 250000 in
private noncomputable def m204 : PLift (verify (segTab 106954344 524286 p14848) 524286 0 11802524 r204 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b204 : Good 106954344 r204 := certifyBlock 106954344 524286 14848 11802524 r204 ok14848 (by decide) e203 m204.down
set_option maxRecDepth 250000 in
private theorem e204 : F 107478630 = 11857351 := atStop (off := 524286) b204 (by decide) (by decide)

private def r205 : List (ℕ × ℕ) := [(370389,11895976),(524286,11912001)]
set_option maxRecDepth 250000 in
private noncomputable def m205 : PLift (verify (segTab 107478630 524286 p14848) 524286 0 11857351 r205 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b205 : Good 107478630 r205 := certifyBlock 107478630 524286 14848 11857351 r205 ok14848 (by decide) e204 m205.down
set_option maxRecDepth 250000 in
private theorem e205 : F 108002916 = 11912001 := atStop (off := 524286) b205 (by decide) (by decide)

private def r206 : List (ℕ × ℕ) := [(524286,11966522)]
set_option maxRecDepth 250000 in
private noncomputable def m206 : PLift (verify (segTab 108002916 524286 p14848) 524286 0 11912001 r206 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b206 : Good 108002916 r206 := certifyBlock 108002916 524286 14848 11912001 r206 ok14848 (by decide) e205 m206.down
set_option maxRecDepth 250000 in
private theorem e206 : F 108527202 = 11966522 := atStop (off := 524286) b206 (by decide) (by decide)

private def r207 : List (ℕ × ℕ) := [(26121,11969229),(524286,12021153)]
set_option maxRecDepth 250000 in
private noncomputable def m207 : PLift (verify (segTab 108527202 524286 p14848) 524286 0 11966522 r207 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b207 : Good 108527202 r207 := certifyBlock 108527202 524286 14848 11966522 r207 ok14848 (by decide) e206 m207.down
set_option maxRecDepth 250000 in
private theorem e207 : F 109051488 = 12021153 := atStop (off := 524286) b207 (by decide) (by decide)

private def r208 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739)]
set_option maxRecDepth 250000 in
private noncomputable def m208 : PLift (verify (segTab 109051488 524286 p14848) 524286 0 12021153 r208 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b208 : Good 109051488 r208 := certifyBlock 109051488 524286 14848 12021153 r208 ok14848 (by decide) e207 m208.down
set_option maxRecDepth 250000 in
private theorem e208 : F 109575774 = 12075739 := atStop (off := 524286) b208 (by decide) (by decide)

private def r209 : List (ℕ × ℕ) := [(254973,12102240),(524286,12130252)]
set_option maxRecDepth 250000 in
private noncomputable def m209 : PLift (verify (segTab 109575774 524286 p14848) 524286 0 12075739 r209 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b209 : Good 109575774 r209 := certifyBlock 109575774 524286 14848 12075739 r209 ok14848 (by decide) e208 m209.down
set_option maxRecDepth 250000 in
private theorem e209 : F 110100060 = 12130252 := atStop (off := 524286) b209 (by decide) (by decide)

private def r210 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778)]
set_option maxRecDepth 250000 in
private noncomputable def m210 : PLift (verify (segTab 110100060 524286 p15360) 524286 0 12130252 r210 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b210 : Good 110100060 r210 := certifyBlock 110100060 524286 15360 12130252 r210 ok15360 (by decide) e209 m210.down
set_option maxRecDepth 250000 in
private theorem e210 : F 110624346 = 12184778 := atStop (off := 524286) b210 (by decide) (by decide)

private def r211 : List (ℕ × ℕ) := [(326262,12218713),(524286,12239455)]
set_option maxRecDepth 250000 in
private noncomputable def m211 : PLift (verify (segTab 110624346 524286 p15360) 524286 0 12184778 r211 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b211 : Good 110624346 r211 := certifyBlock 110624346 524286 15360 12184778 r211 ok15360 (by decide) e210 m211.down
set_option maxRecDepth 250000 in
private theorem e211 : F 111148632 = 12239455 := atStop (off := 524286) b211 (by decide) (by decide)

private def r212 : List (ℕ × ℕ) := [(309324,12271577),(524286,12294098)]
set_option maxRecDepth 250000 in
private noncomputable def m212 : PLift (verify (segTab 111148632 524286 p15360) 524286 0 12239455 r212 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b212 : Good 111148632 r212 := certifyBlock 111148632 524286 15360 12239455 r212 ok15360 (by decide) e211 m212.down
set_option maxRecDepth 250000 in
private theorem e212 : F 111672918 = 12294098 := atStop (off := 524286) b212 (by decide) (by decide)

private def r213 : List (ℕ × ℕ) := [(260814,12321251),(524286,12348746)]
set_option maxRecDepth 250000 in
private noncomputable def m213 : PLift (verify (segTab 111672918 524286 p15360) 524286 0 12294098 r213 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b213 : Good 111672918 r213 := certifyBlock 111672918 524286 15360 12294098 r213 ok15360 (by decide) e212 m213.down
set_option maxRecDepth 250000 in
private theorem e213 : F 112197204 = 12348746 := atStop (off := 524286) b213 (by decide) (by decide)

private def r214 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090)]
set_option maxRecDepth 250000 in
private noncomputable def m214 : PLift (verify (segTab 112197204 524286 p15360) 524286 0 12348746 r214 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b214 : Good 112197204 r214 := certifyBlock 112197204 524286 15360 12348746 r214 ok15360 (by decide) e213 m214.down
set_option maxRecDepth 250000 in
private theorem e214 : F 112721490 = 12403090 := atStop (off := 524286) b214 (by decide) (by decide)

private def r215 : List (ℕ × ℕ) := [(77826,12411160),(468489,12451815),(524286,12457634)]
set_option maxRecDepth 250000 in
private noncomputable def m215 : PLift (verify (segTab 112721490 524286 p15360) 524286 0 12403090 r215 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b215 : Good 112721490 r215 := certifyBlock 112721490 524286 15360 12403090 r215 ok15360 (by decide) e214 m215.down
set_option maxRecDepth 250000 in
private theorem e215 : F 113245776 = 12457634 := atStop (off := 524286) b215 (by decide) (by decide)

private def r216 : List (ℕ × ℕ) := [(310098,12489902),(524286,12512144)]
set_option maxRecDepth 250000 in
private noncomputable def m216 : PLift (verify (segTab 113245776 524286 p15360) 524286 0 12457634 r216 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b216 : Good 113245776 r216 := certifyBlock 113245776 524286 15360 12457634 r216 ok15360 (by decide) e215 m216.down
set_option maxRecDepth 250000 in
private theorem e216 : F 113770062 = 12512144 := atStop (off := 524286) b216 (by decide) (by decide)

private def r217 : List (ℕ × ℕ) := [(128595,12525394),(448023,12558576),(524286,12566488)]
set_option maxRecDepth 250000 in
private noncomputable def m217 : PLift (verify (segTab 113770062 524286 p15360) 524286 0 12512144 r217 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b217 : Good 113770062 r217 := certifyBlock 113770062 524286 15360 12512144 r217 ok15360 (by decide) e216 m217.down
set_option maxRecDepth 250000 in
private theorem e217 : F 114294348 = 12566488 := atStop (off := 524286) b217 (by decide) (by decide)

private def r218 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901)]
set_option maxRecDepth 250000 in
private noncomputable def m218 : PLift (verify (segTab 114294348 524286 p15360) 524286 0 12566488 r218 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b218 : Good 114294348 r218 := certifyBlock 114294348 524286 15360 12566488 r218 ok15360 (by decide) e217 m218.down
set_option maxRecDepth 250000 in
private theorem e218 : F 114818634 = 12620901 := atStop (off := 524286) b218 (by decide) (by decide)

private def r219 : List (ℕ × ℕ) := [(239268,12645916),(484149,12671346),(524286,12675567)]
set_option maxRecDepth 250000 in
private noncomputable def m219 : PLift (verify (segTab 114818634 524286 p15360) 524286 0 12620901 r219 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b219 : Good 114818634 r219 := certifyBlock 114818634 524286 15360 12620901 r219 ok15360 (by decide) e218 m219.down
set_option maxRecDepth 250000 in
private theorem e219 : F 115342920 = 12675567 := atStop (off := 524286) b219 (by decide) (by decide)

private def r220 : List (ℕ × ℕ) := [(188733,12695173),(403176,12717528),(524286,12730070)]
set_option maxRecDepth 250000 in
private noncomputable def m220 : PLift (verify (segTab 115342920 524286 p15360) 524286 0 12675567 r220 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b220 : Good 115342920 r220 := certifyBlock 115342920 524286 15360 12675567 r220 ok15360 (by decide) e219 m220.down
set_option maxRecDepth 250000 in
private theorem e220 : F 115867206 = 12730070 := atStop (off := 524286) b220 (by decide) (by decide)

private def r221 : List (ℕ × ℕ) := [(80085,12738372),(267681,12757818),(442695,12775908),(524286,12784420)]
set_option maxRecDepth 250000 in
private noncomputable def m221 : PLift (verify (segTab 115867206 524286 p15360) 524286 0 12730070 r221 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b221 : Good 115867206 r221 := certifyBlock 115867206 524286 15360 12730070 r221 ok15360 (by decide) e220 m221.down
set_option maxRecDepth 250000 in
private theorem e221 : F 116391492 = 12784420 := atStop (off := 524286) b221 (by decide) (by decide)

private def r222 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636)]
set_option maxRecDepth 250000 in
private noncomputable def m222 : PLift (verify (segTab 116391492 524286 p15360) 524286 0 12784420 r222 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b222 : Good 116391492 r222 := certifyBlock 116391492 524286 15360 12784420 r222 ok15360 (by decide) e221 m222.down
set_option maxRecDepth 250000 in
private theorem e222 : F 116915778 = 12838636 := atStop (off := 524286) b222 (by decide) (by decide)

private def r223 : List (ℕ × ℕ) := [(106311,12849594),(220107,12861441),(326730,12872459),(425892,12882748),(518493,12892531),(524286,12893111)]
set_option maxRecDepth 250000 in
private noncomputable def m223 : PLift (verify (segTab 116915778 524286 p15360) 524286 0 12838636 r223 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b223 : Good 116915778 r223 := certifyBlock 116915778 524286 15360 12838636 r223 ok15360 (by decide) e222 m223.down
set_option maxRecDepth 250000 in
private theorem e223 : F 117440064 = 12893111 := atStop (off := 524286) b223 (by decide) (by decide)

private def r224 : List (ℕ × ℕ) := [(82254,12901647),(164298,12910144),(240771,12918171),(313014,12925629),(351873,12929712),(380136,12932640),(443235,12939105),(501420,12945127),(524286,12947500)]
set_option maxRecDepth 250000 in
private noncomputable def m224 : PLift (verify (segTab 117440064 524286 p15360) 524286 0 12893111 r224 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b224 : Good 117440064 r224 := certifyBlock 117440064 524286 15360 12893111 r224 ok15360 (by decide) e223 m224.down
set_option maxRecDepth 250000 in
private theorem e224 : F 117964350 = 12947500 := atStop (off := 524286) b224 (by decide) (by decide)

private def r225 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029)]
set_option maxRecDepth 250000 in
private noncomputable def m225 : PLift (verify (segTab 117964350 524286 p15872) 524286 0 12947500 r225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b225 : Good 117964350 r225 := certifyBlock 117964350 524286 15872 12947500 r225 ok15872 (by decide) e224 m225.down
set_option maxRecDepth 250000 in
private theorem e225 : F 118488636 = 13002029 := atStop (off := 524286) b225 (by decide) (by decide)

private def r226 : List (ℕ × ℕ) := [(1929,13002228),(20955,13004187),(38586,13006038),(55245,13007743),(70590,13009324),(84819,13010826),(98337,13012229),(110964,13013550),(122853,13014794),(134049,13015973),(144660,13017052),(154371,13018055),(163398,13018986),(171777,13019852),(179571,13020660),(186843,13021426),(193737,13022157),(200316,13022798),(206085,13023405),(211548,13023981),(216732,13024540),(221763,13025054),(226389,13025530),(230673,13025983),(234750,13026387),(238386,13026755),(241698,13027102),(244821,13027418),(247665,13027717),(250356,13027996),(252867,13028239),(255054,13028475),(257178,13028711),(259302,13028928),(261255,13029120),(262983,13029301),(264612,13029470),(266133,13029635),(267618,13029785),(268968,13029936),(270327,13030083),(271650,13030227),(272946,13030361),(274152,13030480),(275223,13030590),(276213,13030694),(277149,13030799),(278094,13030897),(278976,13030995),(279858,13031086),(280677,13031172),(281451,13031263),(282270,13031351),(283062,13031437),(283836,13031518),(284565,13031585),(285168,13031655),(285798,13031721),(286392,13031783),(286950,13031844),(287499,13031900),(288003,13031958),(288525,13032012),(289011,13032058),(289425,13032100),(289803,13032127),(290046,13032152),(290271,13032182),(290541,13032204),(290739,13032220),(290883,13032234),(291009,13032248),(291135,13032260),(291243,13032270),(291333,13032276),(291387,13032280),(291423,13032283),(291450,13032288),(291495,13032291),(291522,13032294),(291549,13032298),(291585,13032301),(291612,13032303),(291630,13032305),(291648,13032307),(291666,13032310),(291693,13032314),(291729,13032316),(291747,13032318),(291765,13032321),(291792,13032324),(291819,13032330),(291873,13032333),(291900,13032337),(291936,13032342),(291981,13032351),(292062,13032361),(292152,13032372),(292251,13032383),(292350,13032390),(292413,13032397),(292476,13032405),(292548,13032415),(292638,13032426),(292737,13032439),(292854,13032453),(292980,13032464),(293079,13032482),(293241,13032504),(293439,13032521),(293592,13032536),(293727,13032554),(293889,13032572),(294051,13032588),(294195,13032609),(294384,13032633),(294600,13032664),(294879,13032690),(295113,13032714),(295329,13032731),(295482,13032746),(295617,13032758),(295725,13032774),(295869,13032784),(295959,13032799),(296094,13032818),(296265,13032833),(296400,13032847),(296526,13032867),(296706,13032884),(296859,13032897),(296976,13032908),(297075,13032915),(297138,13032917),(524286,13056574)]
set_option maxRecDepth 250000 in
private noncomputable def m226 : PLift (verify (segTab 118488636 524286 p15872) 524286 0 13002029 r226 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b226 : Good 118488636 r226 := certifyBlock 118488636 524286 15872 13002029 r226 ok15872 (by decide) e225 m226.down
set_option maxRecDepth 250000 in
private theorem e226 : F 119012922 = 13056574 := atStop (off := 524286) b226 (by decide) (by decide)

private def r227 : List (ℕ × ℕ) := [(524286,13110911)]
set_option maxRecDepth 250000 in
private noncomputable def m227 : PLift (verify (segTab 119012922 524286 p15872) 524286 0 13056574 r227 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b227 : Good 119012922 r227 := certifyBlock 119012922 524286 15872 13056574 r227 ok15872 (by decide) e226 m227.down
set_option maxRecDepth 250000 in
private theorem e227 : F 119537208 = 13110911 := atStop (off := 524286) b227 (by decide) (by decide)

private def r228 : List (ℕ × ℕ) := [(524286,13165268)]
set_option maxRecDepth 250000 in
private noncomputable def m228 : PLift (verify (segTab 119537208 524286 p15872) 524286 0 13110911 r228 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b228 : Good 119537208 r228 := certifyBlock 119537208 524286 15872 13110911 r228 ok15872 (by decide) e227 m228.down
set_option maxRecDepth 250000 in
private theorem e228 : F 120061494 = 13165268 := atStop (off := 524286) b228 (by decide) (by decide)

private def r229 : List (ℕ × ℕ) := [(524286,13219757)]
set_option maxRecDepth 250000 in
private noncomputable def m229 : PLift (verify (segTab 120061494 524286 p15872) 524286 0 13165268 r229 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b229 : Good 120061494 r229 := certifyBlock 120061494 524286 15872 13165268 r229 ok15872 (by decide) e228 m229.down
set_option maxRecDepth 250000 in
private theorem e229 : F 120585780 = 13219757 := atStop (off := 524286) b229 (by decide) (by decide)

private def r230 : List (ℕ × ℕ) := [(524286,13273977)]
set_option maxRecDepth 250000 in
private noncomputable def m230 : PLift (verify (segTab 120585780 524286 p15872) 524286 0 13219757 r230 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b230 : Good 120585780 r230 := certifyBlock 120585780 524286 15872 13219757 r230 ok15872 (by decide) e229 m230.down
set_option maxRecDepth 250000 in
private theorem e230 : F 121110066 = 13273977 := atStop (off := 524286) b230 (by decide) (by decide)

private def r231 : List (ℕ × ℕ) := [(524286,13328169)]
set_option maxRecDepth 250000 in
private noncomputable def m231 : PLift (verify (segTab 121110066 524286 p15872) 524286 0 13273977 r231 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b231 : Good 121110066 r231 := certifyBlock 121110066 524286 15872 13273977 r231 ok15872 (by decide) e230 m231.down
set_option maxRecDepth 250000 in
private theorem e231 : F 121634352 = 13328169 := atStop (off := 524286) b231 (by decide) (by decide)

private def r232 : List (ℕ × ℕ) := [(524286,13382332)]
set_option maxRecDepth 250000 in
private noncomputable def m232 : PLift (verify (segTab 121634352 524286 p15872) 524286 0 13328169 r232 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b232 : Good 121634352 r232 := certifyBlock 121634352 524286 15872 13328169 r232 ok15872 (by decide) e231 m232.down
set_option maxRecDepth 250000 in
private theorem e232 : F 122158638 = 13382332 := atStop (off := 524286) b232 (by decide) (by decide)

private def r233 : List (ℕ × ℕ) := [(524286,13436926)]
set_option maxRecDepth 250000 in
private noncomputable def m233 : PLift (verify (segTab 122158638 524286 p15872) 524286 0 13382332 r233 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b233 : Good 122158638 r233 := certifyBlock 122158638 524286 15872 13382332 r233 ok15872 (by decide) e232 m233.down
set_option maxRecDepth 250000 in
private theorem e233 : F 122682924 = 13436926 := atStop (off := 524286) b233 (by decide) (by decide)

private def r234 : List (ℕ × ℕ) := [(524286,13491041)]
set_option maxRecDepth 250000 in
private noncomputable def m234 : PLift (verify (segTab 122682924 524286 p15872) 524286 0 13436926 r234 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b234 : Good 122682924 r234 := certifyBlock 122682924 524286 15872 13436926 r234 ok15872 (by decide) e233 m234.down
set_option maxRecDepth 250000 in
private theorem e234 : F 123207210 = 13491041 := atStop (off := 524286) b234 (by decide) (by decide)

private def r235 : List (ℕ × ℕ) := [(524286,13545325)]
set_option maxRecDepth 250000 in
private noncomputable def m235 : PLift (verify (segTab 123207210 524286 p15872) 524286 0 13491041 r235 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b235 : Good 123207210 r235 := certifyBlock 123207210 524286 15872 13491041 r235 ok15872 (by decide) e234 m235.down
set_option maxRecDepth 250000 in
private theorem e235 : F 123731496 = 13545325 := atStop (off := 524286) b235 (by decide) (by decide)

private def r236 : List (ℕ × ℕ) := [(524286,13599610)]
set_option maxRecDepth 250000 in
private noncomputable def m236 : PLift (verify (segTab 123731496 524286 p15872) 524286 0 13545325 r236 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b236 : Good 123731496 r236 := certifyBlock 123731496 524286 15872 13545325 r236 ok15872 (by decide) e235 m236.down
set_option maxRecDepth 250000 in
private theorem e236 : F 124255782 = 13599610 := atStop (off := 524286) b236 (by decide) (by decide)

private def r237 : List (ℕ × ℕ) := [(524286,13653892)]
set_option maxRecDepth 250000 in
private noncomputable def m237 : PLift (verify (segTab 124255782 524286 p15872) 524286 0 13599610 r237 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b237 : Good 124255782 r237 := certifyBlock 124255782 524286 15872 13599610 r237 ok15872 (by decide) e236 m237.down
set_option maxRecDepth 250000 in
private theorem e237 : F 124780068 = 13653892 := atStop (off := 524286) b237 (by decide) (by decide)

private def r238 : List (ℕ × ℕ) := [(204167,13675015),(524286,13708107)]
set_option maxRecDepth 250000 in
private noncomputable def m238 : PLift (verify (segTab 124780068 524286 p15872) 524286 0 13653892 r238 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b238 : Good 124780068 r238 := certifyBlock 124780068 524286 15872 13653892 r238 ok15872 (by decide) e237 m238.down
set_option maxRecDepth 250000 in
private theorem e238 : F 125304354 = 13708107 := atStop (off := 524286) b238 (by decide) (by decide)

private def r239 : List (ℕ × ℕ) := [(524286,13762424)]
set_option maxRecDepth 250000 in
private noncomputable def m239 : PLift (verify (segTab 125304354 524286 p15872) 524286 0 13708107 r239 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b239 : Good 125304354 r239 := certifyBlock 125304354 524286 15872 13708107 r239 ok15872 (by decide) e238 m239.down
set_option maxRecDepth 250000 in
private theorem e239 : F 125828640 = 13762424 := atStop (off := 524286) b239 (by decide) (by decide)

private def r240 : List (ℕ × ℕ) := [(524286,13816474)]
set_option maxRecDepth 250000 in
private noncomputable def m240 : PLift (verify (segTab 125828640 524286 p16384) 524286 0 13762424 r240 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b240 : Good 125828640 r240 := certifyBlock 125828640 524286 16384 13762424 r240 ok16384 (by decide) e239 m240.down
set_option maxRecDepth 250000 in
private theorem e240 : F 126352926 = 13816474 := atStop (off := 524286) b240 (by decide) (by decide)

private def r241 : List (ℕ × ℕ) := [(524286,13870616)]
set_option maxRecDepth 250000 in
private noncomputable def m241 : PLift (verify (segTab 126352926 524286 p16384) 524286 0 13816474 r241 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b241 : Good 126352926 r241 := certifyBlock 126352926 524286 16384 13816474 r241 ok16384 (by decide) e240 m241.down
set_option maxRecDepth 250000 in
private theorem e241 : F 126877212 = 13870616 := atStop (off := 524286) b241 (by decide) (by decide)

private def r242 : List (ℕ × ℕ) := [(524286,13924905)]
set_option maxRecDepth 250000 in
private noncomputable def m242 : PLift (verify (segTab 126877212 524286 p16384) 524286 0 13870616 r242 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b242 : Good 126877212 r242 := certifyBlock 126877212 524286 16384 13870616 r242 ok16384 (by decide) e241 m242.down
set_option maxRecDepth 250000 in
private theorem e242 : F 127401498 = 13924905 := atStop (off := 524286) b242 (by decide) (by decide)

private def r243 : List (ℕ × ℕ) := [(524286,13979156)]
set_option maxRecDepth 250000 in
private noncomputable def m243 : PLift (verify (segTab 127401498 524286 p16384) 524286 0 13924905 r243 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b243 : Good 127401498 r243 := certifyBlock 127401498 524286 16384 13924905 r243 ok16384 (by decide) e242 m243.down
set_option maxRecDepth 250000 in
private theorem e243 : F 127925784 = 13979156 := atStop (off := 524286) b243 (by decide) (by decide)

private def r244 : List (ℕ × ℕ) := [(524286,14033070)]
set_option maxRecDepth 250000 in
private noncomputable def m244 : PLift (verify (segTab 127925784 524286 p16384) 524286 0 13979156 r244 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b244 : Good 127925784 r244 := certifyBlock 127925784 524286 16384 13979156 r244 ok16384 (by decide) e243 m244.down
set_option maxRecDepth 250000 in
private theorem e244 : F 128450070 = 14033070 := atStop (off := 524286) b244 (by decide) (by decide)

private def r245 : List (ℕ × ℕ) := [(524286,14087354)]
set_option maxRecDepth 250000 in
private noncomputable def m245 : PLift (verify (segTab 128450070 524286 p16384) 524286 0 14033070 r245 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b245 : Good 128450070 r245 := certifyBlock 128450070 524286 16384 14033070 r245 ok16384 (by decide) e244 m245.down
set_option maxRecDepth 250000 in
private theorem e245 : F 128974356 = 14087354 := atStop (off := 524286) b245 (by decide) (by decide)

private def r246 : List (ℕ × ℕ) := [(524286,14141461)]
set_option maxRecDepth 250000 in
private noncomputable def m246 : PLift (verify (segTab 128974356 524286 p16384) 524286 0 14087354 r246 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b246 : Good 128974356 r246 := certifyBlock 128974356 524286 16384 14087354 r246 ok16384 (by decide) e245 m246.down
set_option maxRecDepth 250000 in
private theorem e246 : F 129498642 = 14141461 := atStop (off := 524286) b246 (by decide) (by decide)

private def r247 : List (ℕ × ℕ) := [(524286,14195567)]
set_option maxRecDepth 250000 in
private noncomputable def m247 : PLift (verify (segTab 129498642 524286 p16384) 524286 0 14141461 r247 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b247 : Good 129498642 r247 := certifyBlock 129498642 524286 16384 14141461 r247 ok16384 (by decide) e246 m247.down
set_option maxRecDepth 250000 in
private theorem e247 : F 130022928 = 14195567 := atStop (off := 524286) b247 (by decide) (by decide)

private def r248 : List (ℕ × ℕ) := [(524286,14249684)]
set_option maxRecDepth 250000 in
private noncomputable def m248 : PLift (verify (segTab 130022928 524286 p16384) 524286 0 14195567 r248 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b248 : Good 130022928 r248 := certifyBlock 130022928 524286 16384 14195567 r248 ok16384 (by decide) e247 m248.down
set_option maxRecDepth 250000 in
private theorem e248 : F 130547214 = 14249684 := atStop (off := 524286) b248 (by decide) (by decide)

private def r249 : List (ℕ × ℕ) := [(524286,14303925)]
set_option maxRecDepth 250000 in
private noncomputable def m249 : PLift (verify (segTab 130547214 524286 p16384) 524286 0 14249684 r249 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b249 : Good 130547214 r249 := certifyBlock 130547214 524286 16384 14249684 r249 ok16384 (by decide) e248 m249.down
set_option maxRecDepth 250000 in
private theorem e249 : F 131071500 = 14303925 := atStop (off := 524286) b249 (by decide) (by decide)

private def r250 : List (ℕ × ℕ) := [(524286,14358116)]
set_option maxRecDepth 250000 in
private noncomputable def m250 : PLift (verify (segTab 131071500 524286 p16384) 524286 0 14303925 r250 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b250 : Good 131071500 r250 := certifyBlock 131071500 524286 16384 14303925 r250 ok16384 (by decide) e249 m250.down
set_option maxRecDepth 250000 in
private theorem e250 : F 131595786 = 14358116 := atStop (off := 524286) b250 (by decide) (by decide)

private def r251 : List (ℕ × ℕ) := [(468828,14406131),(524286,14411908)]
set_option maxRecDepth 250000 in
private noncomputable def m251 : PLift (verify (segTab 131595786 524286 p16384) 524286 0 14358116 r251 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b251 : Good 131595786 r251 := certifyBlock 131595786 524286 16384 14358116 r251 ok16384 (by decide) e250 m251.down
set_option maxRecDepth 250000 in
private theorem e251 : F 132120072 = 14411908 := atStop (off := 524286) b251 (by decide) (by decide)

private def r252 : List (ℕ × ℕ) := [(524286,14465998)]
set_option maxRecDepth 250000 in
private noncomputable def m252 : PLift (verify (segTab 132120072 524286 p16384) 524286 0 14411908 r252 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b252 : Good 132120072 r252 := certifyBlock 132120072 524286 16384 14411908 r252 ok16384 (by decide) e251 m252.down
set_option maxRecDepth 250000 in
private theorem e252 : F 132644358 = 14465998 := atStop (off := 524286) b252 (by decide) (by decide)

private def r253 : List (ℕ × ℕ) := [(524286,14520238)]
set_option maxRecDepth 250000 in
private noncomputable def m253 : PLift (verify (segTab 132644358 524286 p16384) 524286 0 14465998 r253 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b253 : Good 132644358 r253 := certifyBlock 132644358 524286 16384 14465998 r253 ok16384 (by decide) e252 m253.down
set_option maxRecDepth 250000 in
private theorem e253 : F 133168644 = 14520238 := atStop (off := 524286) b253 (by decide) (by decide)

private def r254 : List (ℕ × ℕ) := [(524286,14574063)]
set_option maxRecDepth 250000 in
private noncomputable def m254 : PLift (verify (segTab 133168644 524286 p16384) 524286 0 14520238 r254 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b254 : Good 133168644 r254 := certifyBlock 133168644 524286 16384 14520238 r254 ok16384 (by decide) e253 m254.down
set_option maxRecDepth 250000 in
private theorem e254 : F 133692930 = 14574063 := atStop (off := 524286) b254 (by decide) (by decide)

private def r255 : List (ℕ × ℕ) := [(524286,14628086)]
set_option maxRecDepth 250000 in
private noncomputable def m255 : PLift (verify (segTab 133692930 524286 p16384) 524286 0 14574063 r255 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b255 : Good 133692930 r255 := certifyBlock 133692930 524286 16384 14574063 r255 ok16384 (by decide) e254 m255.down
set_option maxRecDepth 250000 in
private theorem e255 : F 134217216 = 14628086 := atStop (off := 524286) b255 (by decide) (by decide)

private def r256 : List (ℕ × ℕ) := [(524286,14682235)]
set_option maxRecDepth 250000 in
private noncomputable def m256 : PLift (verify (segTab 134217216 524286 p16896) 524286 0 14628086 r256 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b256 : Good 134217216 r256 := certifyBlock 134217216 524286 16896 14628086 r256 ok16896 (by decide) e255 m256.down
set_option maxRecDepth 250000 in
private theorem e256 : F 134741502 = 14682235 := atStop (off := 524286) b256 (by decide) (by decide)

private def r257 : List (ℕ × ℕ) := [(524286,14736062)]
set_option maxRecDepth 250000 in
private noncomputable def m257 : PLift (verify (segTab 134741502 524286 p16896) 524286 0 14682235 r257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b257 : Good 134741502 r257 := certifyBlock 134741502 524286 16896 14682235 r257 ok16896 (by decide) e256 m257.down
set_option maxRecDepth 250000 in
private theorem e257 : F 135265788 = 14736062 := atStop (off := 524286) b257 (by decide) (by decide)

private def r258 : List (ℕ × ℕ) := [(524286,14789825)]
set_option maxRecDepth 250000 in
private noncomputable def m258 : PLift (verify (segTab 135265788 524286 p16896) 524286 0 14736062 r258 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b258 : Good 135265788 r258 := certifyBlock 135265788 524286 16896 14736062 r258 ok16896 (by decide) e257 m258.down
set_option maxRecDepth 250000 in
private theorem e258 : F 135790074 = 14789825 := atStop (off := 524286) b258 (by decide) (by decide)

private def r259 : List (ℕ × ℕ) := [(524286,14844003)]
set_option maxRecDepth 250000 in
private noncomputable def m259 : PLift (verify (segTab 135790074 524286 p16896) 524286 0 14789825 r259 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b259 : Good 135790074 r259 := certifyBlock 135790074 524286 16896 14789825 r259 ok16896 (by decide) e258 m259.down
set_option maxRecDepth 250000 in
private theorem e259 : F 136314360 = 14844003 := atStop (off := 524286) b259 (by decide) (by decide)

private def r260 : List (ℕ × ℕ) := [(524286,14897848)]
set_option maxRecDepth 250000 in
private noncomputable def m260 : PLift (verify (segTab 136314360 524286 p16896) 524286 0 14844003 r260 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b260 : Good 136314360 r260 := certifyBlock 136314360 524286 16896 14844003 r260 ok16896 (by decide) e259 m260.down
set_option maxRecDepth 250000 in
private theorem e260 : F 136838646 = 14897848 := atStop (off := 524286) b260 (by decide) (by decide)

private def r261 : List (ℕ × ℕ) := [(524286,14952060)]
set_option maxRecDepth 250000 in
private noncomputable def m261 : PLift (verify (segTab 136838646 524286 p16896) 524286 0 14897848 r261 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b261 : Good 136838646 r261 := certifyBlock 136838646 524286 16896 14897848 r261 ok16896 (by decide) e260 m261.down
set_option maxRecDepth 250000 in
private theorem e261 : F 137362932 = 14952060 := atStop (off := 524286) b261 (by decide) (by decide)

private def r262 : List (ℕ × ℕ) := [(524286,15006048)]
set_option maxRecDepth 250000 in
private noncomputable def m262 : PLift (verify (segTab 137362932 524286 p16896) 524286 0 14952060 r262 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b262 : Good 137362932 r262 := certifyBlock 137362932 524286 16896 14952060 r262 ok16896 (by decide) e261 m262.down
set_option maxRecDepth 250000 in
private theorem e262 : F 137887218 = 15006048 := atStop (off := 524286) b262 (by decide) (by decide)

private def r263 : List (ℕ × ℕ) := [(524286,15059997)]
set_option maxRecDepth 250000 in
private noncomputable def m263 : PLift (verify (segTab 137887218 524286 p16896) 524286 0 15006048 r263 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b263 : Good 137887218 r263 := certifyBlock 137887218 524286 16896 15006048 r263 ok16896 (by decide) e262 m263.down
set_option maxRecDepth 250000 in
private theorem e263 : F 138411504 = 15059997 := atStop (off := 524286) b263 (by decide) (by decide)

private def r264 : List (ℕ × ℕ) := [(524286,15114024)]
set_option maxRecDepth 250000 in
private noncomputable def m264 : PLift (verify (segTab 138411504 524286 p16896) 524286 0 15059997 r264 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b264 : Good 138411504 r264 := certifyBlock 138411504 524286 16896 15059997 r264 ok16896 (by decide) e263 m264.down
set_option maxRecDepth 250000 in
private theorem e264 : F 138935790 = 15114024 := atStop (off := 524286) b264 (by decide) (by decide)

private def r265 : List (ℕ × ℕ) := [(74426,15121619),(524286,15167737)]
set_option maxRecDepth 250000 in
private noncomputable def m265 : PLift (verify (segTab 138935790 524286 p16896) 524286 0 15114024 r265 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b265 : Good 138935790 r265 := certifyBlock 138935790 524286 16896 15114024 r265 ok16896 (by decide) e264 m265.down
set_option maxRecDepth 250000 in
private theorem e265 : F 139460076 = 15167737 := atStop (off := 524286) b265 (by decide) (by decide)

private def r266 : List (ℕ × ℕ) := [(524286,15221745)]
set_option maxRecDepth 250000 in
private noncomputable def m266 : PLift (verify (segTab 139460076 524286 p16896) 524286 0 15167737 r266 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b266 : Good 139460076 r266 := certifyBlock 139460076 524286 16896 15167737 r266 ok16896 (by decide) e265 m266.down
set_option maxRecDepth 250000 in
private theorem e266 : F 139984362 = 15221745 := atStop (off := 524286) b266 (by decide) (by decide)

private def r267 : List (ℕ × ℕ) := [(524286,15275666)]
set_option maxRecDepth 250000 in
private noncomputable def m267 : PLift (verify (segTab 139984362 524286 p16896) 524286 0 15221745 r267 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b267 : Good 139984362 r267 := certifyBlock 139984362 524286 16896 15221745 r267 ok16896 (by decide) e266 m267.down
set_option maxRecDepth 250000 in
private theorem e267 : F 140508648 = 15275666 := atStop (off := 524286) b267 (by decide) (by decide)

private def r268 : List (ℕ × ℕ) := [(524286,15329622)]
set_option maxRecDepth 250000 in
private noncomputable def m268 : PLift (verify (segTab 140508648 524286 p16896) 524286 0 15275666 r268 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b268 : Good 140508648 r268 := certifyBlock 140508648 524286 16896 15275666 r268 ok16896 (by decide) e267 m268.down
set_option maxRecDepth 250000 in
private theorem e268 : F 141032934 = 15329622 := atStop (off := 524286) b268 (by decide) (by decide)

private def r269 : List (ℕ × ℕ) := [(524286,15383462)]
set_option maxRecDepth 250000 in
private noncomputable def m269 : PLift (verify (segTab 141032934 524286 p16896) 524286 0 15329622 r269 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b269 : Good 141032934 r269 := certifyBlock 141032934 524286 16896 15329622 r269 ok16896 (by decide) e268 m269.down
set_option maxRecDepth 250000 in
private theorem e269 : F 141557220 = 15383462 := atStop (off := 524286) b269 (by decide) (by decide)

private def r270 : List (ℕ × ℕ) := [(524286,15437334)]
set_option maxRecDepth 250000 in
private noncomputable def m270 : PLift (verify (segTab 141557220 524286 p16896) 524286 0 15383462 r270 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b270 : Good 141557220 r270 := certifyBlock 141557220 524286 16896 15383462 r270 ok16896 (by decide) e269 m270.down
set_option maxRecDepth 250000 in
private theorem e270 : F 142081506 = 15437334 := atStop (off := 524286) b270 (by decide) (by decide)

private def r271 : List (ℕ × ℕ) := [(524286,15490911)]
set_option maxRecDepth 250000 in
private noncomputable def m271 : PLift (verify (segTab 142081506 524286 p16896) 524286 0 15437334 r271 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b271 : Good 142081506 r271 := certifyBlock 142081506 524286 16896 15437334 r271 ok16896 (by decide) e270 m271.down
set_option maxRecDepth 250000 in
private theorem e271 : F 142605792 = 15490911 := atStop (off := 524286) b271 (by decide) (by decide)

private def r272 : List (ℕ × ℕ) := [(524286,15544805)]
set_option maxRecDepth 250000 in
private noncomputable def m272 : PLift (verify (segTab 142605792 524286 p17408) 524286 0 15490911 r272 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b272 : Good 142605792 r272 := certifyBlock 142605792 524286 17408 15490911 r272 ok17408 (by decide) e271 m272.down
set_option maxRecDepth 250000 in
private theorem e272 : F 143130078 = 15544805 := atStop (off := 524286) b272 (by decide) (by decide)

private def r273 : List (ℕ × ℕ) := [(524286,15598698)]
set_option maxRecDepth 250000 in
private noncomputable def m273 : PLift (verify (segTab 143130078 524286 p17408) 524286 0 15544805 r273 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b273 : Good 143130078 r273 := certifyBlock 143130078 524286 17408 15544805 r273 ok17408 (by decide) e272 m273.down
set_option maxRecDepth 250000 in
private theorem e273 : F 143654364 = 15598698 := atStop (off := 524286) b273 (by decide) (by decide)

private def r274 : List (ℕ × ℕ) := [(524286,15652419)]
set_option maxRecDepth 250000 in
private noncomputable def m274 : PLift (verify (segTab 143654364 524286 p17408) 524286 0 15598698 r274 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b274 : Good 143654364 r274 := certifyBlock 143654364 524286 17408 15598698 r274 ok17408 (by decide) e273 m274.down
set_option maxRecDepth 250000 in
private theorem e274 : F 144178650 = 15652419 := atStop (off := 524286) b274 (by decide) (by decide)

private def r275 : List (ℕ × ℕ) := [(524286,15706324)]
set_option maxRecDepth 250000 in
private noncomputable def m275 : PLift (verify (segTab 144178650 524286 p17408) 524286 0 15652419 r275 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b275 : Good 144178650 r275 := certifyBlock 144178650 524286 17408 15652419 r275 ok17408 (by decide) e274 m275.down
set_option maxRecDepth 250000 in
private theorem e275 : F 144702936 = 15706324 := atStop (off := 524286) b275 (by decide) (by decide)

private def r276 : List (ℕ × ℕ) := [(524286,15760110)]
set_option maxRecDepth 250000 in
private noncomputable def m276 : PLift (verify (segTab 144702936 524286 p17408) 524286 0 15706324 r276 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b276 : Good 144702936 r276 := certifyBlock 144702936 524286 17408 15706324 r276 ok17408 (by decide) e275 m276.down
set_option maxRecDepth 250000 in
private theorem e276 : F 145227222 = 15760110 := atStop (off := 524286) b276 (by decide) (by decide)

private def r277 : List (ℕ × ℕ) := [(524286,15813927)]
set_option maxRecDepth 250000 in
private noncomputable def m277 : PLift (verify (segTab 145227222 524286 p17408) 524286 0 15760110 r277 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b277 : Good 145227222 r277 := certifyBlock 145227222 524286 17408 15760110 r277 ok17408 (by decide) e276 m277.down
set_option maxRecDepth 250000 in
private theorem e277 : F 145751508 = 15813927 := atStop (off := 524286) b277 (by decide) (by decide)

private def r278 : List (ℕ × ℕ) := [(55844,15819633),(524286,15867866)]
set_option maxRecDepth 250000 in
private noncomputable def m278 : PLift (verify (segTab 145751508 524286 p17408) 524286 0 15813927 r278 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b278 : Good 145751508 r278 := certifyBlock 145751508 524286 17408 15813927 r278 ok17408 (by decide) e277 m278.down
set_option maxRecDepth 250000 in
private theorem e278 : F 146275794 = 15867866 := atStop (off := 524286) b278 (by decide) (by decide)

private def r279 : List (ℕ × ℕ) := [(524286,15921588)]
set_option maxRecDepth 250000 in
private noncomputable def m279 : PLift (verify (segTab 146275794 524286 p17408) 524286 0 15867866 r279 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b279 : Good 146275794 r279 := certifyBlock 146275794 524286 17408 15867866 r279 ok17408 (by decide) e278 m279.down
set_option maxRecDepth 250000 in
private theorem e279 : F 146800080 = 15921588 := atStop (off := 524286) b279 (by decide) (by decide)

private def r280 : List (ℕ × ℕ) := [(524286,15975503)]
set_option maxRecDepth 250000 in
private noncomputable def m280 : PLift (verify (segTab 146800080 524286 p17408) 524286 0 15921588 r280 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b280 : Good 146800080 r280 := certifyBlock 146800080 524286 17408 15921588 r280 ok17408 (by decide) e279 m280.down
set_option maxRecDepth 250000 in
private theorem e280 : F 147324366 = 15975503 := atStop (off := 524286) b280 (by decide) (by decide)

private def r281 : List (ℕ × ℕ) := [(524286,16029116)]
set_option maxRecDepth 250000 in
private noncomputable def m281 : PLift (verify (segTab 147324366 524286 p17408) 524286 0 15975503 r281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b281 : Good 147324366 r281 := certifyBlock 147324366 524286 17408 15975503 r281 ok17408 (by decide) e280 m281.down
set_option maxRecDepth 250000 in
private theorem e281 : F 147848652 = 16029116 := atStop (off := 524286) b281 (by decide) (by decide)

private def r282 : List (ℕ × ℕ) := [(524286,16082927)]
set_option maxRecDepth 250000 in
private noncomputable def m282 : PLift (verify (segTab 147848652 524286 p17408) 524286 0 16029116 r282 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b282 : Good 147848652 r282 := certifyBlock 147848652 524286 17408 16029116 r282 ok17408 (by decide) e281 m282.down
set_option maxRecDepth 250000 in
private theorem e282 : F 148372938 = 16082927 := atStop (off := 524286) b282 (by decide) (by decide)

private def r283 : List (ℕ × ℕ) := [(524286,16136629)]
set_option maxRecDepth 250000 in
private noncomputable def m283 : PLift (verify (segTab 148372938 524286 p17408) 524286 0 16082927 r283 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b283 : Good 148372938 r283 := certifyBlock 148372938 524286 17408 16082927 r283 ok17408 (by decide) e282 m283.down
set_option maxRecDepth 250000 in
private theorem e283 : F 148897224 = 16136629 := atStop (off := 524286) b283 (by decide) (by decide)

private def r284 : List (ℕ × ℕ) := [(524286,16190291)]
set_option maxRecDepth 250000 in
private noncomputable def m284 : PLift (verify (segTab 148897224 524286 p17408) 524286 0 16136629 r284 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b284 : Good 148897224 r284 := certifyBlock 148897224 524286 17408 16136629 r284 ok17408 (by decide) e283 m284.down
set_option maxRecDepth 250000 in
private theorem e284 : F 149421510 = 16190291 := atStop (off := 524286) b284 (by decide) (by decide)

private def r285 : List (ℕ × ℕ) := [(524286,16244085)]
set_option maxRecDepth 250000 in
private noncomputable def m285 : PLift (verify (segTab 149421510 524286 p17408) 524286 0 16190291 r285 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b285 : Good 149421510 r285 := certifyBlock 149421510 524286 17408 16190291 r285 ok17408 (by decide) e284 m285.down
set_option maxRecDepth 250000 in
private theorem e285 : F 149945796 = 16244085 := atStop (off := 524286) b285 (by decide) (by decide)

private def r286 : List (ℕ × ℕ) := [(524286,16297903)]
set_option maxRecDepth 250000 in
private noncomputable def m286 : PLift (verify (segTab 149945796 524286 p17408) 524286 0 16244085 r286 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b286 : Good 149945796 r286 := certifyBlock 149945796 524286 17408 16244085 r286 ok17408 (by decide) e285 m286.down
set_option maxRecDepth 250000 in
private theorem e286 : F 150470082 = 16297903 := atStop (off := 524286) b286 (by decide) (by decide)

private def r287 : List (ℕ × ℕ) := [(524286,16351617)]
set_option maxRecDepth 250000 in
private noncomputable def m287 : PLift (verify (segTab 150470082 524286 p17408) 524286 0 16297903 r287 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b287 : Good 150470082 r287 := certifyBlock 150470082 524286 17408 16297903 r287 ok17408 (by decide) e286 m287.down
set_option maxRecDepth 250000 in
private theorem e287 : F 150994368 = 16351617 := atStop (off := 524286) b287 (by decide) (by decide)

private def r288 : List (ℕ × ℕ) := [(524286,16405208)]
set_option maxRecDepth 250000 in
private noncomputable def m288 : PLift (verify (segTab 150994368 524286 p17408) 524286 0 16351617 r288 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b288 : Good 150994368 r288 := certifyBlock 150994368 524286 17408 16351617 r288 ok17408 (by decide) e287 m288.down
set_option maxRecDepth 250000 in
private theorem e288 : F 151518654 = 16405208 := atStop (off := 524286) b288 (by decide) (by decide)

private def r289 : List (ℕ × ℕ) := [(524286,16458703)]
set_option maxRecDepth 250000 in
private noncomputable def m289 : PLift (verify (segTab 151518654 524286 p17920) 524286 0 16405208 r289 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b289 : Good 151518654 r289 := certifyBlock 151518654 524286 17920 16405208 r289 ok17920 (by decide) e288 m289.down
set_option maxRecDepth 250000 in
private theorem e289 : F 152042940 = 16458703 := atStop (off := 524286) b289 (by decide) (by decide)

private def r290 : List (ℕ × ℕ) := [(395545,16499383),(524286,16512617)]
set_option maxRecDepth 250000 in
private noncomputable def m290 : PLift (verify (segTab 152042940 524286 p17920) 524286 0 16458703 r290 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b290 : Good 152042940 r290 := certifyBlock 152042940 524286 17920 16458703 r290 ok17920 (by decide) e289 m290.down
set_option maxRecDepth 250000 in
private theorem e290 : F 152567226 = 16512617 := atStop (off := 524286) b290 (by decide) (by decide)

private def r291 : List (ℕ × ℕ) := [(524286,16566281)]
set_option maxRecDepth 250000 in
private noncomputable def m291 : PLift (verify (segTab 152567226 524286 p17920) 524286 0 16512617 r291 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b291 : Good 152567226 r291 := certifyBlock 152567226 524286 17920 16512617 r291 ok17920 (by decide) e290 m291.down
set_option maxRecDepth 250000 in
private theorem e291 : F 153091512 = 16566281 := atStop (off := 524286) b291 (by decide) (by decide)

private def r292 : List (ℕ × ℕ) := [(524286,16619995)]
set_option maxRecDepth 250000 in
private noncomputable def m292 : PLift (verify (segTab 153091512 524286 p17920) 524286 0 16566281 r292 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b292 : Good 153091512 r292 := certifyBlock 153091512 524286 17920 16566281 r292 ok17920 (by decide) e291 m292.down
set_option maxRecDepth 250000 in
private theorem e292 : F 153615798 = 16619995 := atStop (off := 524286) b292 (by decide) (by decide)

private def r293 : List (ℕ × ℕ) := [(524286,16673752)]
set_option maxRecDepth 250000 in
private noncomputable def m293 : PLift (verify (segTab 153615798 524286 p17920) 524286 0 16619995 r293 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b293 : Good 153615798 r293 := certifyBlock 153615798 524286 17920 16619995 r293 ok17920 (by decide) e292 m293.down
set_option maxRecDepth 250000 in
private theorem e293 : F 154140084 = 16673752 := atStop (off := 524286) b293 (by decide) (by decide)

private def r294 : List (ℕ × ℕ) := [(524286,16727464)]
set_option maxRecDepth 250000 in
private noncomputable def m294 : PLift (verify (segTab 154140084 524286 p17920) 524286 0 16673752 r294 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b294 : Good 154140084 r294 := certifyBlock 154140084 524286 17920 16673752 r294 ok17920 (by decide) e293 m294.down
set_option maxRecDepth 250000 in
private theorem e294 : F 154664370 = 16727464 := atStop (off := 524286) b294 (by decide) (by decide)

private def r295 : List (ℕ × ℕ) := [(524286,16781111)]
set_option maxRecDepth 250000 in
private noncomputable def m295 : PLift (verify (segTab 154664370 524286 p17920) 524286 0 16727464 r295 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b295 : Good 154664370 r295 := certifyBlock 154664370 524286 17920 16727464 r295 ok17920 (by decide) e294 m295.down
set_option maxRecDepth 250000 in
private theorem e295 : F 155188656 = 16781111 := atStop (off := 524286) b295 (by decide) (by decide)

private def r296 : List (ℕ × ℕ) := [(524286,16834572)]
set_option maxRecDepth 250000 in
private noncomputable def m296 : PLift (verify (segTab 155188656 524286 p17920) 524286 0 16781111 r296 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b296 : Good 155188656 r296 := certifyBlock 155188656 524286 17920 16781111 r296 ok17920 (by decide) e295 m296.down
set_option maxRecDepth 250000 in
private theorem e296 : F 155712942 = 16834572 := atStop (off := 524286) b296 (by decide) (by decide)

private def r297 : List (ℕ × ℕ) := [(524286,16888286)]
set_option maxRecDepth 250000 in
private noncomputable def m297 : PLift (verify (segTab 155712942 524286 p17920) 524286 0 16834572 r297 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b297 : Good 155712942 r297 := certifyBlock 155712942 524286 17920 16834572 r297 ok17920 (by decide) e296 m297.down
set_option maxRecDepth 250000 in
private theorem e297 : F 156237228 = 16888286 := atStop (off := 524286) b297 (by decide) (by decide)

private def r298 : List (ℕ × ℕ) := [(524286,16941846)]
set_option maxRecDepth 250000 in
private noncomputable def m298 : PLift (verify (segTab 156237228 524286 p17920) 524286 0 16888286 r298 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b298 : Good 156237228 r298 := certifyBlock 156237228 524286 17920 16888286 r298 ok17920 (by decide) e297 m298.down
set_option maxRecDepth 250000 in
private theorem e298 : F 156761514 = 16941846 := atStop (off := 524286) b298 (by decide) (by decide)

private def r299 : List (ℕ × ℕ) := [(524286,16995507)]
set_option maxRecDepth 250000 in
private noncomputable def m299 : PLift (verify (segTab 156761514 524286 p17920) 524286 0 16941846 r299 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b299 : Good 156761514 r299 := certifyBlock 156761514 524286 17920 16941846 r299 ok17920 (by decide) e298 m299.down
set_option maxRecDepth 250000 in
private theorem e299 : F 157285800 = 16995507 := atStop (off := 524286) b299 (by decide) (by decide)

private def r300 : List (ℕ × ℕ) := [(524286,17049033)]
set_option maxRecDepth 250000 in
private noncomputable def m300 : PLift (verify (segTab 157285800 524286 p17920) 524286 0 16995507 r300 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b300 : Good 157285800 r300 := certifyBlock 157285800 524286 17920 16995507 r300 ok17920 (by decide) e299 m300.down
set_option maxRecDepth 250000 in
private theorem e300 : F 157810086 = 17049033 := atStop (off := 524286) b300 (by decide) (by decide)

private def r301 : List (ℕ × ℕ) := [(524286,17102565)]
set_option maxRecDepth 250000 in
private noncomputable def m301 : PLift (verify (segTab 157810086 524286 p17920) 524286 0 17049033 r301 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b301 : Good 157810086 r301 := certifyBlock 157810086 524286 17920 17049033 r301 ok17920 (by decide) e300 m301.down
set_option maxRecDepth 250000 in
private theorem e301 : F 158334372 = 17102565 := atStop (off := 524286) b301 (by decide) (by decide)

private def r302 : List (ℕ × ℕ) := [(524286,17156120)]
set_option maxRecDepth 250000 in
private noncomputable def m302 : PLift (verify (segTab 158334372 524286 p17920) 524286 0 17102565 r302 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b302 : Good 158334372 r302 := certifyBlock 158334372 524286 17920 17102565 r302 ok17920 (by decide) e301 m302.down
set_option maxRecDepth 250000 in
private theorem e302 : F 158858658 = 17156120 := atStop (off := 524286) b302 (by decide) (by decide)

private def r303 : List (ℕ × ℕ) := [(37452,17159934),(524286,17209600)]
set_option maxRecDepth 250000 in
private noncomputable def m303 : PLift (verify (segTab 158858658 524286 p17920) 524286 0 17156120 r303 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b303 : Good 158858658 r303 := certifyBlock 158858658 524286 17920 17156120 r303 ok17920 (by decide) e302 m303.down
set_option maxRecDepth 250000 in
private theorem e303 : F 159382944 = 17209600 := atStop (off := 524286) b303 (by decide) (by decide)

private def r304 : List (ℕ × ℕ) := [(524286,17263030)]
set_option maxRecDepth 250000 in
private noncomputable def m304 : PLift (verify (segTab 159382944 524286 p17920) 524286 0 17209600 r304 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b304 : Good 159382944 r304 := certifyBlock 159382944 524286 17920 17209600 r304 ok17920 (by decide) e303 m304.down
set_option maxRecDepth 250000 in
private theorem e304 : F 159907230 = 17263030 := atStop (off := 524286) b304 (by decide) (by decide)

private def r305 : List (ℕ × ℕ) := [(524286,17316669)]
set_option maxRecDepth 250000 in
private noncomputable def m305 : PLift (verify (segTab 159907230 524286 p17920) 524286 0 17263030 r305 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b305 : Good 159907230 r305 := certifyBlock 159907230 524286 17920 17263030 r305 ok17920 (by decide) e304 m305.down
set_option maxRecDepth 250000 in
private theorem e305 : F 160431516 = 17316669 := atStop (off := 524286) b305 (by decide) (by decide)

private def r306 : List (ℕ × ℕ) := [(524286,17370019)]
set_option maxRecDepth 250000 in
private noncomputable def m306 : PLift (verify (segTab 160431516 524286 p18432) 524286 0 17316669 r306 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b306 : Good 160431516 r306 := certifyBlock 160431516 524286 18432 17316669 r306 ok18432 (by decide) e305 m306.down
set_option maxRecDepth 250000 in
private theorem e306 : F 160955802 = 17370019 := atStop (off := 524286) b306 (by decide) (by decide)

private def r307 : List (ℕ × ℕ) := [(524286,17423546)]
set_option maxRecDepth 250000 in
private noncomputable def m307 : PLift (verify (segTab 160955802 524286 p18432) 524286 0 17370019 r307 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b307 : Good 160955802 r307 := certifyBlock 160955802 524286 18432 17370019 r307 ok18432 (by decide) e306 m307.down
set_option maxRecDepth 250000 in
private theorem e307 : F 161480088 = 17423546 := atStop (off := 524286) b307 (by decide) (by decide)

private def r308 : List (ℕ × ℕ) := [(524286,17477161)]
set_option maxRecDepth 250000 in
private noncomputable def m308 : PLift (verify (segTab 161480088 524286 p18432) 524286 0 17423546 r308 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b308 : Good 161480088 r308 := certifyBlock 161480088 524286 18432 17423546 r308 ok18432 (by decide) e307 m308.down
set_option maxRecDepth 250000 in
private theorem e308 : F 162004374 = 17477161 := atStop (off := 524286) b308 (by decide) (by decide)

private def r309 : List (ℕ × ℕ) := [(524286,17530598)]
set_option maxRecDepth 250000 in
private noncomputable def m309 : PLift (verify (segTab 162004374 524286 p18432) 524286 0 17477161 r309 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b309 : Good 162004374 r309 := certifyBlock 162004374 524286 18432 17477161 r309 ok18432 (by decide) e308 m309.down
set_option maxRecDepth 250000 in
private theorem e309 : F 162528660 = 17530598 := atStop (off := 524286) b309 (by decide) (by decide)

private def r310 : List (ℕ × ℕ) := [(524286,17584123)]
set_option maxRecDepth 250000 in
private noncomputable def m310 : PLift (verify (segTab 162528660 524286 p18432) 524286 0 17530598 r310 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b310 : Good 162528660 r310 := certifyBlock 162528660 524286 18432 17530598 r310 ok18432 (by decide) e309 m310.down
set_option maxRecDepth 250000 in
private theorem e310 : F 163052946 = 17584123 := atStop (off := 524286) b310 (by decide) (by decide)

private def r311 : List (ℕ × ℕ) := [(524286,17637602)]
set_option maxRecDepth 250000 in
private noncomputable def m311 : PLift (verify (segTab 163052946 524286 p18432) 524286 0 17584123 r311 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b311 : Good 163052946 r311 := certifyBlock 163052946 524286 18432 17584123 r311 ok18432 (by decide) e310 m311.down
set_option maxRecDepth 250000 in
private theorem e311 : F 163577232 = 17637602 := atStop (off := 524286) b311 (by decide) (by decide)

private def r312 : List (ℕ × ℕ) := [(524286,17691126)]
set_option maxRecDepth 250000 in
private noncomputable def m312 : PLift (verify (segTab 163577232 524286 p18432) 524286 0 17637602 r312 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b312 : Good 163577232 r312 := certifyBlock 163577232 524286 18432 17637602 r312 ok18432 (by decide) e311 m312.down
set_option maxRecDepth 250000 in
private theorem e312 : F 164101518 = 17691126 := atStop (off := 524286) b312 (by decide) (by decide)

private def r313 : List (ℕ × ℕ) := [(524286,17744487)]
set_option maxRecDepth 250000 in
private noncomputable def m313 : PLift (verify (segTab 164101518 524286 p18432) 524286 0 17691126 r313 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b313 : Good 164101518 r313 := certifyBlock 164101518 524286 18432 17691126 r313 ok18432 (by decide) e312 m313.down
set_option maxRecDepth 250000 in
private theorem e313 : F 164625804 = 17744487 := atStop (off := 524286) b313 (by decide) (by decide)

private def r314 : List (ℕ × ℕ) := [(524286,17797932)]
set_option maxRecDepth 250000 in
private noncomputable def m314 : PLift (verify (segTab 164625804 524286 p18432) 524286 0 17744487 r314 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b314 : Good 164625804 r314 := certifyBlock 164625804 524286 18432 17744487 r314 ok18432 (by decide) e313 m314.down
set_option maxRecDepth 250000 in
private theorem e314 : F 165150090 = 17797932 := atStop (off := 524286) b314 (by decide) (by decide)

private def r315 : List (ℕ × ℕ) := [(21254,17800064),(524286,17851365)]
set_option maxRecDepth 250000 in
private noncomputable def m315 : PLift (verify (segTab 165150090 524286 p18432) 524286 0 17797932 r315 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b315 : Good 165150090 r315 := certifyBlock 165150090 524286 18432 17797932 r315 ok18432 (by decide) e314 m315.down
set_option maxRecDepth 250000 in
private theorem e315 : F 165674376 = 17851365 := atStop (off := 524286) b315 (by decide) (by decide)

private def r316 : List (ℕ × ℕ) := [(524286,17904678)]
set_option maxRecDepth 250000 in
private noncomputable def m316 : PLift (verify (segTab 165674376 524286 p18432) 524286 0 17851365 r316 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b316 : Good 165674376 r316 := certifyBlock 165674376 524286 18432 17851365 r316 ok18432 (by decide) e315 m316.down
set_option maxRecDepth 250000 in
private theorem e316 : F 166198662 = 17904678 := atStop (off := 524286) b316 (by decide) (by decide)

private def r317 : List (ℕ × ℕ) := [(524286,17958207)]
set_option maxRecDepth 250000 in
private noncomputable def m317 : PLift (verify (segTab 166198662 524286 p18432) 524286 0 17904678 r317 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b317 : Good 166198662 r317 := certifyBlock 166198662 524286 18432 17904678 r317 ok18432 (by decide) e316 m317.down
set_option maxRecDepth 250000 in
private theorem e317 : F 166722948 = 17958207 := atStop (off := 524286) b317 (by decide) (by decide)

private def r318 : List (ℕ × ℕ) := [(524286,18011598)]
set_option maxRecDepth 250000 in
private noncomputable def m318 : PLift (verify (segTab 166722948 524286 p18432) 524286 0 17958207 r318 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b318 : Good 166722948 r318 := certifyBlock 166722948 524286 18432 17958207 r318 ok18432 (by decide) e317 m318.down
set_option maxRecDepth 250000 in
private theorem e318 : F 167247234 = 18011598 := atStop (off := 524286) b318 (by decide) (by decide)

private def r319 : List (ℕ × ℕ) := [(524286,18065167)]
set_option maxRecDepth 250000 in
private noncomputable def m319 : PLift (verify (segTab 167247234 524286 p18432) 524286 0 18011598 r319 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b319 : Good 167247234 r319 := certifyBlock 167247234 524286 18432 18011598 r319 ok18432 (by decide) e318 m319.down
set_option maxRecDepth 250000 in
private theorem e319 : F 167771520 = 18065167 := atStop (off := 524286) b319 (by decide) (by decide)

private def r320 : List (ℕ × ℕ) := [(524286,18118455)]
set_option maxRecDepth 250000 in
private noncomputable def m320 : PLift (verify (segTab 167771520 524286 p18432) 524286 0 18065167 r320 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b320 : Good 167771520 r320 := certifyBlock 167771520 524286 18432 18065167 r320 ok18432 (by decide) e319 m320.down
set_option maxRecDepth 250000 in
private theorem e320 : F 168295806 = 18118455 := atStop (off := 524286) b320 (by decide) (by decide)

private def r321 : List (ℕ × ℕ) := [(524286,18171867)]
set_option maxRecDepth 250000 in
private noncomputable def m321 : PLift (verify (segTab 168295806 524286 p18432) 524286 0 18118455 r321 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b321 : Good 168295806 r321 := certifyBlock 168295806 524286 18432 18118455 r321 ok18432 (by decide) e320 m321.down
set_option maxRecDepth 250000 in
private theorem e321 : F 168820092 = 18171867 := atStop (off := 524286) b321 (by decide) (by decide)

private def r322 : List (ℕ × ℕ) := [(524286,18225106)]
set_option maxRecDepth 250000 in
private noncomputable def m322 : PLift (verify (segTab 168820092 524286 p18432) 524286 0 18171867 r322 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b322 : Good 168820092 r322 := certifyBlock 168820092 524286 18432 18171867 r322 ok18432 (by decide) e321 m322.down
set_option maxRecDepth 250000 in
private theorem e322 : F 169344378 = 18225106 := atStop (off := 524286) b322 (by decide) (by decide)

private def r323 : List (ℕ × ℕ) := [(524286,18278572)]
set_option maxRecDepth 250000 in
private noncomputable def m323 : PLift (verify (segTab 169344378 524286 p18432) 524286 0 18225106 r323 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b323 : Good 169344378 r323 := certifyBlock 169344378 524286 18432 18225106 r323 ok18432 (by decide) e322 m323.down
set_option maxRecDepth 250000 in
private theorem e323 : F 169868664 = 18278572 := atStop (off := 524286) b323 (by decide) (by decide)

private def r324 : List (ℕ × ℕ) := [(524286,18332085)]
set_option maxRecDepth 250000 in
private noncomputable def m324 : PLift (verify (segTab 169868664 524286 p18944) 524286 0 18278572 r324 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b324 : Good 169868664 r324 := certifyBlock 169868664 524286 18944 18278572 r324 ok18944 (by decide) e323 m324.down
set_option maxRecDepth 250000 in
private theorem e324 : F 170392950 = 18332085 := atStop (off := 524286) b324 (by decide) (by decide)

private def r325 : List (ℕ × ℕ) := [(524286,18385503)]
set_option maxRecDepth 250000 in
private noncomputable def m325 : PLift (verify (segTab 170392950 524286 p18944) 524286 0 18332085 r325 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b325 : Good 170392950 r325 := certifyBlock 170392950 524286 18944 18332085 r325 ok18944 (by decide) e324 m325.down
set_option maxRecDepth 250000 in
private theorem e325 : F 170917236 = 18385503 := atStop (off := 524286) b325 (by decide) (by decide)

private def r326 : List (ℕ × ℕ) := [(335343,18419642),(524286,18438746)]
set_option maxRecDepth 250000 in
private noncomputable def m326 : PLift (verify (segTab 170917236 524286 p18944) 524286 0 18385503 r326 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b326 : Good 170917236 r326 := certifyBlock 170917236 524286 18944 18385503 r326 ok18944 (by decide) e325 m326.down
set_option maxRecDepth 250000 in
private theorem e326 : F 171441522 = 18438746 := atStop (off := 524286) b326 (by decide) (by decide)

private def r327 : List (ℕ × ℕ) := [(524286,18492221)]
set_option maxRecDepth 250000 in
private noncomputable def m327 : PLift (verify (segTab 171441522 524286 p18944) 524286 0 18438746 r327 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b327 : Good 171441522 r327 := certifyBlock 171441522 524286 18944 18438746 r327 ok18944 (by decide) e326 m327.down
set_option maxRecDepth 250000 in
private theorem e327 : F 171965808 = 18492221 := atStop (off := 524286) b327 (by decide) (by decide)

private def r328 : List (ℕ × ℕ) := [(524286,18545613)]
set_option maxRecDepth 250000 in
private noncomputable def m328 : PLift (verify (segTab 171965808 524286 p18944) 524286 0 18492221 r328 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b328 : Good 171965808 r328 := certifyBlock 171965808 524286 18944 18492221 r328 ok18944 (by decide) e327 m328.down
set_option maxRecDepth 250000 in
private theorem e328 : F 172490094 = 18545613 := atStop (off := 524286) b328 (by decide) (by decide)

private def r329 : List (ℕ × ℕ) := [(524286,18598916)]
set_option maxRecDepth 250000 in
private noncomputable def m329 : PLift (verify (segTab 172490094 524286 p18944) 524286 0 18545613 r329 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b329 : Good 172490094 r329 := certifyBlock 172490094 524286 18944 18545613 r329 ok18944 (by decide) e328 m329.down
set_option maxRecDepth 250000 in
private theorem e329 : F 173014380 = 18598916 := atStop (off := 524286) b329 (by decide) (by decide)

private def r330 : List (ℕ × ℕ) := [(524286,18652227)]
set_option maxRecDepth 250000 in
private noncomputable def m330 : PLift (verify (segTab 173014380 524286 p18944) 524286 0 18598916 r330 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b330 : Good 173014380 r330 := certifyBlock 173014380 524286 18944 18598916 r330 ok18944 (by decide) e329 m330.down
set_option maxRecDepth 250000 in
private theorem e330 : F 173538666 = 18652227 := atStop (off := 524286) b330 (by decide) (by decide)

private def r331 : List (ℕ × ℕ) := [(524286,18705392)]
set_option maxRecDepth 250000 in
private noncomputable def m331 : PLift (verify (segTab 173538666 524286 p18944) 524286 0 18652227 r331 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b331 : Good 173538666 r331 := certifyBlock 173538666 524286 18944 18652227 r331 ok18944 (by decide) e330 m331.down
set_option maxRecDepth 250000 in
private theorem e331 : F 174062952 = 18705392 := atStop (off := 524286) b331 (by decide) (by decide)

private def r332 : List (ℕ × ℕ) := [(524286,18758648)]
set_option maxRecDepth 250000 in
private noncomputable def m332 : PLift (verify (segTab 174062952 524286 p18944) 524286 0 18705392 r332 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b332 : Good 174062952 r332 := certifyBlock 174062952 524286 18944 18705392 r332 ok18944 (by decide) e331 m332.down
set_option maxRecDepth 250000 in
private theorem e332 : F 174587238 = 18758648 := atStop (off := 524286) b332 (by decide) (by decide)

private def r333 : List (ℕ × ℕ) := [(524286,18812168)]
set_option maxRecDepth 250000 in
private noncomputable def m333 : PLift (verify (segTab 174587238 524286 p18944) 524286 0 18758648 r333 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b333 : Good 174587238 r333 := certifyBlock 174587238 524286 18944 18758648 r333 ok18944 (by decide) e332 m333.down
set_option maxRecDepth 250000 in
private theorem e333 : F 175111524 = 18812168 := atStop (off := 524286) b333 (by decide) (by decide)

private def r334 : List (ℕ × ℕ) := [(524286,18865468)]
set_option maxRecDepth 250000 in
private noncomputable def m334 : PLift (verify (segTab 175111524 524286 p18944) 524286 0 18812168 r334 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b334 : Good 175111524 r334 := certifyBlock 175111524 524286 18944 18812168 r334 ok18944 (by decide) e333 m334.down
set_option maxRecDepth 250000 in
private theorem e334 : F 175635810 = 18865468 := atStop (off := 524286) b334 (by decide) (by decide)

private def r335 : List (ℕ × ℕ) := [(524286,18918545)]
set_option maxRecDepth 250000 in
private noncomputable def m335 : PLift (verify (segTab 175635810 524286 p18944) 524286 0 18865468 r335 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b335 : Good 175635810 r335 := certifyBlock 175635810 524286 18944 18865468 r335 ok18944 (by decide) e334 m335.down
set_option maxRecDepth 250000 in
private theorem e335 : F 176160096 = 18918545 := atStop (off := 524286) b335 (by decide) (by decide)

private def r336 : List (ℕ × ℕ) := [(524286,18971934)]
set_option maxRecDepth 250000 in
private noncomputable def m336 : PLift (verify (segTab 176160096 524286 p18944) 524286 0 18918545 r336 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b336 : Good 176160096 r336 := certifyBlock 176160096 524286 18944 18918545 r336 ok18944 (by decide) e335 m336.down
set_option maxRecDepth 250000 in
private theorem e336 : F 176684382 = 18971934 := atStop (off := 524286) b336 (by decide) (by decide)

private def r337 : List (ℕ × ℕ) := [(454188,19018123),(524286,19025249)]
set_option maxRecDepth 250000 in
private noncomputable def m337 : PLift (verify (segTab 176684382 524286 p18944) 524286 0 18971934 r337 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b337 : Good 176684382 r337 := certifyBlock 176684382 524286 18944 18971934 r337 ok18944 (by decide) e336 m337.down
set_option maxRecDepth 250000 in
private theorem e337 : F 177208668 = 19025249 := atStop (off := 524286) b337 (by decide) (by decide)

private def r338 : List (ℕ × ℕ) := [(524286,19078511)]
set_option maxRecDepth 250000 in
private noncomputable def m338 : PLift (verify (segTab 177208668 524286 p18944) 524286 0 19025249 r338 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b338 : Good 177208668 r338 := certifyBlock 177208668 524286 18944 19025249 r338 ok18944 (by decide) e337 m338.down
set_option maxRecDepth 250000 in
private theorem e338 : F 177732954 = 19078511 := atStop (off := 524286) b338 (by decide) (by decide)

private def r339 : List (ℕ × ℕ) := [(524286,19131748)]
set_option maxRecDepth 250000 in
private noncomputable def m339 : PLift (verify (segTab 177732954 524286 p18944) 524286 0 19078511 r339 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b339 : Good 177732954 r339 := certifyBlock 177732954 524286 18944 19078511 r339 ok18944 (by decide) e338 m339.down
set_option maxRecDepth 250000 in
private theorem e339 : F 178257240 = 19131748 := atStop (off := 524286) b339 (by decide) (by decide)

private def r340 : List (ℕ × ℕ) := [(524286,19184945)]
set_option maxRecDepth 250000 in
private noncomputable def m340 : PLift (verify (segTab 178257240 524286 p18944) 524286 0 19131748 r340 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b340 : Good 178257240 r340 := certifyBlock 178257240 524286 18944 19131748 r340 ok18944 (by decide) e339 m340.down
set_option maxRecDepth 250000 in
private theorem e340 : F 178781526 = 19184945 := atStop (off := 524286) b340 (by decide) (by decide)

private def r341 : List (ℕ × ℕ) := [(524286,19238118)]
set_option maxRecDepth 250000 in
private noncomputable def m341 : PLift (verify (segTab 178781526 524286 p18944) 524286 0 19184945 r341 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b341 : Good 178781526 r341 := certifyBlock 178781526 524286 18944 19184945 r341 ok18944 (by decide) e340 m341.down
set_option maxRecDepth 250000 in
private theorem e341 : F 179305812 = 19238118 := atStop (off := 524286) b341 (by decide) (by decide)

private def r342 : List (ℕ × ℕ) := [(524286,19291357)]
set_option maxRecDepth 250000 in
private noncomputable def m342 : PLift (verify (segTab 179305812 524286 p19456) 524286 0 19238118 r342 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b342 : Good 179305812 r342 := certifyBlock 179305812 524286 19456 19238118 r342 ok19456 (by decide) e341 m342.down
set_option maxRecDepth 250000 in
private theorem e342 : F 179830098 = 19291357 := atStop (off := 524286) b342 (by decide) (by decide)

private def r343 : List (ℕ × ℕ) := [(524286,19344307)]
set_option maxRecDepth 250000 in
private noncomputable def m343 : PLift (verify (segTab 179830098 524286 p19456) 524286 0 19291357 r343 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b343 : Good 179830098 r343 := certifyBlock 179830098 524286 19456 19291357 r343 ok19456 (by decide) e342 m343.down
set_option maxRecDepth 250000 in
private theorem e343 : F 180354384 = 19344307 := atStop (off := 524286) b343 (by decide) (by decide)

private def r344 : List (ℕ × ℕ) := [(524286,19397667)]
set_option maxRecDepth 250000 in
private noncomputable def m344 : PLift (verify (segTab 180354384 524286 p19456) 524286 0 19344307 r344 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b344 : Good 180354384 r344 := certifyBlock 180354384 524286 19456 19344307 r344 ok19456 (by decide) e343 m344.down
set_option maxRecDepth 250000 in
private theorem e344 : F 180878670 = 19397667 := atStop (off := 524286) b344 (by decide) (by decide)

private def r345 : List (ℕ × ℕ) := [(524286,19450771)]
set_option maxRecDepth 250000 in
private noncomputable def m345 : PLift (verify (segTab 180878670 524286 p19456) 524286 0 19397667 r345 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b345 : Good 180878670 r345 := certifyBlock 180878670 524286 19456 19397667 r345 ok19456 (by decide) e344 m345.down
set_option maxRecDepth 250000 in
private theorem e345 : F 181402956 = 19450771 := atStop (off := 524286) b345 (by decide) (by decide)

private def r346 : List (ℕ × ℕ) := [(524286,19504113)]
set_option maxRecDepth 250000 in
private noncomputable def m346 : PLift (verify (segTab 181402956 524286 p19456) 524286 0 19450771 r346 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b346 : Good 181402956 r346 := certifyBlock 181402956 524286 19456 19450771 r346 ok19456 (by decide) e345 m346.down
set_option maxRecDepth 250000 in
private theorem e346 : F 181927242 = 19504113 := atStop (off := 524286) b346 (by decide) (by decide)

private def r347 : List (ℕ × ℕ) := [(524286,19557151)]
set_option maxRecDepth 250000 in
private noncomputable def m347 : PLift (verify (segTab 181927242 524286 p19456) 524286 0 19504113 r347 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b347 : Good 181927242 r347 := certifyBlock 181927242 524286 19456 19504113 r347 ok19456 (by decide) e346 m347.down
set_option maxRecDepth 250000 in
private theorem e347 : F 182451528 = 19557151 := atStop (off := 524286) b347 (by decide) (by decide)

private def r348 : List (ℕ × ℕ) := [(372612,19595149),(524286,19610435)]
set_option maxRecDepth 250000 in
private noncomputable def m348 : PLift (verify (segTab 182451528 524286 p19456) 524286 0 19557151 r348 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b348 : Good 182451528 r348 := certifyBlock 182451528 524286 19456 19557151 r348 ok19456 (by decide) e347 m348.down
set_option maxRecDepth 250000 in
private theorem e348 : F 182975814 = 19610435 := atStop (off := 524286) b348 (by decide) (by decide)

private def r349 : List (ℕ × ℕ) := [(524286,19663748)]
set_option maxRecDepth 250000 in
private noncomputable def m349 : PLift (verify (segTab 182975814 524286 p19456) 524286 0 19610435 r349 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b349 : Good 182975814 r349 := certifyBlock 182975814 524286 19456 19610435 r349 ok19456 (by decide) e348 m349.down
set_option maxRecDepth 250000 in
private theorem e349 : F 183500100 = 19663748 := atStop (off := 524286) b349 (by decide) (by decide)

private def r350 : List (ℕ × ℕ) := [(524286,19716957)]
set_option maxRecDepth 250000 in
private noncomputable def m350 : PLift (verify (segTab 183500100 524286 p19456) 524286 0 19663748 r350 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b350 : Good 183500100 r350 := certifyBlock 183500100 524286 19456 19663748 r350 ok19456 (by decide) e349 m350.down
set_option maxRecDepth 250000 in
private theorem e350 : F 184024386 = 19716957 := atStop (off := 524286) b350 (by decide) (by decide)

private def r351 : List (ℕ × ℕ) := [(524286,19769981)]
set_option maxRecDepth 250000 in
private noncomputable def m351 : PLift (verify (segTab 184024386 524286 p19456) 524286 0 19716957 r351 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b351 : Good 184024386 r351 := certifyBlock 184024386 524286 19456 19716957 r351 ok19456 (by decide) e350 m351.down
set_option maxRecDepth 250000 in
private theorem e351 : F 184548672 = 19769981 := atStop (off := 524286) b351 (by decide) (by decide)

private def r352 : List (ℕ × ℕ) := [(524286,19823045)]
set_option maxRecDepth 250000 in
private noncomputable def m352 : PLift (verify (segTab 184548672 524286 p19456) 524286 0 19769981 r352 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b352 : Good 184548672 r352 := certifyBlock 184548672 524286 19456 19769981 r352 ok19456 (by decide) e351 m352.down
set_option maxRecDepth 250000 in
private theorem e352 : F 185072958 = 19823045 := atStop (off := 524286) b352 (by decide) (by decide)

private def r353 : List (ℕ × ℕ) := [(524286,19876071)]
set_option maxRecDepth 250000 in
private noncomputable def m353 : PLift (verify (segTab 185072958 524286 p19456) 524286 0 19823045 r353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b353 : Good 185072958 r353 := certifyBlock 185072958 524286 19456 19823045 r353 ok19456 (by decide) e352 m353.down
set_option maxRecDepth 250000 in
private theorem e353 : F 185597244 = 19876071 := atStop (off := 524286) b353 (by decide) (by decide)

private def r354 : List (ℕ × ℕ) := [(524286,19929245)]
set_option maxRecDepth 250000 in
private noncomputable def m354 : PLift (verify (segTab 185597244 524286 p19456) 524286 0 19876071 r354 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b354 : Good 185597244 r354 := certifyBlock 185597244 524286 19456 19876071 r354 ok19456 (by decide) e353 m354.down
set_option maxRecDepth 250000 in
private theorem e354 : F 186121530 = 19929245 := atStop (off := 524286) b354 (by decide) (by decide)

private def r355 : List (ℕ × ℕ) := [(524286,19982234)]
set_option maxRecDepth 250000 in
private noncomputable def m355 : PLift (verify (segTab 186121530 524286 p19456) 524286 0 19929245 r355 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b355 : Good 186121530 r355 := certifyBlock 186121530 524286 19456 19929245 r355 ok19456 (by decide) e354 m355.down
set_option maxRecDepth 250000 in
private theorem e355 : F 186645816 = 19982234 := atStop (off := 524286) b355 (by decide) (by decide)

private def r356 : List (ℕ × ℕ) := [(524286,20035415)]
set_option maxRecDepth 250000 in
private noncomputable def m356 : PLift (verify (segTab 186645816 524286 p19456) 524286 0 19982234 r356 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b356 : Good 186645816 r356 := certifyBlock 186645816 524286 19456 19982234 r356 ok19456 (by decide) e355 m356.down
set_option maxRecDepth 250000 in
private theorem e356 : F 187170102 = 20035415 := atStop (off := 524286) b356 (by decide) (by decide)

private def r357 : List (ℕ × ℕ) := [(524286,20088795)]
set_option maxRecDepth 250000 in
private noncomputable def m357 : PLift (verify (segTab 187170102 524286 p19456) 524286 0 20035415 r357 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b357 : Good 187170102 r357 := certifyBlock 187170102 524286 19456 20035415 r357 ok19456 (by decide) e356 m357.down
set_option maxRecDepth 250000 in
private theorem e357 : F 187694388 = 20088795 := atStop (off := 524286) b357 (by decide) (by decide)

private def r358 : List (ℕ × ℕ) := [(524286,20141932)]
set_option maxRecDepth 250000 in
private noncomputable def m358 : PLift (verify (segTab 187694388 524286 p19456) 524286 0 20088795 r358 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b358 : Good 187694388 r358 := certifyBlock 187694388 524286 19456 20088795 r358 ok19456 (by decide) e357 m358.down
set_option maxRecDepth 250000 in
private theorem e358 : F 188218674 = 20141932 := atStop (off := 524286) b358 (by decide) (by decide)

private def r359 : List (ℕ × ℕ) := [(87213,20150826),(524286,20195128)]
set_option maxRecDepth 250000 in
private noncomputable def m359 : PLift (verify (segTab 188218674 524286 p19456) 524286 0 20141932 r359 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b359 : Good 188218674 r359 := certifyBlock 188218674 524286 19456 20141932 r359 ok19456 (by decide) e358 m359.down
set_option maxRecDepth 250000 in
private theorem e359 : F 188742960 = 20195128 := atStop (off := 524286) b359 (by decide) (by decide)

private def r360 : List (ℕ × ℕ) := [(524286,20248518)]
set_option maxRecDepth 250000 in
private noncomputable def m360 : PLift (verify (segTab 188742960 524286 p19456) 524286 0 20195128 r360 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b360 : Good 188742960 r360 := certifyBlock 188742960 524286 19456 20195128 r360 ok19456 (by decide) e359 m360.down
set_option maxRecDepth 250000 in
private theorem e360 : F 189267246 = 20248518 := atStop (off := 524286) b360 (by decide) (by decide)

private def r361 : List (ℕ × ℕ) := [(524286,20301538)]
set_option maxRecDepth 250000 in
private noncomputable def m361 : PLift (verify (segTab 189267246 524286 p19968) 524286 0 20248518 r361 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b361 : Good 189267246 r361 := certifyBlock 189267246 524286 19968 20248518 r361 ok19968 (by decide) e360 m361.down
set_option maxRecDepth 250000 in
private theorem e361 : F 189791532 = 20301538 := atStop (off := 524286) b361 (by decide) (by decide)

private def r362 : List (ℕ × ℕ) := [(524286,20354787)]
set_option maxRecDepth 250000 in
private noncomputable def m362 : PLift (verify (segTab 189791532 524286 p19968) 524286 0 20301538 r362 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b362 : Good 189791532 r362 := certifyBlock 189791532 524286 19968 20301538 r362 ok19968 (by decide) e361 m362.down
set_option maxRecDepth 250000 in
private theorem e362 : F 190315818 = 20354787 := atStop (off := 524286) b362 (by decide) (by decide)

private def r363 : List (ℕ × ℕ) := [(524286,20407915)]
set_option maxRecDepth 250000 in
private noncomputable def m363 : PLift (verify (segTab 190315818 524286 p19968) 524286 0 20354787 r363 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b363 : Good 190315818 r363 := certifyBlock 190315818 524286 19968 20354787 r363 ok19968 (by decide) e362 m363.down
set_option maxRecDepth 250000 in
private theorem e363 : F 190840104 = 20407915 := atStop (off := 524286) b363 (by decide) (by decide)

private def r364 : List (ℕ × ℕ) := [(524286,20460961)]
set_option maxRecDepth 250000 in
private noncomputable def m364 : PLift (verify (segTab 190840104 524286 p19968) 524286 0 20407915 r364 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b364 : Good 190840104 r364 := certifyBlock 190840104 524286 19968 20407915 r364 ok19968 (by decide) e363 m364.down
set_option maxRecDepth 250000 in
private theorem e364 : F 191364390 = 20460961 := atStop (off := 524286) b364 (by decide) (by decide)

private def r365 : List (ℕ × ℕ) := [(524286,20514005)]
set_option maxRecDepth 250000 in
private noncomputable def m365 : PLift (verify (segTab 191364390 524286 p19968) 524286 0 20460961 r365 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b365 : Good 191364390 r365 := certifyBlock 191364390 524286 19968 20460961 r365 ok19968 (by decide) e364 m365.down
set_option maxRecDepth 250000 in
private theorem e365 : F 191888676 = 20514005 := atStop (off := 524286) b365 (by decide) (by decide)

private def r366 : List (ℕ × ℕ) := [(524286,20566952)]
set_option maxRecDepth 250000 in
private noncomputable def m366 : PLift (verify (segTab 191888676 524286 p19968) 524286 0 20514005 r366 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b366 : Good 191888676 r366 := certifyBlock 191888676 524286 19968 20514005 r366 ok19968 (by decide) e365 m366.down
set_option maxRecDepth 250000 in
private theorem e366 : F 192412962 = 20566952 := atStop (off := 524286) b366 (by decide) (by decide)

private def r367 : List (ℕ × ℕ) := [(524286,20619912)]
set_option maxRecDepth 250000 in
private noncomputable def m367 : PLift (verify (segTab 192412962 524286 p19968) 524286 0 20566952 r367 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b367 : Good 192412962 r367 := certifyBlock 192412962 524286 19968 20566952 r367 ok19968 (by decide) e366 m367.down
set_option maxRecDepth 250000 in
private theorem e367 : F 192937248 = 20619912 := atStop (off := 524286) b367 (by decide) (by decide)

private def r368 : List (ℕ × ℕ) := [(524286,20672881)]
set_option maxRecDepth 250000 in
private noncomputable def m368 : PLift (verify (segTab 192937248 524286 p19968) 524286 0 20619912 r368 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b368 : Good 192937248 r368 := certifyBlock 192937248 524286 19968 20619912 r368 ok19968 (by decide) e367 m368.down
set_option maxRecDepth 250000 in
private theorem e368 : F 193461534 = 20672881 := atStop (off := 524286) b368 (by decide) (by decide)

private def r369 : List (ℕ × ℕ) := [(123284,20685390),(524286,20726041)]
set_option maxRecDepth 250000 in
private noncomputable def m369 : PLift (verify (segTab 193461534 524286 p19968) 524286 0 20672881 r369 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b369 : Good 193461534 r369 := certifyBlock 193461534 524286 19968 20672881 r369 ok19968 (by decide) e368 m369.down
set_option maxRecDepth 250000 in
private theorem e369 : F 193985820 = 20726041 := atStop (off := 524286) b369 (by decide) (by decide)

private def r370 : List (ℕ × ℕ) := [(524286,20778973)]
set_option maxRecDepth 250000 in
private noncomputable def m370 : PLift (verify (segTab 193985820 524286 p19968) 524286 0 20726041 r370 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b370 : Good 193985820 r370 := certifyBlock 193985820 524286 19968 20726041 r370 ok19968 (by decide) e369 m370.down
set_option maxRecDepth 250000 in
private theorem e370 : F 194510106 = 20778973 := atStop (off := 524286) b370 (by decide) (by decide)

private def r371 : List (ℕ × ℕ) := [(524286,20831931)]
set_option maxRecDepth 250000 in
private noncomputable def m371 : PLift (verify (segTab 194510106 524286 p19968) 524286 0 20778973 r371 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b371 : Good 194510106 r371 := certifyBlock 194510106 524286 19968 20778973 r371 ok19968 (by decide) e370 m371.down
set_option maxRecDepth 250000 in
private theorem e371 : F 195034392 = 20831931 := atStop (off := 524286) b371 (by decide) (by decide)

private def r372 : List (ℕ × ℕ) := [(524286,20884819)]
set_option maxRecDepth 250000 in
private noncomputable def m372 : PLift (verify (segTab 195034392 524286 p19968) 524286 0 20831931 r372 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b372 : Good 195034392 r372 := certifyBlock 195034392 524286 19968 20831931 r372 ok19968 (by decide) e371 m372.down
set_option maxRecDepth 250000 in
private theorem e372 : F 195558678 = 20884819 := atStop (off := 524286) b372 (by decide) (by decide)

private def r373 : List (ℕ × ℕ) := [(524286,20937952)]
set_option maxRecDepth 250000 in
private noncomputable def m373 : PLift (verify (segTab 195558678 524286 p19968) 524286 0 20884819 r373 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b373 : Good 195558678 r373 := certifyBlock 195558678 524286 19968 20884819 r373 ok19968 (by decide) e372 m373.down
set_option maxRecDepth 250000 in
private theorem e373 : F 196082964 = 20937952 := atStop (off := 524286) b373 (by decide) (by decide)

private def r374 : List (ℕ × ℕ) := [(524286,20990849)]
set_option maxRecDepth 250000 in
private noncomputable def m374 : PLift (verify (segTab 196082964 524286 p19968) 524286 0 20937952 r374 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b374 : Good 196082964 r374 := certifyBlock 196082964 524286 19968 20937952 r374 ok19968 (by decide) e373 m374.down
set_option maxRecDepth 250000 in
private theorem e374 : F 196607250 = 20990849 := atStop (off := 524286) b374 (by decide) (by decide)

private def r375 : List (ℕ × ℕ) := [(524286,21043890)]
set_option maxRecDepth 250000 in
private noncomputable def m375 : PLift (verify (segTab 196607250 524286 p19968) 524286 0 20990849 r375 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b375 : Good 196607250 r375 := certifyBlock 196607250 524286 19968 20990849 r375 ok19968 (by decide) e374 m375.down
set_option maxRecDepth 250000 in
private theorem e375 : F 197131536 = 21043890 := atStop (off := 524286) b375 (by decide) (by decide)

private def r376 : List (ℕ × ℕ) := [(524286,21096945)]
set_option maxRecDepth 250000 in
private noncomputable def m376 : PLift (verify (segTab 197131536 524286 p19968) 524286 0 21043890 r376 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b376 : Good 197131536 r376 := certifyBlock 197131536 524286 19968 21043890 r376 ok19968 (by decide) e375 m376.down
set_option maxRecDepth 250000 in
private theorem e376 : F 197655822 = 21096945 := atStop (off := 524286) b376 (by decide) (by decide)

private def r377 : List (ℕ × ℕ) := [(524286,21149623)]
set_option maxRecDepth 250000 in
private noncomputable def m377 : PLift (verify (segTab 197655822 524286 p19968) 524286 0 21096945 r377 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b377 : Good 197655822 r377 := certifyBlock 197655822 524286 19968 21096945 r377 ok19968 (by decide) e376 m377.down
set_option maxRecDepth 250000 in
private theorem e377 : F 198180108 = 21149623 := atStop (off := 524286) b377 (by decide) (by decide)

private def r378 : List (ℕ × ℕ) := [(483068,21198448),(524286,21202608)]
set_option maxRecDepth 250000 in
private noncomputable def m378 : PLift (verify (segTab 198180108 524286 p19968) 524286 0 21149623 r378 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b378 : Good 198180108 r378 := certifyBlock 198180108 524286 19968 21149623 r378 ok19968 (by decide) e377 m378.down
set_option maxRecDepth 250000 in
private theorem e378 : F 198704394 = 21202608 := atStop (off := 524286) b378 (by decide) (by decide)

private def r379 : List (ℕ × ℕ) := [(524286,21255697)]
set_option maxRecDepth 250000 in
private noncomputable def m379 : PLift (verify (segTab 198704394 524286 p19968) 524286 0 21202608 r379 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b379 : Good 198704394 r379 := certifyBlock 198704394 524286 19968 21202608 r379 ok19968 (by decide) e378 m379.down
set_option maxRecDepth 250000 in
private theorem e379 : F 199228680 = 21255697 := atStop (off := 524286) b379 (by decide) (by decide)

private def r380 : List (ℕ × ℕ) := [(524286,21308476)]
set_option maxRecDepth 250000 in
private noncomputable def m380 : PLift (verify (segTab 199228680 524286 p20480) 524286 0 21255697 r380 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b380 : Good 199228680 r380 := certifyBlock 199228680 524286 20480 21255697 r380 ok20480 (by decide) e379 m380.down
set_option maxRecDepth 250000 in
private theorem e380 : F 199752966 = 21308476 := atStop (off := 524286) b380 (by decide) (by decide)

private def r381 : List (ℕ × ℕ) := [(524286,21361528)]
set_option maxRecDepth 250000 in
private noncomputable def m381 : PLift (verify (segTab 199752966 524286 p20480) 524286 0 21308476 r381 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b381 : Good 199752966 r381 := certifyBlock 199752966 524286 20480 21308476 r381 ok20480 (by decide) e380 m381.down
set_option maxRecDepth 250000 in
private theorem e381 : F 200277252 = 21361528 := atStop (off := 524286) b381 (by decide) (by decide)

private def r382 : List (ℕ × ℕ) := [(524286,21414389)]
set_option maxRecDepth 250000 in
private noncomputable def m382 : PLift (verify (segTab 200277252 524286 p20480) 524286 0 21361528 r382 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b382 : Good 200277252 r382 := certifyBlock 200277252 524286 20480 21361528 r382 ok20480 (by decide) e381 m382.down
set_option maxRecDepth 250000 in
private theorem e382 : F 200801538 = 21414389 := atStop (off := 524286) b382 (by decide) (by decide)

private def r383 : List (ℕ × ℕ) := [(524286,21467360)]
set_option maxRecDepth 250000 in
private noncomputable def m383 : PLift (verify (segTab 200801538 524286 p20480) 524286 0 21414389 r383 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b383 : Good 200801538 r383 := certifyBlock 200801538 524286 20480 21414389 r383 ok20480 (by decide) e382 m383.down
set_option maxRecDepth 250000 in
private theorem e383 : F 201325824 = 21467360 := atStop (off := 524286) b383 (by decide) (by decide)

private def r384 : List (ℕ × ℕ) := [(524286,21520354)]
set_option maxRecDepth 250000 in
private noncomputable def m384 : PLift (verify (segTab 201325824 524286 p20480) 524286 0 21467360 r384 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b384 : Good 201325824 r384 := certifyBlock 201325824 524286 20480 21467360 r384 ok20480 (by decide) e383 m384.down
set_option maxRecDepth 250000 in
private theorem e384 : F 201850110 = 21520354 := atStop (off := 524286) b384 (by decide) (by decide)

private def r385 : List (ℕ × ℕ) := [(524286,21573198)]
set_option maxRecDepth 250000 in
private noncomputable def m385 : PLift (verify (segTab 201850110 524286 p20480) 524286 0 21520354 r385 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b385 : Good 201850110 r385 := certifyBlock 201850110 524286 20480 21520354 r385 ok20480 (by decide) e384 m385.down
set_option maxRecDepth 250000 in
private theorem e385 : F 202374396 = 21573198 := atStop (off := 524286) b385 (by decide) (by decide)

private def r386 : List (ℕ × ℕ) := [(524286,21626140)]
set_option maxRecDepth 250000 in
private noncomputable def m386 : PLift (verify (segTab 202374396 524286 p20480) 524286 0 21573198 r386 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b386 : Good 202374396 r386 := certifyBlock 202374396 524286 20480 21573198 r386 ok20480 (by decide) e385 m386.down
set_option maxRecDepth 250000 in
private theorem e386 : F 202898682 = 21626140 := atStop (off := 524286) b386 (by decide) (by decide)

private def r387 : List (ℕ × ℕ) := [(524286,21679019)]
set_option maxRecDepth 250000 in
private noncomputable def m387 : PLift (verify (segTab 202898682 524286 p20480) 524286 0 21626140 r387 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b387 : Good 202898682 r387 := certifyBlock 202898682 524286 20480 21626140 r387 ok20480 (by decide) e386 m387.down
set_option maxRecDepth 250000 in
private theorem e387 : F 203422968 = 21679019 := atStop (off := 524286) b387 (by decide) (by decide)

private def r388 : List (ℕ × ℕ) := [(114259,21690651),(524286,21731937)]
set_option maxRecDepth 250000 in
private noncomputable def m388 : PLift (verify (segTab 203422968 524286 p20480) 524286 0 21679019 r388 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b388 : Good 203422968 r388 := certifyBlock 203422968 524286 20480 21679019 r388 ok20480 (by decide) e387 m388.down
set_option maxRecDepth 250000 in
private theorem e388 : F 203947254 = 21731937 := atStop (off := 524286) b388 (by decide) (by decide)

private def r389 : List (ℕ × ℕ) := [(524286,21784787)]
set_option maxRecDepth 250000 in
private noncomputable def m389 : PLift (verify (segTab 203947254 524286 p20480) 524286 0 21731937 r389 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b389 : Good 203947254 r389 := certifyBlock 203947254 524286 20480 21731937 r389 ok20480 (by decide) e388 m389.down
set_option maxRecDepth 250000 in
private theorem e389 : F 204471540 = 21784787 := atStop (off := 524286) b389 (by decide) (by decide)

private def r390 : List (ℕ × ℕ) := [(524286,21837597)]
set_option maxRecDepth 250000 in
private noncomputable def m390 : PLift (verify (segTab 204471540 524286 p20480) 524286 0 21784787 r390 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b390 : Good 204471540 r390 := certifyBlock 204471540 524286 20480 21784787 r390 ok20480 (by decide) e389 m390.down
set_option maxRecDepth 250000 in
private theorem e390 : F 204995826 = 21837597 := atStop (off := 524286) b390 (by decide) (by decide)

private def r391 : List (ℕ × ℕ) := [(524286,21890517)]
set_option maxRecDepth 250000 in
private noncomputable def m391 : PLift (verify (segTab 204995826 524286 p20480) 524286 0 21837597 r391 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b391 : Good 204995826 r391 := certifyBlock 204995826 524286 20480 21837597 r391 ok20480 (by decide) e390 m391.down
set_option maxRecDepth 250000 in
private theorem e391 : F 205520112 = 21890517 := atStop (off := 524286) b391 (by decide) (by decide)

private def r392 : List (ℕ × ℕ) := [(524286,21943374)]
set_option maxRecDepth 250000 in
private noncomputable def m392 : PLift (verify (segTab 205520112 524286 p20480) 524286 0 21890517 r392 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b392 : Good 205520112 r392 := certifyBlock 205520112 524286 20480 21890517 r392 ok20480 (by decide) e391 m392.down
set_option maxRecDepth 250000 in
private theorem e392 : F 206044398 = 21943374 := atStop (off := 524286) b392 (by decide) (by decide)

private def r393 : List (ℕ × ℕ) := [(524286,21996241)]
set_option maxRecDepth 250000 in
private noncomputable def m393 : PLift (verify (segTab 206044398 524286 p20480) 524286 0 21943374 r393 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b393 : Good 206044398 r393 := certifyBlock 206044398 524286 20480 21943374 r393 ok20480 (by decide) e392 m393.down
set_option maxRecDepth 250000 in
private theorem e393 : F 206568684 = 21996241 := atStop (off := 524286) b393 (by decide) (by decide)

private def r394 : List (ℕ × ℕ) := [(524286,22049107)]
set_option maxRecDepth 250000 in
private noncomputable def m394 : PLift (verify (segTab 206568684 524286 p20480) 524286 0 21996241 r394 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b394 : Good 206568684 r394 := certifyBlock 206568684 524286 20480 21996241 r394 ok20480 (by decide) e393 m394.down
set_option maxRecDepth 250000 in
private theorem e394 : F 207092970 = 22049107 := atStop (off := 524286) b394 (by decide) (by decide)

private def r395 : List (ℕ × ℕ) := [(524286,22101998)]
set_option maxRecDepth 250000 in
private noncomputable def m395 : PLift (verify (segTab 207092970 524286 p20480) 524286 0 22049107 r395 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b395 : Good 207092970 r395 := certifyBlock 207092970 524286 20480 22049107 r395 ok20480 (by decide) e394 m395.down
set_option maxRecDepth 250000 in
private theorem e395 : F 207617256 = 22101998 := atStop (off := 524286) b395 (by decide) (by decide)

private def r396 : List (ℕ × ℕ) := [(524286,22154769)]
set_option maxRecDepth 250000 in
private noncomputable def m396 : PLift (verify (segTab 207617256 524286 p20480) 524286 0 22101998 r396 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b396 : Good 207617256 r396 := certifyBlock 207617256 524286 20480 22101998 r396 ok20480 (by decide) e395 m396.down
set_option maxRecDepth 250000 in
private theorem e396 : F 208141542 = 22154769 := atStop (off := 524286) b396 (by decide) (by decide)

private def r397 : List (ℕ × ℕ) := [(71614,22162010),(524286,22207720)]
set_option maxRecDepth 250000 in
private noncomputable def m397 : PLift (verify (segTab 208141542 524286 p20480) 524286 0 22154769 r397 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b397 : Good 208141542 r397 := certifyBlock 208141542 524286 20480 22154769 r397 ok20480 (by decide) e396 m397.down
set_option maxRecDepth 250000 in
private theorem e397 : F 208665828 = 22207720 := atStop (off := 524286) b397 (by decide) (by decide)

private def r398 : List (ℕ × ℕ) := [(524286,22260465)]
set_option maxRecDepth 250000 in
private noncomputable def m398 : PLift (verify (segTab 208665828 524286 p20480) 524286 0 22207720 r398 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b398 : Good 208665828 r398 := certifyBlock 208665828 524286 20480 22207720 r398 ok20480 (by decide) e397 m398.down
set_option maxRecDepth 250000 in
private theorem e398 : F 209190114 = 22260465 := atStop (off := 524286) b398 (by decide) (by decide)

private def r399 : List (ℕ × ℕ) := [(524286,22313139)]
set_option maxRecDepth 250000 in
private noncomputable def m399 : PLift (verify (segTab 209190114 524286 p20480) 524286 0 22260465 r399 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b399 : Good 209190114 r399 := certifyBlock 209190114 524286 20480 22260465 r399 ok20480 (by decide) e398 m399.down
set_option maxRecDepth 250000 in
private theorem e399 : F 209714400 = 22313139 := atStop (off := 524286) b399 (by decide) (by decide)

private def r400 : List (ℕ × ℕ) := [(524286,22365788)]
set_option maxRecDepth 250000 in
private noncomputable def m400 : PLift (verify (segTab 209714400 524286 p20992) 524286 0 22313139 r400 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b400 : Good 209714400 r400 := certifyBlock 209714400 524286 20992 22313139 r400 ok20992 (by decide) e399 m400.down
set_option maxRecDepth 250000 in
private theorem e400 : F 210238686 = 22365788 := atStop (off := 524286) b400 (by decide) (by decide)

private def r401 : List (ℕ × ℕ) := [(524286,22418676)]
set_option maxRecDepth 250000 in
private noncomputable def m401 : PLift (verify (segTab 210238686 524286 p20992) 524286 0 22365788 r401 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b401 : Good 210238686 r401 := certifyBlock 210238686 524286 20992 22365788 r401 ok20992 (by decide) e400 m401.down
set_option maxRecDepth 250000 in
private theorem e401 : F 210762972 = 22418676 := atStop (off := 524286) b401 (by decide) (by decide)

private def r402 : List (ℕ × ℕ) := [(524286,22471494)]
set_option maxRecDepth 250000 in
private noncomputable def m402 : PLift (verify (segTab 210762972 524286 p20992) 524286 0 22418676 r402 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b402 : Good 210762972 r402 := certifyBlock 210762972 524286 20992 22418676 r402 ok20992 (by decide) e401 m402.down
set_option maxRecDepth 250000 in
private theorem e402 : F 211287258 = 22471494 := atStop (off := 524286) b402 (by decide) (by decide)

private def r403 : List (ℕ × ℕ) := [(524286,22524384)]
set_option maxRecDepth 250000 in
private noncomputable def m403 : PLift (verify (segTab 211287258 524286 p20992) 524286 0 22471494 r403 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b403 : Good 211287258 r403 := certifyBlock 211287258 524286 20992 22471494 r403 ok20992 (by decide) e402 m403.down
set_option maxRecDepth 250000 in
private theorem e403 : F 211811544 = 22524384 := atStop (off := 524286) b403 (by decide) (by decide)

private def r404 : List (ℕ × ℕ) := [(524286,22577288)]
set_option maxRecDepth 250000 in
private noncomputable def m404 : PLift (verify (segTab 211811544 524286 p20992) 524286 0 22524384 r404 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b404 : Good 211811544 r404 := certifyBlock 211811544 524286 20992 22524384 r404 ok20992 (by decide) e403 m404.down
set_option maxRecDepth 250000 in
private theorem e404 : F 212335830 = 22577288 := atStop (off := 524286) b404 (by decide) (by decide)

private def r405 : List (ℕ × ℕ) := [(355236,22613050),(524286,22630175)]
set_option maxRecDepth 250000 in
private noncomputable def m405 : PLift (verify (segTab 212335830 524286 p20992) 524286 0 22577288 r405 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b405 : Good 212335830 r405 := certifyBlock 212335830 524286 20992 22577288 r405 ok20992 (by decide) e404 m405.down
set_option maxRecDepth 250000 in
private theorem e405 : F 212860116 = 22630175 := atStop (off := 524286) b405 (by decide) (by decide)

private def r406 : List (ℕ × ℕ) := [(524286,22682867)]
set_option maxRecDepth 250000 in
private noncomputable def m406 : PLift (verify (segTab 212860116 524286 p20992) 524286 0 22630175 r406 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b406 : Good 212860116 r406 := certifyBlock 212860116 524286 20992 22630175 r406 ok20992 (by decide) e405 m406.down
set_option maxRecDepth 250000 in
private theorem e406 : F 213384402 = 22682867 := atStop (off := 524286) b406 (by decide) (by decide)

private def r407 : List (ℕ × ℕ) := [(524286,22735544)]
set_option maxRecDepth 250000 in
private noncomputable def m407 : PLift (verify (segTab 213384402 524286 p20992) 524286 0 22682867 r407 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b407 : Good 213384402 r407 := certifyBlock 213384402 524286 20992 22682867 r407 ok20992 (by decide) e406 m407.down
set_option maxRecDepth 250000 in
private theorem e407 : F 213908688 = 22735544 := atStop (off := 524286) b407 (by decide) (by decide)

private def r408 : List (ℕ × ℕ) := [(524286,22788393)]
set_option maxRecDepth 250000 in
private noncomputable def m408 : PLift (verify (segTab 213908688 524286 p20992) 524286 0 22735544 r408 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b408 : Good 213908688 r408 := certifyBlock 213908688 524286 20992 22735544 r408 ok20992 (by decide) e407 m408.down
set_option maxRecDepth 250000 in
private theorem e408 : F 214432974 = 22788393 := atStop (off := 524286) b408 (by decide) (by decide)

private def r409 : List (ℕ × ℕ) := [(524286,22841022)]
set_option maxRecDepth 250000 in
private noncomputable def m409 : PLift (verify (segTab 214432974 524286 p20992) 524286 0 22788393 r409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b409 : Good 214432974 r409 := certifyBlock 214432974 524286 20992 22788393 r409 ok20992 (by decide) e408 m409.down
set_option maxRecDepth 250000 in
private theorem e409 : F 214957260 = 22841022 := atStop (off := 524286) b409 (by decide) (by decide)

private def r410 : List (ℕ × ℕ) := [(524286,22893811)]
set_option maxRecDepth 250000 in
private noncomputable def m410 : PLift (verify (segTab 214957260 524286 p20992) 524286 0 22841022 r410 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b410 : Good 214957260 r410 := certifyBlock 214957260 524286 20992 22841022 r410 ok20992 (by decide) e409 m410.down
set_option maxRecDepth 250000 in
private theorem e410 : F 215481546 = 22893811 := atStop (off := 524286) b410 (by decide) (by decide)

private def r411 : List (ℕ × ℕ) := [(524286,22946474)]
set_option maxRecDepth 250000 in
private noncomputable def m411 : PLift (verify (segTab 215481546 524286 p20992) 524286 0 22893811 r411 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b411 : Good 215481546 r411 := certifyBlock 215481546 524286 20992 22893811 r411 ok20992 (by decide) e410 m411.down
set_option maxRecDepth 250000 in
private theorem e411 : F 216005832 = 22946474 := atStop (off := 524286) b411 (by decide) (by decide)

private def r412 : List (ℕ × ℕ) := [(524286,22999118)]
set_option maxRecDepth 250000 in
private noncomputable def m412 : PLift (verify (segTab 216005832 524286 p20992) 524286 0 22946474 r412 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b412 : Good 216005832 r412 := certifyBlock 216005832 524286 20992 22946474 r412 ok20992 (by decide) e411 m412.down
set_option maxRecDepth 250000 in
private theorem e412 : F 216530118 = 22999118 := atStop (off := 524286) b412 (by decide) (by decide)

private def r413 : List (ℕ × ℕ) := [(445828,23043839),(524286,23051757)]
set_option maxRecDepth 250000 in
private noncomputable def m413 : PLift (verify (segTab 216530118 524286 p20992) 524286 0 22999118 r413 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b413 : Good 216530118 r413 := certifyBlock 216530118 524286 20992 22999118 r413 ok20992 (by decide) e412 m413.down
set_option maxRecDepth 250000 in
private theorem e413 : F 217054404 = 23051757 := atStop (off := 524286) b413 (by decide) (by decide)

private def r414 : List (ℕ × ℕ) := [(524286,23104580)]
set_option maxRecDepth 250000 in
private noncomputable def m414 : PLift (verify (segTab 217054404 524286 p20992) 524286 0 23051757 r414 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b414 : Good 217054404 r414 := certifyBlock 217054404 524286 20992 23051757 r414 ok20992 (by decide) e413 m414.down
set_option maxRecDepth 250000 in
private theorem e414 : F 217578690 = 23104580 := atStop (off := 524286) b414 (by decide) (by decide)

private def r415 : List (ℕ × ℕ) := [(524286,23157169)]
set_option maxRecDepth 250000 in
private noncomputable def m415 : PLift (verify (segTab 217578690 524286 p20992) 524286 0 23104580 r415 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b415 : Good 217578690 r415 := certifyBlock 217578690 524286 20992 23104580 r415 ok20992 (by decide) e414 m415.down
set_option maxRecDepth 250000 in
private theorem e415 : F 218102976 = 23157169 := atStop (off := 524286) b415 (by decide) (by decide)

private def r416 : List (ℕ × ℕ) := [(524286,23209911)]
set_option maxRecDepth 250000 in
private noncomputable def m416 : PLift (verify (segTab 218102976 524286 p20992) 524286 0 23157169 r416 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b416 : Good 218102976 r416 := certifyBlock 218102976 524286 20992 23157169 r416 ok20992 (by decide) e415 m416.down
set_option maxRecDepth 250000 in
private theorem e416 : F 218627262 = 23209911 := atStop (off := 524286) b416 (by decide) (by decide)

private def r417 : List (ℕ × ℕ) := [(524286,23262591)]
set_option maxRecDepth 250000 in
private noncomputable def m417 : PLift (verify (segTab 218627262 524286 p20992) 524286 0 23209911 r417 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b417 : Good 218627262 r417 := certifyBlock 218627262 524286 20992 23209911 r417 ok20992 (by decide) e416 m417.down
set_option maxRecDepth 250000 in
private theorem e417 : F 219151548 = 23262591 := atStop (off := 524286) b417 (by decide) (by decide)

private def r418 : List (ℕ × ℕ) := [(524286,23315343)]
set_option maxRecDepth 250000 in
private noncomputable def m418 : PLift (verify (segTab 219151548 524286 p20992) 524286 0 23262591 r418 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b418 : Good 219151548 r418 := certifyBlock 219151548 524286 20992 23262591 r418 ok20992 (by decide) e417 m418.down
set_option maxRecDepth 250000 in
private theorem e418 : F 219675834 = 23315343 := atStop (off := 524286) b418 (by decide) (by decide)

private def r419 : List (ℕ × ℕ) := [(524286,23367958)]
set_option maxRecDepth 250000 in
private noncomputable def m419 : PLift (verify (segTab 219675834 524286 p20992) 524286 0 23315343 r419 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b419 : Good 219675834 r419 := certifyBlock 219675834 524286 20992 23315343 r419 ok20992 (by decide) e418 m419.down
set_option maxRecDepth 250000 in
private theorem e419 : F 220200120 = 23367958 := atStop (off := 524286) b419 (by decide) (by decide)

private def r420 : List (ℕ × ℕ) := [(524286,23420839)]
set_option maxRecDepth 250000 in
private noncomputable def m420 : PLift (verify (segTab 220200120 524286 p21504) 524286 0 23367958 r420 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b420 : Good 220200120 r420 := certifyBlock 220200120 524286 21504 23367958 r420 ok21504 (by decide) e419 m420.down
set_option maxRecDepth 250000 in
private theorem e420 : F 220724406 = 23420839 := atStop (off := 524286) b420 (by decide) (by decide)

private def r421 : List (ℕ × ℕ) := [(344036,23455428),(524286,23473524)]
set_option maxRecDepth 250000 in
private noncomputable def m421 : PLift (verify (segTab 220724406 524286 p21504) 524286 0 23420839 r421 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b421 : Good 220724406 r421 := certifyBlock 220724406 524286 21504 23420839 r421 ok21504 (by decide) e420 m421.down
set_option maxRecDepth 250000 in
private theorem e421 : F 221248692 = 23473524 := atStop (off := 524286) b421 (by decide) (by decide)

private def r422 : List (ℕ × ℕ) := [(524286,23526455)]
set_option maxRecDepth 250000 in
private noncomputable def m422 : PLift (verify (segTab 221248692 524286 p21504) 524286 0 23473524 r422 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b422 : Good 221248692 r422 := certifyBlock 221248692 524286 21504 23473524 r422 ok21504 (by decide) e421 m422.down
set_option maxRecDepth 250000 in
private theorem e422 : F 221772978 = 23526455 := atStop (off := 524286) b422 (by decide) (by decide)

private def r423 : List (ℕ × ℕ) := [(524286,23578982)]
set_option maxRecDepth 250000 in
private noncomputable def m423 : PLift (verify (segTab 221772978 524286 p21504) 524286 0 23526455 r423 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b423 : Good 221772978 r423 := certifyBlock 221772978 524286 21504 23526455 r423 ok21504 (by decide) e422 m423.down
set_option maxRecDepth 250000 in
private theorem e423 : F 222297264 = 23578982 := atStop (off := 524286) b423 (by decide) (by decide)

private def r424 : List (ℕ × ℕ) := [(524286,23631516)]
set_option maxRecDepth 250000 in
private noncomputable def m424 : PLift (verify (segTab 222297264 524286 p21504) 524286 0 23578982 r424 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b424 : Good 222297264 r424 := certifyBlock 222297264 524286 21504 23578982 r424 ok21504 (by decide) e423 m424.down
set_option maxRecDepth 250000 in
private theorem e424 : F 222821550 = 23631516 := atStop (off := 524286) b424 (by decide) (by decide)

private def r425 : List (ℕ × ℕ) := [(524286,23684204)]
set_option maxRecDepth 250000 in
private noncomputable def m425 : PLift (verify (segTab 222821550 524286 p21504) 524286 0 23631516 r425 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b425 : Good 222821550 r425 := certifyBlock 222821550 524286 21504 23631516 r425 ok21504 (by decide) e424 m425.down
set_option maxRecDepth 250000 in
private theorem e425 : F 223345836 = 23684204 := atStop (off := 524286) b425 (by decide) (by decide)

private def r426 : List (ℕ × ℕ) := [(524286,23736931)]
set_option maxRecDepth 250000 in
private noncomputable def m426 : PLift (verify (segTab 223345836 524286 p21504) 524286 0 23684204 r426 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b426 : Good 223345836 r426 := certifyBlock 223345836 524286 21504 23684204 r426 ok21504 (by decide) e425 m426.down
set_option maxRecDepth 250000 in
private theorem e426 : F 223870122 = 23736931 := atStop (off := 524286) b426 (by decide) (by decide)

private def r427 : List (ℕ × ℕ) := [(524286,23789477)]
set_option maxRecDepth 250000 in
private noncomputable def m427 : PLift (verify (segTab 223870122 524286 p21504) 524286 0 23736931 r427 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b427 : Good 223870122 r427 := certifyBlock 223870122 524286 21504 23736931 r427 ok21504 (by decide) e426 m427.down
set_option maxRecDepth 250000 in
private theorem e427 : F 224394408 = 23789477 := atStop (off := 524286) b427 (by decide) (by decide)

private def r428 : List (ℕ × ℕ) := [(524286,23842196)]
set_option maxRecDepth 250000 in
private noncomputable def m428 : PLift (verify (segTab 224394408 524286 p21504) 524286 0 23789477 r428 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b428 : Good 224394408 r428 := certifyBlock 224394408 524286 21504 23789477 r428 ok21504 (by decide) e427 m428.down
set_option maxRecDepth 250000 in
private theorem e428 : F 224918694 = 23842196 := atStop (off := 524286) b428 (by decide) (by decide)

private def r429 : List (ℕ × ℕ) := [(59843,23848170),(524286,23894672)]
set_option maxRecDepth 250000 in
private noncomputable def m429 : PLift (verify (segTab 224918694 524286 p21504) 524286 0 23842196 r429 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b429 : Good 224918694 r429 := certifyBlock 224918694 524286 21504 23842196 r429 ok21504 (by decide) e428 m429.down
set_option maxRecDepth 250000 in
private theorem e429 : F 225442980 = 23894672 := atStop (off := 524286) b429 (by decide) (by decide)

private def r430 : List (ℕ × ℕ) := [(524286,23947370)]
set_option maxRecDepth 250000 in
private noncomputable def m430 : PLift (verify (segTab 225442980 524286 p21504) 524286 0 23894672 r430 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b430 : Good 225442980 r430 := certifyBlock 225442980 524286 21504 23894672 r430 ok21504 (by decide) e429 m430.down
set_option maxRecDepth 250000 in
private theorem e430 : F 225967266 = 23947370 := atStop (off := 524286) b430 (by decide) (by decide)

private def r431 : List (ℕ × ℕ) := [(524286,23999927)]
set_option maxRecDepth 250000 in
private noncomputable def m431 : PLift (verify (segTab 225967266 524286 p21504) 524286 0 23947370 r431 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b431 : Good 225967266 r431 := certifyBlock 225967266 524286 21504 23947370 r431 ok21504 (by decide) e430 m431.down
set_option maxRecDepth 250000 in
private theorem e431 : F 226491552 = 23999927 := atStop (off := 524286) b431 (by decide) (by decide)

private def r432 : List (ℕ × ℕ) := [(524286,24052598)]
set_option maxRecDepth 250000 in
private noncomputable def m432 : PLift (verify (segTab 226491552 524286 p21504) 524286 0 23999927 r432 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b432 : Good 226491552 r432 := certifyBlock 226491552 524286 21504 23999927 r432 ok21504 (by decide) e431 m432.down
set_option maxRecDepth 250000 in
private theorem e432 : F 227015838 = 24052598 := atStop (off := 524286) b432 (by decide) (by decide)

private def r433 : List (ℕ × ℕ) := [(524286,24105104)]
set_option maxRecDepth 250000 in
private noncomputable def m433 : PLift (verify (segTab 227015838 524286 p21504) 524286 0 24052598 r433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b433 : Good 227015838 r433 := certifyBlock 227015838 524286 21504 24052598 r433 ok21504 (by decide) e432 m433.down
set_option maxRecDepth 250000 in
private theorem e433 : F 227540124 = 24105104 := atStop (off := 524286) b433 (by decide) (by decide)

private def r434 : List (ℕ × ℕ) := [(524286,24157844)]
set_option maxRecDepth 250000 in
private noncomputable def m434 : PLift (verify (segTab 227540124 524286 p21504) 524286 0 24105104 r434 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b434 : Good 227540124 r434 := certifyBlock 227540124 524286 21504 24105104 r434 ok21504 (by decide) e433 m434.down
set_option maxRecDepth 250000 in
private theorem e434 : F 228064410 = 24157844 := atStop (off := 524286) b434 (by decide) (by decide)

private def r435 : List (ℕ × ℕ) := [(524286,24210504)]
set_option maxRecDepth 250000 in
private noncomputable def m435 : PLift (verify (segTab 228064410 524286 p21504) 524286 0 24157844 r435 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b435 : Good 228064410 r435 := certifyBlock 228064410 524286 21504 24157844 r435 ok21504 (by decide) e434 m435.down
set_option maxRecDepth 250000 in
private theorem e435 : F 228588696 = 24210504 := atStop (off := 524286) b435 (by decide) (by decide)

private def r436 : List (ℕ × ℕ) := [(120890,24222530),(524286,24262978)]
set_option maxRecDepth 250000 in
private noncomputable def m436 : PLift (verify (segTab 228588696 524286 p21504) 524286 0 24210504 r436 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b436 : Good 228588696 r436 := certifyBlock 228588696 524286 21504 24210504 r436 ok21504 (by decide) e435 m436.down
set_option maxRecDepth 250000 in
private theorem e436 : F 229112982 = 24262978 := atStop (off := 524286) b436 (by decide) (by decide)

private def r437 : List (ℕ × ℕ) := [(524286,24315531)]
set_option maxRecDepth 250000 in
private noncomputable def m437 : PLift (verify (segTab 229112982 524286 p21504) 524286 0 24262978 r437 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b437 : Good 229112982 r437 := certifyBlock 229112982 524286 21504 24262978 r437 ok21504 (by decide) e436 m437.down
set_option maxRecDepth 250000 in
private theorem e437 : F 229637268 = 24315531 := atStop (off := 524286) b437 (by decide) (by decide)

private def r438 : List (ℕ × ℕ) := [(524286,24368031)]
set_option maxRecDepth 250000 in
private noncomputable def m438 : PLift (verify (segTab 229637268 524286 p21504) 524286 0 24315531 r438 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b438 : Good 229637268 r438 := certifyBlock 229637268 524286 21504 24315531 r438 ok21504 (by decide) e437 m438.down
set_option maxRecDepth 250000 in
private theorem e438 : F 230161554 = 24368031 := atStop (off := 524286) b438 (by decide) (by decide)

private def r439 : List (ℕ × ℕ) := [(524286,24420585)]
set_option maxRecDepth 250000 in
private noncomputable def m439 : PLift (verify (segTab 230161554 524286 p21504) 524286 0 24368031 r439 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b439 : Good 230161554 r439 := certifyBlock 230161554 524286 21504 24368031 r439 ok21504 (by decide) e438 m439.down
set_option maxRecDepth 250000 in
private theorem e439 : F 230685840 = 24420585 := atStop (off := 524286) b439 (by decide) (by decide)

private def r440 : List (ℕ × ℕ) := [(524286,24473081)]
set_option maxRecDepth 250000 in
private noncomputable def m440 : PLift (verify (segTab 230685840 524286 p21504) 524286 0 24420585 r440 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b440 : Good 230685840 r440 := certifyBlock 230685840 524286 21504 24420585 r440 ok21504 (by decide) e439 m440.down
set_option maxRecDepth 250000 in
private theorem e440 : F 231210126 = 24473081 := atStop (off := 524286) b440 (by decide) (by decide)

private def r441 : List (ℕ × ℕ) := [(524286,24525792)]
set_option maxRecDepth 250000 in
private noncomputable def m441 : PLift (verify (segTab 231210126 524286 p22016) 524286 0 24473081 r441 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b441 : Good 231210126 r441 := certifyBlock 231210126 524286 22016 24473081 r441 ok22016 (by decide) e440 m441.down
set_option maxRecDepth 250000 in
private theorem e441 : F 231734412 = 24525792 := atStop (off := 524286) b441 (by decide) (by decide)

private def r442 : List (ℕ × ℕ) := [(524286,24578379)]
set_option maxRecDepth 250000 in
private noncomputable def m442 : PLift (verify (segTab 231734412 524286 p22016) 524286 0 24525792 r442 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b442 : Good 231734412 r442 := certifyBlock 231734412 524286 22016 24525792 r442 ok22016 (by decide) e441 m442.down
set_option maxRecDepth 250000 in
private theorem e442 : F 232258698 = 24578379 := atStop (off := 524286) b442 (by decide) (by decide)

private def r443 : List (ℕ × ℕ) := [(7308,24579085),(524286,24630835)]
set_option maxRecDepth 250000 in
private noncomputable def m443 : PLift (verify (segTab 232258698 524286 p22016) 524286 0 24578379 r443 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b443 : Good 232258698 r443 := certifyBlock 232258698 524286 22016 24578379 r443 ok22016 (by decide) e442 m443.down
set_option maxRecDepth 250000 in
private theorem e443 : F 232782984 = 24630835 := atStop (off := 524286) b443 (by decide) (by decide)

private def r444 : List (ℕ × ℕ) := [(524286,24683507)]
set_option maxRecDepth 250000 in
private noncomputable def m444 : PLift (verify (segTab 232782984 524286 p22016) 524286 0 24630835 r444 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b444 : Good 232782984 r444 := certifyBlock 232782984 524286 22016 24630835 r444 ok22016 (by decide) e443 m444.down
set_option maxRecDepth 250000 in
private theorem e444 : F 233307270 = 24683507 := atStop (off := 524286) b444 (by decide) (by decide)

private def r445 : List (ℕ × ℕ) := [(524286,24736097)]
set_option maxRecDepth 250000 in
private noncomputable def m445 : PLift (verify (segTab 233307270 524286 p22016) 524286 0 24683507 r445 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b445 : Good 233307270 r445 := certifyBlock 233307270 524286 22016 24683507 r445 ok22016 (by decide) e444 m445.down
set_option maxRecDepth 250000 in
private theorem e445 : F 233831556 = 24736097 := atStop (off := 524286) b445 (by decide) (by decide)

private def r446 : List (ℕ × ℕ) := [(524286,24788656)]
set_option maxRecDepth 250000 in
private noncomputable def m446 : PLift (verify (segTab 233831556 524286 p22016) 524286 0 24736097 r446 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b446 : Good 233831556 r446 := certifyBlock 233831556 524286 22016 24736097 r446 ok22016 (by decide) e445 m446.down
set_option maxRecDepth 250000 in
private theorem e446 : F 234355842 = 24788656 := atStop (off := 524286) b446 (by decide) (by decide)

private def r447 : List (ℕ × ℕ) := [(524286,24841029)]
set_option maxRecDepth 250000 in
private noncomputable def m447 : PLift (verify (segTab 234355842 524286 p22016) 524286 0 24788656 r447 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b447 : Good 234355842 r447 := certifyBlock 234355842 524286 22016 24788656 r447 ok22016 (by decide) e446 m447.down
set_option maxRecDepth 250000 in
private theorem e447 : F 234880128 = 24841029 := atStop (off := 524286) b447 (by decide) (by decide)

private def r448 : List (ℕ × ℕ) := [(524286,24893597)]
set_option maxRecDepth 250000 in
private noncomputable def m448 : PLift (verify (segTab 234880128 524286 p22016) 524286 0 24841029 r448 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b448 : Good 234880128 r448 := certifyBlock 234880128 524286 22016 24841029 r448 ok22016 (by decide) e447 m448.down
set_option maxRecDepth 250000 in
private theorem e448 : F 235404414 = 24893597 := atStop (off := 524286) b448 (by decide) (by decide)

private def r449 : List (ℕ × ℕ) := [(248865,24918558),(524286,24946114)]
set_option maxRecDepth 250000 in
private noncomputable def m449 : PLift (verify (segTab 235404414 524286 p22016) 524286 0 24893597 r449 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b449 : Good 235404414 r449 := certifyBlock 235404414 524286 22016 24893597 r449 ok22016 (by decide) e448 m449.down
set_option maxRecDepth 250000 in
private theorem e449 : F 235928700 = 24946114 := atStop (off := 524286) b449 (by decide) (by decide)

private def r450 : List (ℕ × ℕ) := [(524286,24998512)]
set_option maxRecDepth 250000 in
private noncomputable def m450 : PLift (verify (segTab 235928700 524286 p22016) 524286 0 24946114 r450 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b450 : Good 235928700 r450 := certifyBlock 235928700 524286 22016 24946114 r450 ok22016 (by decide) e449 m450.down
set_option maxRecDepth 250000 in
private theorem e450 : F 236452986 = 24998512 := atStop (off := 524286) b450 (by decide) (by decide)

private def r451 : List (ℕ × ℕ) := [(524286,25050883)]
set_option maxRecDepth 250000 in
private noncomputable def m451 : PLift (verify (segTab 236452986 524286 p22016) 524286 0 24998512 r451 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b451 : Good 236452986 r451 := certifyBlock 236452986 524286 22016 24998512 r451 ok22016 (by decide) e450 m451.down
set_option maxRecDepth 250000 in
private theorem e451 : F 236977272 = 25050883 := atStop (off := 524286) b451 (by decide) (by decide)

private def r452 : List (ℕ × ℕ) := [(524286,25103296)]
set_option maxRecDepth 250000 in
private noncomputable def m452 : PLift (verify (segTab 236977272 524286 p22016) 524286 0 25050883 r452 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b452 : Good 236977272 r452 := certifyBlock 236977272 524286 22016 25050883 r452 ok22016 (by decide) e451 m452.down
set_option maxRecDepth 250000 in
private theorem e452 : F 237501558 = 25103296 := atStop (off := 524286) b452 (by decide) (by decide)

private def r453 : List (ℕ × ℕ) := [(524286,25155759)]
set_option maxRecDepth 250000 in
private noncomputable def m453 : PLift (verify (segTab 237501558 524286 p22016) 524286 0 25103296 r453 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b453 : Good 237501558 r453 := certifyBlock 237501558 524286 22016 25103296 r453 ok22016 (by decide) e452 m453.down
set_option maxRecDepth 250000 in
private theorem e453 : F 238025844 = 25155759 := atStop (off := 524286) b453 (by decide) (by decide)

private def r454 : List (ℕ × ℕ) := [(524286,25208282)]
set_option maxRecDepth 250000 in
private noncomputable def m454 : PLift (verify (segTab 238025844 524286 p22016) 524286 0 25155759 r454 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b454 : Good 238025844 r454 := certifyBlock 238025844 524286 22016 25155759 r454 ok22016 (by decide) e453 m454.down
set_option maxRecDepth 250000 in
private theorem e454 : F 238550130 = 25208282 := atStop (off := 524286) b454 (by decide) (by decide)

private def r455 : List (ℕ × ℕ) := [(328142,25241231),(524286,25260942)]
set_option maxRecDepth 250000 in
private noncomputable def m455 : PLift (verify (segTab 238550130 524286 p22016) 524286 0 25208282 r455 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b455 : Good 238550130 r455 := certifyBlock 238550130 524286 22016 25208282 r455 ok22016 (by decide) e454 m455.down
set_option maxRecDepth 250000 in
private theorem e455 : F 239074416 = 25260942 := atStop (off := 524286) b455 (by decide) (by decide)

private def r456 : List (ℕ × ℕ) := [(524286,25313454)]
set_option maxRecDepth 250000 in
private noncomputable def m456 : PLift (verify (segTab 239074416 524286 p22016) 524286 0 25260942 r456 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b456 : Good 239074416 r456 := certifyBlock 239074416 524286 22016 25260942 r456 ok22016 (by decide) e455 m456.down
set_option maxRecDepth 250000 in
private theorem e456 : F 239598702 = 25313454 := atStop (off := 524286) b456 (by decide) (by decide)

private def r457 : List (ℕ × ℕ) := [(524286,25366097)]
set_option maxRecDepth 250000 in
private noncomputable def m457 : PLift (verify (segTab 239598702 524286 p22016) 524286 0 25313454 r457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b457 : Good 239598702 r457 := certifyBlock 239598702 524286 22016 25313454 r457 ok22016 (by decide) e456 m457.down
set_option maxRecDepth 250000 in
private theorem e457 : F 240122988 = 25366097 := atStop (off := 524286) b457 (by decide) (by decide)

private def r458 : List (ℕ × ℕ) := [(524286,25418472)]
set_option maxRecDepth 250000 in
private noncomputable def m458 : PLift (verify (segTab 240122988 524286 p22016) 524286 0 25366097 r458 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b458 : Good 240122988 r458 := certifyBlock 240122988 524286 22016 25366097 r458 ok22016 (by decide) e457 m458.down
set_option maxRecDepth 250000 in
private theorem e458 : F 240647274 = 25418472 := atStop (off := 524286) b458 (by decide) (by decide)

private def r459 : List (ℕ × ℕ) := [(524286,25470849)]
set_option maxRecDepth 250000 in
private noncomputable def m459 : PLift (verify (segTab 240647274 524286 p22016) 524286 0 25418472 r459 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b459 : Good 240647274 r459 := certifyBlock 240647274 524286 22016 25418472 r459 ok22016 (by decide) e458 m459.down
set_option maxRecDepth 250000 in
private theorem e459 : F 241171560 = 25470849 := atStop (off := 524286) b459 (by decide) (by decide)

private def r460 : List (ℕ × ℕ) := [(524286,25523299)]
set_option maxRecDepth 250000 in
private noncomputable def m460 : PLift (verify (segTab 241171560 524286 p22016) 524286 0 25470849 r460 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b460 : Good 241171560 r460 := certifyBlock 241171560 524286 22016 25470849 r460 ok22016 (by decide) e459 m460.down
set_option maxRecDepth 250000 in
private theorem e460 : F 241695846 = 25523299 := atStop (off := 524286) b460 (by decide) (by decide)

private def r461 : List (ℕ × ℕ) := [(247820,25548053),(524286,25575789)]
set_option maxRecDepth 250000 in
private noncomputable def m461 : PLift (verify (segTab 241695846 524286 p22016) 524286 0 25523299 r461 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b461 : Good 241695846 r461 := certifyBlock 241695846 524286 22016 25523299 r461 ok22016 (by decide) e460 m461.down
set_option maxRecDepth 250000 in
private theorem e461 : F 242220132 = 25575789 := atStop (off := 524286) b461 (by decide) (by decide)

private def r462 : List (ℕ × ℕ) := [(524286,25628168)]
set_option maxRecDepth 250000 in
private noncomputable def m462 : PLift (verify (segTab 242220132 524286 p22528) 524286 0 25575789 r462 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b462 : Good 242220132 r462 := certifyBlock 242220132 524286 22528 25575789 r462 ok22528 (by decide) e461 m462.down
set_option maxRecDepth 250000 in
private theorem e462 : F 242744418 = 25628168 := atStop (off := 524286) b462 (by decide) (by decide)

private def r463 : List (ℕ × ℕ) := [(524286,25680622)]
set_option maxRecDepth 250000 in
private noncomputable def m463 : PLift (verify (segTab 242744418 524286 p22528) 524286 0 25628168 r463 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b463 : Good 242744418 r463 := certifyBlock 242744418 524286 22528 25628168 r463 ok22528 (by decide) e462 m463.down
set_option maxRecDepth 250000 in
private theorem e463 : F 243268704 = 25680622 := atStop (off := 524286) b463 (by decide) (by decide)

private def r464 : List (ℕ × ℕ) := [(524286,25732967)]
set_option maxRecDepth 250000 in
private noncomputable def m464 : PLift (verify (segTab 243268704 524286 p22528) 524286 0 25680622 r464 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b464 : Good 243268704 r464 := certifyBlock 243268704 524286 22528 25680622 r464 ok22528 (by decide) e463 m464.down
set_option maxRecDepth 250000 in
private theorem e464 : F 243792990 = 25732967 := atStop (off := 524286) b464 (by decide) (by decide)

private def r465 : List (ℕ × ℕ) := [(524286,25785334)]
set_option maxRecDepth 250000 in
private noncomputable def m465 : PLift (verify (segTab 243792990 524286 p22528) 524286 0 25732967 r465 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b465 : Good 243792990 r465 := certifyBlock 243792990 524286 22528 25732967 r465 ok22528 (by decide) e464 m465.down
set_option maxRecDepth 250000 in
private theorem e465 : F 244317276 = 25785334 := atStop (off := 524286) b465 (by decide) (by decide)

private def r466 : List (ℕ × ℕ) := [(524286,25837723)]
set_option maxRecDepth 250000 in
private noncomputable def m466 : PLift (verify (segTab 244317276 524286 p22528) 524286 0 25785334 r466 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b466 : Good 244317276 r466 := certifyBlock 244317276 524286 22528 25785334 r466 ok22528 (by decide) e465 m466.down
set_option maxRecDepth 250000 in
private theorem e466 : F 244841562 = 25837723 := atStop (off := 524286) b466 (by decide) (by decide)

private def r467 : List (ℕ × ℕ) := [(16913,25839438),(524286,25890203)]
set_option maxRecDepth 250000 in
private noncomputable def m467 : PLift (verify (segTab 244841562 524286 p22528) 524286 0 25837723 r467 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b467 : Good 244841562 r467 := certifyBlock 244841562 524286 22528 25837723 r467 ok22528 (by decide) e466 m467.down
set_option maxRecDepth 250000 in
private theorem e467 : F 245365848 = 25890203 := atStop (off := 524286) b467 (by decide) (by decide)

private def r468 : List (ℕ × ℕ) := [(524286,25942593)]
set_option maxRecDepth 250000 in
private noncomputable def m468 : PLift (verify (segTab 245365848 524286 p22528) 524286 0 25890203 r468 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b468 : Good 245365848 r468 := certifyBlock 245365848 524286 22528 25890203 r468 ok22528 (by decide) e467 m468.down
set_option maxRecDepth 250000 in
private theorem e468 : F 245890134 = 25942593 := atStop (off := 524286) b468 (by decide) (by decide)

private def r469 : List (ℕ × ℕ) := [(524286,25994966)]
set_option maxRecDepth 250000 in
private noncomputable def m469 : PLift (verify (segTab 245890134 524286 p22528) 524286 0 25942593 r469 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b469 : Good 245890134 r469 := certifyBlock 245890134 524286 22528 25942593 r469 ok22528 (by decide) e468 m469.down
set_option maxRecDepth 250000 in
private theorem e469 : F 246414420 = 25994966 := atStop (off := 524286) b469 (by decide) (by decide)

private def r470 : List (ℕ × ℕ) := [(524286,26047351)]
set_option maxRecDepth 250000 in
private noncomputable def m470 : PLift (verify (segTab 246414420 524286 p22528) 524286 0 25994966 r470 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b470 : Good 246414420 r470 := certifyBlock 246414420 524286 22528 25994966 r470 ok22528 (by decide) e469 m470.down
set_option maxRecDepth 250000 in
private theorem e470 : F 246938706 = 26047351 := atStop (off := 524286) b470 (by decide) (by decide)

private def r471 : List (ℕ × ℕ) := [(524286,26099715)]
set_option maxRecDepth 250000 in
private noncomputable def m471 : PLift (verify (segTab 246938706 524286 p22528) 524286 0 26047351 r471 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b471 : Good 246938706 r471 := certifyBlock 246938706 524286 22528 26047351 r471 ok22528 (by decide) e470 m471.down
set_option maxRecDepth 250000 in
private theorem e471 : F 247462992 = 26099715 := atStop (off := 524286) b471 (by decide) (by decide)

private def r472 : List (ℕ × ℕ) := [(163640,26116132),(524286,26152263)]
set_option maxRecDepth 250000 in
private noncomputable def m472 : PLift (verify (segTab 247462992 524286 p22528) 524286 0 26099715 r472 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b472 : Good 247462992 r472 := certifyBlock 247462992 524286 22528 26099715 r472 ok22528 (by decide) e471 m472.down
set_option maxRecDepth 250000 in
private theorem e472 : F 247987278 = 26152263 := atStop (off := 524286) b472 (by decide) (by decide)

private def r473 : List (ℕ × ℕ) := [(524286,26204602)]
set_option maxRecDepth 250000 in
private noncomputable def m473 : PLift (verify (segTab 247987278 524286 p22528) 524286 0 26152263 r473 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b473 : Good 247987278 r473 := certifyBlock 247987278 524286 22528 26152263 r473 ok22528 (by decide) e472 m473.down
set_option maxRecDepth 250000 in
private theorem e473 : F 248511564 = 26204602 := atStop (off := 524286) b473 (by decide) (by decide)

private def r474 : List (ℕ × ℕ) := [(524286,26256941)]
set_option maxRecDepth 250000 in
private noncomputable def m474 : PLift (verify (segTab 248511564 524286 p22528) 524286 0 26204602 r474 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b474 : Good 248511564 r474 := certifyBlock 248511564 524286 22528 26204602 r474 ok22528 (by decide) e473 m474.down
set_option maxRecDepth 250000 in
private theorem e474 : F 249035850 = 26256941 := atStop (off := 524286) b474 (by decide) (by decide)

private def r475 : List (ℕ × ℕ) := [(524286,26309266)]
set_option maxRecDepth 250000 in
private noncomputable def m475 : PLift (verify (segTab 249035850 524286 p22528) 524286 0 26256941 r475 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b475 : Good 249035850 r475 := certifyBlock 249035850 524286 22528 26256941 r475 ok22528 (by decide) e474 m475.down
set_option maxRecDepth 250000 in
private theorem e475 : F 249560136 = 26309266 := atStop (off := 524286) b475 (by decide) (by decide)

private def r476 : List (ℕ × ℕ) := [(524286,26361513)]
set_option maxRecDepth 250000 in
private noncomputable def m476 : PLift (verify (segTab 249560136 524286 p22528) 524286 0 26309266 r476 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b476 : Good 249560136 r476 := certifyBlock 249560136 524286 22528 26309266 r476 ok22528 (by decide) e475 m476.down
set_option maxRecDepth 250000 in
private theorem e476 : F 250084422 = 26361513 := atStop (off := 524286) b476 (by decide) (by decide)

private def r477 : List (ℕ × ℕ) := [(170803,26378667),(524286,26413873)]
set_option maxRecDepth 250000 in
private noncomputable def m477 : PLift (verify (segTab 250084422 524286 p22528) 524286 0 26361513 r477 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b477 : Good 250084422 r477 := certifyBlock 250084422 524286 22528 26361513 r477 ok22528 (by decide) e476 m477.down
set_option maxRecDepth 250000 in
private theorem e477 : F 250608708 = 26413873 := atStop (off := 524286) b477 (by decide) (by decide)

private def r478 : List (ℕ × ℕ) := [(524286,26466022)]
set_option maxRecDepth 250000 in
private noncomputable def m478 : PLift (verify (segTab 250608708 524286 p22528) 524286 0 26413873 r478 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b478 : Good 250608708 r478 := certifyBlock 250608708 524286 22528 26413873 r478 ok22528 (by decide) e477 m478.down
set_option maxRecDepth 250000 in
private theorem e478 : F 251132994 = 26466022 := atStop (off := 524286) b478 (by decide) (by decide)

private def r479 : List (ℕ × ℕ) := [(524286,26518219)]
set_option maxRecDepth 250000 in
private noncomputable def m479 : PLift (verify (segTab 251132994 524286 p22528) 524286 0 26466022 r479 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b479 : Good 251132994 r479 := certifyBlock 251132994 524286 22528 26466022 r479 ok22528 (by decide) e478 m479.down
set_option maxRecDepth 250000 in
private theorem e479 : F 251657280 = 26518219 := atStop (off := 524286) b479 (by decide) (by decide)

private def r480 : List (ℕ × ℕ) := [(524286,26570586)]
set_option maxRecDepth 250000 in
private noncomputable def m480 : PLift (verify (segTab 251657280 524286 p22528) 524286 0 26518219 r480 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b480 : Good 251657280 r480 := certifyBlock 251657280 524286 22528 26518219 r480 ok22528 (by decide) e479 m480.down
set_option maxRecDepth 250000 in
private theorem e480 : F 252181566 = 26570586 := atStop (off := 524286) b480 (by decide) (by decide)

private def r481 : List (ℕ × ℕ) := [(524286,26622712)]
set_option maxRecDepth 250000 in
private noncomputable def m481 : PLift (verify (segTab 252181566 524286 p22528) 524286 0 26570586 r481 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b481 : Good 252181566 r481 := certifyBlock 252181566 524286 22528 26570586 r481 ok22528 (by decide) e480 m481.down
set_option maxRecDepth 250000 in
private theorem e481 : F 252705852 = 26622712 := atStop (off := 524286) b481 (by decide) (by decide)

private def r482 : List (ℕ × ℕ) := [(43456,26627105),(524286,26675096)]
set_option maxRecDepth 250000 in
private noncomputable def m482 : PLift (verify (segTab 252705852 524286 p22528) 524286 0 26622712 r482 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b482 : Good 252705852 r482 := certifyBlock 252705852 524286 22528 26622712 r482 ok22528 (by decide) e481 m482.down
set_option maxRecDepth 250000 in
private theorem e482 : F 253230138 = 26675096 := atStop (off := 524286) b482 (by decide) (by decide)

private def r483 : List (ℕ × ℕ) := [(524286,26727315)]
set_option maxRecDepth 250000 in
private noncomputable def m483 : PLift (verify (segTab 253230138 524286 p22528) 524286 0 26675096 r483 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b483 : Good 253230138 r483 := certifyBlock 253230138 524286 22528 26675096 r483 ok22528 (by decide) e482 m483.down
set_option maxRecDepth 250000 in
private theorem e483 : F 253754424 = 26727315 := atStop (off := 524286) b483 (by decide) (by decide)

private def r484 : List (ℕ × ℕ) := [(524286,26779660)]
set_option maxRecDepth 250000 in
private noncomputable def m484 : PLift (verify (segTab 253754424 524286 p23040) 524286 0 26727315 r484 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b484 : Good 253754424 r484 := certifyBlock 253754424 524286 23040 26727315 r484 ok23040 (by decide) e483 m484.down
set_option maxRecDepth 250000 in
private theorem e484 : F 254278710 = 26779660 := atStop (off := 524286) b484 (by decide) (by decide)

private def r485 : List (ℕ × ℕ) := [(524286,26832077)]
set_option maxRecDepth 250000 in
private noncomputable def m485 : PLift (verify (segTab 254278710 524286 p23040) 524286 0 26779660 r485 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b485 : Good 254278710 r485 := certifyBlock 254278710 524286 23040 26779660 r485 ok23040 (by decide) e484 m485.down
set_option maxRecDepth 250000 in
private theorem e485 : F 254802996 = 26832077 := atStop (off := 524286) b485 (by decide) (by decide)

private def r486 : List (ℕ × ℕ) := [(306473,26862445),(524286,26884158)]
set_option maxRecDepth 250000 in
private noncomputable def m486 : PLift (verify (segTab 254802996 524286 p23040) 524286 0 26832077 r486 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b486 : Good 254802996 r486 := certifyBlock 254802996 524286 23040 26832077 r486 ok23040 (by decide) e485 m486.down
set_option maxRecDepth 250000 in
private theorem e486 : F 255327282 = 26884158 := atStop (off := 524286) b486 (by decide) (by decide)

private def r487 : List (ℕ × ℕ) := [(524286,26936190)]
set_option maxRecDepth 250000 in
private noncomputable def m487 : PLift (verify (segTab 255327282 524286 p23040) 524286 0 26884158 r487 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b487 : Good 255327282 r487 := certifyBlock 255327282 524286 23040 26884158 r487 ok23040 (by decide) e486 m487.down
set_option maxRecDepth 250000 in
private theorem e487 : F 255851568 = 26936190 := atStop (off := 524286) b487 (by decide) (by decide)

private def r488 : List (ℕ × ℕ) := [(524286,26988612)]
set_option maxRecDepth 250000 in
private noncomputable def m488 : PLift (verify (segTab 255851568 524286 p23040) 524286 0 26936190 r488 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b488 : Good 255851568 r488 := certifyBlock 255851568 524286 23040 26936190 r488 ok23040 (by decide) e487 m488.down
set_option maxRecDepth 250000 in
private theorem e488 : F 256375854 = 26988612 := atStop (off := 524286) b488 (by decide) (by decide)

private def r489 : List (ℕ × ℕ) := [(524286,27040828)]
set_option maxRecDepth 250000 in
private noncomputable def m489 : PLift (verify (segTab 256375854 524286 p23040) 524286 0 26988612 r489 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b489 : Good 256375854 r489 := certifyBlock 256375854 524286 23040 26988612 r489 ok23040 (by decide) e488 m489.down
set_option maxRecDepth 250000 in
private theorem e489 : F 256900140 = 27040828 := atStop (off := 524286) b489 (by decide) (by decide)

private def r490 : List (ℕ × ℕ) := [(445059,27085051),(524286,27092951)]
set_option maxRecDepth 250000 in
private noncomputable def m490 : PLift (verify (segTab 256900140 524286 p23040) 524286 0 27040828 r490 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b490 : Good 256900140 r490 := certifyBlock 256900140 524286 23040 27040828 r490 ok23040 (by decide) e489 m490.down
set_option maxRecDepth 250000 in
private theorem e490 : F 257424426 = 27092951 := atStop (off := 524286) b490 (by decide) (by decide)

private def r491 : List (ℕ × ℕ) := [(524286,27145156)]
set_option maxRecDepth 250000 in
private noncomputable def m491 : PLift (verify (segTab 257424426 524286 p23040) 524286 0 27092951 r491 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b491 : Good 257424426 r491 := certifyBlock 257424426 524286 23040 27092951 r491 ok23040 (by decide) e490 m491.down
set_option maxRecDepth 250000 in
private theorem e491 : F 257948712 = 27145156 := atStop (off := 524286) b491 (by decide) (by decide)

private def r492 : List (ℕ × ℕ) := [(524286,27197621)]
set_option maxRecDepth 250000 in
private noncomputable def m492 : PLift (verify (segTab 257948712 524286 p23040) 524286 0 27145156 r492 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b492 : Good 257948712 r492 := certifyBlock 257948712 524286 23040 27145156 r492 ok23040 (by decide) e491 m492.down
set_option maxRecDepth 250000 in
private theorem e492 : F 258472998 = 27197621 := atStop (off := 524286) b492 (by decide) (by decide)

private def r493 : List (ℕ × ℕ) := [(524286,27250000)]
set_option maxRecDepth 250000 in
private noncomputable def m493 : PLift (verify (segTab 258472998 524286 p23040) 524286 0 27197621 r493 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b493 : Good 258472998 r493 := certifyBlock 258472998 524286 23040 27197621 r493 ok23040 (by decide) e492 m493.down
set_option maxRecDepth 250000 in
private theorem e493 : F 258997284 = 27250000 := atStop (off := 524286) b493 (by decide) (by decide)

private def r494 : List (ℕ × ℕ) := [(462672,27296079),(524286,27302248)]
set_option maxRecDepth 250000 in
private noncomputable def m494 : PLift (verify (segTab 258997284 524286 p23040) 524286 0 27250000 r494 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b494 : Good 258997284 r494 := certifyBlock 258997284 524286 23040 27250000 r494 ok23040 (by decide) e493 m494.down
set_option maxRecDepth 250000 in
private theorem e494 : F 259521570 = 27302248 := atStop (off := 524286) b494 (by decide) (by decide)

private def r495 : List (ℕ × ℕ) := [(524286,27354564)]
set_option maxRecDepth 250000 in
private noncomputable def m495 : PLift (verify (segTab 259521570 524286 p23040) 524286 0 27302248 r495 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b495 : Good 259521570 r495 := certifyBlock 259521570 524286 23040 27302248 r495 ok23040 (by decide) e494 m495.down
set_option maxRecDepth 250000 in
private theorem e495 : F 260045856 = 27354564 := atStop (off := 524286) b495 (by decide) (by decide)

private def r496 : List (ℕ × ℕ) := [(524286,27406617)]
set_option maxRecDepth 250000 in
private noncomputable def m496 : PLift (verify (segTab 260045856 524286 p23040) 524286 0 27354564 r496 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b496 : Good 260045856 r496 := certifyBlock 260045856 524286 23040 27354564 r496 ok23040 (by decide) e495 m496.down
set_option maxRecDepth 250000 in
private theorem e496 : F 260570142 = 27406617 := atStop (off := 524286) b496 (by decide) (by decide)

private def r497 : List (ℕ × ℕ) := [(524286,27458822)]
set_option maxRecDepth 250000 in
private noncomputable def m497 : PLift (verify (segTab 260570142 524286 p23040) 524286 0 27406617 r497 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b497 : Good 260570142 r497 := certifyBlock 260570142 524286 23040 27406617 r497 ok23040 (by decide) e496 m497.down
set_option maxRecDepth 250000 in
private theorem e497 : F 261094428 = 27458822 := atStop (off := 524286) b497 (by decide) (by decide)

private def r498 : List (ℕ × ℕ) := [(370294,27495772),(524286,27511187)]
set_option maxRecDepth 250000 in
private noncomputable def m498 : PLift (verify (segTab 261094428 524286 p23040) 524286 0 27458822 r498 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b498 : Good 261094428 r498 := certifyBlock 261094428 524286 23040 27458822 r498 ok23040 (by decide) e497 m498.down
set_option maxRecDepth 250000 in
private theorem e498 : F 261618714 = 27511187 := atStop (off := 524286) b498 (by decide) (by decide)

private def r499 : List (ℕ × ℕ) := [(524286,27563360)]
set_option maxRecDepth 250000 in
private noncomputable def m499 : PLift (verify (segTab 261618714 524286 p23040) 524286 0 27511187 r499 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b499 : Good 261618714 r499 := certifyBlock 261618714 524286 23040 27511187 r499 ok23040 (by decide) e498 m499.down
set_option maxRecDepth 250000 in
private theorem e499 : F 262143000 = 27563360 := atStop (off := 524286) b499 (by decide) (by decide)

private def r500 : List (ℕ × ℕ) := [(524286,27615626)]
set_option maxRecDepth 250000 in
private noncomputable def m500 : PLift (verify (segTab 262143000 524286 p23040) 524286 0 27563360 r500 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b500 : Good 262143000 r500 := certifyBlock 262143000 524286 23040 27563360 r500 ok23040 (by decide) e499 m500.down
set_option maxRecDepth 250000 in
private theorem e500 : F 262667286 = 27615626 := atStop (off := 524286) b500 (by decide) (by decide)

private def r501 : List (ℕ × ℕ) := [(524286,27667739)]
set_option maxRecDepth 250000 in
private noncomputable def m501 : PLift (verify (segTab 262667286 524286 p23040) 524286 0 27615626 r501 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b501 : Good 262667286 r501 := certifyBlock 262667286 524286 23040 27615626 r501 ok23040 (by decide) e500 m501.down
set_option maxRecDepth 250000 in
private theorem e501 : F 263191572 = 27667739 := atStop (off := 524286) b501 (by decide) (by decide)

private def r502 : List (ℕ × ℕ) := [(170233,27684764),(524286,27720044)]
set_option maxRecDepth 250000 in
private noncomputable def m502 : PLift (verify (segTab 263191572 524286 p23040) 524286 0 27667739 r502 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b502 : Good 263191572 r502 := certifyBlock 263191572 524286 23040 27667739 r502 ok23040 (by decide) e501 m502.down
set_option maxRecDepth 250000 in
private theorem e502 : F 263715858 = 27720044 := atStop (off := 524286) b502 (by decide) (by decide)

private def r503 : List (ℕ × ℕ) := [(524286,27772359)]
set_option maxRecDepth 250000 in
private noncomputable def m503 : PLift (verify (segTab 263715858 524286 p23040) 524286 0 27720044 r503 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b503 : Good 263715858 r503 := certifyBlock 263715858 524286 23040 27720044 r503 ok23040 (by decide) e502 m503.down
set_option maxRecDepth 250000 in
private theorem e503 : F 264240144 = 27772359 := atStop (off := 524286) b503 (by decide) (by decide)

private def r504 : List (ℕ × ℕ) := [(524286,27824498)]
set_option maxRecDepth 250000 in
private noncomputable def m504 : PLift (verify (segTab 264240144 524286 p23040) 524286 0 27772359 r504 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b504 : Good 264240144 r504 := certifyBlock 264240144 524286 23040 27772359 r504 ok23040 (by decide) e503 m504.down
set_option maxRecDepth 250000 in
private theorem e504 : F 264764430 = 27824498 := atStop (off := 524286) b504 (by decide) (by decide)

private def r505 : List (ℕ × ℕ) := [(392799,27863723),(524286,27876806)]
set_option maxRecDepth 250000 in
private noncomputable def m505 : PLift (verify (segTab 264764430 524286 p23040) 524286 0 27824498 r505 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b505 : Good 264764430 r505 := certifyBlock 264764430 524286 23040 27824498 r505 ok23040 (by decide) e504 m505.down
set_option maxRecDepth 250000 in
private theorem e505 : F 265288716 = 27876806 := atStop (off := 524286) b505 (by decide) (by decide)

private def r506 : List (ℕ × ℕ) := [(524286,27928876)]
set_option maxRecDepth 250000 in
private noncomputable def m506 : PLift (verify (segTab 265288716 524286 p23552) 524286 0 27876806 r506 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b506 : Good 265288716 r506 := certifyBlock 265288716 524286 23552 27876806 r506 ok23552 (by decide) e505 m506.down
set_option maxRecDepth 250000 in
private theorem e506 : F 265813002 = 27928876 := atStop (off := 524286) b506 (by decide) (by decide)

private def r507 : List (ℕ × ℕ) := [(524286,27981043)]
set_option maxRecDepth 250000 in
private noncomputable def m507 : PLift (verify (segTab 265813002 524286 p23552) 524286 0 27928876 r507 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b507 : Good 265813002 r507 := certifyBlock 265813002 524286 23552 27928876 r507 ok23552 (by decide) e506 m507.down
set_option maxRecDepth 250000 in
private theorem e507 : F 266337288 = 27981043 := atStop (off := 524286) b507 (by decide) (by decide)

private def r508 : List (ℕ × ℕ) := [(520052,28032802),(524286,28033198)]
set_option maxRecDepth 250000 in
private noncomputable def m508 : PLift (verify (segTab 266337288 524286 p23552) 524286 0 27981043 r508 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b508 : Good 266337288 r508 := certifyBlock 266337288 524286 23552 27981043 r508 ok23552 (by decide) e507 m508.down
set_option maxRecDepth 250000 in
private theorem e508 : F 266861574 = 28033198 := atStop (off := 524286) b508 (by decide) (by decide)

private def r509 : List (ℕ × ℕ) := [(524286,28085393)]
set_option maxRecDepth 250000 in
private noncomputable def m509 : PLift (verify (segTab 266861574 524286 p23552) 524286 0 28033198 r509 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b509 : Good 266861574 r509 := certifyBlock 266861574 524286 23552 28033198 r509 ok23552 (by decide) e508 m509.down
set_option maxRecDepth 250000 in
private theorem e509 : F 267385860 = 28085393 := atStop (off := 524286) b509 (by decide) (by decide)

private def r510 : List (ℕ × ℕ) := [(524286,28137686)]
set_option maxRecDepth 250000 in
private noncomputable def m510 : PLift (verify (segTab 267385860 524286 p23552) 524286 0 28085393 r510 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b510 : Good 267385860 r510 := certifyBlock 267385860 524286 23552 28085393 r510 ok23552 (by decide) e509 m510.down
set_option maxRecDepth 250000 in
private theorem e510 : F 267910146 = 28137686 := atStop (off := 524286) b510 (by decide) (by decide)

private def r511 : List (ℕ × ℕ) := [(524286,28189951)]
set_option maxRecDepth 250000 in
private noncomputable def m511 : PLift (verify (segTab 267910146 524286 p23552) 524286 0 28137686 r511 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b511 : Good 267910146 r511 := certifyBlock 267910146 524286 23552 28137686 r511 ok23552 (by decide) e510 m511.down
set_option maxRecDepth 250000 in
private theorem e511 : F 268434432 = 28189951 := atStop (off := 524286) b511 (by decide) (by decide)

private def r512 : List (ℕ × ℕ) := [(29158,28192873),(524286,28242150)]
set_option maxRecDepth 250000 in
private noncomputable def m512 : PLift (verify (segTab 268434432 524286 p23552) 524286 0 28189951 r512 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b512 : Good 268434432 r512 := certifyBlock 268434432 524286 23552 28189951 r512 ok23552 (by decide) e511 m512.down
set_option maxRecDepth 250000 in
private theorem e512 : F 268958718 = 28242150 := atStop (off := 524286) b512 (by decide) (by decide)

private def r513 : List (ℕ × ℕ) := [(524286,28294194)]
set_option maxRecDepth 250000 in
private noncomputable def m513 : PLift (verify (segTab 268958718 524286 p23552) 524286 0 28242150 r513 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b513 : Good 268958718 r513 := certifyBlock 268958718 524286 23552 28242150 r513 ok23552 (by decide) e512 m513.down
set_option maxRecDepth 250000 in
private theorem e513 : F 269483004 = 28294194 := atStop (off := 524286) b513 (by decide) (by decide)

private def r514 : List (ℕ × ℕ) := [(501261,28344140),(524286,28346385)]
set_option maxRecDepth 250000 in
private noncomputable def m514 : PLift (verify (segTab 269483004 524286 p23552) 524286 0 28294194 r514 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b514 : Good 269483004 r514 := certifyBlock 269483004 524286 23552 28294194 r514 ok23552 (by decide) e513 m514.down
set_option maxRecDepth 250000 in
private theorem e514 : F 270007290 = 28346385 := atStop (off := 524286) b514 (by decide) (by decide)

private def r515 : List (ℕ × ℕ) := [(524286,28398589)]
set_option maxRecDepth 250000 in
private noncomputable def m515 : PLift (verify (segTab 270007290 524286 p23552) 524286 0 28346385 r515 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b515 : Good 270007290 r515 := certifyBlock 270007290 524286 23552 28346385 r515 ok23552 (by decide) e514 m515.down
set_option maxRecDepth 250000 in
private theorem e515 : F 270531576 = 28398589 := atStop (off := 524286) b515 (by decide) (by decide)

private def r516 : List (ℕ × ℕ) := [(524286,28450592)]
set_option maxRecDepth 250000 in
private noncomputable def m516 : PLift (verify (segTab 270531576 524286 p23552) 524286 0 28398589 r516 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b516 : Good 270531576 r516 := certifyBlock 270531576 524286 23552 28398589 r516 ok23552 (by decide) e515 m516.down
set_option maxRecDepth 250000 in
private theorem e516 : F 271055862 = 28450592 := atStop (off := 524286) b516 (by decide) (by decide)

private def r517 : List (ℕ × ℕ) := [(365439,28486880),(524286,28502671)]
set_option maxRecDepth 250000 in
private noncomputable def m517 : PLift (verify (segTab 271055862 524286 p23552) 524286 0 28450592 r517 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b517 : Good 271055862 r517 := certifyBlock 271055862 524286 23552 28450592 r517 ok23552 (by decide) e516 m517.down
set_option maxRecDepth 250000 in
private theorem e517 : F 271580148 = 28502671 := atStop (off := 524286) b517 (by decide) (by decide)

private def r518 : List (ℕ × ℕ) := [(524286,28554706)]
set_option maxRecDepth 250000 in
private noncomputable def m518 : PLift (verify (segTab 271580148 524286 p23552) 524286 0 28502671 r518 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b518 : Good 271580148 r518 := certifyBlock 271580148 524286 23552 28502671 r518 ok23552 (by decide) e517 m518.down
set_option maxRecDepth 250000 in
private theorem e518 : F 272104434 = 28554706 := atStop (off := 524286) b518 (by decide) (by decide)

private def r519 : List (ℕ × ℕ) := [(524286,28606778)]
set_option maxRecDepth 250000 in
private noncomputable def m519 : PLift (verify (segTab 272104434 524286 p23552) 524286 0 28554706 r519 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b519 : Good 272104434 r519 := certifyBlock 272104434 524286 23552 28554706 r519 ok23552 (by decide) e518 m519.down
set_option maxRecDepth 250000 in
private theorem e519 : F 272628720 = 28606778 := atStop (off := 524286) b519 (by decide) (by decide)

private def r520 : List (ℕ × ℕ) := [(148611,28621503),(524286,28658896)]
set_option maxRecDepth 250000 in
private noncomputable def m520 : PLift (verify (segTab 272628720 524286 p23552) 524286 0 28606778 r520 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b520 : Good 272628720 r520 := certifyBlock 272628720 524286 23552 28606778 r520 ok23552 (by decide) e519 m520.down
set_option maxRecDepth 250000 in
private theorem e520 : F 273153006 = 28658896 := atStop (off := 524286) b520 (by decide) (by decide)

private def r521 : List (ℕ × ℕ) := [(524286,28711089)]
set_option maxRecDepth 250000 in
private noncomputable def m521 : PLift (verify (segTab 273153006 524286 p23552) 524286 0 28658896 r521 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b521 : Good 273153006 r521 := certifyBlock 273153006 524286 23552 28658896 r521 ok23552 (by decide) e520 m521.down
set_option maxRecDepth 250000 in
private theorem e521 : F 273677292 = 28711089 := atStop (off := 524286) b521 (by decide) (by decide)

private def r522 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244)]
set_option maxRecDepth 250000 in
private noncomputable def m522 : PLift (verify (segTab 273677292 524286 p23552) 524286 0 28711089 r522 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b522 : Good 273677292 r522 := certifyBlock 273677292 524286 23552 28711089 r522 ok23552 (by decide) e521 m522.down
set_option maxRecDepth 250000 in
private theorem e522 : F 274201578 = 28763244 := atStop (off := 524286) b522 (by decide) (by decide)

private def r523 : List (ℕ × ℕ) := [(524286,28815351)]
set_option maxRecDepth 250000 in
private noncomputable def m523 : PLift (verify (segTab 274201578 524286 p23552) 524286 0 28763244 r523 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b523 : Good 274201578 r523 := certifyBlock 274201578 524286 23552 28763244 r523 ok23552 (by decide) e522 m523.down
set_option maxRecDepth 250000 in
private theorem e523 : F 274725864 = 28815351 := atStop (off := 524286) b523 (by decide) (by decide)

private def r524 : List (ℕ × ℕ) := [(524286,28867608)]
set_option maxRecDepth 250000 in
private noncomputable def m524 : PLift (verify (segTab 274725864 524286 p23552) 524286 0 28815351 r524 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b524 : Good 274725864 r524 := certifyBlock 274725864 524286 23552 28815351 r524 ok23552 (by decide) e523 m524.down
set_option maxRecDepth 250000 in
private theorem e524 : F 275250150 = 28867608 := atStop (off := 524286) b524 (by decide) (by decide)

private def r525 : List (ℕ × ℕ) := [(15355,28869152),(524286,28919775)]
set_option maxRecDepth 250000 in
private noncomputable def m525 : PLift (verify (segTab 275250150 524286 p23552) 524286 0 28867608 r525 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b525 : Good 275250150 r525 := certifyBlock 275250150 524286 23552 28867608 r525 ok23552 (by decide) e524 m525.down
set_option maxRecDepth 250000 in
private theorem e525 : F 275774436 = 28919775 := atStop (off := 524286) b525 (by decide) (by decide)

private def r526 : List (ℕ × ℕ) := [(524286,28971961)]
set_option maxRecDepth 250000 in
private noncomputable def m526 : PLift (verify (segTab 275774436 524286 p23552) 524286 0 28919775 r526 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b526 : Good 275774436 r526 := certifyBlock 275774436 524286 23552 28919775 r526 ok23552 (by decide) e525 m526.down
set_option maxRecDepth 250000 in
private theorem e526 : F 276298722 = 28971961 := atStop (off := 524286) b526 (by decide) (by decide)

private def r527 : List (ℕ × ℕ) := [(110193,28982951),(524286,29024185)]
set_option maxRecDepth 250000 in
private noncomputable def m527 : PLift (verify (segTab 276298722 524286 p23552) 524286 0 28971961 r527 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b527 : Good 276298722 r527 := certifyBlock 276298722 524286 23552 28971961 r527 ok23552 (by decide) e526 m527.down
set_option maxRecDepth 250000 in
private theorem e527 : F 276823008 = 29024185 := atStop (off := 524286) b527 (by decide) (by decide)

private def r528 : List (ℕ × ℕ) := [(524286,29076087)]
set_option maxRecDepth 250000 in
private noncomputable def m528 : PLift (verify (segTab 276823008 524286 p23552) 524286 0 29024185 r528 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b528 : Good 276823008 r528 := certifyBlock 276823008 524286 23552 29024185 r528 ok23552 (by decide) e527 m528.down
set_option maxRecDepth 250000 in
private theorem e528 : F 277347294 = 29076087 := atStop (off := 524286) b528 (by decide) (by decide)

private def r529 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223)]
set_option maxRecDepth 250000 in
private noncomputable def m529 : PLift (verify (segTab 277347294 524286 p24064) 524286 0 29076087 r529 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b529 : Good 277347294 r529 := certifyBlock 277347294 524286 24064 29076087 r529 ok24064 (by decide) e528 m529.down
set_option maxRecDepth 250000 in
private theorem e529 : F 277871580 = 29128223 := atStop (off := 524286) b529 (by decide) (by decide)

private def r530 : List (ℕ × ℕ) := [(524286,29180250)]
set_option maxRecDepth 250000 in
private noncomputable def m530 : PLift (verify (segTab 277871580 524286 p24064) 524286 0 29128223 r530 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b530 : Good 277871580 r530 := certifyBlock 277871580 524286 24064 29128223 r530 ok24064 (by decide) e529 m530.down
set_option maxRecDepth 250000 in
private theorem e530 : F 278395866 = 29180250 := atStop (off := 524286) b530 (by decide) (by decide)

private def r531 : List (ℕ × ℕ) := [(113708,29191500),(524286,29232250)]
set_option maxRecDepth 250000 in
private noncomputable def m531 : PLift (verify (segTab 278395866 524286 p24064) 524286 0 29180250 r531 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b531 : Good 278395866 r531 := certifyBlock 278395866 524286 24064 29180250 r531 ok24064 (by decide) e530 m531.down
set_option maxRecDepth 250000 in
private theorem e531 : F 278920152 = 29232250 := atStop (off := 524286) b531 (by decide) (by decide)

private def r532 : List (ℕ × ℕ) := [(524286,29284427)]
set_option maxRecDepth 250000 in
private noncomputable def m532 : PLift (verify (segTab 278920152 524286 p24064) 524286 0 29232250 r532 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b532 : Good 278920152 r532 := certifyBlock 278920152 524286 24064 29232250 r532 ok24064 (by decide) e531 m532.down
set_option maxRecDepth 250000 in
private theorem e532 : F 279444438 = 29284427 := atStop (off := 524286) b532 (by decide) (by decide)

private def r533 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371)]
set_option maxRecDepth 250000 in
private noncomputable def m533 : PLift (verify (segTab 279444438 524286 p24064) 524286 0 29284427 r533 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b533 : Good 279444438 r533 := certifyBlock 279444438 524286 24064 29284427 r533 ok24064 (by decide) e532 m533.down
set_option maxRecDepth 250000 in
private theorem e533 : F 279968724 = 29336371 := atStop (off := 524286) b533 (by decide) (by decide)

private def r534 : List (ℕ × ℕ) := [(410602,29377179),(524286,29388415)]
set_option maxRecDepth 250000 in
private noncomputable def m534 : PLift (verify (segTab 279968724 524286 p24064) 524286 0 29336371 r534 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b534 : Good 279968724 r534 := certifyBlock 279968724 524286 24064 29336371 r534 ok24064 (by decide) e533 m534.down
set_option maxRecDepth 250000 in
private theorem e534 : F 280493010 = 29388415 := atStop (off := 524286) b534 (by decide) (by decide)

private def r535 : List (ℕ × ℕ) := [(524286,29440482)]
set_option maxRecDepth 250000 in
private noncomputable def m535 : PLift (verify (segTab 280493010 524286 p24064) 524286 0 29388415 r535 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b535 : Good 280493010 r535 := certifyBlock 280493010 524286 24064 29388415 r535 ok24064 (by decide) e534 m535.down
set_option maxRecDepth 250000 in
private theorem e535 : F 281017296 = 29440482 := atStop (off := 524286) b535 (by decide) (by decide)

private def r536 : List (ℕ × ℕ) := [(217876,29462189),(524286,29492599)]
set_option maxRecDepth 250000 in
private noncomputable def m536 : PLift (verify (segTab 281017296 524286 p24064) 524286 0 29440482 r536 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b536 : Good 281017296 r536 := certifyBlock 281017296 524286 24064 29440482 r536 ok24064 (by decide) e535 m536.down
set_option maxRecDepth 250000 in
private theorem e536 : F 281541582 = 29492599 := atStop (off := 524286) b536 (by decide) (by decide)

private def r537 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608)]
set_option maxRecDepth 250000 in
private noncomputable def m537 : PLift (verify (segTab 281541582 524286 p24064) 524286 0 29492599 r537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b537 : Good 281541582 r537 := certifyBlock 281541582 524286 24064 29492599 r537 ok24064 (by decide) e536 m537.down
set_option maxRecDepth 250000 in
private theorem e537 : F 282065868 = 29544608 := atStop (off := 524286) b537 (by decide) (by decide)

private def r538 : List (ℕ × ℕ) := [(524286,29596603)]
set_option maxRecDepth 250000 in
private noncomputable def m538 : PLift (verify (segTab 282065868 524286 p24064) 524286 0 29544608 r538 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b538 : Good 282065868 r538 := certifyBlock 282065868 524286 24064 29544608 r538 ok24064 (by decide) e537 m538.down
set_option maxRecDepth 250000 in
private theorem e538 : F 282590154 = 29596603 := atStop (off := 524286) b538 (by decide) (by decide)

private def r539 : List (ℕ × ℕ) := [(213914,29617767),(524286,29648573)]
set_option maxRecDepth 250000 in
private noncomputable def m539 : PLift (verify (segTab 282590154 524286 p24064) 524286 0 29596603 r539 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b539 : Good 282590154 r539 := certifyBlock 282590154 524286 24064 29596603 r539 ok24064 (by decide) e538 m539.down
set_option maxRecDepth 250000 in
private theorem e539 : F 283114440 = 29648573 := atStop (off := 524286) b539 (by decide) (by decide)

private def r540 : List (ℕ × ℕ) := [(406318,29688920),(524286,29700569)]
set_option maxRecDepth 250000 in
private noncomputable def m540 : PLift (verify (segTab 283114440 524286 p24064) 524286 0 29648573 r540 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b540 : Good 283114440 r540 := certifyBlock 283114440 524286 24064 29648573 r540 ok24064 (by decide) e539 m540.down
set_option maxRecDepth 250000 in
private theorem e540 : F 283638726 = 29700569 := atStop (off := 524286) b540 (by decide) (by decide)

private def r541 : List (ℕ × ℕ) := [(524286,29752695)]
set_option maxRecDepth 250000 in
private noncomputable def m541 : PLift (verify (segTab 283638726 524286 p24064) 524286 0 29700569 r541 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b541 : Good 283638726 r541 := certifyBlock 283638726 524286 24064 29700569 r541 ok24064 (by decide) e540 m541.down
set_option maxRecDepth 250000 in
private theorem e541 : F 284163012 = 29752695 := atStop (off := 524286) b541 (by decide) (by decide)

private def r542 : List (ℕ × ℕ) := [(33699,29755993),(524286,29804652)]
set_option maxRecDepth 250000 in
private noncomputable def m542 : PLift (verify (segTab 284163012 524286 p24064) 524286 0 29752695 r542 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b542 : Good 284163012 r542 := certifyBlock 284163012 524286 24064 29752695 r542 ok24064 (by decide) e541 m542.down
set_option maxRecDepth 250000 in
private theorem e542 : F 284687298 = 29804652 := atStop (off := 524286) b542 (by decide) (by decide)

private def r543 : List (ℕ × ℕ) := [(146607,29819218),(524286,29856593)]
set_option maxRecDepth 250000 in
private noncomputable def m543 : PLift (verify (segTab 284687298 524286 p24064) 524286 0 29804652 r543 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b543 : Good 284687298 r543 := certifyBlock 284687298 524286 24064 29804652 r543 ok24064 (by decide) e542 m543.down
set_option maxRecDepth 250000 in
private theorem e543 : F 285211584 = 29856593 := atStop (off := 524286) b543 (by decide) (by decide)

private def r544 : List (ℕ × ℕ) := [(222958,29878629),(524286,29908507)]
set_option maxRecDepth 250000 in
private noncomputable def m544 : PLift (verify (segTab 285211584 524286 p24064) 524286 0 29856593 r544 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b544 : Good 285211584 r544 := certifyBlock 285211584 524286 24064 29856593 r544 ok24064 (by decide) e543 m544.down
set_option maxRecDepth 250000 in
private theorem e544 : F 285735870 = 29908507 := atStop (off := 524286) b544 (by decide) (by decide)

private def r545 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594)]
set_option maxRecDepth 250000 in
private noncomputable def m545 : PLift (verify (segTab 285735870 524286 p24064) 524286 0 29908507 r545 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b545 : Good 285735870 r545 := certifyBlock 285735870 524286 24064 29908507 r545 ok24064 (by decide) e544 m545.down
set_option maxRecDepth 250000 in
private theorem e545 : F 286260156 = 29960594 := atStop (off := 524286) b545 (by decide) (by decide)

private def r546 : List (ℕ × ℕ) := [(270544,29987462),(524286,30012683)]
set_option maxRecDepth 250000 in
private noncomputable def m546 : PLift (verify (segTab 286260156 524286 p24064) 524286 0 29960594 r546 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b546 : Good 286260156 r546 := certifyBlock 286260156 524286 24064 29960594 r546 ok24064 (by decide) e545 m546.down
set_option maxRecDepth 250000 in
private theorem e546 : F 286784442 = 30012683 := atStop (off := 524286) b546 (by decide) (by decide)

private def r547 : List (ℕ × ℕ) := [(248418,30037296),(524286,30064507)]
set_option maxRecDepth 250000 in
private noncomputable def m547 : PLift (verify (segTab 286784442 524286 p24064) 524286 0 30012683 r547 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b547 : Good 286784442 r547 := certifyBlock 286784442 524286 24064 30012683 r547 ok24064 (by decide) e546 m547.down
set_option maxRecDepth 250000 in
private theorem e547 : F 287308728 = 30064507 := atStop (off := 524286) b547 (by decide) (by decide)

private def r548 : List (ℕ × ℕ) := [(197555,30084238),(524286,30116570)]
set_option maxRecDepth 250000 in
private noncomputable def m548 : PLift (verify (segTab 287308728 524286 p24064) 524286 0 30064507 r548 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b548 : Good 287308728 r548 := certifyBlock 287308728 524286 24064 30064507 r548 ok24064 (by decide) e547 m548.down
set_option maxRecDepth 250000 in
private theorem e548 : F 287833014 = 30116570 := atStop (off := 524286) b548 (by decide) (by decide)

private def r549 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588)]
set_option maxRecDepth 250000 in
private noncomputable def m549 : PLift (verify (segTab 287833014 524286 p24064) 524286 0 30116570 r549 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b549 : Good 287833014 r549 := certifyBlock 287833014 524286 24064 30116570 r549 ok24064 (by decide) e548 m549.down
set_option maxRecDepth 250000 in
private theorem e549 : F 288357300 = 30168588 := atStop (off := 524286) b549 (by decide) (by decide)

private def r550 : List (ℕ × ℕ) := [(14310,30170060),(410241,30209289),(524286,30220607)]
set_option maxRecDepth 250000 in
private noncomputable def m550 : PLift (verify (segTab 288357300 524286 p24064) 524286 0 30168588 r550 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b550 : Good 288357300 r550 := certifyBlock 288357300 524286 24064 30168588 r550 ok24064 (by decide) e549 m550.down
set_option maxRecDepth 250000 in
private theorem e550 : F 288881586 = 30220607 := atStop (off := 524286) b550 (by decide) (by decide)

private def r551 : List (ℕ × ℕ) := [(258631,30246151),(524286,30272457)]
set_option maxRecDepth 250000 in
private noncomputable def m551 : PLift (verify (segTab 288881586 524286 p24064) 524286 0 30220607 r551 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b551 : Good 288881586 r551 := certifyBlock 288881586 524286 24064 30220607 r551 ok24064 (by decide) e550 m551.down
set_option maxRecDepth 250000 in
private theorem e551 : F 289405872 = 30272457 := atStop (off := 524286) b551 (by decide) (by decide)

private def r552 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533)]
set_option maxRecDepth 250000 in
private noncomputable def m552 : PLift (verify (segTab 289405872 524286 p24301) 524286 0 30272457 r552 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b552 : Good 289405872 r552 := certifyBlock 289405872 524286 24301 30272457 r552 ok24301 (by decide) e551 m552.down
set_option maxRecDepth 250000 in
private theorem e552 : F 289930158 = 30324533 := atStop (off := 524286) b552 (by decide) (by decide)

private def r553 : List (ℕ × ℕ) := [(201498,30344458),(494164,30373577),(524286,30376530)]
set_option maxRecDepth 250000 in
private noncomputable def m553 : PLift (verify (segTab 289930158 524286 p24301) 524286 0 30324533 r553 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b553 : Good 289930158 r553 := certifyBlock 289930158 524286 24301 30324533 r553 ok24301 (by decide) e552 m553.down
set_option maxRecDepth 250000 in
private theorem e553 : F 290454444 = 30376530 := atStop (off := 524286) b553 (by decide) (by decide)

private def r554 : List (ℕ × ℕ) := [(246509,30400808),(505203,30426533),(524286,30428397)]
set_option maxRecDepth 250000 in
private noncomputable def m554 : PLift (verify (segTab 290454444 524286 p24301) 524286 0 30376530 r554 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b554 : Good 290454444 r554 := certifyBlock 290454444 524286 24301 30376530 r554 ok24301 (by decide) e553 m554.down
set_option maxRecDepth 250000 in
private theorem e554 : F 290978730 = 30428397 := atStop (off := 524286) b554 (by decide) (by decide)

private def r555 : List (ℕ × ℕ) := [(225305,30450764),(455499,30473651),(524286,30480538)]
set_option maxRecDepth 250000 in
private noncomputable def m555 : PLift (verify (segTab 290978730 524286 p24301) 524286 0 30428397 r555 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b555 : Good 290978730 r555 := certifyBlock 290978730 524286 24301 30428397 r555 ok24301 (by decide) e554 m555.down
set_option maxRecDepth 250000 in
private theorem e555 : F 291503016 = 30480538 := atStop (off := 524286) b555 (by decide) (by decide)

private def r556 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532)]
set_option maxRecDepth 250000 in
private noncomputable def m556 : PLift (verify (segTab 291503016 524286 p24301) 524286 0 30480538 r556 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b556 : Good 291503016 r556 := certifyBlock 291503016 524286 24301 30480538 r556 ok24301 (by decide) e555 m556.down
set_option maxRecDepth 250000 in
private theorem e556 : F 292027302 = 30532532 := atStop (off := 524286) b556 (by decide) (by decide)

private def r557 : List (ℕ × ℕ) := [(23297,30534789),(205165,30552692),(375243,30569641),(524286,30584309)]
set_option maxRecDepth 250000 in
private noncomputable def m557 : PLift (verify (segTab 292027302 524286 p24301) 524286 0 30532532 r557 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b557 : Good 292027302 r557 := certifyBlock 292027302 524286 24301 30532532 r557 ok24301 (by decide) e556 m557.down
set_option maxRecDepth 250000 in
private theorem e557 : F 292551588 = 30584309 := atStop (off := 524286) b557 (by decide) (by decide)

private def r558 : List (ℕ × ℕ) := [(11973,30585472),(162367,30600338),(303594,30614459),(437744,30627635),(524286,30636080)]
set_option maxRecDepth 250000 in
private noncomputable def m558 : PLift (verify (segTab 292551588 524286 p24301) 524286 0 30584309 r558 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b558 : Good 292551588 r558 := certifyBlock 292551588 524286 24301 30584309 r558 ok24301 (by decide) e557 m558.down
set_option maxRecDepth 250000 in
private theorem e558 : F 293075874 = 30636080 := atStop (off := 524286) b558 (by decide) (by decide)

private def r559 : List (ℕ × ℕ) := [(38630,30639952),(155641,30651541),(265737,30662563),(370446,30672916),(468799,30682621),(524286,30688095)]
set_option maxRecDepth 250000 in
private noncomputable def m559 : PLift (verify (segTab 293075874 524286 p24301) 524286 0 30636080 r559 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b559 : Good 293075874 r559 := certifyBlock 293075874 524286 24301 30636080 r559 ok24301 (by decide) e558 m559.down
set_option maxRecDepth 250000 in
private theorem e559 : F 293600160 = 30688095 := atStop (off := 524286) b559 (by decide) (by decide)

private def r560 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869)]
set_option maxRecDepth 250000 in
private noncomputable def m560 : PLift (verify (segTab 293600160 524286 p24301) 524286 0 30688095 r560 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b560 : Good 293600160 r560 := certifyBlock 293600160 524286 24301 30688095 r560 ok24301 (by decide) e559 m560.down
set_option maxRecDepth 250000 in
private theorem e560 : F 294124446 = 30739869 := atStop (off := 524286) b560 (by decide) (by decide)

private def r561 : List (ℕ × ℕ) := [(19924,30741905),(75623,30747435),(128158,30752648),(177681,30757459),(223386,30761943),(265984,30766158),(306026,30770146),(343912,30773949),(380041,30777576),(414497,30780985),(446883,30784213),(477549,30787306),(506932,30790232),(524286,30791925)]
set_option maxRecDepth 250000 in
private noncomputable def m561 : PLift (verify (segTab 294124446 524286 p24301) 524286 0 30739869 r561 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b561 : Good 294124446 r561 := certifyBlock 294124446 524286 24301 30739869 r561 ok24301 (by decide) e560 m561.down
set_option maxRecDepth 250000 in
private theorem e561 : F 294648732 = 30791925 := atStop (off := 524286) b561 (by decide) (by decide)

private def r562 : List (ℕ × ℕ) := [(10443,30792989),(36635,30795543),(60898,30797979),(84040,30800282),(105918,30802430),(126324,30804443),(145448,30806373),(163783,30808150),(180664,30809827),(196596,30811413),(211663,30812913),(225913,30814314),(239222,30815656),(251971,30816904),(263827,30818117),(275351,30819267),(286276,30820373),(296783,30821418),(306710,30822405),(316087,30823330),(324874,30824219),(333320,30825029),(341015,30825819),(348520,30826565),(355607,30827305),(362637,30827977),(369021,30828604),(374977,30829180),(380449,30829727),(385646,30830248),(390595,30830743),(395298,30831214),(399772,30831663),(404038,30832052),(407733,30832414),(411172,30832777),(414621,30833101),(417699,30833411),(420644,30833703),(423418,30833979),(426040,30834225),(428377,30834460),(430609,30834682),(432718,30834903),(434818,30835115),(436832,30835311),(438694,30835503),(440518,30835675),(442152,30835832),(443643,30835981),(445059,30836122),(446398,30836263),(447738,30836393),(448973,30836511),(450094,30836613),(451063,30836705),(451937,30836797),(452811,30836891),(453704,30836982),(454568,30837074),(455442,30837164),(456297,30837253),(457143,30837339),(457960,30837416),(458691,30837490),(459394,30837569),(460145,30837645),(460867,30837718),(461560,30837789),(462235,30837847),(462786,30837908),(463365,30837959),(463850,30838002),(464258,30838046),(464676,30838092),(465113,30838130),(465474,30838168),(465835,30838202),(466158,30838231),(466434,30838254),(466652,30838277),(466871,30838300),(467089,30838319),(467270,30838342),(467488,30838361),(467669,30838375),(467802,30838390),(467944,30838408),(468115,30838422),(468248,30838439),(468410,30838453),(468543,30838470),(468704,30838485),(468847,30838503),(469018,30838522),(469198,30838535),(469322,30838544),(469407,30838552),(469483,30838559),(469550,30838567),(469626,30838580),(469749,30838589),(469835,30838598),(469920,30838602),(469958,30838605),(469987,30838608),(470015,30838610),(470034,30838611)]
set_option maxRecDepth 250000 in
private noncomputable def m562 : PLift (verify (segTab 294648732 470034 p24301) 470034 0 30791925 r562 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 250000 in
private theorem b562 : Good 294648732 r562 := certifyBlock 294648732 470034 24301 30791925 r562 ok24301 (by decide) e561 m562.down
set_option maxRecDepth 250000 in
private theorem e562 : F 295118766 = 30838611 := atStop (off := 470034) b562 (by decide) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 : Nat.primeCounting' 2930497 = 212158 := atRank (off := 416676) (val := 209459) b2 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_2 : Nat.primeCounting' 6749341 = 460670 := atRank (off := 228954) (val := 457971) b6 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_3 : Nat.primeCounting' 11222557 = 740257 := atRank (off := 368418) (val := 737558) b10 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_4 : Nat.primeCounting' 16255123 = 1046462 := atRank (off := 263271) (val := 1043763) b15 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_5 : Nat.primeCounting' 21766813 = 1375413 := atRank (off := 397686) (val := 1372714) b20 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_6 : Nat.primeCounting' 27687931 = 1723214 := atRank (off := 212529) (val := 1720515) b26 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_7 : Nat.primeCounting' 33948349 = 2086431 := atRank (off := 197022) (val := 2083732) b32 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_8 : Nat.primeCounting' 40486255 = 2461462 := atRank (off := 320259) (val := 2458763) b38 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_9 : Nat.primeCounting' 47236813 = 2845060 := atRank (off := 25536) (val := 2842361) b45 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_10 : Nat.primeCounting' 54141577 = 3234147 := atRank (off := 332202) (val := 3231448) b51 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_11 : Nat.primeCounting' 61145143 = 3626088 := atRank (off := 163983) (val := 3623389) b58 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_12 : Nat.primeCounting' 68200081 = 4018399 := atRank (off := 21450) (val := 4015700) b65 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_13 : Nat.primeCounting' 75261679 = 4408771 := atRank (off := 406533) (val := 4406072) b71 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_14 : Nat.primeCounting' 82288375 = 4795173 := atRank (off := 249879) (val := 4792474) b78 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_15 : Nat.primeCounting' 89243611 = 5175893 := atRank (off := 57495) (val := 5173194) b85 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_16 : Nat.primeCounting' 96096571 = 5549398 := atRank (off := 338259) (val := 5546699) b91 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_17 : Nat.primeCounting' 102819661 = 5914512 := atRank (off := 29802) (val := 5911813) b98 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_18 : Nat.primeCounting' 109391713 = 6270330 := atRank (off := 170112) (val := 6267631) b104 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_19 : Nat.primeCounting' 115796437 = 6615540 := atRank (off := 226758) (val := 6612841) b110 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_20 : Nat.primeCounting' 122010217 = 6949592 := atRank (off := 187932) (val := 6946893) b116 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_21 : Nat.primeCounting' 128023153 = 7272283 := atRank (off := 48684) (val := 7269584) b122 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_22 : Nat.primeCounting' 133831591 = 7582964 := atRank (off := 331473) (val := 7580265) b127 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_23 : Nat.primeCounting' 139423849 = 7881420 := atRank (off := 506172) (val := 7878721) b132 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_24 : Nat.primeCounting' 144796057 = 8167803 := atRank (off := 46560) (val := 8165104) b138 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_25 : Nat.primeCounting' 149950951 = 8441844 := atRank (off := 2577) (val := 8439145) b143 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_26 : Nat.primeCounting' 154883689 = 8703394 := atRank (off := 371802) (val := 8700695) b147 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_27 : Nat.primeCounting' 159591589 = 8952789 := atRank (off := 104322) (val := 8950090) b152 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_28 : Nat.primeCounting' 164080699 = 9190409 := atRank (off := 251733) (val := 9187710) b156 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_29 : Nat.primeCounting' 168357859 = 9416324 := atRank (off := 293169) (val := 9413625) b160 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_30 : Nat.primeCounting' 172424329 = 9631078 := atRank (off := 229260) (val := 9628379) b164 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_31 : Nat.primeCounting' 176289901 = 9834818 := atRank (off := 64902) (val := 9832119) b168 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_32 : Nat.primeCounting' 179957221 = 10028100 := atRank (off := 325704) (val := 10025401) b171 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_33 : Nat.primeCounting' 183436297 = 10210544 := atRank (off := 492384) (val := 10207845) b174 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_34 : Nat.primeCounting' 186720289 = 10383386 := atRank (off := 37236) (val := 10380687) b178 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_35 : Nat.primeCounting' 189831445 = 10546566 := atRank (off := 19956) (val := 10543867) b181 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_36 : Nat.primeCounting' 192768685 = 10700407 := atRank (off := 440004) (val := 10697708) b183 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_37 : Nat.primeCounting' 195537823 = 10845641 := atRank (off := 251715) (val := 10842942) b186 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_38 : Nat.primeCounting' 198152035 = 10982164 := atRank (off := 510249) (val := 10979465) b188 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_39 : Nat.primeCounting' 200609449 = 11110891 := atRank (off := 166098) (val := 11108192) b191 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_40 : Nat.primeCounting' 202926535 = 11231964 := atRank (off := 276069) (val := 11229265) b193 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_41 : Nat.primeCounting' 205105849 = 11345967 := atRank (off := 317154) (val := 11343268) b195 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_42 : Nat.primeCounting' 207157903 = 11453128 := atRank (off := 294609) (val := 11450429) b197 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_43 : Nat.primeCounting' 209086801 = 11553758 := atRank (off := 210486) (val := 11551059) b199 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_44 : Nat.primeCounting' 210898141 = 11648355 := atRank (off := 67584) (val := 11645656) b201 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_45 : Nat.primeCounting' 212600887 = 11737172 := atRank (off := 394671) (val := 11734473) b202 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_46 : Nat.primeCounting' 214199593 = 11820419 := atRank (off := 145452) (val := 11817720) b204 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_47 : Nat.primeCounting' 215698039 = 11898675 := atRank (off := 370389) (val := 11895976) b205 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_48 : Nat.primeCounting' 217106647 = 11971928 := atRank (off := 26121) (val := 11969229) b207 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_49 : Nat.primeCounting' 218425201 = 12040611 := atRank (off := 161112) (val := 12037912) b208 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_50 : Nat.primeCounting' 219661495 = 12104939 := atRank (off := 254973) (val := 12102240) b209 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_51 : Nat.primeCounting' 220819399 = 12165040 := atRank (off := 309639) (val := 12162341) b210 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_52 : Nat.primeCounting' 221901217 = 12221412 := atRank (off := 326262) (val := 12218713) b211 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_53 : Nat.primeCounting' 222915913 = 12274276 := atRank (off := 309324) (val := 12271577) b212 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_54 : Nat.primeCounting' 223867465 = 12323950 := atRank (off := 260814) (val := 12321251) b213 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_55 : Nat.primeCounting' 224761597 = 12370452 := atRank (off := 183594) (val := 12367753) b214 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_56 : Nat.primeCounting' 225598633 = 12413859 := atRank (off := 77826) (val := 12411160) b215 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_57 : Nat.primeCounting' 226379959 = 12454514 := atRank (off := 468489) (val := 12451815) b215 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_58 : Nat.primeCounting' 227111749 = 12492601 := atRank (off := 310098) (val := 12489902) b216 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_59 : Nat.primeCounting' 227797315 = 12528093 := atRank (off := 128595) (val := 12525394) b217 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_60 : Nat.primeCounting' 228436171 = 12561275 := atRank (off := 448023) (val := 12558576) b217 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_61 : Nat.primeCounting' 229033447 = 12592411 := atRank (off := 222375) (val := 12589712) b218 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_62 : Nat.primeCounting' 229593895 = 12621406 := atRank (off := 502599) (val := 12618707) b218 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_63 : Nat.primeCounting' 230115805 = 12648615 := atRank (off := 239268) (val := 12645916) b219 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_64 : Nat.primeCounting' 230605567 = 12674045 := atRank (off := 484149) (val := 12671346) b219 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_65 : Nat.primeCounting' 231063307 = 12697872 := atRank (off := 188733) (val := 12695173) b220 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_66 : Nat.primeCounting' 231492193 = 12720227 := atRank (off := 403176) (val := 12717528) b220 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_67 : Nat.primeCounting' 231894583 = 12741071 := atRank (off := 80085) (val := 12738372) b221 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_68 : Nat.primeCounting' 232269775 = 12760517 := atRank (off := 267681) (val := 12757818) b221 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_69 : Nat.primeCounting' 232619803 = 12778607 := atRank (off := 442695) (val := 12775908) b221 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_70 : Nat.primeCounting' 232945423 = 12795599 := atRank (off := 81219) (val := 12792900) b222 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_71 : Nat.primeCounting' 233251279 = 12811351 := atRank (off := 234147) (val := 12808652) b222 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_72 : Nat.primeCounting' 233534815 = 12825987 := atRank (off := 375915) (val := 12823288) b222 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_73 : Nat.primeCounting' 233798263 = 12839649 := atRank (off := 507639) (val := 12836950) b222 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_74 : Nat.primeCounting' 234044179 = 12852293 := atRank (off := 106311) (val := 12849594) b223 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_75 : Nat.primeCounting' 234271771 = 12864140 := atRank (off := 220107) (val := 12861441) b223 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_76 : Nat.primeCounting' 234485017 = 12875158 := atRank (off := 326730) (val := 12872459) b223 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_77 : Nat.primeCounting' 234683341 = 12885447 := atRank (off := 425892) (val := 12882748) b223 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_78 : Nat.primeCounting' 234868543 = 12895230 := atRank (off := 518493) (val := 12892531) b223 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_79 : Nat.primeCounting' 235044637 = 12904346 := atRank (off := 82254) (val := 12901647) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_80 : Nat.primeCounting' 235208725 = 12912843 := atRank (off := 164298) (val := 12910144) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_81 : Nat.primeCounting' 235361671 = 12920870 := atRank (off := 240771) (val := 12918171) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_82 : Nat.primeCounting' 235506157 = 12928328 := atRank (off := 313014) (val := 12925629) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_83 : Nat.primeCounting' 235640401 = 12935339 := atRank (off := 380136) (val := 12932640) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_84 : Nat.primeCounting' 235766599 = 12941804 := atRank (off := 443235) (val := 12939105) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_85 : Nat.primeCounting' 235882969 = 12947826 := atRank (off := 501420) (val := 12945127) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_86 : Nat.primeCounting' 235991365 = 12953442 := atRank (off := 31332) (val := 12950743) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_87 : Nat.primeCounting' 236092453 = 12958716 := atRank (off := 81876) (val := 12956017) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_88 : Nat.primeCounting' 236187385 = 12963696 := atRank (off := 129342) (val := 12960997) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_89 : Nat.primeCounting' 236277025 = 12968339 := atRank (off := 174162) (val := 12965640) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_90 : Nat.primeCounting' 236360599 = 12972685 := atRank (off := 215949) (val := 12969986) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_91 : Nat.primeCounting' 236438827 = 12976704 := atRank (off := 255063) (val := 12974005) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_92 : Nat.primeCounting' 236511169 = 12980411 := atRank (off := 291234) (val := 12977712) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_93 : Nat.primeCounting' 236577895 = 12983932 := atRank (off := 324597) (val := 12981233) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_94 : Nat.primeCounting' 236641273 = 12987224 := atRank (off := 356286) (val := 12984525) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_95 : Nat.primeCounting' 236700529 = 12990260 := atRank (off := 385914) (val := 12987561) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_96 : Nat.primeCounting' 236755177 = 12993084 := atRank (off := 413238) (val := 12990385) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_97 : Nat.primeCounting' 236806009 = 12995744 := atRank (off := 438654) (val := 12993045) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_98 : Nat.primeCounting' 236853889 = 12998263 := atRank (off := 462594) (val := 12995564) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_99 : Nat.primeCounting' 236899231 = 13000609 := atRank (off := 485265) (val := 12997910) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_100 : Nat.primeCounting' 236941459 = 13002813 := atRank (off := 506379) (val := 13000114) b225 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_101 : Nat.primeCounting' 236981131 = 13004927 := atRank (off := 1929) (val := 13002228) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_102 : Nat.primeCounting' 237019183 = 13006886 := atRank (off := 20955) (val := 13004187) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_103 : Nat.primeCounting' 237054445 = 13008737 := atRank (off := 38586) (val := 13006038) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_104 : Nat.primeCounting' 237087763 = 13010442 := atRank (off := 55245) (val := 13007743) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_105 : Nat.primeCounting' 237118453 = 13012023 := atRank (off := 70590) (val := 13009324) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_106 : Nat.primeCounting' 237146911 = 13013525 := atRank (off := 84819) (val := 13010826) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_107 : Nat.primeCounting' 237173947 = 13014928 := atRank (off := 98337) (val := 13012229) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_108 : Nat.primeCounting' 237199201 = 13016249 := atRank (off := 110964) (val := 13013550) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_109 : Nat.primeCounting' 237222979 = 13017493 := atRank (off := 122853) (val := 13014794) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_110 : Nat.primeCounting' 237245371 = 13018672 := atRank (off := 134049) (val := 13015973) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_111 : Nat.primeCounting' 237266593 = 13019751 := atRank (off := 144660) (val := 13017052) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_112 : Nat.primeCounting' 237286015 = 13020754 := atRank (off := 154371) (val := 13018055) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_113 : Nat.primeCounting' 237304069 = 13021685 := atRank (off := 163398) (val := 13018986) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_114 : Nat.primeCounting' 237320827 = 13022551 := atRank (off := 171777) (val := 13019852) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_115 : Nat.primeCounting' 237336415 = 13023359 := atRank (off := 179571) (val := 13020660) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_116 : Nat.primeCounting' 237350959 = 13024125 := atRank (off := 186843) (val := 13021426) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_117 : Nat.primeCounting' 237364747 = 13024856 := atRank (off := 193737) (val := 13022157) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_118 : Nat.primeCounting' 237377905 = 13025497 := atRank (off := 200316) (val := 13022798) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_119 : Nat.primeCounting' 237389443 = 13026104 := atRank (off := 206085) (val := 13023405) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_120 : Nat.primeCounting' 237400369 = 13026680 := atRank (off := 211548) (val := 13023981) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_121 : Nat.primeCounting' 237410737 = 13027239 := atRank (off := 216732) (val := 13024540) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_122 : Nat.primeCounting' 237420799 = 13027753 := atRank (off := 221763) (val := 13025054) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_123 : Nat.primeCounting' 237430051 = 13028229 := atRank (off := 226389) (val := 13025530) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_124 : Nat.primeCounting' 237438619 = 13028682 := atRank (off := 230673) (val := 13025983) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_125 : Nat.primeCounting' 237446773 = 13029086 := atRank (off := 234750) (val := 13026387) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_126 : Nat.primeCounting' 237454045 = 13029454 := atRank (off := 238386) (val := 13026755) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_127 : Nat.primeCounting' 237460669 = 13029801 := atRank (off := 241698) (val := 13027102) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_128 : Nat.primeCounting' 237466915 = 13030117 := atRank (off := 244821) (val := 13027418) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_129 : Nat.primeCounting' 237472603 = 13030416 := atRank (off := 247665) (val := 13027717) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_130 : Nat.primeCounting' 237477985 = 13030695 := atRank (off := 250356) (val := 13027996) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_131 : Nat.primeCounting' 237483007 = 13030938 := atRank (off := 252867) (val := 13028239) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_132 : Nat.primeCounting' 237487381 = 13031174 := atRank (off := 255054) (val := 13028475) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_133 : Nat.primeCounting' 237491629 = 13031410 := atRank (off := 257178) (val := 13028711) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_134 : Nat.primeCounting' 237495877 = 13031627 := atRank (off := 259302) (val := 13028928) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_135 : Nat.primeCounting' 237499783 = 13031819 := atRank (off := 261255) (val := 13029120) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_136 : Nat.primeCounting' 237503239 = 13032000 := atRank (off := 262983) (val := 13029301) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_137 : Nat.primeCounting' 237506497 = 13032169 := atRank (off := 264612) (val := 13029470) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_138 : Nat.primeCounting' 237509539 = 13032334 := atRank (off := 266133) (val := 13029635) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_139 : Nat.primeCounting' 237512509 = 13032484 := atRank (off := 267618) (val := 13029785) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_140 : Nat.primeCounting' 237515209 = 13032635 := atRank (off := 268968) (val := 13029936) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_141 : Nat.primeCounting' 237517927 = 13032782 := atRank (off := 270327) (val := 13030083) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_142 : Nat.primeCounting' 237520573 = 13032926 := atRank (off := 271650) (val := 13030227) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_143 : Nat.primeCounting' 237523165 = 13033060 := atRank (off := 272946) (val := 13030361) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_144 : Nat.primeCounting' 237525577 = 13033179 := atRank (off := 274152) (val := 13030480) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_145 : Nat.primeCounting' 237527719 = 13033289 := atRank (off := 275223) (val := 13030590) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_146 : Nat.primeCounting' 237529699 = 13033393 := atRank (off := 276213) (val := 13030694) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_147 : Nat.primeCounting' 237531571 = 13033498 := atRank (off := 277149) (val := 13030799) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_148 : Nat.primeCounting' 237533461 = 13033596 := atRank (off := 278094) (val := 13030897) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_149 : Nat.primeCounting' 237535225 = 13033694 := atRank (off := 278976) (val := 13030995) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_150 : Nat.primeCounting' 237536989 = 13033785 := atRank (off := 279858) (val := 13031086) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_151 : Nat.primeCounting' 237538627 = 13033871 := atRank (off := 280677) (val := 13031172) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_152 : Nat.primeCounting' 237540175 = 13033962 := atRank (off := 281451) (val := 13031263) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_153 : Nat.primeCounting' 237541813 = 13034050 := atRank (off := 282270) (val := 13031351) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_154 : Nat.primeCounting' 237543397 = 13034136 := atRank (off := 283062) (val := 13031437) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_155 : Nat.primeCounting' 237544945 = 13034217 := atRank (off := 283836) (val := 13031518) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_156 : Nat.primeCounting' 237546403 = 13034284 := atRank (off := 284565) (val := 13031585) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_157 : Nat.primeCounting' 237547609 = 13034354 := atRank (off := 285168) (val := 13031655) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_158 : Nat.primeCounting' 237548869 = 13034420 := atRank (off := 285798) (val := 13031721) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_159 : Nat.primeCounting' 237550057 = 13034482 := atRank (off := 286392) (val := 13031783) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_160 : Nat.primeCounting' 237551173 = 13034543 := atRank (off := 286950) (val := 13031844) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_161 : Nat.primeCounting' 237552271 = 13034599 := atRank (off := 287499) (val := 13031900) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_162 : Nat.primeCounting' 237553279 = 13034657 := atRank (off := 288003) (val := 13031958) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_163 : Nat.primeCounting' 237554323 = 13034711 := atRank (off := 288525) (val := 13032012) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_164 : Nat.primeCounting' 237555295 = 13034757 := atRank (off := 289011) (val := 13032058) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_165 : Nat.primeCounting' 237556123 = 13034799 := atRank (off := 289425) (val := 13032100) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_166 : Nat.primeCounting' 237556879 = 13034826 := atRank (off := 289803) (val := 13032127) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_167 : Nat.primeCounting' 237557365 = 13034851 := atRank (off := 290046) (val := 13032152) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_168 : Nat.primeCounting' 237557815 = 13034881 := atRank (off := 290271) (val := 13032182) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_169 : Nat.primeCounting' 237558355 = 13034903 := atRank (off := 290541) (val := 13032204) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_170 : Nat.primeCounting' 237558751 = 13034919 := atRank (off := 290739) (val := 13032220) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_171 : Nat.primeCounting' 237559039 = 13034933 := atRank (off := 290883) (val := 13032234) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_172 : Nat.primeCounting' 237559291 = 13034947 := atRank (off := 291009) (val := 13032248) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_173 : Nat.primeCounting' 237559543 = 13034959 := atRank (off := 291135) (val := 13032260) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_174 : Nat.primeCounting' 237559759 = 13034969 := atRank (off := 291243) (val := 13032270) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_175 : Nat.primeCounting' 237559939 = 13034975 := atRank (off := 291333) (val := 13032276) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_176 : Nat.primeCounting' 237560047 = 13034979 := atRank (off := 291387) (val := 13032280) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_177 : Nat.primeCounting' 237560119 = 13034982 := atRank (off := 291423) (val := 13032283) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_178 : Nat.primeCounting' 237560173 = 13034987 := atRank (off := 291450) (val := 13032288) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_179 : Nat.primeCounting' 237560263 = 13034990 := atRank (off := 291495) (val := 13032291) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_180 : Nat.primeCounting' 237560317 = 13034993 := atRank (off := 291522) (val := 13032294) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_181 : Nat.primeCounting' 237560371 = 13034997 := atRank (off := 291549) (val := 13032298) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_182 : Nat.primeCounting' 237560443 = 13035000 := atRank (off := 291585) (val := 13032301) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_183 : Nat.primeCounting' 237560497 = 13035002 := atRank (off := 291612) (val := 13032303) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_184 : Nat.primeCounting' 237560533 = 13035004 := atRank (off := 291630) (val := 13032305) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_185 : Nat.primeCounting' 237560569 = 13035006 := atRank (off := 291648) (val := 13032307) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_186 : Nat.primeCounting' 237560605 = 13035009 := atRank (off := 291666) (val := 13032310) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_187 : Nat.primeCounting' 237560659 = 13035013 := atRank (off := 291693) (val := 13032314) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_188 : Nat.primeCounting' 237560731 = 13035015 := atRank (off := 291729) (val := 13032316) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_189 : Nat.primeCounting' 237560767 = 13035017 := atRank (off := 291747) (val := 13032318) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_190 : Nat.primeCounting' 237560803 = 13035020 := atRank (off := 291765) (val := 13032321) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_191 : Nat.primeCounting' 237560857 = 13035023 := atRank (off := 291792) (val := 13032324) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_192 : Nat.primeCounting' 237560911 = 13035029 := atRank (off := 291819) (val := 13032330) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_193 : Nat.primeCounting' 237561019 = 13035032 := atRank (off := 291873) (val := 13032333) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_194 : Nat.primeCounting' 237561073 = 13035036 := atRank (off := 291900) (val := 13032337) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_195 : Nat.primeCounting' 237561145 = 13035041 := atRank (off := 291936) (val := 13032342) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_196 : Nat.primeCounting' 237561235 = 13035050 := atRank (off := 291981) (val := 13032351) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_197 : Nat.primeCounting' 237561397 = 13035060 := atRank (off := 292062) (val := 13032361) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_198 : Nat.primeCounting' 237561577 = 13035071 := atRank (off := 292152) (val := 13032372) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_199 : Nat.primeCounting' 237561775 = 13035082 := atRank (off := 292251) (val := 13032383) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_200 : Nat.primeCounting' 237561973 = 13035089 := atRank (off := 292350) (val := 13032390) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_201 : Nat.primeCounting' 237562099 = 13035096 := atRank (off := 292413) (val := 13032397) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_202 : Nat.primeCounting' 237562225 = 13035104 := atRank (off := 292476) (val := 13032405) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_203 : Nat.primeCounting' 237562369 = 13035114 := atRank (off := 292548) (val := 13032415) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_204 : Nat.primeCounting' 237562549 = 13035125 := atRank (off := 292638) (val := 13032426) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_205 : Nat.primeCounting' 237562747 = 13035138 := atRank (off := 292737) (val := 13032439) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_206 : Nat.primeCounting' 237562981 = 13035152 := atRank (off := 292854) (val := 13032453) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_207 : Nat.primeCounting' 237563233 = 13035163 := atRank (off := 292980) (val := 13032464) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_208 : Nat.primeCounting' 237563431 = 13035181 := atRank (off := 293079) (val := 13032482) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_209 : Nat.primeCounting' 237563755 = 13035203 := atRank (off := 293241) (val := 13032504) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_210 : Nat.primeCounting' 237564151 = 13035220 := atRank (off := 293439) (val := 13032521) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_211 : Nat.primeCounting' 237564457 = 13035235 := atRank (off := 293592) (val := 13032536) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_212 : Nat.primeCounting' 237564727 = 13035253 := atRank (off := 293727) (val := 13032554) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_213 : Nat.primeCounting' 237565051 = 13035271 := atRank (off := 293889) (val := 13032572) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_214 : Nat.primeCounting' 237565375 = 13035287 := atRank (off := 294051) (val := 13032588) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_215 : Nat.primeCounting' 237565663 = 13035308 := atRank (off := 294195) (val := 13032609) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_216 : Nat.primeCounting' 237566041 = 13035332 := atRank (off := 294384) (val := 13032633) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_217 : Nat.primeCounting' 237566473 = 13035363 := atRank (off := 294600) (val := 13032664) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_218 : Nat.primeCounting' 237567031 = 13035389 := atRank (off := 294879) (val := 13032690) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_219 : Nat.primeCounting' 237567499 = 13035413 := atRank (off := 295113) (val := 13032714) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_220 : Nat.primeCounting' 237567931 = 13035430 := atRank (off := 295329) (val := 13032731) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_221 : Nat.primeCounting' 237568237 = 13035445 := atRank (off := 295482) (val := 13032746) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_222 : Nat.primeCounting' 237568507 = 13035457 := atRank (off := 295617) (val := 13032758) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_223 : Nat.primeCounting' 237568723 = 13035473 := atRank (off := 295725) (val := 13032774) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_224 : Nat.primeCounting' 237569011 = 13035483 := atRank (off := 295869) (val := 13032784) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_225 : Nat.primeCounting' 237569191 = 13035498 := atRank (off := 295959) (val := 13032799) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_226 : Nat.primeCounting' 237569461 = 13035517 := atRank (off := 296094) (val := 13032818) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_227 : Nat.primeCounting' 237569803 = 13035532 := atRank (off := 296265) (val := 13032833) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_228 : Nat.primeCounting' 237570073 = 13035546 := atRank (off := 296400) (val := 13032847) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_229 : Nat.primeCounting' 237570325 = 13035566 := atRank (off := 296526) (val := 13032867) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_230 : Nat.primeCounting' 237570685 = 13035583 := atRank (off := 296706) (val := 13032884) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_231 : Nat.primeCounting' 237570991 = 13035596 := atRank (off := 296859) (val := 13032897) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_232 : Nat.primeCounting' 237571225 = 13035607 := atRank (off := 296976) (val := 13032908) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_233 : Nat.primeCounting' 237571423 = 13035614 := atRank (off := 297075) (val := 13032915) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q18_234 : Nat.primeCounting' 237571549 = 13035616 := atRank (off := 297138) (val := 13032917) b226 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_1 : Nat.primeCounting' 4252662 = 299762 := atRank (off := 29187) (val := 297063) b4 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_2 : Nat.primeCounting' 9948140 = 661409 := atRank (off := 255496) (val := 658710) b9 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_3 : Nat.primeCounting' 16819433 = 1080449 := atRank (off := 21140) (val := 1077750) b16 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_4 : Nat.primeCounting' 24781193 = 1553167 := atRank (off := 332018) (val := 1550468) b23 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_5 : Nat.primeCounting' 33762835 = 2075725 := atRank (off := 104265) (val := 2073026) b32 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_6 : Nat.primeCounting' 43691437 = 2643824 := atRank (off := 349992) (val := 2641125) b41 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_7 : Nat.primeCounting' 54485318 = 3253329 := atRank (off := 504073) (val := 3250630) b51 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_8 : Nat.primeCounting' 66065913 = 3899841 := atRank (off := 2938) (val := 3897142) b63 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_9 : Nat.primeCounting' 78349641 = 4578710 := atRank (off := 377656) (val := 4576011) b74 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_10 : Nat.primeCounting' 91248152 = 5285242 := atRank (off := 11194) (val := 5282543) b87 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_11 : Nat.primeCounting' 104672260 = 6014967 := atRank (off := 431816) (val := 6012268) b99 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_12 : Nat.primeCounting' 118537035 = 6763130 := atRank (off := 24199) (val := 6760431) b113 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_13 : Nat.primeCounting' 132752132 = 7525340 := atRank (off := 316030) (val := 7522641) b126 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_14 : Nat.primeCounting' 147234122 = 8297559 := atRank (off := 217021) (val := 8294860) b140 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_15 : Nat.primeCounting' 161906283 = 9075280 := atRank (off := 213097) (val := 9072581) b154 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_16 : Nat.primeCounting' 176682982 = 9855484 := atRank (off := 261443) (val := 9852785) b168 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_17 : Nat.primeCounting' 191506858 = 10634313 := atRank (off := 333377) (val := 10631614) b182 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_18 : Nat.primeCounting' 206304609 = 11408566 := atRank (off := 392248) (val := 11405867) b196 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_19 : Nat.primeCounting' 221015416 = 12175327 := atRank (off := 407648) (val := 12172628) b210 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_20 : Nat.primeCounting' 235583875 = 12932411 := atRank (off := 351873) (val := 12929712) b224 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_21 : Nat.primeCounting' 249968471 = 13677714 := atRank (off := 204167) (val := 13675015) b238 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_22 : Nat.primeCounting' 264129228 = 14408830 := atRank (off := 468828) (val := 14406131) b251 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_23 : Nat.primeCounting' 278020432 = 15124318 := atRank (off := 74426) (val := 15121619) b265 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_24 : Nat.primeCounting' 291614704 = 15822332 := atRank (off := 55844) (val := 15819633) b278 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_25 : Nat.primeCounting' 304876970 = 16502082 := atRank (off := 395545) (val := 16499383) b290 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_26 : Nat.primeCounting' 317792220 = 17162633 := atRank (off := 37452) (val := 17159934) b303 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_27 : Nat.primeCounting' 330342689 = 17802763 := atRank (off := 21254) (val := 17800064) b315 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_28 : Nat.primeCounting' 342505159 = 18422341 := atRank (off := 335343) (val := 18419642) b326 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_29 : Nat.primeCounting' 354277141 = 19020822 := atRank (off := 454188) (val := 19018123) b337 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_30 : Nat.primeCounting' 365648280 = 19597848 := atRank (off := 372612) (val := 19595149) b348 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_31 : Nat.primeCounting' 376611774 = 20153525 := atRank (off := 87213) (val := 20150826) b359 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_32 : Nat.primeCounting' 387169637 = 20688089 := atRank (off := 123284) (val := 20685390) b369 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_33 : Nat.primeCounting' 397326353 = 21201147 := atRank (off := 483068) (val := 21198448) b378 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_34 : Nat.primeCounting' 407074455 = 21693350 := atRank (off := 114259) (val := 21690651) b388 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_35 : Nat.primeCounting' 416426312 = 22164709 := atRank (off := 71614) (val := 22162010) b397 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_36 : Nat.primeCounting' 425382133 = 22615749 := atRank (off := 355236) (val := 22613050) b405 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_37 : Nat.primeCounting' 433951893 = 23046538 := atRank (off := 445828) (val := 23043839) b413 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_38 : Nat.primeCounting' 442136884 = 23458127 := atRank (off := 344036) (val := 23455428) b421 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_39 : Nat.primeCounting' 449957075 = 23850869 := atRank (off := 59843) (val := 23848170) b429 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_40 : Nat.primeCounting' 457419173 = 24225229 := atRank (off := 120890) (val := 24222530) b436 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_41 : Nat.primeCounting' 464532013 = 24581784 := atRank (off := 7308) (val := 24579085) b443 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_42 : Nat.primeCounting' 471306558 = 24921257 := atRank (off := 248865) (val := 24918558) b449 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_43 : Nat.primeCounting' 477756545 = 25243930 := atRank (off := 328142) (val := 25241231) b455 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_44 : Nat.primeCounting' 483887332 = 25550752 := atRank (off := 247820) (val := 25548053) b461 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_45 : Nat.primeCounting' 489716950 = 25842137 := atRank (off := 16913) (val := 25839438) b467 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_46 : Nat.primeCounting' 495253265 = 26118831 := atRank (off := 163640) (val := 26116132) b472 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_47 : Nat.primeCounting' 500510451 = 26381366 := atRank (off := 170803) (val := 26378667) b477 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_48 : Nat.primeCounting' 505498616 = 26629804 := atRank (off := 43456) (val := 26627105) b482 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_49 : Nat.primeCounting' 510218938 = 26865144 := atRank (off := 306473) (val := 26862445) b486 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_50 : Nat.primeCounting' 514690398 = 27087750 := atRank (off := 445059) (val := 27085051) b490 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_51 : Nat.primeCounting' 518919912 = 27298778 := atRank (off := 462672) (val := 27296079) b494 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_52 : Nat.primeCounting' 522929444 = 27498471 := atRank (off := 370294) (val := 27495772) b498 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_53 : Nat.primeCounting' 526723611 = 27687463 := atRank (off := 170233) (val := 27684764) b502 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_54 : Nat.primeCounting' 530314459 = 27866422 := atRank (off := 392799) (val := 27863723) b505 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_55 : Nat.primeCounting' 533714680 = 28035501 := atRank (off := 520052) (val := 28032802) b508 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_56 : Nat.primeCounting' 536927181 = 28195572 := atRank (off := 29158) (val := 28192873) b512 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_57 : Nat.primeCounting' 539968530 = 28346839 := atRank (off := 501261) (val := 28344140) b514 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_58 : Nat.primeCounting' 542842603 = 28489579 := atRank (off := 365439) (val := 28486880) b517 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_59 : Nat.primeCounting' 545554663 = 28624202 := atRank (off := 148611) (val := 28621503) b520 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_60 : Nat.primeCounting' 548112500 = 28751492 := atRank (off := 378958) (val := 28748793) b522 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_61 : Nat.primeCounting' 550531010 = 28871851 := atRank (off := 15355) (val := 28869152) b525 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_62 : Nat.primeCounting' 552817831 = 28985650 := atRank (off := 110193) (val := 28982951) b527 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_63 : Nat.primeCounting' 554980012 = 29092973 := atRank (off := 142712) (val := 29090274) b529 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_64 : Nat.primeCounting' 557019149 = 29194199 := atRank (off := 113708) (val := 29191500) b531 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_65 : Nat.primeCounting' 558942443 = 29289789 := atRank (off := 26783) (val := 29287090) b533 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_66 : Nat.primeCounting' 560758653 = 29379878 := atRank (off := 410602) (val := 29377179) b534 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_67 : Nat.primeCounting' 562470344 = 29464888 := atRank (off := 217876) (val := 29462189) b536 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_68 : Nat.primeCounting' 564085534 = 29545025 := atRank (off := 501185) (val := 29542326) b537 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_69 : Nat.primeCounting' 565608137 = 29620466 := atRank (off := 213914) (val := 29617767) b539 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_70 : Nat.primeCounting' 567041516 = 29691619 := atRank (off := 406318) (val := 29688920) b540 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_71 : Nat.primeCounting' 568393423 = 29758692 := atRank (off := 33699) (val := 29755993) b542 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_72 : Nat.primeCounting' 569667810 = 29821917 := atRank (off := 146607) (val := 29819218) b543 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_73 : Nat.primeCounting' 570869085 = 29881328 := atRank (off := 222958) (val := 29878629) b544 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_74 : Nat.primeCounting' 571997894 = 29937302 := atRank (off := 263077) (val := 29934603) b545 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_75 : Nat.primeCounting' 573061400 = 29990161 := atRank (off := 270544) (val := 29987462) b546 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_76 : Nat.primeCounting' 574065721 = 30039995 := atRank (off := 248418) (val := 30037296) b547 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_77 : Nat.primeCounting' 575012567 = 30086937 := atRank (off := 197555) (val := 30084238) b548 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_78 : Nat.primeCounting' 575904465 = 30131082 := atRank (off := 119218) (val := 30128383) b549 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_79 : Nat.primeCounting' 576743220 = 30172759 := atRank (off := 14310) (val := 30170060) b550 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_80 : Nat.primeCounting' 577535083 = 30211988 := atRank (off := 410241) (val := 30209289) b550 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_81 : Nat.primeCounting' 578280434 = 30248850 := atRank (off := 258631) (val := 30246151) b551 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_82 : Nat.primeCounting' 578980812 = 30283549 := atRank (off := 84534) (val := 30280850) b552 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_83 : Nat.primeCounting' 579640093 = 30316350 := atRank (off := 414174) (val := 30313651) b552 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_84 : Nat.primeCounting' 580263312 = 30347157 := atRank (off := 201498) (val := 30344458) b553 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_85 : Nat.primeCounting' 580848645 = 30376276 := atRank (off := 494164) (val := 30373577) b553 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_86 : Nat.primeCounting' 581401906 = 30403507 := atRank (off := 246509) (val := 30400808) b554 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_87 : Nat.primeCounting' 581919295 = 30429232 := atRank (off := 505203) (val := 30426533) b554 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_88 : Nat.primeCounting' 582408070 = 30453463 := atRank (off := 225305) (val := 30450764) b555 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_89 : Nat.primeCounting' 582868459 = 30476350 := atRank (off := 455499) (val := 30473651) b555 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_90 : Nat.primeCounting' 583303312 = 30497903 := atRank (off := 148640) (val := 30495204) b556 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_91 : Nat.primeCounting' 583712819 = 30518344 := atRank (off := 353393) (val := 30515645) b556 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_92 : Nat.primeCounting' 584101198 = 30537488 := atRank (off := 23297) (val := 30534789) b557 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_93 : Nat.primeCounting' 584464934 = 30555391 := atRank (off := 205165) (val := 30552692) b557 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_94 : Nat.primeCounting' 584805091 = 30572340 := atRank (off := 375243) (val := 30569641) b557 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_95 : Nat.primeCounting' 585127122 = 30588171 := atRank (off := 11973) (val := 30585472) b558 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_96 : Nat.primeCounting' 585427911 = 30603037 := atRank (off := 162367) (val := 30600338) b558 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_97 : Nat.primeCounting' 585710365 = 30617158 := atRank (off := 303594) (val := 30614459) b558 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_98 : Nat.primeCounting' 585978664 = 30630334 := atRank (off := 437744) (val := 30627635) b558 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_99 : Nat.primeCounting' 586229008 = 30642651 := atRank (off := 38630) (val := 30639952) b559 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_100 : Nat.primeCounting' 586463031 = 30654240 := atRank (off := 155641) (val := 30651541) b559 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_101 : Nat.primeCounting' 586683222 = 30665262 := atRank (off := 265737) (val := 30662563) b559 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_102 : Nat.primeCounting' 586892640 = 30675615 := atRank (off := 370446) (val := 30672916) b559 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_103 : Nat.primeCounting' 587089347 = 30685320 := atRank (off := 468799) (val := 30682621) b559 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_104 : Nat.primeCounting' 587273742 = 30694397 := atRank (off := 36711) (val := 30691698) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_105 : Nat.primeCounting' 587446205 = 30702991 := atRank (off := 122942) (val := 30700292) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_106 : Nat.primeCounting' 587609491 = 30711116 := atRank (off := 204585) (val := 30708417) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_107 : Nat.primeCounting' 587763866 = 30718699 := atRank (off := 281773) (val := 30716000) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_108 : Nat.primeCounting' 587907943 = 30725858 := atRank (off := 353811) (val := 30723159) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_109 : Nat.primeCounting' 588043964 = 30732489 := atRank (off := 421822) (val := 30729790) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_110 : Nat.primeCounting' 588169953 = 30738741 := atRank (off := 484816) (val := 30736042) b560 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_111 : Nat.primeCounting' 588288741 = 30744604 := atRank (off := 19924) (val := 30741905) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_112 : Nat.primeCounting' 588400138 = 30750134 := atRank (off := 75623) (val := 30747435) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_113 : Nat.primeCounting' 588505208 = 30755347 := atRank (off := 128158) (val := 30752648) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_114 : Nat.primeCounting' 588604255 = 30760158 := atRank (off := 177681) (val := 30757459) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_115 : Nat.primeCounting' 588695664 = 30764642 := atRank (off := 223386) (val := 30761943) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_116 : Nat.primeCounting' 588780860 = 30768857 := atRank (off := 265984) (val := 30766158) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_117 : Nat.primeCounting' 588860945 = 30772845 := atRank (off := 306026) (val := 30770146) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_118 : Nat.primeCounting' 588936717 = 30776648 := atRank (off := 343912) (val := 30773949) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_119 : Nat.primeCounting' 589008974 = 30780275 := atRank (off := 380041) (val := 30777576) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_120 : Nat.primeCounting' 589077887 = 30783684 := atRank (off := 414497) (val := 30780985) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_121 : Nat.primeCounting' 589142658 = 30786912 := atRank (off := 446883) (val := 30784213) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_122 : Nat.primeCounting' 589203990 = 30790005 := atRank (off := 477549) (val := 30787306) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_123 : Nat.primeCounting' 589262757 = 30792931 := atRank (off := 506932) (val := 30790232) b561 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_124 : Nat.primeCounting' 589318351 = 30795688 := atRank (off := 10443) (val := 30792989) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_125 : Nat.primeCounting' 589370734 = 30798242 := atRank (off := 36635) (val := 30795543) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_126 : Nat.primeCounting' 589419260 = 30800678 := atRank (off := 60898) (val := 30797979) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_127 : Nat.primeCounting' 589465544 = 30802981 := atRank (off := 84040) (val := 30800282) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_128 : Nat.primeCounting' 589509301 = 30805129 := atRank (off := 105918) (val := 30802430) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_129 : Nat.primeCounting' 589550113 = 30807142 := atRank (off := 126324) (val := 30804443) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_130 : Nat.primeCounting' 589588360 = 30809072 := atRank (off := 145448) (val := 30806373) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_131 : Nat.primeCounting' 589625030 = 30810849 := atRank (off := 163783) (val := 30808150) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_132 : Nat.primeCounting' 589658793 = 30812526 := atRank (off := 180664) (val := 30809827) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_133 : Nat.primeCounting' 589690656 = 30814112 := atRank (off := 196596) (val := 30811413) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_134 : Nat.primeCounting' 589720790 = 30815612 := atRank (off := 211663) (val := 30812913) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_135 : Nat.primeCounting' 589749290 = 30817013 := atRank (off := 225913) (val := 30814314) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_136 : Nat.primeCounting' 589775909 = 30818355 := atRank (off := 239222) (val := 30815656) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_137 : Nat.primeCounting' 589801407 = 30819603 := atRank (off := 251971) (val := 30816904) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_138 : Nat.primeCounting' 589825119 = 30820816 := atRank (off := 263827) (val := 30818117) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_139 : Nat.primeCounting' 589848166 = 30821966 := atRank (off := 275351) (val := 30819267) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_140 : Nat.primeCounting' 589870016 = 30823072 := atRank (off := 286276) (val := 30820373) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_141 : Nat.primeCounting' 589891030 = 30824117 := atRank (off := 296783) (val := 30821418) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_142 : Nat.primeCounting' 589910885 = 30825104 := atRank (off := 306710) (val := 30822405) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_143 : Nat.primeCounting' 589929638 = 30826029 := atRank (off := 316087) (val := 30823330) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_144 : Nat.primeCounting' 589947213 = 30826918 := atRank (off := 324874) (val := 30824219) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_145 : Nat.primeCounting' 589964104 = 30827728 := atRank (off := 333320) (val := 30825029) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_146 : Nat.primeCounting' 589979494 = 30828518 := atRank (off := 341015) (val := 30825819) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_147 : Nat.primeCounting' 589994504 = 30829264 := atRank (off := 348520) (val := 30826565) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_148 : Nat.primeCounting' 590008678 = 30830004 := atRank (off := 355607) (val := 30827305) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_149 : Nat.primeCounting' 590022738 = 30830676 := atRank (off := 362637) (val := 30827977) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_150 : Nat.primeCounting' 590035506 = 30831303 := atRank (off := 369021) (val := 30828604) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_151 : Nat.primeCounting' 590047419 = 30831879 := atRank (off := 374977) (val := 30829180) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_152 : Nat.primeCounting' 590058363 = 30832426 := atRank (off := 380449) (val := 30829727) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_153 : Nat.primeCounting' 590068756 = 30832947 := atRank (off := 385646) (val := 30830248) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_154 : Nat.primeCounting' 590078655 = 30833442 := atRank (off := 390595) (val := 30830743) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_155 : Nat.primeCounting' 590088060 = 30833913 := atRank (off := 395298) (val := 30831214) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_156 : Nat.primeCounting' 590097009 = 30834362 := atRank (off := 399772) (val := 30831663) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_157 : Nat.primeCounting' 590105540 = 30834751 := atRank (off := 404038) (val := 30832052) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_158 : Nat.primeCounting' 590112931 = 30835113 := atRank (off := 407733) (val := 30832414) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_159 : Nat.primeCounting' 590119809 = 30835476 := atRank (off := 411172) (val := 30832777) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_160 : Nat.primeCounting' 590126706 = 30835800 := atRank (off := 414621) (val := 30833101) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_161 : Nat.primeCounting' 590132862 = 30836110 := atRank (off := 417699) (val := 30833411) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_162 : Nat.primeCounting' 590138752 = 30836402 := atRank (off := 420644) (val := 30833703) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_163 : Nat.primeCounting' 590144300 = 30836678 := atRank (off := 423418) (val := 30833979) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_164 : Nat.primeCounting' 590149544 = 30836924 := atRank (off := 426040) (val := 30834225) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_165 : Nat.primeCounting' 590154218 = 30837159 := atRank (off := 428377) (val := 30834460) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_166 : Nat.primeCounting' 590158683 = 30837381 := atRank (off := 430609) (val := 30834682) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_167 : Nat.primeCounting' 590162901 = 30837602 := atRank (off := 432718) (val := 30834903) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_168 : Nat.primeCounting' 590167100 = 30837814 := atRank (off := 434818) (val := 30835115) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_169 : Nat.primeCounting' 590171128 = 30838010 := atRank (off := 436832) (val := 30835311) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_170 : Nat.primeCounting' 590174852 = 30838202 := atRank (off := 438694) (val := 30835503) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_171 : Nat.primeCounting' 590178500 = 30838374 := atRank (off := 440518) (val := 30835675) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_172 : Nat.primeCounting' 590181768 = 30838531 := atRank (off := 442152) (val := 30835832) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_173 : Nat.primeCounting' 590184751 = 30838680 := atRank (off := 443643) (val := 30835981) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_174 : Nat.primeCounting' 590187582 = 30838821 := atRank (off := 445059) (val := 30836122) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_175 : Nat.primeCounting' 590190261 = 30838962 := atRank (off := 446398) (val := 30836263) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_176 : Nat.primeCounting' 590192940 = 30839092 := atRank (off := 447738) (val := 30836393) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_177 : Nat.primeCounting' 590195410 = 30839210 := atRank (off := 448973) (val := 30836511) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_178 : Nat.primeCounting' 590197652 = 30839312 := atRank (off := 450094) (val := 30836613) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_179 : Nat.primeCounting' 590199590 = 30839404 := atRank (off := 451063) (val := 30836705) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_180 : Nat.primeCounting' 590201338 = 30839496 := atRank (off := 451937) (val := 30836797) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_181 : Nat.primeCounting' 590203086 = 30839590 := atRank (off := 452811) (val := 30836891) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_182 : Nat.primeCounting' 590204872 = 30839681 := atRank (off := 453704) (val := 30836982) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_183 : Nat.primeCounting' 590206601 = 30839773 := atRank (off := 454568) (val := 30837074) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_184 : Nat.primeCounting' 590208349 = 30839863 := atRank (off := 455442) (val := 30837164) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_185 : Nat.primeCounting' 590210059 = 30839952 := atRank (off := 456297) (val := 30837253) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_186 : Nat.primeCounting' 590211750 = 30840038 := atRank (off := 457143) (val := 30837339) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_187 : Nat.primeCounting' 590213384 = 30840115 := atRank (off := 457960) (val := 30837416) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_188 : Nat.primeCounting' 590214847 = 30840189 := atRank (off := 458691) (val := 30837490) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_189 : Nat.primeCounting' 590216253 = 30840268 := atRank (off := 459394) (val := 30837569) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_190 : Nat.primeCounting' 590217754 = 30840344 := atRank (off := 460145) (val := 30837645) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_191 : Nat.primeCounting' 590219198 = 30840417 := atRank (off := 460867) (val := 30837718) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_192 : Nat.primeCounting' 590220585 = 30840488 := atRank (off := 461560) (val := 30837789) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_193 : Nat.primeCounting' 590221934 = 30840546 := atRank (off := 462235) (val := 30837847) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_194 : Nat.primeCounting' 590223036 = 30840607 := atRank (off := 462786) (val := 30837908) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_195 : Nat.primeCounting' 590224195 = 30840658 := atRank (off := 463365) (val := 30837959) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_196 : Nat.primeCounting' 590225164 = 30840701 := atRank (off := 463850) (val := 30838002) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_197 : Nat.primeCounting' 590225981 = 30840745 := atRank (off := 464258) (val := 30838046) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_198 : Nat.primeCounting' 590226817 = 30840791 := atRank (off := 464676) (val := 30838092) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_199 : Nat.primeCounting' 590227691 = 30840829 := atRank (off := 465113) (val := 30838130) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_200 : Nat.primeCounting' 590228413 = 30840867 := atRank (off := 465474) (val := 30838168) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_201 : Nat.primeCounting' 590229135 = 30840901 := atRank (off := 465835) (val := 30838202) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_202 : Nat.primeCounting' 590229781 = 30840930 := atRank (off := 466158) (val := 30838231) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_203 : Nat.primeCounting' 590230332 = 30840953 := atRank (off := 466434) (val := 30838254) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_204 : Nat.primeCounting' 590230769 = 30840976 := atRank (off := 466652) (val := 30838277) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_205 : Nat.primeCounting' 590231206 = 30840999 := atRank (off := 466871) (val := 30838300) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_206 : Nat.primeCounting' 590231643 = 30841018 := atRank (off := 467089) (val := 30838319) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_207 : Nat.primeCounting' 590232004 = 30841041 := atRank (off := 467270) (val := 30838342) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_208 : Nat.primeCounting' 590232441 = 30841060 := atRank (off := 467488) (val := 30838361) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_209 : Nat.primeCounting' 590232802 = 30841074 := atRank (off := 467669) (val := 30838375) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_210 : Nat.primeCounting' 590233068 = 30841089 := atRank (off := 467802) (val := 30838390) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_211 : Nat.primeCounting' 590233353 = 30841107 := atRank (off := 467944) (val := 30838408) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_212 : Nat.primeCounting' 590233695 = 30841121 := atRank (off := 468115) (val := 30838422) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_213 : Nat.primeCounting' 590233961 = 30841138 := atRank (off := 468248) (val := 30838439) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_214 : Nat.primeCounting' 590234284 = 30841152 := atRank (off := 468410) (val := 30838453) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_215 : Nat.primeCounting' 590234550 = 30841169 := atRank (off := 468543) (val := 30838470) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_216 : Nat.primeCounting' 590234873 = 30841184 := atRank (off := 468704) (val := 30838485) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_217 : Nat.primeCounting' 590235158 = 30841202 := atRank (off := 468847) (val := 30838503) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_218 : Nat.primeCounting' 590235500 = 30841221 := atRank (off := 469018) (val := 30838522) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_219 : Nat.primeCounting' 590235861 = 30841234 := atRank (off := 469198) (val := 30838535) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_220 : Nat.primeCounting' 590236108 = 30841243 := atRank (off := 469322) (val := 30838544) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_221 : Nat.primeCounting' 590236279 = 30841251 := atRank (off := 469407) (val := 30838552) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_222 : Nat.primeCounting' 590236431 = 30841258 := atRank (off := 469483) (val := 30838559) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_223 : Nat.primeCounting' 590236564 = 30841266 := atRank (off := 469550) (val := 30838567) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_224 : Nat.primeCounting' 590236716 = 30841279 := atRank (off := 469626) (val := 30838580) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_225 : Nat.primeCounting' 590236963 = 30841288 := atRank (off := 469749) (val := 30838589) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_226 : Nat.primeCounting' 590237134 = 30841297 := atRank (off := 469835) (val := 30838598) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_227 : Nat.primeCounting' 590237305 = 30841301 := atRank (off := 469920) (val := 30838602) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_228 : Nat.primeCounting' 590237381 = 30841304 := atRank (off := 469958) (val := 30838605) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_229 : Nat.primeCounting' 590237438 = 30841307 := atRank (off := 469987) (val := 30838608) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_230 : Nat.primeCounting' 590237495 = 30841309 := atRank (off := 470015) (val := 30838610) b562 (by decide) (by decide)
set_option maxRecDepth 250000 in
theorem q19_231 : Nat.primeCounting' 590237533 = 30841310 := atRank (off := 470034) (val := 30838611) b562 (by decide) (by decide)

end ForwardRanks854.Table

/-!
# Certified lower trajectories for the four smallest forward slopes

The forward map and the 850-step target are @Wrosoly's reduction of the
counterexample of Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

namespace W854.Forward

/-- The forward map in the upstream statement. -/
def step (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))

theorem step_mono (k : ℕ) : Monotone (step k) := by
  intro a b hab
  apply max_le_max hab
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473))

theorem step_grows (k a : ℕ) : a ≤ step k a := le_max_left _ _

theorem rank_step {k a b : ℕ} (cap : b ≤ 1748116320732)
    (rank : b ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1) :
    b ≤ step k a := (le_min cap rank).trans (le_max_right _ _)

/-- Successive lower bounds for the values of a monotone forward iteration. -/
def Valid (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, b :: tail => b ≤ step k a ∧ Valid k b tail

/-- The last lower bound in a certificate, including the empty one. -/
def lastFrom : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: tail => lastFrom b tail

theorem follow (k : ℕ) (values : List ℕ) {a start : ℕ} (lower : a ≤ start)
    (valid : Valid k a values) : lastFrom a values ≤ (step k)^[values.length] start := by
  induction values generalizing a start with
  | nil => exact lower
  | cons b tail ih =>
    obtain ⟨next, rest⟩ := valid
    simpa only [lastFrom, List.length_cons, Function.iterate_succ_apply] using
      ih (a := b) (start := step k start) (next.trans (step_mono k lower)) rest

theorem pad (k start n extra : ℕ) : (step k)^[n] start ≤ (step k)^[n+extra] start := by
  induction extra with
  | zero => exact le_rfl
  | succ extra ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact ih.trans (step_grows k _)

theorem certified {k target : ℕ} (values : List ℕ) (valid : Valid k 1 values)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values) :
    target ≤ (step k)^[850] 1 := by
  have h := pad k 1 values.length (850 - values.length)
  rw [Nat.add_sub_of_le length] at h
  exact terminal.trans ((follow k values (a := 1) (start := 1) le_rfl valid).trans h)

end W854.Forward

/-!
# Turn a finite list of prime-count lower bounds into an 850-step trajectory

The signed proof uses the strict prime-count convention of the original forward reduction.
-/

namespace W854.Forward

/-- Each consecutive pair contributes one required lower bound on a strict prime count. -/
def requirements (k : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | a, b :: tail => (k * (a + 1322164) - 20868473, b - 1) :: requirements k b tail

/-- A pointwise lower bound supplied by a certified rank table. -/
def LowerRanks (pairs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ pairs, q.2 ≤ Nat.primeCounting' q.1

/-- Conjunction form of the lower-rank table, suitable for assembling concrete kernel proofs. -/
def AllRanks : List (ℕ × ℕ) → Prop
  | [] => True
  | q :: tail => q.2 ≤ Nat.primeCounting' q.1 ∧ AllRanks tail

theorem allRanks_sound {pairs : List (ℕ × ℕ)} (checked : AllRanks pairs) : LowerRanks pairs := by
  induction pairs with
  | nil => simp [LowerRanks]
  | cons q tail ih =>
    intro row hr
    obtain rfl | hm := List.mem_cons.mp hr
    · exact checked.1
    · exact ih checked.2 row hm

theorem fromRanks (k : ℕ) (values : List ℕ) {a : ℕ}
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (counts : LowerRanks (requirements k a values)) : Valid k a values := by
  induction values generalizing a with
  | nil => trivial
  | cons b tail ih =>
    have cap : b ≤ 1748116320732 :=
      of_decide_eq_true (List.all_eq_true.mp bounded b (List.mem_cons_self ..))
    have sub : b - 1 ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) := by
      exact counts _ (List.mem_cons_self ..)
    refine ⟨rank_step cap (by omega), ih ?_ ?_⟩
    · apply List.all_eq_true.mpr
      intro j hj
      exact List.all_eq_true.mp bounded j (List.mem_cons_of_mem _ hj)
    · intro q hq
      exact counts q (List.mem_cons_of_mem _ hq)

theorem certifiedRanks {k target : ℕ} (values : List ℕ) (pairs : List (ℕ × ℕ))
    (shape : requirements k 1 values = pairs)
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values)
    (counts : LowerRanks pairs) : target ≤ (step k)^[850] 1 := by
  rw [← shape] at counts
  exact certified values (fromRanks k values bounded counts) length terminal

end W854.Forward

/-!
# Four certified forward trajectories for OEIS A247824

The registered reduction of @Wrosoly splits the counterexample of Khai-Hoan
Nguyen-Dang to Zhi-Wei Sun's conjecture into four consecutive slope bands.
For each slope in the first band, the exact rank table supplies every increment.
The monotonicity of the forward map extends each trajectory to 850 steps.
-/

namespace W854.Assembly
open W854.Forward ForwardRanks854.Table

def values18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,4018400,4408772,4795174,5175894,5549399,5914513,6270331,6615541,6949593,7272284,7582965,7881421,8167804,8441845,8703395,8952790,9190410,9416325,9631079,9834819,10028101,10210545,10383387,10546567,10700408,10845642,10982165,11110892,11231965,11345968,11453129,11553759,11648356,11737173,11820420,11898676,11971929,12040612,12104940,12165041,12221413,12274277,12323951,12370453,12413860,12454515,12492602,12528094,12561276,12592412,12621407,12648616,12674046,12697873,12720228,12741072,12760518,12778608,12795600,12811352,12825988,12839650,12852294,12864141,12875159,12885448,12895231,12904347,12912844,12920871,12928329,12935340,12941805,12947827,12953443,12958717,12963697,12968340,12972686,12976705,12980412,12983933,12987225,12990261,12993085,12995745,12998264,13000610,13002814,13004928,13006887,13008738,13010443,13012024,13013526,13014929,13016250,13017494,13018673,13019752,13020755,13021686,13022552,13023360,13024126,13024857,13025498,13026105,13026681,13027240,13027754,13028230,13028683,13029087,13029455,13029802,13030118,13030417,13030696,13030939,13031175,13031411,13031628,13031820,13032001,13032170,13032335,13032485,13032636,13032783,13032927,13033061,13033180,13033290,13033394,13033499,13033597,13033695,13033786,13033872,13033963,13034051,13034137,13034218,13034285,13034355,13034421,13034483,13034544,13034600,13034658,13034712,13034758,13034800,13034827,13034852,13034882,13034904,13034920,13034934,13034948,13034960,13034970,13034976,13034980,13034983,13034988,13034991,13034994,13034998,13035001,13035003,13035005,13035007,13035010,13035014,13035016,13035018,13035021,13035024,13035030,13035033,13035037,13035042,13035051,13035061,13035072,13035083,13035090,13035097,13035105,13035115,13035126,13035139,13035153,13035164,13035182,13035204,13035221,13035236,13035254,13035272,13035288,13035309,13035333,13035364,13035390,13035414,13035431,13035446,13035458,13035474,13035484,13035499,13035518,13035533,13035547,13035567,13035584,13035597,13035608,13035615,13035617]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts18 : AllRanks (requirements 18 1 values18) :=
  ⟨
    q18_1.ge, q18_2.ge, q18_3.ge, q18_4.ge, q18_5.ge, q18_6.ge, q18_7.ge, q18_8.ge, q18_9.ge, q18_10.ge, q18_11.ge, q18_12.ge,
    q18_13.ge, q18_14.ge, q18_15.ge, q18_16.ge, q18_17.ge, q18_18.ge, q18_19.ge, q18_20.ge, q18_21.ge, q18_22.ge, q18_23.ge, q18_24.ge,
    q18_25.ge, q18_26.ge, q18_27.ge, q18_28.ge, q18_29.ge, q18_30.ge, q18_31.ge, q18_32.ge, q18_33.ge, q18_34.ge, q18_35.ge, q18_36.ge,
    q18_37.ge, q18_38.ge, q18_39.ge, q18_40.ge, q18_41.ge, q18_42.ge, q18_43.ge, q18_44.ge, q18_45.ge, q18_46.ge, q18_47.ge, q18_48.ge,
    q18_49.ge, q18_50.ge, q18_51.ge, q18_52.ge, q18_53.ge, q18_54.ge, q18_55.ge, q18_56.ge, q18_57.ge, q18_58.ge, q18_59.ge, q18_60.ge,
    q18_61.ge, q18_62.ge, q18_63.ge, q18_64.ge, q18_65.ge, q18_66.ge, q18_67.ge, q18_68.ge, q18_69.ge, q18_70.ge, q18_71.ge, q18_72.ge,
    q18_73.ge, q18_74.ge, q18_75.ge, q18_76.ge, q18_77.ge, q18_78.ge, q18_79.ge, q18_80.ge, q18_81.ge, q18_82.ge, q18_83.ge, q18_84.ge,
    q18_85.ge, q18_86.ge, q18_87.ge, q18_88.ge, q18_89.ge, q18_90.ge, q18_91.ge, q18_92.ge, q18_93.ge, q18_94.ge, q18_95.ge, q18_96.ge,
    q18_97.ge, q18_98.ge, q18_99.ge, q18_100.ge, q18_101.ge, q18_102.ge, q18_103.ge, q18_104.ge, q18_105.ge, q18_106.ge, q18_107.ge, q18_108.ge,
    q18_109.ge, q18_110.ge, q18_111.ge, q18_112.ge, q18_113.ge, q18_114.ge, q18_115.ge, q18_116.ge, q18_117.ge, q18_118.ge, q18_119.ge, q18_120.ge,
    q18_121.ge, q18_122.ge, q18_123.ge, q18_124.ge, q18_125.ge, q18_126.ge, q18_127.ge, q18_128.ge, q18_129.ge, q18_130.ge, q18_131.ge, q18_132.ge,
    q18_133.ge, q18_134.ge, q18_135.ge, q18_136.ge, q18_137.ge, q18_138.ge, q18_139.ge, q18_140.ge, q18_141.ge, q18_142.ge, q18_143.ge, q18_144.ge,
    q18_145.ge, q18_146.ge, q18_147.ge, q18_148.ge, q18_149.ge, q18_150.ge, q18_151.ge, q18_152.ge, q18_153.ge, q18_154.ge, q18_155.ge, q18_156.ge,
    q18_157.ge, q18_158.ge, q18_159.ge, q18_160.ge, q18_161.ge, q18_162.ge, q18_163.ge, q18_164.ge, q18_165.ge, q18_166.ge, q18_167.ge, q18_168.ge,
    q18_169.ge, q18_170.ge, q18_171.ge, q18_172.ge, q18_173.ge, q18_174.ge, q18_175.ge, q18_176.ge, q18_177.ge, q18_178.ge, q18_179.ge, q18_180.ge,
    q18_181.ge, q18_182.ge, q18_183.ge, q18_184.ge, q18_185.ge, q18_186.ge, q18_187.ge, q18_188.ge, q18_189.ge, q18_190.ge, q18_191.ge, q18_192.ge,
    q18_193.ge, q18_194.ge, q18_195.ge, q18_196.ge, q18_197.ge, q18_198.ge, q18_199.ge, q18_200.ge, q18_201.ge, q18_202.ge, q18_203.ge, q18_204.ge,
    q18_205.ge, q18_206.ge, q18_207.ge, q18_208.ge, q18_209.ge, q18_210.ge, q18_211.ge, q18_212.ge, q18_213.ge, q18_214.ge, q18_215.ge, q18_216.ge,
    q18_217.ge, q18_218.ge, q18_219.ge, q18_220.ge, q18_221.ge, q18_222.ge, q18_223.ge, q18_224.ge, q18_225.ge, q18_226.ge, q18_227.ge, q18_228.ge,
    q18_229.ge, q18_230.ge, q18_231.ge, q18_232.ge, q18_233.ge, q18_234.ge, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=
  certified values18 (fromRanks 18 values18 (by decide +kernel) (allRanks_sound counts18))
    (by decide +kernel) (by decide +kernel)

def values19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4578711,5285243,6014968,6763131,7525341,8297560,9075281,9855485,10634314,11408567,12175328,12932412,13677715,14408831,15124319,15822333,16502083,17162634,17802764,18422342,19020823,19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931,25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28751493,28871852,28985651,29092974,29194200,29289790,29379879,29464889,29545026,29620467,29691620,29758693,29821918,29881329,29937303,29990162,30039996,30086938,30131083,30172760,30211989,30248851,30283550,30316351,30347158,30376277,30403508,30429233,30453464,30476351,30497904,30518345,30537489,30555392,30572341,30588172,30603038,30617159,30630335,30642652,30654241,30665263,30675616,30685321,30694398,30702992,30711117,30718700,30725859,30732490,30738742,30744605,30750135,30755348,30760159,30764643,30768858,30772846,30776649,30780276,30783685,30786913,30790006,30792932,30795689,30798243,30800679,30802982,30805130,30807143,30809073,30810850,30812527,30814113,30815613,30817014,30818356,30819604,30820817,30821967,30823073,30824118,30825105,30826030,30826919,30827729,30828519,30829265,30830005,30830677,30831304,30831880,30832427,30832948,30833443,30833914,30834363,30834752,30835114,30835477,30835801,30836111,30836403,30836679,30836925,30837160,30837382,30837603,30837815,30838011,30838203,30838375,30838532,30838681,30838822,30838963,30839093,30839211,30839313,30839405,30839497,30839591,30839682,30839774,30839864,30839953,30840039,30840116,30840190,30840269,30840345,30840418,30840489,30840547,30840608,30840659,30840702,30840746,30840792,30840830,30840868,30840902,30840931,30840954,30840977,30841000,30841019,30841042,30841061,30841075,30841090,30841108,30841122,30841139,30841153,30841170,30841185,30841203,30841222,30841235,30841244,30841252,30841259,30841267,30841280,30841289,30841298,30841302,30841305,30841308,30841310,30841311]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts19 : AllRanks (requirements 19 1 values19) :=
  ⟨
    q19_1.ge, q19_2.ge, q19_3.ge, q19_4.ge, q19_5.ge, q19_6.ge, q19_7.ge, q19_8.ge, q19_9.ge, q19_10.ge, q19_11.ge, q19_12.ge,
    q19_13.ge, q19_14.ge, q19_15.ge, q19_16.ge, q19_17.ge, q19_18.ge, q19_19.ge, q19_20.ge, q19_21.ge, q19_22.ge, q19_23.ge, q19_24.ge,
    q19_25.ge, q19_26.ge, q19_27.ge, q19_28.ge, q19_29.ge, q19_30.ge, q19_31.ge, q19_32.ge, q19_33.ge, q19_34.ge, q19_35.ge, q19_36.ge,
    q19_37.ge, q19_38.ge, q19_39.ge, q19_40.ge, q19_41.ge, q19_42.ge, q19_43.ge, q19_44.ge, q19_45.ge, q19_46.ge, q19_47.ge, q19_48.ge,
    q19_49.ge, q19_50.ge, q19_51.ge, q19_52.ge, q19_53.ge, q19_54.ge, q19_55.ge, q19_56.ge, q19_57.ge, q19_58.ge, q19_59.ge, q19_60.ge,
    q19_61.ge, q19_62.ge, q19_63.ge, q19_64.ge, q19_65.ge, q19_66.ge, q19_67.ge, q19_68.ge, q19_69.ge, q19_70.ge, q19_71.ge, q19_72.ge,
    q19_73.ge, q19_74.ge, q19_75.ge, q19_76.ge, q19_77.ge, q19_78.ge, q19_79.ge, q19_80.ge, q19_81.ge, q19_82.ge, q19_83.ge, q19_84.ge,
    q19_85.ge, q19_86.ge, q19_87.ge, q19_88.ge, q19_89.ge, q19_90.ge, q19_91.ge, q19_92.ge, q19_93.ge, q19_94.ge, q19_95.ge, q19_96.ge,
    q19_97.ge, q19_98.ge, q19_99.ge, q19_100.ge, q19_101.ge, q19_102.ge, q19_103.ge, q19_104.ge, q19_105.ge, q19_106.ge, q19_107.ge, q19_108.ge,
    q19_109.ge, q19_110.ge, q19_111.ge, q19_112.ge, q19_113.ge, q19_114.ge, q19_115.ge, q19_116.ge, q19_117.ge, q19_118.ge, q19_119.ge, q19_120.ge,
    q19_121.ge, q19_122.ge, q19_123.ge, q19_124.ge, q19_125.ge, q19_126.ge, q19_127.ge, q19_128.ge, q19_129.ge, q19_130.ge, q19_131.ge, q19_132.ge,
    q19_133.ge, q19_134.ge, q19_135.ge, q19_136.ge, q19_137.ge, q19_138.ge, q19_139.ge, q19_140.ge, q19_141.ge, q19_142.ge, q19_143.ge, q19_144.ge,
    q19_145.ge, q19_146.ge, q19_147.ge, q19_148.ge, q19_149.ge, q19_150.ge, q19_151.ge, q19_152.ge, q19_153.ge, q19_154.ge, q19_155.ge, q19_156.ge,
    q19_157.ge, q19_158.ge, q19_159.ge, q19_160.ge, q19_161.ge, q19_162.ge, q19_163.ge, q19_164.ge, q19_165.ge, q19_166.ge, q19_167.ge, q19_168.ge,
    q19_169.ge, q19_170.ge, q19_171.ge, q19_172.ge, q19_173.ge, q19_174.ge, q19_175.ge, q19_176.ge, q19_177.ge, q19_178.ge, q19_179.ge, q19_180.ge,
    q19_181.ge, q19_182.ge, q19_183.ge, q19_184.ge, q19_185.ge, q19_186.ge, q19_187.ge, q19_188.ge, q19_189.ge, q19_190.ge, q19_191.ge, q19_192.ge,
    q19_193.ge, q19_194.ge, q19_195.ge, q19_196.ge, q19_197.ge, q19_198.ge, q19_199.ge, q19_200.ge, q19_201.ge, q19_202.ge, q19_203.ge, q19_204.ge,
    q19_205.ge, q19_206.ge, q19_207.ge, q19_208.ge, q19_209.ge, q19_210.ge, q19_211.ge, q19_212.ge, q19_213.ge, q19_214.ge, q19_215.ge, q19_216.ge,
    q19_217.ge, q19_218.ge, q19_219.ge, q19_220.ge, q19_221.ge, q19_222.ge, q19_223.ge, q19_224.ge, q19_225.ge, q19_226.ge, q19_227.ge, q19_228.ge,
    q19_229.ge, q19_230.ge, q19_231.ge, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certified values19 (fromRanks 19 values19 (by decide +kernel) (allRanks_sound counts19))
    (by decide +kernel) (by decide +kernel)

end W854.Assembly

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2.H2 :=
  ⟨W854.Assembly.slope18, W854.Assembly.slope19⟩
