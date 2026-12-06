import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Lower bounds for all four slopes of the registered forward barrier. The counterexample is due to Khai-Hoan Nguyen-Dang. The reductions are by @steveDOTdigital, @connoranderson and @Wrosoly. The segmented sieve is due to @tushargupta-hy and the wheel includes the Colton sieve. The Meissel count is credited below. The same 838-cut tables certify the absolute ranks and the interval upper bounds on prime counts. -/

section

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

end

section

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

end ForwardRanks854

end

section

/-!
# Bounded differences in a wider prime-sieve segment

Each adjacent interval has at most 524,286 odd positions. The common sieve
for all these bounded differences can be wider. This reuses the exact sieve
and bit counter of @tushargupta-hy, and the W854 simultaneous rank lemma.
-/

namespace ForwardRanks854.Wide
open H2Masks H2SegT H1P2E

theorem step {A S o t k Y : ℕ} {PL : List ℕ}
    (primes : PrimeList (k-1) PL) (cut : 3 ≤ k)
    (valid : k = Y ∨ (k ≤ Y ∧ Y ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (cap : t-o ≤ 524286) (hot : o ≤ t) (ht : t ≤ S) :
    Fc Y (A+t) = Fc Y (A+o) + intervalCount (segTab A S PL) o t := by
  have rt := Fc_exact (A := A) primes cut valid ht
  have ro := Fc_exact (A := A) primes cut valid (hot.trans ht)
  have divided := H2Query.cnt_split (T := segTab A S PL) (N1 := S) (N2 := S)
    (N3 := t-o) (C := t-o) hot (by omega) ht (hot.trans ht) (le_refl _)
  rw [Nat.mod_mod] at divided
  unfold intervalCount
  rw [Nat.and_two_pow_sub_one_eq_mod,
    ecnt_spec (N := t-o) (Nat.mod_lt _ (Nat.two_pow_pos _)) cap (le_refl _)]
  omega

/-- Validate absolute survivor counts using differences inside a single mask. -/
noncomputable def verify (mask S o c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (t,d) :: rest =>
    decide (o ≤ t ∧ t ≤ S ∧ t-o ≤ 524286 ∧ c + intervalCount mask o t = d) && verify mask S t d rest

theorem verify_correct {A S k Y : ℕ} {PL : List ℕ}
    (primes : PrimeList (k-1) PL) (cut : 3 ≤ k)
    (valid : k = Y ∨ (k ≤ Y ∧ Y ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    {o c : ℕ} (rows : List (ℕ × ℕ))
    (start : Fc Y (A+o) = c)
    (ok : verify (segTab A S PL) S o c rows = true) :
    ∀ p ∈ rows, Fc Y (A+p.1) = p.2 := by
  induction rows generalizing o c with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨t,d⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hot, ht, cap, hc⟩, tail⟩ := ok
    have hnow : Fc Y (A+t) = d := by
      rw [step primes cut valid cap hot ht, start, hc]
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      exact hnow
    · exact ih hnow tail q hq

end ForwardRanks854.Wide

end

section

/-!
# Exact prime counts through 710000

This prefix of the accepted wheel sieve in upstream PR #125387 uses its original
wheel words, offset encoding and correctness proofs. That submission credits
VestigeClub (#30900), Physbuzz (#9315), Daniel Veljjanoski, rleshner and Genbox.
The shortened range covers every lookup for the four A247824 forward slopes.
-/

namespace MSLReuse_ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private def eligibleDivisors : List Nat :=
  (List.range 3201).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
  1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
  1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
  2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 3201 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 3201) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 10240000) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3201 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
private def primeMaskCore (lo len : Nat) : Nat := liveMask 1 lo len

private theorem primeMaskCore_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMaskCore lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMaskCore
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

def primeMask (lo len : Nat) : Nat :=
  if lo = 1 then primeMaskCore 2 (len-1) <<< 1 else primeMaskCore lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 1 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  by_cases h : lo = 1
  · subst lo
    rw [if_pos rfl, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [Nat.not_prime_one]
    | succ i =>
      simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      rw [primeMaskCore_bit (by decide : 2 ≤ 2) (by omega : 2+(len-1) ≤ 10240000)
        (by omega : i < len-1), show 2+i = 1+i.succ by omega]
  · rw [if_neg h]
    exact primeMaskCore_bit (by omega) hhi hi

end MSLReuse_ColtonSieve


/- A small verified population-count table for packed prime flags. -/

namespace ColtonPop

open Finset

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

private lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word%256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256:Nat) = 2^8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | len+1, word => popByte word + popBytes len (word >>> 8)

private lemma popBytes_eq (len word : Nat) :
    popBytes len word = ∑ i ∈ range (8*len), (word.testBit i).toNat := by
  induction len generalizing word with
  | zero => simp [popBytes]
  | succ len ih =>
    rw [popBytes, popByte_eq, ih]
    rw [show 8*(len+1) = 8 + 8*len by omega, sum_range_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

/-- Counts the bits strictly below the given index. -/
def popPrefix (word len : Nat) : Nat :=
  popBytes (len/8) word + popByte ((word >>> (8*(len/8))) % (2^(len%8)))

theorem popPrefix_eq (word len : Nat) :
    popPrefix word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  unfold popPrefix
  rw [popBytes_eq, popByte_eq]
  let base := 8*(len/8)
  let tail := len%8
  have hsum : base+tail=len := by
    dsimp [base,tail]
    omega
  conv_rhs => rw [← hsum, sum_range_add]
  apply congrArg (fun x : Nat => (∑ i ∈ range base, (word.testBit i).toNat) + x)
  rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < tail)]
  rw [show (range 8).filter (fun i => i < tail) = range tail by
    ext i
    rw [mem_filter, mem_range, mem_range]
    dsimp [tail]
    omega]
  have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < tail),
      (((word >>> base) % (2 ^ tail)).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, hi']
  rw [hz, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : i < len % 8 := mem_range.mp hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h, base, Nat.add_comm]

end ColtonPop



namespace WheelTableA10425

def index (n : ℕ) : ℕ := 8*(n/30) + ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16

def number (i : ℕ) : ℕ := 30*(i/8) + ((1021784272097 : ℕ) >>> (5*(i%8)))%32

theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r := by
  unfold index
  rw [Nat.mul_add_div (by decide : 0<30),Nat.mul_add_mod]
  omega

theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j := by
  unfold number
  rw [Nat.mul_add_div (by decide : 0<8),Nat.mul_add_mod]
  omega

theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1) := by
  have tab : ∀ r : Fin 30,
      (index (r.1+1) = index r.1 ∧ (2 ∣ r.1+1 ∨ 3 ∣ r.1+1 ∨ 5 ∣ r.1+1)) ∨
      (index (r.1+1) = index r.1+1 ∧ number (index r.1) = r.1+1) := by decide +kernel
  let q := n/30
  let r := n%30
  have split : n = 30*q+r := (Nat.div_add_mod n 30).symm
  have next : n+1 = 30*q+(r+1) := by omega
  rcases tab ⟨r,Nat.mod_lt _ (by decide)⟩ with ⟨eq,hd⟩ | ⟨eq,hn⟩
  · left
    constructor
    · rw [next,split,shift_index,shift_index,eq]
    · rw [next]
      rcases hd with h|h|h
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 2 ∣ 30) q) h)
      · exact Or.inr (Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 3 ∣ 30) q) h))
      · exact Or.inr (Or.inr (dvd_add (dvd_mul_of_dvd_left (by decide : 5 ∣ 30) q) h))
  · change index (r+1) = index r+1 at eq
    change number (index r) = r+1 at hn
    right
    constructor
    · rw [next,split,shift_index,shift_index,eq]
      omega
    · rw [next,split,shift_index,shift_number,hn]

theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime := by
  intro h
  rcases d with hd|hd|hd
  all_goals rcases (Nat.dvd_prime h).mp hd with e|e <;> omega

theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2) := by
  have t : ∀ r : Fin 30, ((703383147439395582067753010374709520 : ℕ) >>> (4*r.val))%16 ≤ 8 := by decide +kernel
  have a := t ⟨n%30,Nat.mod_lt _ (by decide)⟩
  change ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16 ≤ 8 at a
  have d : n/30 ≤ b/30 := Nat.div_le_div_right h
  unfold index
  omega


private def packet (i : ℕ) : ℕ := (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xe5360ca2f2ae68392e117599e589223849f164000000060e119d9b6d2b6344308218d32405aae522434c0a262c757b01689d1784d8c18ada9c22287ce2405618302abcad593d22770494d45aa5a8614089851b7e355602e1568bf88056a079c742f3ad40648d1c41e22a6502b96248dea735ca8950119f8246c44cbf10b43307a4c570c944ab202cdcdb50238f12cc383dc8219f6264e4c58b42aa71c8b5a4d33f3243e88518d99eb813c26c73811a0e3266581d892d287588f9265aefb72468c83e5081a9654ef17c19b717158214f8cbcc8b37ac18c54bf11453a2b4cb83a13f666e944fd2ef8a154039ff0a3d9554c2ade2dade35656a61e78bd92676aa559dd3bd3d30ce69eeda6eaf31e4fd5f93ddbb67eefdffe else 0xc0ac9a826b8ea04745a05b13c420d3274660c800003caa1aab3e1522a44b5155941180896a816b1474266d7588898f40c0fd888a1336730831c4901c11218e8021d1461b0180d5c788582a4742d9fa08ac312424892d5073110366302a4b01b6614e808d83c6ac476e0092ca50a614a84d62d2a8b9356c319653818c126cd91500ec0f60c2e0615a9d8d2182f54f00931a610461a81828bc61a44c88c2722c760421da13859b2104ac2b029c3d300a508e9861b265682818992787024225d4c8ed84446e5c16cb430300a25c31934e34730e982b129e91006c514dc3dcb142e644e1194e3471a2902ac8f81c5680a1cb59861572ae6c338b14873440319e032c8231e685da127105574a88388099a947a44d060391a67) else (if i < 3 then 0xb5ea99de43851e66c17e55d283d0c0244630d400006ffb7484c511415c0161a8596b4a171c00e2d050c8b409530c0197c9080613a698cd9364b110a844565866253324449301db2f02e6f1008977014780a82150eaae11483817d0c62a472c280308cf9324441912809c930700d06e0bb5812248c845938db21462d1ccc92c1834c29426c92b304002a54cd032bd37e47c008a48aa32e0c518403e1146428903c80a0805a42c4c525021058098e49076a4626448f309c6b2520cf8291bc083730adc5093211c1328a0cb018b1e120a3d629317a25562c022439c28252c20b750b88570ce409c41063206c478c980b50a0560e57012ca8840a61d0780191567e08150c826b36200ad654be00673ca30ca5111855624559 else (if i < 4 then 0xaea8f98a35809d569179525183a4ba244610ac0000a085a952b004238a29c30860982146a41a909532438eb84908c28221601d9188881c45009c16123701604484ac5b842d1522145352a53c102605e80848b24268a1a612c29522ec79b2cb618c242e1ca0180b2f000a50c4409b3230686435c3148061aecd9f8078851140c05b0838296320302808f2981148042391b8914542e144d8ca9445083dddc835014462046a0a352d11286981d9228d5442e88092671216cc88a3421c1634248d2692cf1064001da898452e13c015aa029ca1712421c40b64872222704a9188823548144410652a16061d12c82900406a851a1197b5528e3471023aae20ec48b5c2033c078e91eb4220891108190d51ca1022e8a89109579 else 0xade8897a2a7f9d26917a5291c3b4bd2205d0c00000cef43047663443486d26028088a811e1b0012a5510c8c02022c0ac891af329768430890ae3170184851a5208a1206a1ca2819e99312448f94a163544a8299653818f30800c84c2ac2c522860514324b021ecac44930a9342e04d1800300025c605f3101326344489b0593030404e496acac18010ca0c2543c220472a44ad18459c02a2d9990a4413512ce4bc11c09333800062c820307446154319473a1482016f9b6c2644aa6026910f995300209658580d14c62c8d991c382206c0ee4203a500a45c2ec1c1b220ccd07e91cf0071849c88c30aaf430c54a001148b010c1853c221ac2144a1d1c2680001e821b9016f3606e2e8c05a928c054270445ada2c14a02))) else (if i < 8 then (if i < 6 then 0xa8e7692e207cdca67d6d4e90e368b321c5b0b00000fd1458300a4e80050c95e009b10131a8508b0994855002a48910eb26462401584378051400a1968928a9160a29c448598174e0288dc974060102d140009fa811ca481e5312936166d48418240017e280704258a73380c10941511740005c1450243222442481990c8a34ac18069a41a5152aed22c04239040a65f583b28a342cc109c9ba22404cd08788cbb115a89c0641582a014a717d880e1d122480cb41540212a4f4cf12d1806168b0844aa0a6274e9116480b80032235089a2d9207802074000d0470862cc392a083460e442811ad3b424a48aa826816204c505e00560a24e8c594005f2a50e28daa01c6043284e445529094232cec38ca1c836400401f100 else (if i < 7 then 0xa726d9161979dbc655654e50936cb320c550b0000129c8130c418eb9c218218204627062818a1b02c068d3099728602615b108ce1821a08925594502620674c9520184006ac014582e2412e4a14413303211c248ac1a8b2523081c168930ac6448743c4b7d0413c821851a278231c200599016194288c52a9009a44420906102f01e24a0184541a6165064c071010d1e5528e4c2c02738114494738139111382a4a00b3c08664638c382c12314047c3908ec1225ca988500229b20ea3970c003930646141d817c8907244460c8522841a8a05a12820d006c6c3412250b3300e1d8438a8a5284b57008532344c82daa11110813ae4503502180208849341b60196184788e8858aa046a31781210192342d02a09d0b406c else 0xa6e6d9121d7adc1655664ed0a370ad2045a0a4000156202c18a6c03414144008d2424034614014a79b0a00508ce1a88a1b3572000949802c242484b1061340a8034aa1dd00698851424028808232458c2c1e437011620620e5c32d2b540014869b242a46a4acc2d949851768001003151512a86044c2a2a04060d934cb81160040b96e18e21a056c641181851842aa0cf4116e2a266015130304a120242ca318119a50c4cc8e492989600e8552d9c4243706a130d15606134204eacba4b114aa0412038b032262149d40980d2108f0e842afad04047155c2da8a0148510918121417c4100a8bb014212c0c7812468a43206846022d103602a11d10e63867820d1ec1711645284020919290540a20d50249a370684c158)) else (if i < 9 then 0xa125e8ca04759af619564a90537ca9204570b00001820a00b01a5404212f58801c1162a8c98a0c111106515d83a00a10421018422f005140c9129080a966e054248a32a7548a0810494b29344e60a75a420e0108d113c3499a440c6c90818b9602a4d049409a946404891518968a41a8448599a0141008404e41038c616804c5434211176209101bb921662a38b718220326a4518188a3220486e14e5a14871502113853460144c4202889c0b65324008a80cc061400a8c640350311c08851818d210208b005988e94452ab86b097b221542a5861a393531c8603013080864a2a81803d80b4506502850949411828d25508a8165a8051080619704008d5840fa0851a8347948a20250a2804142a4353566841d82659c1 else (if i < 10 then 0xa1a5f8c60876daf6115f4c50836cac1f8500a40001acd07184210d1841a210e2655410c42b04808c1e90a0072286580240fe207080888441b504538e0c4b40b19d54080141d9252c222889b8934882060069c002168566647022591ba9008099255073084642c0e580b1a8204ae93a901c306162045601252b060091414a9c15072c550d00b284602ad0629108a00240154048c70e218e34769a00a10182a94ad38580226405934050062460a138c3d0074202d985920d94342a394d13091042ec14240182992086c4aacb06bf20a0e98210758a024a08935a391c5326c40488822821a2390cc22833434a809c103628426c38e518f209520af008584823274809c30231140404010803d5a260ce406180072c45c09c2 else 0xa025a8be08779ae61d544a8ff350ac2145d0b00001d7b1ad51590303a8042ad2588570083d0141880c544624841190231204986948e100214ab53a8118120724f98100211636208d1082049c0120cd4703c200308e507a182d9d0040a45a0142307726949a0005135780e4ba1888a822064921c9632a400ee52800a21240ce902cc00c8714a0486543d7920486b90088ca8f132091f9435601212418c308210c32282c92d311a740603048432d0601c8b1cdd0290003e220f64a1a300440459389298a4688581542ec142086400b004a1721888d78011530068424b8983929032040214170a21604cda310420a5128a84602818a04649196cb42307066bc361b411300aa68a04bcf04506460144832a440cc0d04c13a1)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x9c64a885f971d9c5b148498f7338a81ec51094000202848260a0540d03761200a064f051841444025015c0488c078491b70042b406a80c86db4318008a294111710434c4a00842a3095308802792160301e2cc008254292764883108ec1772a608ab410a9a262c00025b851741c0bc510a918d540224864166880426b199506d821108a4b483fe10324011f4031801048c1c0191080330481864402802208a0109d19891416884158116187642dc8383b8b85404b18408258c61c0d0381899844260c44a4b8002750404648a462003022c42c25134448a59d091e2ae026650b1c0a803324000c28805bb044044344346396142158108eb1012c0c4a009ac9c02244cf04932133102801b0118a0514c708e18020244ce1 else (if i < 13 then 0x9f24f8960075db1625614d106374b222c5f0bc00022c0ea8a1409f0a30846076438122024271630102235480540bca8e04458c44ab1ba70903428039c20c194104c48912ac8a632821e302303502008c10413038254468065bc883300210241807075704580692813f0020c40850813b4124140211ea8c10640161c32aab40a0708013418121aa744841043c064e04d2192900220c81931322b056200cdc8135b0004665124a610670ca948809302d62cc9904907794014e80588188836646702188a01814a499d880a43d43081c7310940a3008c07a08a883266264d710411820c208c4002830478285f8802905402e21c5da022a12c4ad0d001503514281e8525a34252cd939809330018a381299eda4310215b88b8 else 0x9b240849ed70d985c146484fe350a51dc4d0900002569300a640002168880e14226440261a39844088e911817c0411c2e94692e9381000f01100d53145a859b39083a34402cc2000cc256488a89402200350a054a602b005172e4109016ab876002ccb120505012040360912a4304a1860ca988d74e24881885d2412c8010cc821993006c1069306a302a44ddb900c8820e0d108008632340c15b608409140cae0288918003100b01082eb0c01442418c072121182c00043a58065066c871051832028291c02d627504a11c3589699250a604e8381284366144491161441e4cd220a48a63480bd0013a49a43e244414a30256500050c59083406860816100b27548a2034c8e484326020a688c20c022c0898500c30720)) else (if i < 15 then 0x9963f851f27059e5c949478f3354a71f45109800027f9084c5a209601c60a0409282250b166c041a5ac19c30a000ad100901408a486a02678164040da0d0928d244e40050a271a17008120c041230468242100d713002800a609ff9546c459f109123e4108902913100060a410cdc8803042020500cb60ba1764a8448a55234048218e02841d27425d10d0202c644c600c49e10662008165101c8330600c3a90069802286dea18881d0146184040728d37a4a0d30872000208d056519004100a008e48a020450cb48bda2600506004c21a2e21632058d48169a054a22408581a3c55048904507b8d25ec0146c252230102b00111962700e214430980171424b4e842630a1064e85051851527201191438d10304e10800 else (if i < 16 then 0x9ca42871f370d9d5b949484fd33ca71f4580a40002a8534aa80914c21404c01b0860a2e946801f0421c20d904bc0a3110848df518199520c2480030401512041d3134d143508b8440b3cb61468080259488011c21d6101eb2a3466b0098b16195146212d48140400647442120ca0248a91a010b3234144d482c0521a6624c9241b33853042b88488010b02060053c105a01688183b892d00050065f09092190168287640988c42880415829a264400218f02c21c21009075801b88214ae05c192cb072c2c88300341a3700056408d41a204a588cc180aa4044e5064a87941108a8b8015223450800880bc11451a4415252008e2600592850ba0031083880c0d79e3464fd550088a144e85504881a024200c57ac20a245 else 0x99a41855e96f1945a147480f7330a71ec540900002d1f51582a9289a0b8d01823c44589021422e3430806c231500900482a9890040d827408f2b426e08c21140876402c9a2003c2c122455da58840c61cc00330104af024640981a0db230ce207950642314c88d02c800a4410c105401aaa320442d3c5aad037602482540a08604845079534322050c841811c00832848003498010768c940450d0807022f46490200a6560111792041461222176d00617432080149904b1658a596140122320444c29908a16224459640253b404822478100b2005060cfa88668e04804130c886322700019f02f103108cd0acc12100106e8454410486646021e941343214c0e126c82aa9638044620a0a2c420434150a1130158a406))) else (if i < 20 then (if i < 18 then 0x98a3b849e16e98d59142458f231c9a1d04d0900002fb080958a605434c402c8135180708609140a4a8028c81a501091505a08d8e98440c120a75059303200202ec9c002e1a40c028cd18c03811c0897650d4a2678c55aa81912526240c128324a4030028cd025202302478605325be5204110bc8e298270a10f11059941048490a8b2a0060e825330109045028e80809f000058840a1181e9d00e2a42d1154080762ac02998808018490d04804b94628c02448c20c4068246819388754409189806d2612840877084507442000fa136a31366200379242031284711889853602063106804b02100a3d0ac04b00274a90f11019305044096b037080550075811854804288d01610983620200088c961880202b03ed80a0 else (if i < 19 then 0x94a2d81de26ed955c14b46cf43309e1dc4e0ac000323a0a2100e283380cc384580c90391d13654a25048018c2c02a4200c4842855304b0510b802a204cb14a40680846ac18111852270602446a12b08407c20080d0308870a0081c00f532008a4928c22887112ecd30829101060070ee00210860e40480009e8a01a0e0604b13041304200b58ada810088544522028204035468b4093016a491058712014c61487404b2b662e91004a1b104604a04c0270ad14ca18605142b04402a00a09c3836422985902e60b34a038b001868770444c611289313168844019800a7306115450309102aa4d10c02a38412055830a89a34686f0a040192804c84900900128250e8c1243808260061169097e20318258a1c8c22642807 else 0x9b643869f1709995d549478f031ca61f0510b000034b820506da222d33024ca2817a200040118509e8001642b80b08379a15240d00511aa30182c84018cf26640011a10a4cac010444e41b24030302e4434189980624b51543a2963528b046815827008a85e0921d90404038271a380a36c825014b0411200a01639244a504026547808c190028fd8210413d34405418885a854320906a19c200038408d4d8b808474c705489223a04249c82d92b85514068f410bc0904c421d0c382a202823190990a16314240c202883c11e8804cc01421022200468112ae462288d109a091702430380a7105524e8483590893012c811843a09460c02d8941228210e8282c10863c01022522ca20ab440a14b090410c2744d86388c)) else (if i < 21 then 0x94627809d36bd895953f43ce83189c1d44b094000374c18190402a640512ac29130081871049a241c899329b3896044028c0908d25240e000491308e1020fc08ca43003048198c12ee831164e01d021c984646a1518813224500058acb600c22880584421188118c00915b100805247155912908028a241752048244e24810c88030222e4010c16920748c182c400b0b2002588682a1071080983193cd9b6264150c10790d0260c0990014a31008a997485616200850e1011800550a200b932000326a08584260000040e0d8926581572e15814a9a231240948489f0052642104ad0742201c8212c5005a025c2442b08a58253041c1ac084150208a8261294932188c0c381113d6420700748c330102000ae884802446 else (if i < 22 then 0x91a23801d66998558539460ee31ca01d44b0a000039c30a09d0c400412454c2180991802158250b882100514046ca1118014220c60ac811080326cc00243490840a415d18005101442eca4401a38034814318a03a9706ce82d084a0077c428c018848b246ee070400111022e80b808e889222289600210847404115011a1063208081fc0a401530ad5900aad00362291c50026141440808e0b601904801090035208608830a481e232004481439a8135104a491ac254830186114891fc0022445d42425096010c45b440b08101e8043c819133000a844c58632800c038a8c1213242aac0681a6695424c542583a284320c180880072d424800040a120c0168b920d01e024106d4d90082191246c471805c0061241c8c1 else 0x95a2981de56f5945c149478f6330a8200520a00003c2d21b443953a838139289a766004535521c0c0344f0e0c8cb0a308ca840c3818a6488d04080860c44a414c048a2913008400012041b42049808993422424205c910828e31889805007324450821384a471041022d10537303246804a94152290780c8a99a6222044e4074801800032009c5880b1d0260094288c2b60080056e083102506834ac89ac944322001dd20434552608878859a1018a087240012d026c419680e08d22cc6900929a20570a20c400490c14c4040bc04093078c2011814234352641ba407208350c083302a48140869cf102898e652a20445845224460358e1808b502a8c408d16aa11424141691010a06463d040ac3086242118b880b910))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then 0x94a2980dd86b58759545478ee30c961b44909c0003eb5212c8504b41843034264582ca832070028900c0073410204578019f2c53002d928b3a86200441100818296408498742a132148a8100d1439926a8490a88e49503009c0908468243285c7a03331911246c98c02083274a7083020b8006249803084b204000e58482dc81108030c248c00a00209020138c184042210d000c3c1544810c12513163463c5018410021c4843a49e8af0008bd4202a307134484dc88a826546864c9416032448680b0826a8156402412d3a98c13ac418001d00636e07830934838258058a1481b1421885124c30310422689a780189160c60013010412008c10b500f2060126108908b8050066500082e2a045c620280b3b0540c8205 else 0x9562f811e46f18f59d41480f8338a91ec4f098000412f82882160041e0d483012e39014208d1cb30bf40800098031019600890e60a112d410800165840ac658e803a032a851780ac2010000c632254645280204222418090602d33089162c0a30124847054838c8222a8cd83915917206011ca82221a200030c348819d1042e4e052240a7560844c0880a81488b1320a44b65448002a49a020000270249073255084050440522253c0208910a03c14a8ad4b0081802746741f90570c2280090102ba100284e4a34a470a11c840001a11083300815892ab1060e80da04266a51360a58608dc2827246ce050428336e8152048101e018e4104900d36340a3d4143832804c208bc00208554a218e3016c054324302802119) else (if i < 26 then 0x9462c805db6c98a5993c464ee320a61ec540a400043abe2110c428041b81a2360c25140831006440c00c100b90216ce818025fb00240884889648e1086044ac326310324906350c18c0222348191801f2548e0014182ac40caa0704b07121102044602da38138e649180192512a6048cc0402942c4310818492a30e4042612c618228a00280141934100157a0830341680b1e01aa58c00287057c23108000c4019118a2425480cca4072920580e17089478c0264043243c22e00620da1d2a00852043106409080308088038200a222429599012488370015d940ce155184088809e18a40a40c7480bd212044118012c4ac0084344693521503a2a432512d00212039d1d1aa0300c0411581c720164e00e44894b005a8a else (if i < 27 then 0x90e217c9ce6958056d35444e7318971c44d0a000046220d8350919036202340290698400ccb928003d860200080059858014284d3102e88870065c9992b7040400e86d48d1b9040601250086004400f0a9880e2a25a495e3402229202424d11156151284c806811581130045d0188902204499850078304760217c1a5800440004d581402906aa38a05906241308f000800f91204a8840001a1b05c4d8f88808b7048041000148b23508d10b08450821e62089433411220a0450100cb066221900921180034a21c850629526664027c973244244b40c4a612033c41904c808282140641c8192194082306390030e5344012a40148a1108096e00040430a030d55281842160554c11010416ae0140d2098412e8a0da412 else 0x95e3081dde6ed995cd4b490fd33ca51fc560b4000488e000a106041426116396168045b24188185328cd4c025490022408a2c22436006294d389878a11422542401134000a64ca018c80514801341a2a2344a2ac940ac832208e094800ad17152051000010b84500ac60014235264088800190062384305508410a010a0ce01ba80152603190d0e60824c8803c091504060a8c34415b8d20c20185da0100308cf009899c04424e00489218010582714111d0190708a53608e6266660443241b28b2020711e486083310a28c11b8c88214a501453a53203a8b4ca890402140a41c0c0e11900a029020a4325206219040ade0f1408e9018a171415a2003a52052902e0e5540028245302841a02d48a060c70f95aa482416))) else (if i < 31 then (if i < 29 then 0x922227e9d16a58455530408e12fc931ac4a09c0004b0a5020982910185128041088a332d4608200380d92700a8cc6b01d00844086520812fa03380c4310b02295500dc0001341052aae0c80015ba20400402c9eb98406691204a3580040a8ca8c01820564670a1520081022c708000a01e074cf142506a8b21e8710f030aa92026a4419183095400d46040a0220488b44c53171c3080242e8a24122740615392481876021d27125500002808a41042b161e820441a0183400a0c04502d217144080398030a050a5923d38f00444e380d00701220a0d0a103582252047874488217412038c08890105062c10b020604300c28ad90502400c2894a80b4a060642407428020248051a459810e42c2290c4a003614c401244 else (if i < 30 then 0x95628805d46ad875753a450ed3109f1d8520980004d76789991c5422b48802a53266202418cb00a00362887ec9369003645c170a290a048e8414120437258a518d809001208c1c0cd1cab2038431c5010123556208f80a743a040c7078414497100264a112048620600086082028008a2c14c31d9341c868ec122d3400061130c9192d10c6408110400505c040878aa8900142ad524047104184c5091921050420511a8816862080254d12d202120a481b18902c402ad0c8038e88606004c7c02b0511e001ec8a0b3024042862595280442048a948a806344a802450b28c1006412e415292614618901935120282188002fc0043a011190190090388244c1a8411434c958dcb6000460620d90b13255280a51882ec004 else 0x8920376dba66176525243fcda2d8911bc480900004ff98034a61e80850a340405189815c80122054200821000242909291b104240cf50018e48244c02029db000506c22cb842910804882983520829600e81a0404b002488612c8061091028594200c78060820cc011510c66868038010209030880d0487200324234078b3911240c641e520cb4048c088b103b1205e0400410d705520835f14a508c2088248818f0185100010980878c106a4038020900272011b3818912504498c18098004020c1095155065020d01a12849130620489034c3851a0818008012310822c5c1805803186143219ca08000a411090ea16660498c4ca022b150e381081020043022453182a1e0044c8a902f08a0484a01101d2014266100)) else (if i < 32 then 0x9422c7f9d86bd8f59941450ed3189f1d8530b40005243d4640d08b40e0c0bc41c023628008624a700205c21821900e810026006998e08142a454630388ac350824554296993284f015830823324860049288841142154a0a320003c0c19483a08d602e41d0d0208050060d0d01691a5180104a10019025800d2a811882622e6440109a1627428c3102080c642060d10a148b00089c925985b10564d00910699600e838a1c20c9240c0c5b4905e0820a811208b5924202c808cca92110286a94108542b10402c4c01900247420197000d061246488bc1682526008c3c41860430ca10149129267208105d038126012495c0426122014881a0410e18270c681242238c542a2010811a087448a106c25510312cb057500e9 else (if i < 33 then 0x91e237f1d66998059d3f454ee30c981c44c09000054bcda0334c110081880003840c108804864222cd6803a00941661020416282140810ac4a54084686a0848896b60042002990983825a864c2181020302488d80146ac55a0b90502a08160e0d8f34a81095744048b9808086468ad20d94cb404080400801a00548c004401422c000808a088443d6508e1844057851108893081490026841c67008bb8252049410186323004e1aa08210150000ceb52342e062630811949aa0582059150321140aac12440cb30630a355443c026044a8508c85a0a31c01887d2051a10044c48d28702420a4c1480100227004142417eaa000c3cb602470c10e0e829099906020090528b023070aca510d820820142e4101b1098100c4 else 0x8fe197d9d16b58056933448f0318a01d0510b400057230495891c98a50408ce80310950580306208361e200c3443c9040a200280475a4020424020bcc10d8100206c90d044a15126788501312802c25138021201400ad0af40c200008a556a030110210c288591b18835e04c4942620d1588843b08a0941104646f4030160740a0448be100340011e3110910404208e889a03850c851b48a180950442c288024112240c98010981100c22056028b30410e981080c289054200024b4c26608828d809d107212a780401a486022e61831040b627240c0452088002e829dc09b1254686253613122e20e095855888062180802108181120a2a802025828072211420090b946a2190b426406532c542418538740a4b034482)))) else (if i < 40 then (if i < 37 then (if i < 35 then 0x92a277c1c768d7b5512d418e12e48f1b444088000598a2f3264080450500813b350208040004003464206a108480428c04801848bd250615508b3c0373a8d54950f19a12ccd8844138320726a106c02002210cb1a54b41831060280253f434062008101b0301504ac401d24210050c294ec2e38c20601014d152a1412a3c00001d0271c0c49241a610038401d350240d52a0c80111b11a120e500b10eaae402008b218628300208500904e94128c00500b03a4544c18a081d51a138c3880182c0021605945419c9800ac59880084a7222654600a52b4208810290265040220c03c89903c302424c2d20a04126219548054310500ed5c0a182105c801014020826462152080f2156502880192e10a052c1050528003002 else (if i < 36 then 0x90a197c9c96918058d3c43cec31ca31e0540b40005bf414e0048c9a604216a087411041603e2694c1af110012404a04a48295082dc0c50981f060e1108ca029021443d180182a9048474420875b941a048998940221600090211d0840068804548a4993428e49240892260ca9841014524022a2004c990084164042080002a04c2d88400b0286504b9881ad2053428800701582304824044118b8101060568caf62223a860de405004028a1c130228a2364861188284803308a0c6011a94420881b0800b9451406c030909243480b4348802144340c90a4a2c1215a4e90880d5110240ac69181aa841a4d020c8381140a881681000161246908450a10c462c00905a87a0552010315a4f2051020d1a838e01362410c7c else 0x8e21a7cdcc6857a5412840cde2f4931c44b0a00005e5fe1944835084086902009831ac1c104122034346c4425304201502000089200064c60c73881023518801e2486509070005b750010a360000b042271d0200e9409a40012420f84c02561225c0a12b81b53123008cf1c818ba6200001e004589614c1ca1182c11004c848109aab62648a1401a4237140225bc1360a9044018041330a1068e29800a47024146512242808520a00950430a0a62a4b1d090181455200429400800542c057a00810c3040203c590c2f4024c1131049b850ec00fa08208504a2400a41ab11038641145222804008bc09088701700460a700e323108c80035004804262991580ad000324901181160b30882de019821100c02c0f4181262)) else (if i < 38 then 0x8e6147a5c16796e52526420e0304a01e0550a400060bd620481430591302000e284c50270801ea300d11802a470405c900e0ad1600810a4330903020703f01f18022e228c1ca0c8a6120000c8a4c1062a0813dd2253100284de002161560022501898880422c88a1124c0a3486c086585b1e018ad87a8118a020cca40510c02e170000b24b029140a48c1a01a481310e58010209160420200c4025b8144c011012580211082900d00220058035415a338812aa612d0320063400200088109234c45524108e1805c28dab81519300804802800814020404cc0a6706200010198015a85320b0d8c80b8c6106b09001008113c0414248521c524214220901231022cd850bfc32434480e452330d210ca12910108345e0509 else (if i < 39 then 0x89a0177db86656f52920404d82cc8f1c04b090000631a443c10316170630304204324120a906833280050020154318230488f910514e080080a0411a060e21841124d11b8002a08c541864106640941988202914084db240048c332210b148010205640042508426320601d812580004e860e65a858c410078f00b8b8060002ca0022e1d1444082908903130845d02c3d5b2012a410680800050644180021e3020a08c154922190082901c0b813a0706450a024eb47040808b480004428a094240b40563c62871921b2860802c8c9a81100280c06090a20d10624c6600040104ac5088014a1002e01543830c2d5000408e00920222623422813c8d406041925106ba110091940a44225400c13400da213026400419298 else 0x92a227fdd56b5825793141ce230c9b1d048090000656631c2244c900ca1007428cb1a348108a21c81480032416344ca159092b181006a808c32a9014024c48102520056a10845ac300040c559090902f4246f02cca0111054a000192d40826e0184d81e62310a2554a88209442201c6552630e30c4a840c20c05440cc102538a96240831221209241108649e03838550ea01c680520b7064ad91002020360838860aeaba114c4435c052290440442209bd9005040889480002232c403418e0844000800bc80ca56120d08602e014162c285700101716228c10c8c88021e240e291800c322421b418062940ca286e9814b31406c90013d0826420219718202e40e0990a08808524a8540c50640101429458d080a403023))) else (if i < 43 then (if i < 41 then 0x8ce08785ba6516851527400d92e8901ac4709800067d98102503510664005187520c2430244438034a0201e6ac089829a0260045fa48d22e060800a419720a430cac76812030000a3414d168a2426004e7083001428a60f8090518020c2522c3808712c4c128021025644690c2c8d63f0040114cc19c204540011300319003a0c1e2800c03738000850224123286c80100ad8424480015492208604c301e12503751808420116d0072462c8108e0841480bc01480330700c380900380821c0911a014501602c08b218c49a6180906801c63a5080852153160832ea004f822038264090049044184126113b582124408205bcc0880c0006693440512402020890c89500020410e212e20d00ac4050408b1143004dbc801 else (if i < 42 then 0x936247f5d96d9895813843ce8300981c04907c0006a31a269006062d001a280053a8841808198d3306541300520066e20834930211134438a008030c24a4685ed2002946a28402118531200099920156901028408d0b211840c29405421113200a24c7030e0206c2b0c5991895016864021b400527027c02015921424aa89d126036340a0824508a272182696042020362c414b8901d04574448124b00840524498103269b52261c5c4121810004319f00c42022602dc0d95414406ae0a2009c0c324814c5c00ba0222a480403342254407109921d0314aa802750c9900560103c188a844486107048c696208c092511c08132202cc14214081600f140918e0a636091591309920080496082980022a42920c28185240 else 0x8f2147c1cc6a17c55530438e42f0931a8490980006ca2726010ac0a035630c297002458000ca900d41b50b2560308888c0121500246b93248351208452c28108104058740328836080482113981a0082c0400a511c24e09542808030034c81d5010624450258cb8b08231108b10a08d38232ce849b4001b36224601c8880a00248057c8078841780400280603547043991cb00a222600008c088003008884fc299850082a036105d1200a0e8e289d504612040e18126a850080c8b40421b1344840098943a7706501618281a54a481289163070102a5461b68b0104a1c0048ba08544c68a41041014586080108e828016800708359090300e0c280fa1c00041c8140023415a0810f029218514a0020d921080208e51cc)) else (if i < 44 then 0x8da0f78dc0675775452c420e02f4981c8490980006f069d0fc21044250415252a30400e943018111034e2457100792008041520a542d1008591503868760208c66908d344746408108a094012004e9d210b416c208580801902188249700418a064c9408492229018e0940c0308214481500d215a2616648e4804039108005b2c162915508801340e50023c4a888c82811100ab10502822c5028884c40110044ea211c52a11402440c25c83aa824227409988509204241e0425e07006444341100922288490010b007400609f1414c00002c249019d619018848881b0525132c40c210688811c090068b07a652006082430b89450a51a092b102108464240081292388c0e10858ae14c4610d00080202e60c0918c3103 else (if i < 45 then 0x8b606771bd64d7152d243f4d62bc8f1b04c0a0000716587064302cd04402000860160340900682082143510f1068a4a419700e0204d08a5221040026040d0014a140c6bd5709f4014080886100968470001d99180108214a605e199902400490dc01a78834a20c2c91003451080842080a1c3446406080328d002c08a1411318140ac9e208c11c1568044141db200486e11008923401c288114232a522241151198400012cd4b600a8924044018711220823eea90a0257210088a06c885788420060e209b20310243020508803740ce9611008802104197202582102ce3192810920410084088054220528902453319062040c020108813200919511218a00081d8440219214e28838c9ab9145a47c620000052206280 else 0x902187cdce68d7c57137440ed3149d1d4550a000073b208100c293250849a050441a43042473801198104041894a028446c610de1368a240e22914400499162c1110481a810662150c98e1103480090442250a21247419c0570b02a0083090231d7442d430027214028c617a48250260a0c810800dbc4060600090290c12082067000e04118aed80427a950282290181008a240a2cb0009f3e254490004069b0044a98160118022742804d100aa2420050a90196a10020f5d9482404210ab86850880025049157cb460264081442c9192010424868c28e0800a0500212232032a265b0d8081f540400c68091a21004044852033a21481d881008be63c6495281180531083c31481604220424234880b4462ae14a89a03)))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then 0x8b60b7b9c76697653929420e9318a21dc4c0940007617f00300cc1e41a08000006204600501900621110002527310681b38000184624214002110211000435129005144230ca02470243222181934984430065a8500c1126ac1043c339084488a59553010570c050099233200408647b808e9043800c0e10402d200080820aa8b903a08d7e02c59e402c040150090f0204d41a130a02438681100a6a2700a200588012301404204049c8824226c00900451220c40820c0ec9420088003138610254248a480e10a148210ca4bb885112008c6512010004410091aa4ab6326d40040e82e02489520c931820140cc000ad61055c42db013e008128e103081f530040a714b008d2521204961935401206048cc88520216608 else 0x902197c9ca6957f55530424e52e8941dc4c0900007862409881255104580480e0180ac04e02846496aa222400028020e265602704c52249914a099521009810142201701989a324409c10208b964a445324ad2106000b4e500102c00207109c38a2401c8a52a09729742a0a1041a90881604001302328b000a8819106321670af046c0290505c0384442892a220c086588451a1684081002e8226224314440e4881264b08c0994986044859013040e0060092b415310160a057048150802426d5681508340e2f889803900320c78080039a301a8d115019000400ec524010602124010008a9a2475ac0cd001949111a02c4ac1048d442ac1c0802f0c2180289d00011254684c745804b934024067c0820010c20084cb8) else (if i < 49 then 0x88dfb735a95fd604ed133b4cd28c851883e0840007ac413400700890a503108a12e66014180114022c640380a194240e8598113c0510e84040c3e58c02a83cf40a8b07608a0ca80b092c544a91e898042021404411c00a026462e00208898a25468c3a0a32950280182400a180608268540034011306a00088ee20708018edd1410044880982c0c110722e2d06928b093428e0000891145406616400ce3c10800d0951003a2488515b01063540220022080c0d2024480612450103829c565039a41304d00999030000080836c02094020080acc04ea0512844b459d2240000001141ac0a2444516092b6190184205740c012428099200041880062000b001412148ca01152058823600ca0012812142080dc80a90200e else (if i < 50 then 0x88e00761ba65d715352840cdf2d8921bc4a0940007d0a18c50a8420395312c0c04c345982428b80c080b0c102045514018024580b8e8529208428804f180b02c630c80cc504e26426405030044b04080645802140024264110d902a140029020c06b05208838200a178831460c4dc18613008cc8130000a1512250b142281b0708a10408a00152c040a080841d4500a4071a631041ea015900123003888066890e21412041c699888122c25098025c236204890d80002b25248534028721264a148800e888628414700a149a448c818a0142140102a89a808999204c4046484400102414624a5221414084a290e5341148000518ab0160a04824c12c081240500288f0380566750b024a2822e28d811850bc002284100 else 0x8ca09791b96516d5312741ce3304981cc4c0a00007f588426c0204220100d007ad11405483130826442405a85a183c0006a8424850973180c50000408906e8899d18ad842244009ac0700f6520801a51b195410a08349284890642404bc2e50611201849000726006808f2414a81338440c1c0f2082486610113c4301000a04a0af2000446900c418c3041ee043a11300201e401c0018802508c310708548120420c808980a04048a04c81072651020d41112724014060120201011686207258220d10484038d0dc0e070889a8009e9b048078214106216108b14490180800e2513ac83214500425c810701a32040c129b083a2224409042a20071600c31887080464a6024093e01018428911b23a104a434850a32091))) else (if i < 54 then (if i < 52 then 0x8ea157adc868d8156d3d458ee338a71f4530a800081ad40000f419411499416268940228146420a09c00481844c80158522e0211e8452409b89425482d00428b81268e901492112022086807c2c12404803823c3060a07000c7100ec0c2540c0c10284b1242445b201d0040000008e82213e10643588080d240386045c0a28271420099210d81012804964180080226211310151100586100e9820a000cca45440588962e6082980b3844022102bc1022f620405c843420c3240801883a028104a4451098282048a0929111a1017a001084a3625622845f158602c1004c590105911300c706512a78811a0cd0390883963803864080c2212820c4889a0a402846c431bd296410e90d90a84122142119a91051201cc30c else (if i < 53 then 0x861f7739a962d645011e3e0d42bc8f1b84f0a0000840c08092100104882162000a230448c0179911b8402085104a6600650020b800a0850124382b01141d032211884acf2840682093436403054081c40928b95208240018c32850ea5000001d280680008c1000010022e52c121e0b4100c8471814393006884042789a30804932190181026438481191272048800c006282624834c20046140508ed00d00384004e60a503f20030001095c253342004088658d8a82488c10003c11846ac0543882c21422600c08062184300a113090180016450325828054242900291298a21008c60804e24000288d4183409620804005112285002553113a129014088a310c20e0460c910c000b2626819218191b11182d40282da0 else 0x8be0c7bdc96ad8255d3443ce93009c1e05009c00086423b704c8603288442170c42c3118c0aa106e082043651613804040902b8821060c22c2c082012831b0011089400080028194816428c8c7588508210e00d00a102410082001932a98702005450011200680898602d711258a1513c9502166008014ca081733862061c2ad03044e0c120251204102d41181242c446250f88082060020894c0b51111242e020500d391400d58298a21826c080c2c30504020aa154827a305580688698c022022a808d08b416014a19a0187821012480421284b1224c84c009102c26840cd908b420048c014a41e48a1160409452bd060160114242443a20a28864915c0145a8094c422d0032cc402010ab207264a89993062200822)) else (if i < 55 then 0x8ba0b799c46797954d2b41cdd2d49a1cc4e0ac000889d42c8858610e42840068dbad12012404051001103080193f406693000801149a84a9104a44828040226624c498098a21204a0803c01e1a25401540008c194046192218243657a41c9040c08800a0816818028740840070d904805500408f49e12415aa8d108042255048405c51400103e001b042b20c72a2cd94484a0121c0e00c0044122180543f508a88022a6902082e1463241d5008cc08508491f810429500e29098c83108074031449049247640ac28002722052000341a90201002042202c08c0444f188c3bf02040050ae08402f00223000928ab94042900619820261665463812c852228210858040800c4109312b419264244114a0c8e11040c8f815 else (if i < 56 then 0x8a1fb775ba6496d5192840ce22f09a1c44c0840008af20600f10c4b97b40c1a14400e84798900b44625d23886628330800f211b110432a4400812021400204948361085004b50e000bb24288c0085008880704187001b3a004803d85c33a0c070a00834045b010001832004d80216ee41a10a30603e0804840241f060460c053861610022ce7433010704084d1002200314c04125100861180c040999000632208160a730c5600009040900c40889848c0c7052406295c1181280304309309050142069832cb40390308a94200618b220450468100164400f194090d2a64c80129d91210018aa0845a98252022011143300d12e2648801442b6346484c00b2b43482910801939b6020a81e007201014015b900020c102 else 0x8fa197e1d26a98156d34444e5304951b8490740008d4548a0560d2002026aa60e00093054040ac8508500e60c4b004128da00408445250011b20a4183110431c20e6092200240716841100516101704024a48304a64328200a92c202176604be9204101328e04a8121a520c078564380086002652dc8152a758410830a82201184c01242583063a4a095814d12522041e1400a181184400d1901816222841cd2a1014200b0188a4286710a107e48350050a2ac58808e181424092403900d34001830832b0916482984588aa51160510601cf1020acb43480261473a0c1e108182417007511009402034c086c0a1123310c90854028a462623828133691464a88f88b408800ca4481c90085108024888b280004002840d)))) else (if i < 63 then (if i < 60 then (if i < 58 then 0x8de0f7a1bf64d6a511203f8d52b487194420700008fa6500008211265008098910056200d842642815ae1434c102044142642209aba026cc10c003c0275080083d10760a01883980982a9f1100115e105302020c61d480482436a20cb000d48d70887d0d022718316cc0088210bd226ca44640008a43c0311b0928030180a81440a9347168490240eb804424a1201b13201104a02112a10d21a2084c10801a0220456200ea20374284c84382981480885300941540e8d0001b1d236040d00e902e141242318748101500288856480894360449568289a1424445a84244161348112a008a8401089514801080030e34608928a700824091407034520845e209060a510048915294940204c01003091022a08811490a004 else (if i < 59 then 0x879fd75db462d614e5133a4ce2a8881884608c00091fc900840c0281808006205520881013100611280bd8200480142402018a02a450581001a01528214392e288340c90a08a5ba11242054608401811204546c3020030e2000d8232043042898dc23a3f2140291102c119450604bc10549532805d2309aa824124c5600a5316524008109124a8400e74824843ac000088634844a45622cc22c0d61924a0401782022106ec88340815052100e1201012000040412d90168002402d2b185085206494108034a213a0c82c00c5006140181148119e22400416400724718c018942240250884458d0822800ac118001200d0248808191411b0484888cc0703a004c4140900c0305401545082a1830064028c82ca0602824a else 0x871fb76db163d7053d253f4de2e08f1b04a088000943453000590425aa0850900024402cac0900682111425121127c920400102c80803224408800914316640000c80b84302584e19411068813002418013ca577226148880938010a108c4a528704c0450200382505a80002093a8006000da9083804048840298a0108112e5413004d01600a04579182890364489280c823602c14d20a0418700058438120260744e1538aa60072228126080480148081180b101124ae2894421088620c102151c221070c21641ad0b234409c6842c1a8416a040c00a414470459180b84082600d80c01228301c0b080c028287044a1051ac882500808c2d2151214a22064830021038468f1181a81000050100361095608292b10658)) else (if i < 61 then 0x899fb75db665d73545233f4d42a8901a04a09c000967149210084c0602309802643197026a0a502491079b00a40482a88a595730602c61b3c1310810862180430624414610c4006d00300e200c02112066a004190882b5210080508806225084b18010d088406e44aa0901191500144b104610420a90414052800280890680330c72001827d0890b7042ec84d9a908240ec1e74009042064606b1006292280d0411858b10460c0fa02482454a4881918b21c2144b030888ca4020234d083e40220861cb41332a24100048000c0840520595451000402ac21acc822393202d1051a41903060140842500846a2a04080b10460604408c000012720890e1240110220e0e44205ab0622811441821402c0387e190d9040c88 else (if i < 62 then 0x8e6107b1c667d7856136438e8308981c84f0b000098bd0a073421b894420b1ab08742626c241da0b1c24020c408913641b10e06cc08a200a700cd41100050a75680128182a310300690a00d934074805841a09a262041091029528418aa90950cb922162800810ce000224310808eda344c240e0c150a82028f0a941120001488083130409310c0450596206402098c400290052c208ca48970006064d9401b028200a9c3410b024520818a5ca4326108c4c31120198040098e29028ac43005890402c033504718148160212420ce14b88125448d589ca02242708942f42361003e208408a22091302445509a0a06428640c10c811010a110b905086246a2408914202014204a4008f8a506414430ab435468c61410ac else 0x88a0375db5641675151d3f0d92b486190450880009b25b182570aa20428a4025508651048329212502406e580982202050110011302304c12888ac936386154182022f440064bd1260881084e48a00051c104e610082020633a0b108c043951288094210920824282c8401e002106871b489a51412ca286a40408904244945001100018c956e00d82a16a2c90900000c032485505b878011c80c58429425560010000a8292448628905a0131012a21865258053000401382418564625494d10c3b110811608ac01404c2d57640161000ccc0aa190a12238200518140884528d94302700140260431c8b102420204184984220248008840118113c2600250629840840ca290c22c1668000d03200e304c6022080d88042))) else (if i < 66 then (if i < 64 then 0x86df7745aa619614d50f3acc82747d178440880009d700ec100d00319f030c500c406a2800c21804c33934110a280098140100c46813cae20c468060810206056344308a40750020c8c918c0d11864a6c044801b8c108011ca00a82a630830a8088518214860a6401482544220498840b0320a8d53005d340502048088433840ae7c20cae3a056820009405d0c048038809a4689152c503901c81000227d2381708805841102c1a004128c381511438c20080c611320142764e1128a091c500c813b025ca44020c49882889054e40422108a8000e80104191211200ca1040a2201254294601000800340703490469242201020002408012c450440061721009007032831064220c408883450c2b0494128104428208c8 else (if i < 65 then 0x89e0478dba6557755527408da2cc90198440940009fb02c35f220182b009913420430404794a801a0580c8a141c1834202f0309010130108118408c894008e2d020207124440c06a523604052871135292054200488d5a6200214461c408703300880c794241820424143200420602004d728902100684bc0818450401800c920904ad140c20434366380542212bc31f01104069944959a432281052105a8e0060e101020d26040c008c1ab68d30686861c2182040c0a1ca912033310410214834a852808d0348218c01e420265880243106a05400452407821084530293542a2dd8810c344220005490880212e05900c95b11044090618056a900020c41c100000004853d09a0a840820531882c81322028cd10d0036 else 0x88200765ae62d664fd1d3f4de2ec971c04909c000a201445023480980b84220ac491c1521a0504416f0052900444c112909020000a482901600640660118c2a68d408824d44a221a03223c47003091430ab14558e01c25a81431c0632100200570132c0421c00c60008b0e246a082049303e10809101528e2b100a30389344812004a0da809c00440454a2ca48252108e52009340020882404411804114a215802262214c43006813900524880021041192100501440b8a604606510420413640a0049d008251424001480902a4420c1091106ad6422d08900ba9021a4d874424311004e8c30020429002a44c891860c1462202bc223a402e08912080e2420a6040211402a30eec991504a0624c2088540c8320524084)) else (if i < 67 then 0x87df9759ab6316c50d213f8d72b88c1a848090000a44709e8800862208648609438a112021a49878165100a508501a00134a68368250040006181c0269206542e0a90804072142c42d519a220366400c18a23141c0951049de0551a0208a020084502218010021201402205940c28230a890550100944200e0968a462125a8286051a02a10a4d43cc09820628c4800d2220021a4851003150003c2c8c20010b800c610124910b5260821304bb310220628580985806420740f42a48456ac1401024986060221b082308003241114818026744ec021414a100108804518072a118a304c0085886060c8ac8112020564019a0254233080094d18240c30a0502e110087404050445b0992000021809b0e8342080c841216a else (if i < 68 then 0x8be06789bc669755492c418df2d88e1943f08c000a68bf124160240699210c4002853a404e192684241b10041133a8b441081c2f022a11144043b422200478c813a414082460810620664808d3086308000065989aea073200408400429405845828419722440025a201849421824160c9ca2020a414ce00318923208050593c203042c08410818047c239e90a01005128049200e11943001112404b83124c3c9883202251086841901500002e7000030ea94700f95b00369505008932c962a842007d4400938b1060b02a508020364a84874b0418628229d1115a0604a0e58a8af020110605040852a024660485d0601564c851288209010008107940908801e010868043001000010a8088ad5604897c10121f10005 else 0x88dfa765b865970521243f4d32b88c1a845094000a8e2000410ae0007088f42908830113821000d0902c2540c86880c18365001da190e10840e404d248800b12a81c4002011862008cd480098a0420a14181613004c095c0124912140a8806481810058650a0810805426c60a50054110382988c085d800180b546004c3800661c2c1939a844c090588292817500013c42148e0308602799200617248518082816026e2142402c901620c162c2339c008801b04ac1a52040008998df3c4286a060c8009030c80402c0001b200408c308f008226458e842068955a00122092181210814361220172340a1c4c247060524203881201002a028020980085108198201d18b1020e9098b9824100890e10a0a0614c02502c24))))) else (if i < 81 then (if i < 75 then (if i < 72 then (if i < 70 then 0x8a1fc74daf6356f52d23414e02d8911d8530ac000ab249882101000004c28190214814415224a012606c7a10a6a8432a00d3c28b0930444880c0c61237c428218090bd04ac980340590b40a2452708021a00449151090e812308c10c4b4000026058888080aa244a448600418c00429482815912000201205b393070821044024180604c70809216050104518b8aae1e0148a82152410126c4101400940c02000d008a14816500e92c1922084224c41e90180900260452d14c08628299c0113c1200e8644c08e50532400d8690028240a26d0002503535c280004048a034c2586041102000040db009448a05068490c2408502a8201102758120a4d0d40a900f010ae540018816028e05895922a500a8050451623c62a else (if i < 71 then 0x861fa755b4621654f9183d8d32bc911ac47080000ad6a122448810d10705068008c128af1020a45301e20110644002819130420605000003880408b00e8b00005760600853b39111e600058a58217400c80d008021060e40eb4295a420ee4420100b09406cd0440150345106858000062933882c31401010008290d1092c265744d481c2e11020480831087601528260440b43bc6088282052ca02446231144096012048214810003034408c1e1004bb000ac92318380241801da380309844243d2a1842104004002043108f0024108cc1249e40040083c20300120068dc834189006c48f600280c20067001404d1a3448d90018102a340ec15100930120c2e42b00180761e08c180850004288a0b010b60e028290204 else 0x871fb755b462d6850d1d3d8d12c0861a846084000afa600189823448e03843810a0042c08190d60000e2044110961820880125980d1850464538004c0640a49d8612c001322e088c1084214428511200c9220088ac0e09258653028018d0d205046448f153010452821939000a11020e2040c26c0b3004c8230302a040a40c20011b8d5422c42308e43c100c509200168043224483ca10384026d005810d8255e014560225310280492498c81c452c1460884086344804850a8a0806003002484617010cb10810c62a4528289d90901326e01050c26c00100c45a041110131a2044e100010024a1550938988208809400010b64502849c110c1902e0651310022e32848420188b144004706a081cb02582a8011002004)) else (if i < 73 then 0x881f973dae62d6a519223dcd62e4961bc4d090000b1e5861005440db492044009033900fb512ca25a6c02aa0450205450a50a860280c2d0ac035534cc08a404103240c210893d0a10482911800628130844c0300f2205084108849841e434e20744000822300d08d090a161424092140010640e040ca19d904140c104511980c128400380a4c164000600c00050b1562312640143a474e4c9189e8122746882281a210060414740af48a4062008483153100245000118380014601355020060100c06042181412203521c04801040a3584c8002a4182e00f90ba2d10682c1d1106006080251300a020268281830a602d0320403450c09860a220420b2506310c215c9289a0552c3002900203060864509887853504144 else (if i < 74 then 0x82de772da4619604e11b3c0d32c484178440a4000b42e08a80703734c4094208a83213a008f5121089510808be1030080702a11a014d200600250008380411602c10c934281008309010282734628c2001bf100004f9850020900400e4469210322120910c011b18220085180180015104ac6e03628c5300f845888c996022b40118022a042e882708500101884006c264812400048141a90b50ec04b81947014488a0a81a418910260132115601018400050082a05400c82303d0234100208808240613886078592d8c4260405082468856c690d51b00231422096e00798574c8101448220440041924919520000a092140848020002802c24000420a09a980a0204202544002f61d0200281a01e68120a4742212889 else 0x8920077dbc6657654126400e02f4951a449078000b66310710c481a9101105054e286090dc30048a8059101a0024007c4c81843e01248508038a850008019a00159621247820018836200e808580032e100210cf010a1050c081a4481994622860e30812812000190199bc31020640c90a24a00108c40b400110240c1d0c1904b55102006983ce0b350818325227090106d4121281071020250ed18006028081f5405aa2506a0c2080ce00500030840b12025082301c58052412820948503a221142d940100588256aa09108ab1b61c01d9a8808000084605442471743c890810905a2564e20c919c09600ae1c0081221117000800c0039d0668186140f1a0566880159104142180408a4a242a01024404509c0061880))) else (if i < 78 then (if i < 76 then 0x891fd781ba64d6d51d273fce02d8951bc4c098000b8ad6305c8100a6544a206d41130052a228a258a90022005d04d2300902c04895c1781902841104501a0230aa104003080061cc156308042031c0c0b04846a41220a498198508230438301089886428d49480c32065c2a01a18320112022c5848a0a5072430e482e1011608813000281c6640d00812918c04009800c044b30024e842080ca1154084e8c19c1e670410a302041041e6480308008d060405481300a01066388b004a1702204d348182ad24423814813b0110069420110424324018234a62a2112841484001032448893d809581032098e1024a020428e0911384830122800ac00000622e70cd4b218060ce888642701300428d0001f489504848025a9 else (if i < 77 then 0x88603779bc6757855529404d72d48c1b040080000bafa0431312040090c1641a3404018602c201028e204443800b310a8505000800302aa501c80b940140447e083015418000908199086486c0301006035600182450c8082028603880d2a3460898008830010760447009100d058084a3520018026c908180ac190044211a024710542690a24b1a25016088a408c730452a04e6089aac20a869815010053380084a82b53105c4601c529aa04262d50810908900e2c960c01c17060421c80a5180208200aad0253102280403cae5b802482db0114482156860248145041420618298402200884d01d2f60c5440b10e8802192026ac26014ea0604200c1094d23200418480084244008458511520102829c4012a885010 else 0x88600779b764d725312a400d92e4941b042084000bd3b0ce3580c09524410aa00350723c04004060130529422a808180100a0706518288380120200c1a0a85841360002bc8a08e6248c104118b943600301c88480201e0008e1001a4172208f2508a2260241c8492ae0101881006080c1020cc746202098304caa14811fe200180813000143c2000240343068040c0101c928c91750830c31aa1b62700891c194a0103c0841a12222461003c44d2032830e22808c9d0111488f109900124052844060292000520006200770524024d728308394080c1c450e70642c240d25204a50248a196800406318090ce12691111228cc200e3351388102708010e4224682800882015443100483e02108e045842808a022451910)) else (if i < 79 then 0x875f9761b16356750d233f4d52d48d1b045084000bf820008e80234a0945800c84060044d8007080140054170a790520a448ad49020a000221001a2f8414c2a14080d4082688006b9011a105801848c9042a4104382e5142871300580e8a0909006015110a4e0e110aa40210000006a045480337bc42e460d24a480a2044a00d92c42124405802024081012c4408c0d10104c8b06208650250428c89c32029458014144b141050a054790b20b06204e04dc12e00124c00ac8216b01660212210411800c02101489108228e34295237002100894750069b1006e11580401020e8885410290220229891c0782366883c6403000250c4804c821d024224408608429c45029540510c13000aa992904c14144410078101080 else (if i < 80 then 0x8a201771ba64d6e53d25414e52ec951c04b0b4000c1bf1200441c90008072588941450029320008c1249a0063402055183218a042c1c794011a1002a259a8a6c900300480701610c0228b0b940912c0242a0c280801110020145c253300602a09609870472e44c29c9442c03a0d0040824111044207c40242e424600048188a005080130d059051082209c1323ad11c41c46115288062cc410092a284002604a408b0d0500801080403a000ce122004c183402448043be10152c204511b29820a2a8954a0c8c054261800b20b00724b448082aa0142a8418d0003824481c569b280706000511111d0b000610c152d20c10a6800811c5130028048211041000e000ab4bc016028845e309d18d01e0788288052e104025d else 0x88202771b3645735492c434e62fc951c045098000c40651c0a240064849804420a2a10e2405b40801140045468084da1120219a0000684240899a841261822087401c891061528840b484910306894a642350053a064580148004606390012202252e4149810b220158c90a040300001448046839500234a08300960ab324048808b34820000098240a20772204800831501132c51198302044048040658009640202c240a5138172e61600028015202e508510e1d108629c018151a2122c9134054822142c80f8912a40606002a012eb2460c18e1403509108e60599a340e1020a0424221880742855e5203100528210849cc0964ca20e08a0a8600205101c0251200c40128909c20008ec915930cb802c4608500218)))) else (if i < 87 then (if i < 84 then (if i < 82 then 0x811e6719a36095e4f11b3e8d72d08e19447090000c64b1a4538080b8c3010614220950d05810108c008140a08042029d84031601104259c3804a3c10001411000d2021824ca008483013a690090180b9140095825002101364089200b8a344023010580880170608141941214282485cc8410106a260204182245244d58403fb100288090080062434a0005201598901800444190a06260450324224000300e57218008922a040090314090624308958061c20a08125900100026a0d6281730422803c2018692b140850011ac032560e408a8828233022a526809b120080688f08f894604081500100351580d1465ac012004000201310ad2124204a12008460428802831d81530a84e000830111c44103c00323468c4 else (if i < 83 then 0x88e00775b86496a509213f8dd2dc8e19847098000c8740c80a0b3a35408818150a010d0000e425130024426814ca58208412800cbc02060013800c9291a5303080098300d88502ea08a8c90916410038620288260180a90452548306ec28e99801a00302010148440a0720d05c412403312c381c02a1a0564c90104105046542b164496b10054840449034b400a00487d1320000260c889a000127c821470821211580492050801224209530189110360401818188a82388406010e489000654e3c305307208054513c09200e80164c83d830200ccb019040c258a38a19b820a60620110cb0c0151cc40004204a020427c14118500018e490800a7a202c09510801006022844220193902140208d03240b4744640982a else 0x809dc6d1955b9544ad0c3a4cb2887e1744209c000caba0352266c820449a13a5006c25191118a22382a84d18019050e69101406220708cdd3201e2084268280e8b0000404285d05a880c2504240d8a44060000c08091898002423456522185302878840b4a0300448004804527202020298098000040b4b300b894034200c04a02895584bc98130090400c8018181c126462c1100122284224a0209816a1400085ac89508d20043015006388540e001808a50050028081823b1e0404c94a024e2b240a606001cc0000224ceb41301a342430e01280105028680f80101335001406806c3204808062084020030a0c0640310020482c34001221240280804359050046608000038204805901d043ba422021e0809a8a162)) else (if i < 85 then 0x849f0741ab62d705051e400d82c48c1a045084000cce7102bd8201303351aac02c00e2301666581610e922008060388288204080906d985c8300e02c23410100002c344300601114065168c0da0622a0608b0110853006d0b40218001008018a518d08070200910223205240240e0000285200305201112362889db848290076cc01a848799901c418401117900100817080be82016054314316100408804a09461b200400081009801740d1068b0a3254008962994a2104c028c053120c45c605065128a830628904491817154480c00a481111c8492c10d821262e88b40051004022054a01c2a6000084d508020350ec200ecb200605022482806036214c0420932494134848f003479104ca2425088001040028094 else (if i < 86 then 0x851ed735a7609645011a3e4dd2d0901bc44088000cf250080293232808705123112148a0f50898847022148c4804184486198a5942825460a4260010852208115009c820102e20914ac40d24c0712080c004108e855a83002120a42449183a831502490a89b00a340044891844041108880409801e0122c10a83c61244841104ca490401a000741a5309062248a040028a14466031d1400f20402806480c223026d545811000454a80240880204426440b00200101a0a03d00661951621088022c31404cb0ce40410054220594d0209502208966190e2062400cd5109b0a400234204284340106c863c82108250e542c5306980048691280e50270e088c309d0901000050850150403a00481c08104034225d68046304 else 0x879f9761b964d72535223e8d82cc901b04e0ac000d15fc404608660a60881084382b10489103642c40011f12312411e009d0920480c84050138450001c0e0828121102d00619a12463a0280313108143e08004081028060465060a1aa05684c0a0c1002404cc91068022062446a821c2010a014a4016891295430455c208ea310508801203800e310810ebc09cae5228601211441a204808c4804c2054ea41440a37b820244981c1208106041c101bdd3a20008103004a1210cc180c41c8202046303801f82301068828c082865128204113641502803009c9883150608102c060862244a05a422f8204002810410c801580054180e20860844430002c311380086fc0482a0482451d00c43a6220e80418833e07224c8))) else (if i < 90 then (if i < 88 then 0x859f2731aa61d604f5173cccf2b0861783e06c000d3a29a1101604000089744ad81010a80d1001428814e8412cd0c6266008012192040931e4087a535ca8200400918044121204152042068a600c98150893002048541012002155482000030f0e02a608890b7317500a2430c1443c010278c682080526a0909c01b63924008024c80521004284060003024546904388931561a288ca08583c74a011401304891040640c5021884160911089888622688848185405460a24609048a1260440640b1086022c2508c16711200a088c90a212354c202a03001b404841b4910fa8006080814bba206020410018918c534808539030001500b519020c0a062a040f1014901162893000ba1906e600400120002004040412c20 else (if i < 89 then 0x861ff76db56456f5191a3d8cf2a0891a844094000d5d948f5520306150a6043040400a8a0190304401148040000242244e830c2101200112429429700441b199092a2080f0000a890267429088801c88348068098114a20508c1b0182b8070604413c240091124183342571202201c6042842a00204144912302438804d15920b143c0890689180c20e2090692708b3628ac2440f40a520281a01033110444ac16c08a23020e20998190211380084ac0309206880dea58000f706c6494029891174460c80a0082764a2080c111240082a10040202416202101c1290020c6c000d944011104d80002e4012102e0611250b9456a94180820146564084800688004040c0158648b002a0c434010221602754303881c02661 else 0x86dfa751b564d6c531233e0d92cc921ac4a09c000d816ec0e25808910060040a03181820a0201808900862809418c10aa9212044045a040020862888882001474264cf1061aa50048c00124730500200385046891068496188402050a67414420a320108700088a536210a61701090904020e49588228221060511022c1125806481121514002a882d0911160164044250e21465c4ac08d16a20048008d253449057a63c2011c8850068903c0118081080900c82862500068c608300026182d10b015b1c668201000a020442aca10a0956100162c41283209343086043100828108e94b2484992040209120ac730640401a1094b21008614a90283284708086040a03e10042120810c9a24e4d90d09329d40c00541000)) else (if i < 91 then 0x87dfe765b36356d52923408da2cc931c04a074000da510083002800c9008900041267114412385120a11a4da0004400040a0c8628d110631001201030704f40500d60406e041b08b3c102080780150411550aa888e1810282700c59880a518120c0d600824a55020a4829a858055880010080b073402080009221d0602514282132611469540029121406238238992a6010040514b4a206728300842e01802c4206000188a306a44c1d10108756aac01d804360000807a42880830800072430a8826e07d180a30180784a00152e08c25008100800b2920aa1062008d07208090100a548962047040510714002c54bb10a50b360a101013410a1640294c0859b140e889060bc9b051401c84100a04440a108d822820500 else (if i < 92 then 0x875f976daf621624f91d3ccd52ac8a1a048090000dc8d10429440124062106742408b483542a011a8ac8a222089417403a910408009080020442c04132880001242a200953c12c228491ce80260101ea89675112814520249b18310117420c01004e3a148c0d1451510a03ac502c01a492220204845a4ca4400018300a16301088287241229d440819e01002841400208548e12c2404d1464004ab014ab50212c512076cc0c908168c0364412001600d4004108108141052485883589808632a858398a3120248203a03090102002498808989254230524240241406a031d02408120680e1c24983006c5810030e392020403590000400a0c1608a20025100511b50828d2046a0860b10907162308c098c2030a008864 else 0x88e00765b76557052924408d92e0981bc450a0000dece1820296050090280141192444c0e10045a0004481130280827120016a41e2183146a01d4b09202208401552261c01e220400831b21040c0d0106ea02728002258ca00220899044881101104a92c8a222a3080386752060902a408ab088122204409290200883484d02802471332463c259b04130000848411ce06606c948ac00ab051c28460190800020240c18851a0364255950a281a04cc98038811322008e46810191106c0315001d8a10024003a08a4ac0308840010808821401c8e01219c2100805d88458842c208c34a10175560c9ce9026286468250542b8a50004c42040283820821042884808310c914810831224441d2401681505e60c0a40d4a01)))))))

/-- Spread a byte of wheel flags into their positions in a thirty-number interval. -/
private def spreadByte (x : ℕ) : ℕ :=
  (0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % 2^30

private theorem residue_lt (r : ℕ) : number (r%8) - 1 < 30 := by
  have h : ∀ a : Fin 8, number a.val - 1 < 30 := by decide +kernel
  exact h ⟨r%8, Nat.mod_lt _ (by decide)⟩

private theorem spreadByte_spec (x r : ℕ) (hr : r < 8) :
    (spreadByte x).testBit (number r - 1) = x.testBit r := by
  have h : ∀ b : Fin 256, ∀ i : Fin 8,
      (spreadByte b.val).testBit (number i.val - 1) = b.val.testBit i.val := by decide +kernel
  have h0 := h ⟨x%256, Nat.mod_lt _ (by decide)⟩ ⟨r, hr⟩
  change (spreadByte (x%256)).testBit (number r-1) = (x%256).testBit r at h0
  rw [show spreadByte (x%256) = spreadByte x by simp [spreadByte],
    show (256:ℕ)=2^8 by decide, Nat.testBit_mod_two_pow] at h0
  simpa only [hr, decide_true, Bool.true_and] using h0

private def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, x => ((spread l (x >>> 8)) <<< 30) ||| spreadByte x

private theorem spread_spec (l x q r : ℕ) (hq : q < l) (hr : r < 8) :
    (spread l x).testBit (30*q+(number r-1)) = x.testBit (8*q+r) := by
  induction l generalizing x q with
  | zero => omega
  | succ l ih =>
    have hlim : number r - 1 < 30 := by simpa [Nat.mod_eq_of_lt hr] using residue_lt r
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero => simp [Nat.not_le.mpr hlim, spreadByte_spec x r hr]
    | succ q =>
      have hc : ¬ 30*q.succ + (number r-1) < 30 := by omega
      have hd : 30 ≤ 30*q.succ + (number r-1) := by omega
      have he : 30*q.succ + (number r-1) - 30 = 30*q+(number r-1) := by omega
      rw [show (spreadByte x).testBit (30*q.succ+(number r-1)) = false by
        change ((0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % (2^30)).testBit _ = false
        rw [Nat.testBit_mod_two_pow]
        simp [hc]]
      simp only [Bool.or_false, hd, decide_true, Bool.true_and, he, ih _ _ (by omega : q<l), Nat.testBit_shiftRight]
      congr 1
      omega

private def word (q : ℕ) : ℕ := packet (q/16) >>> (128*(q%16))

private def offset (q : ℕ) : ℕ :=
  let data := packet (q/16)
  (data >>> 2048) % 2^20 + (data >>> (2068+10*(q%16))) % 1024

private def raw (j : ℕ) : ℕ := offset (j/128) + ColtonPop.popPrefix (word (j/128)) (j%128)

private def small (n : ℕ) : ℕ := if 5≤n then 3 else if 3≤n then 2 else if 2≤n then 1 else 0

def direct (n : ℕ) : ℕ := raw (index n) + small n

private def checkPacket (i : ℕ) : Bool :=
  (spread 256 (packet i) ||| if i=0 then 22 else 0) ==
    MSLReuse_ColtonSieve.primeMask (7680*i+1) 7680

private def checkOffset (i : ℕ) : Bool :=
  offset (i+1) == offset i + ColtonPop.popPrefix (word i) 128

private def good (test : ℕ → Bool) (lo count : ℕ) : Prop := (List.range' lo count).all test = true

private theorem join_good (test : ℕ → Bool) (lo a b : ℕ)
    (u : good test lo a) (v : good test (lo+a) b) : good test lo (a+b) := by
  unfold good at *
  rw [←List.range'_append_1,List.all_append,u,v]
  rfl

private theorem of_good (test : ℕ → Bool) {n j : ℕ} (h : good test 0 n) (hj : j < n) : test j = true :=
  List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa using hj⟩)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def p0 : PLift (good checkPacket 0 11) := ⟨by unfold good; decide +kernel⟩
private def p11 : PLift (good checkPacket 11 12) := ⟨by unfold good; decide +kernel⟩
private def p23 : PLift (good checkPacket 23 11) := ⟨by unfold good; decide +kernel⟩
private def p34 : PLift (good checkPacket 34 12) := ⟨by unfold good; decide +kernel⟩
private def p46 : PLift (good checkPacket 46 11) := ⟨by unfold good; decide +kernel⟩
private def p57 : PLift (good checkPacket 57 12) := ⟨by unfold good; decide +kernel⟩
private def p69 : PLift (good checkPacket 69 12) := ⟨by unfold good; decide +kernel⟩
private def p81 : PLift (good checkPacket 81 12) := ⟨by unfold good; decide +kernel⟩
private theorem packets_ok : good checkPacket 0 93 := (join_good checkPacket 0 46 47 (join_good checkPacket 0 23 23 (join_good checkPacket 0 11 12 p0.down p11.down) (join_good checkPacket 23 11 12 p23.down p34.down)) (join_good checkPacket 46 23 24 (join_good checkPacket 46 11 12 p46.down p57.down) (join_good checkPacket 69 12 12 p69.down p81.down)))
private def o0 : PLift (good checkOffset 0 185) := ⟨by unfold good; decide +kernel⟩
private def o185 : PLift (good checkOffset 185 185) := ⟨by unfold good; decide +kernel⟩
private def o370 : PLift (good checkOffset 370 185) := ⟨by unfold good; decide +kernel⟩
private def o555 : PLift (good checkOffset 555 185) := ⟨by unfold good; decide +kernel⟩
private def o740 : PLift (good checkOffset 740 185) := ⟨by unfold good; decide +kernel⟩
private def o925 : PLift (good checkOffset 925 185) := ⟨by unfold good; decide +kernel⟩
private def o1110 : PLift (good checkOffset 1110 185) := ⟨by unfold good; decide +kernel⟩
private def o1295 : PLift (good checkOffset 1295 185) := ⟨by unfold good; decide +kernel⟩
private theorem offsets_ok : good checkOffset 0 1480 := (join_good checkOffset 0 740 740 (join_good checkOffset 0 370 370 (join_good checkOffset 0 185 185 o0.down o185.down) (join_good checkOffset 370 185 185 o370.down o555.down)) (join_good checkOffset 740 370 370 (join_good checkOffset 740 185 185 o740.down o925.down) (join_good checkOffset 1110 185 185 o1110.down o1295.down)))
end


private theorem flag_correct (j : ℕ) (hj : j < 189344) :
    (word (j/128)).testBit (j%128) = true ↔ (number j).Prime := by
  let i := j/2048
  let q := j%2048/8
  let r := j%8
  have hbound : i < 93 := by dsimp [i]; omega
  have hc := beq_iff_eq.mp (of_good checkPacket packets_ok hbound)
  let bit := 30*q+(number r-1)
  have hlt : bit < 7680 := by
    have h := residue_lt j
    dsimp [bit,q,r]; omega
  have hnum : 7680*i+1+bit = number j := by
    have hp : 0 < number r := by
      have f : ∀ a : Fin 8, 0 < number a.val := by decide +kernel
      exact f ⟨r, Nat.mod_lt _ (by decide)⟩
    have hw : number j = 30*(j/8)+number r := by
      conv_lhs => rw [show j = 8*(j/8)+r by dsimp [r]; omega]
      exact shift_number _ _
    dsimp [i,q,r,bit] at *
    omega
  have he := congrArg (fun x : ℕ => x.testBit bit) hc
  change ((spread 256 (packet i)) ||| _).testBit bit = _ at he
  rw [Nat.testBit_or, spread_spec 256 (packet i) q r (by dsimp [q]; omega)
    (Nat.mod_lt _ (by decide))] at he
  have hspecial : (if i=0 then (22:ℕ) else 0).testBit bit = false := by
    split_ifs with h0
    · by_cases q0 : q = 0
      ·
        have f : ∀ a : Fin 8, (22:ℕ).testBit (number a.val-1) = false := by decide +kernel
        simpa only [bit, q0, Nat.mul_zero, Nat.zero_add] using f ⟨r, Nat.mod_lt _ (by decide)⟩
      · have hh : bit ≥ 30 := by dsimp only [bit]; omega
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 22 < (2:ℕ)^30)
          (Nat.pow_le_pow_right (by decide) hh))
    · simp
  rw [hspecial, Bool.or_false] at he
  rw [word, Nat.testBit_shiftRight]
  have hp : (j/128)/16 = i := by dsimp [i]; omega
  have hq : 128*(j/128%16)+j%128 = 8*q+r := by dsimp [q,r]; omega
  have cap : 7680*i+1+7680 ≤ 10240000 := by omega
  rw [hp,hq,he, MSLReuse_ColtonSieve.primeMask_bit (by dsimp [i]; omega) cap hlt, hnum]

private theorem raw_succ (j : ℕ) (hj : j < 189344) :
    raw (j+1) = raw j + ((word (j/128)).testBit (j%128)).toNat := by
  let q := j/128
  let r := j%128
  have hq : q < 1480 := by dsimp [q]; omega
  have hp : ColtonPop.popPrefix (word q) (r+1) =
      ColtonPop.popPrefix (word q) r + ((word q).testBit r).toNat := by
    simp only [ColtonPop.popPrefix_eq, Finset.sum_range_succ]
  by_cases h : r+1=128
  · have he : (j+1)/128 = q+1 := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = 0 := by dsimp [r] at *; omega
    have ho := beq_iff_eq.mp (of_good checkOffset offsets_ok hq)
    change offset (q+1) = offset q + ColtonPop.popPrefix (word q) 128 at ho
    unfold raw
    rw [he, hm, ho, show ColtonPop.popPrefix (word q) 128 = _ from h ▸ hp,
      show ColtonPop.popPrefix (word (q+1)) 0 = 0 by simp [ColtonPop.popPrefix_eq], Nat.add_zero]
    exact (Nat.add_assoc ..).symm
  · have heir : (j+1)/128 = q := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = r+1 := by dsimp [r] at *; omega
    unfold raw
    rw [heir, hm, hp]
    exact (Nat.add_assoc ..).symm

theorem direct_correct (n : ℕ) (bound : n ≤ 710000) : direct n = Nat.primeCounting n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases smallN : n < 6
    · have tests : ∀ i : Fin 7, direct i.val = Nat.primeCounting i.val := by decide +kernel
      exact tests ⟨n+1,by omega⟩
    · have unchanged : small (n+1) = small n := by simp [small,show 5≤n by omega,show 5≤n+1 by omega]
      rw [show Nat.primeCounting (n+1) = Nat.primeCounting n + (if (n+1).Prime then 1 else 0)
          from Nat.count_succ Nat.Prime (n+1),←ih (by omega)]
      rcases wheel_step n with ⟨e,hd⟩ | ⟨e,whose⟩
      · have hp := skips_composite (by omega : 5<n+1) hd
        simp only [direct,e,unchanged,if_neg hp,Nat.add_zero]
      · have ix := index_bound (show n≤710000 by omega)
        rw [direct, direct, unchanged, e, raw_succ _ ix]
        have hh := flag_correct _ ix
        rw [whose] at hh
        by_cases hp : (n+1).Prime
        · simp [hp,hh.mpr hp,Nat.add_right_comm]
        · simp [hp, Bool.eq_false_iff.mpr (hp ∘ hh.mp)]

def prime (n : ℕ) : Bool :=
  if n ≤ 5 then decide n.Prime else
    let j := index (n-1)
    if number j = n then (word (j/128)).testBit (j%128) else false

theorem prime_ok (n : ℕ) (hn : n ≤ 710000) : prime n = true ↔ n.Prime := by
  simp only [prime]
  split_ifs with hsmall hnum
  · simp
  · have hj := index_bound (show n-1 ≤ 710000 by omega)
    exact (flag_correct _ hj).trans (by rw [hnum])
  · simp only [Bool.false_eq_true, false_iff]
    have e : n-1+1 = n := by omega
    rcases wheel_step (n-1) with ⟨_,ht⟩ | ⟨_,ht⟩
    · rw [e] at ht
      exact skips_composite (by omega) ht
    · rw [e] at ht
      exact (hnum ht).elim

/-- Direct ranks for the small arguments used most often in the Meissel recurrence. -/
private def tinyPacket (i : ℕ) : ℕ := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7c1e0781e0781e0781e0781e0781e0781e0781d0741d0741c0701b06c1b06c1a0681906419064180601806018060180601705c1705c1705c1605816058150541505415054140501304c1304c120481204812048110441004010040100400f03c0f03c0f03c0e0380e0380d0340c0300c0300b02c0b02c0b02c0a02809024090240902408020080200701c06018060180501404010040100300c020080100000 else (if i < 2 then 0xd8360d8360d8350d4350d4350d4350d4350d4340d0330cc330cc330cc320c8320c8310c4300c0300c02f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2e0b82e0b82e0b82e0b82e0b82e0b82d0b42c0b02c0b02b0ac2a0a82a0a82a0a82a0a82a0a8290a4280a0280a0280a02709c2709c2709c26098260982509425094250942409024090240902308c2208822088220882208822088210842008020080200801f07c1f else 0x1304b12c4b12c4a1284a1284a128491244912449124481204812048120481204711c4711c4711c46118461184511444110441104411044110441104310c4310c4310c421084210842108421084210842108421084110441104401003f0fc3f0fc3e0f83e0f83e0f83e0f83e0f83e0f83e0f83d0f43d0f43d0f43d0f43d0f43c0f03b0ec3b0ec3a0e83a0e83a0e8390e4380e0380e0380e0370dc370dc370dc36)) else (if i < 5 then (if i < 4 then 0x184611846018060180601805f17c5f17c5e1785e1785e1785e1785d1745d1745c1705c1705c1705c1705b16c5b16c5b16c5b16c5b16c5b16c5a1685a1685916458160581605715c5715c5715c5715c56158561585615855154551545415054150541505314c52148521485214852148521485114450140501405014050140501404f13c4f13c4f13c4f13c4e1384e1384d1344d1344d1344d1344c1304c1304c else 0x1cc731cc731cc731cc731cc721c8721c8721c8721c8721c8721c8711c4701c0701c06f1bc6f1bc6f1bc6e1b86e1b86e1b86d1b46c1b06c1b06c1b06b1ac6b1ac6b1ac6a1a86a1a86a1a86a1a86a1a8691a4691a4691a4681a06719c6719c6719c66198661986619865194651946519465194651946419064190641906318c6318c6318c6318c6318c6318c6318c6318c6318c621886118461184611846118461) else (if i < 6 then 0x21c8721c8721c8721c8621886218852148521485214842108421084210842108320c8320c822088220882208812048120481204802008020080200802007f1fc7f1fc7f1fc7f1fc7f1fc7e1f87e1f87e1f87e1f87d1f47d1f47d1f47d1f47d1f47c1f07c1f07c1f07c1f07b1ec7b1ec7b1ec7a1e87a1e8791e4791e4791e4791e4791e4791e4781e0771dc771dc771dc761d8761d8761d8751d4751d4741d073 else 0x2689a2689a2689a2689a2689926499264982609725c9725c962589625896258962589625896258962589525495254942509324c9324c922489224892248922489224892248922489124491244912449124491244902408f23c8f23c8e2388d2348d2348d2348d2348d2348c2308b22c8b22c8b22c8b22c8b22c8b22c8a2288a2288a2288a2288a22889224892248922489224892248922489224882208822087))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x2b0ac2b0ab2acaa2a8aa2a8aa2a8a92a4a92a4a82a0a82a0a82a0a82a0a82a0a82a0a729ca729ca729ca6298a6298a6298a6298a5294a5294a5294a4290a4290a4290a328ca328ca2288a2288a2288a2288a2288a2288a2288a1284a1284a1284a0280a0280a02809f27c9f27c9e2789e2789e2789e2789d2749d2749d2749d2749d2749c2709c2709c2709c2709b26c9b26c9a2689a2689a2689a2689a2689a else 0x2f8bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bc2f0bc2f0bc2f0bb2ecbb2ecbb2ecba2e8ba2e8ba2e8ba2e8b92e4b92e4b92e4b82e0b82e0b82e0b72dcb72dcb62d8b52d4b52d4b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b32ccb32ccb32ccb22c8b12c4b12c4b12c4b12c4b12c4b02c0af2bcaf2bcaf2bcaf2bcaf2bcae2b8ae2b8ae2b8ad2b4ac2b0ac2b0ac2b0ac) else (if i < 10 then 0x33cce338cd334cd334cd334cd334cd334cd334cd334cd334cd334cc330cc330cc330cc330cc330cb32ccb32ccb32ccb32ccb32ccb32cca328ca328ca328c9324c8320c8320c8320c731cc731cc731cc6318c6318c5314c5314c5314c5314c5314c5314c4310c4310c4310c4310c330cc330cc330cc2308c2308c2308c1304c1304c1304c1304c1304c0300c0300c0300c0300bf2fcbf2fcbf2fcbf2fcbf2fcbe else 0x378de378de378de378de378dd374dd374dd374dd374dd374dd374dd374dd374dd374dc370dc370dc370dc370db36cdb36cdb36cda368da368da368d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d8360d8360d8360d735cd6358d6358d6358d6358d6358d6358d5354d5354d4350d334cd334cd2348d2348d2348d1344d0340d0340d0340cf33ccf)) else (if i < 13 then (if i < 12 then 0x3c8f23c8f23c8f13c4f13c4f13c4f13c4f03c0f03c0f03c0f03c0f03c0f03c0ef3bcef3bcef3bcef3bcef3bcef3bcee3b8ee3b8ee3b8ed3b4ed3b4ec3b0eb3aceb3acea3a8e93a4e93a4e93a4e93a4e93a4e83a0e83a0e83a0e83a0e83a0e83a0e739ce739ce739ce6398e5394e5394e4390e4390e4390e4390e338ce338ce338ce2388e2388e1384e0380e0380df37cdf37cdf37cdf37cdf37cdf37cdf37cde else 0x4150441104411044110340d0340d0340d0340d0340d0340d0340d0340d0340d0340d024090240902409024090240901405014050140500400ff3fcff3fcff3fcfe3f8fe3f8fd3f4fc3f0fc3f0fc3f0fb3ecfb3ecfa3e8fa3e8fa3e8fa3e8fa3e8fa3e8fa3e8f93e4f93e4f83e0f83e0f83e0f83e0f73dcf73dcf63d8f63d8f63d8f63d8f53d4f53d4f53d4f43d0f43d0f33ccf33ccf33ccf23c8f23c8f23c8f2) else (if i < 14 then 0x459164591545514451144511344d1344d1344d1244912449124491244912449124491244912449124491144511445114451044110441104410f43d0f43d0f43d0e4390e4390e4390e4390d4350d4350d4350d4350d4350c4310b42d0b42d0b42d0b42d0b42d0b42d0a4290a4290a4290a4290a4290942508421084210741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d064190541505 else 0x4952549525495254952449124491244912348d2348d2348d2248922489224892248922489224892148521485214852148521485204811f47d1f47d1e4791d4751d4751c4711c4711c4711b46d1b46d1b46d1b46d1b46d1b46d1b46d1a4691a4691a4691a4691a4691a4691a4691a469194651946519465194651846118461184611846118461184611745d1745d1745d1745d1745d1645916459164591645916)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x4d5354d5354d5354d5354d5344d1344d1344d1344d1344d1334cd324c9324c9324c9324c9324c9314c5314c5314c5304c1304c1304c1304c12f4bd2f4bd2e4b92d4b52d4b52c4b12c4b12c4b12b4ad2b4ad2b4ad2b4ad2a4a92a4a92a4a9294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5284a12749d2749d2749d2749d2749d2749d2749d2749d26499254952549525495254952549525 else (if i < 17 then 0x519465194651946519465194651946519465194551545515455154551544511445114451144511445114350d4250942509415054150541505405013f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3e4f93d4f53d4f53d4f53d4f53d4f53d4f53c4f13c4f13c4f13c4f13c4f13b4ed3a4e93a4e9394e5384e1384e1384e1384e1384e1384e1374dd374dd374dd364d9364d9364d9364d9364d9354d5354d535 else 0x55956559565595655955555555555455154551545515354d5354d5354d525495254952549525495154551545505414f53d4f53d4f53d4f53d4f53d4f53d4f53d4f53d4e5394e5394e5394e5394d5354d5354c5314b52d4b52d4b52d4b52d4b52d4b52d4b52d4b52d4a5294a5294a5294a52949525495254952548521485214751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4651946)) else (if i < 20 then (if i < 19 then 0x5a1685a1685a1685a1685a16759d6759d6759d6659966599665996559565595655956559565595655956459164591645916358d6358d6258962589625896158560581605815f57d5f57d5f57d5e5795e5795e5795e5795e5795e5795e5795d5755d5755d5755c5715c5715b56d5b56d5b56d5a56959565595655956558561585615856158561585615856158561585615856158561585615755d565595655956 else 0x5dd775dd765d9765d9765d9755d5745d1745d1745d1735cd735cd725c9725c9725c9725c9715c5715c5715c5715c5715c5705c1705c1705c1705c1705c1705c1705c1705c1705c16f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6e5b96e5b96d5b56d5b56d5b56c5b16c5b16c5b16c5b16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5a96a5a96a5a9695a5695a5685a1685a168) else (if i < 21 then 0x61985615856158461184611846118360d8360d8360d826098260982609826098160581605806017f5fd7f5fd7f5fd7f5fd7f5fd7e5f97e5f97e5f97e5f97e5f97e5f97e5f97d5f57d5f57d5f57d5f57d5f57d5f57c5f17c5f17b5ed7b5ed7b5ed7b5ed7a5e97a5e97a5e97a5e97a5e97a5e97a5e97a5e9795e5785e1785e1785e1785e1785e1785e1775dd775dd775dd775dd775dd775dd775dd775dd775dd77 else 0x665996659966599665996659966599665986619765d9765d966599665996659956559465194651946519465194651946519364d9364d9364d9364d9364d926499264992649926499264992649926499164591645906419064190641906418f63d8f63d8f63d8f63d8f63d8e6398d6358d6358d6358d6358d6358c6318c6318c6318b62d8a6298a629896258962589625896258862188621886218761d8761d86))) else (if i < 26 then (if i < 24 then (if i < 23 then 0x6a1a86a1a86a1a769da769da769da769da769da769da6699a6699a6699a6699a6699a5695a5695a5695a5695a4691a4691a4691a368da368da368da2689a2689a2689a2689a2689a1685a1685a1685a1685a0681a0681a0681a0681a0681a0681a0681a0681a06819f67d9f67d9e6799e6799e6799d6759d6759d6759d6759c6719c6719c6719b66d9b66d9a6699a6699a6699a6699a6699a6699a6699966599 else 0x6ddb76ddb76ddb66d9b66d9b66d9b56d5b56d5b56d5b56d5b56d5b56d5b46d1b46d1b46d1b46d1b36cdb36cdb26c9b26c9b26c9b26c9b26c9b26c9b26c9b16c5b16c5b06c1b06c1b06c1b06c1af6bdaf6bdaf6bdaf6bdaf6bdae6b9ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b1ab6adab6adab6adaa6a9aa6a9aa6a9a96a5a96a5a86a1a86a1a86a1a86a1a8) else (if i < 25 then 0x711c4711c4711c4711c4711c370dc370dc2709c2709c2709c1705c1705c1705c1705c1705c1705c0701bf6fdbf6fdbe6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bc6f1bb6edbb6edbb6edbb6edbb6edba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9b96e5b96e5b96e5b86e1b86e1b76ddb76ddb76ddb7 else 0x751d4751d4751d374dd374dd2749d2749d2749d1745d1745d1745d0741d0741d0741cf73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cd735cd735cd735cd735cd735cd735cc731cb72dcb72dca729c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c8721c8721c8721c8721c771dc771dc6719c6719c6719c6719c5715c5715c5715c4711c4)) else (if i < 28 then (if i < 27 then 0x789e2789e2789e2789e1785e1785e1785e1785e1785e1785e1785e1785e0781e0781e0781e0781e0781e0781e0781e0781e0781e0781df77ddf77ddf77dde779de779de779de779de779de779de779de779dd775dc771dc771dc771dc771dc771dc771dc771dc771db76dda769da769da769da769da769d9765d8761d8761d8761d8761d8761d8761d775dd775dd6759d6759d6759d6759d6759d6759d5755d4 else 0x7d9f57d5f47d1f47d1f47d1f47d1f47d1f37cdf37cdf37cdf37cdf37cdf37cdf27c9f17c5f17c5f17c5f17c5f17c5f07c1f07c1f07c1ef7bdee7b9ee7b9ee7b9ed7b5ed7b5ec7b1eb7adeb7adeb7adeb7adeb7adea7a9ea7a9ea7a9e97a5e97a5e97a5e97a5e97a5e97a5e87a1e87a1e87a1e87a1e779de779de779de779de779de779de779de779de779de779de779de6799e5795e5795e4791e378de378de2) else (if i < 29 then 0x81a0681a0581605816058160581604812048120380e0380e0380e0280a0280a0280a0280a0280a0280a0280a018060180600801ff7fdff7fdff7fdff7fdff7fdff7fdfe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fd7f5fd7f5fd7f5fc7f1fc7f1fc7f1fb7edfb7edfb7edfb7edfa7e9fa7e9fa7e9f97e5f97e5f87e1f87e1f87e1f77ddf77ddf77ddf77ddf77ddf77ddf77ddf67d9f67d9f67d9f67d9f6 else 0x8521485214852148521384e1384e1384e1384e1384e1284a1184611846118461184611846118461184611846118461084210842108420f83e0f83e0e83a0e83a0e83a0e83a0e83a0e83a0e83a0d8360d8360d8360d8360d8360c8320b82e0b82e0b82e0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0982609826098260882208822088220781e0781e0781e0781e0681a0681a0681a06)))))
private def tiny (n : ℕ) : ℕ := (tinyPacket (n/128) >>> (10*(n%128))) % 1024
private def checkTiny (n : ℕ) : Bool := tiny n == direct n

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def t0 : PLift (good checkTiny 0 960) := ⟨by unfold good; decide +kernel⟩
private def t960 : PLift (good checkTiny 960 960) := ⟨by unfold good; decide +kernel⟩
private def t1920 : PLift (good checkTiny 1920 960) := ⟨by unfold good; decide +kernel⟩
private def t2880 : PLift (good checkTiny 2880 960) := ⟨by unfold good; decide +kernel⟩
private theorem tiny_ok : good checkTiny 0 3840 := (join_good checkTiny 0 1920 1920 (join_good checkTiny 0 960 960 t0.down t960.down) (join_good checkTiny 1920 960 960 t1920.down t2880.down))
end

def fast (n : ℕ) : ℕ := if n < 3840 then tiny n else direct n

theorem fast_correct (n : ℕ) (hn : n ≤ 710000) : fast n = Nat.primeCounting n := by
  rw [← direct_correct n hn, fast]
  split_ifs with h
  · exact beq_iff_eq.mp (of_good checkTiny tiny_ok h)
  · rfl

end WheelTableA10425

end

section

/-! The Legendre and Meissel identities come from PR #125387 by VestigeClub, Physbuzz, Daniel Veljjanoski, rleshner and Genbox. The generic two-sum interface and W854 application are by @tharunekam. -/

open Finset
namespace CompactRank10425Wheel

lemma legendre {ps : List ℕ} (hsort : ps.Pairwise (· > ·)) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hcomp : ∀ p ∈ ps, ∀ q, Nat.Prime q → q < p → q ∈ ps) (x : ℕ) :
    ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x =
      ((Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)).card := by
  let sieveSet (ps : List ℕ) (x : ℕ) := (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)
  have mem_sieveSet {ps : List ℕ} {x n : ℕ} :
      n ∈ sieveSet ps x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ n := by
    simp [sieveSet]

  have sieveSet_nil (x : ℕ) : sieveSet [] x = Finset.Icc 1 x := by
    ext n; simp [sieveSet]

  /- Legendre's recursion step. -/
  have card_sieveSet_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p)
      (x : ℕ) :
      (sieveSet (p :: ps) x).card = (sieveSet ps x).card - (sieveSet ps (x / p)).card := by
    have hsplit : sieveSet (p :: ps) x = (sieveSet ps x).filter (fun n => ¬ p ∣ n) := by
      ext n; simp [sieveSet, List.mem_cons]; tauto
    have himage : (sieveSet ps x).filter (fun n => p ∣ n) = (sieveSet ps (x / p)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, mem_sieveSet, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at h1
          · exact hm
        · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact hx)
        · intro q hq' hdvd
          exact hq q hq' (dvd_mul_of_dvd_right hdvd p)
      · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
        · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
        · intro q hq' hdvd
          obtain ⟨hqp, hqne⟩ := hps q hq'
          rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
          · exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 h)
          · exact hq q hq' h
    have hcard := Finset.card_filter_add_card_filter_not (s := sieveSet ps x) (fun n => p ∣ n)
    rw [himage, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at hcard
    rw [hsplit]
    omega

  /- Pruning: below `p`, only `1` survives the sieve by all primes less than `p`. -/
  have card_sieveSet_of_lt {p : ℕ} {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime)
      (hcomplete : ∀ q, q.Prime → q < p → q ∈ ps) {x : ℕ} (hx : x < p) :
      (sieveSet (p :: ps) x).card = if x = 0 then 0 else 1 := by
    split_ifs with h0
    · subst h0; simp [sieveSet]
    · have : sieveSet (p :: ps) x = {1} := by
        ext n
        simp only [mem_sieveSet, Finset.mem_singleton, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, hnx⟩, -, hq⟩
          by_contra hne
          have hn1 : n ≠ 1 := hne
          have hmf := Nat.minFac_prime hn1
          have hlt : Nat.minFac n < p := lt_of_le_of_lt (Nat.minFac_le (by omega)) (by omega)
          exact hq _ (hcomplete _ hmf hlt) (Nat.minFac_dvd n)
        · rintro rfl
          refine ⟨⟨le_rfl, by omega⟩, ?_, ?_⟩
          · intro h
            have := Nat.le_of_dvd one_pos h
            omega
          · intro q hq; exact Nat.Prime.not_dvd_one (hps q hq)
      rw [this, Finset.card_singleton]

  change _ = (sieveSet ps x).card
  induction ps generalizing x with
  | nil => simp [sieveSet_nil]
  | cons p ps ih =>
    obtain ⟨hgt,hs⟩ := List.pairwise_cons.mp hsort
    have hp := hprime p List.mem_cons_self
    have hq (q) (hq : q ∈ ps) := hprime q (List.mem_cons_of_mem p hq)
    have hc (q) (h : q.Prime) (lt : q < p) : q ∈ ps := by
      rcases List.mem_cons.mp (hcomp p List.mem_cons_self q h lt) with eq | hm
      · omega
      · exact hm
    have closed (r) (hr : r ∈ ps) (q) (h : q.Prime) (lt : q < r) := hc q h (lt.trans (hgt r hr))
    simp only [List.foldr_cons]
    split_ifs with lt zero
    · rw [card_sieveSet_of_lt hq hc lt, if_pos zero]
    · rw [card_sieveSet_of_lt hq hc lt, if_neg zero]
    · rw [card_sieveSet_cons hp (fun q h => ⟨hq q h, (hgt q h).ne⟩), ih hs hq closed, ih hs hq closed]

lemma legendre_range (y x : ℕ) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) =
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card := by
  let ps := ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse
  have mem (p : ℕ) : p ∈ ps ↔ p ∈ Nat.primesLE y := by simp [ps, Nat.mem_primesLE]
  have hsort : ps.Pairwise (· > ·) := by
    apply List.pairwise_reverse.mpr
    exact List.pairwise_lt_range.filter _
  have e := legendre hsort (fun p hp => Nat.prime_of_mem_primesLE ((mem p).mp hp))
    (fun p hp q hq hlt => (mem q).mpr (Nat.mem_primesLE.mpr ⟨hlt.le.trans (Nat.le_of_mem_primesLE ((mem p).mp hp)), hq⟩)) x
  convert e using 1
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem]

/-- At a cube-root cutoff, every surviving composite has exactly two prime factors,
with multiplicity. Sorting the factors makes this parametrization injective. -/
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card := by
  classical
  let R := (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)
  let T := R.filter (fun n => n ≠ 1 ∧ ¬n.Prime)
  let B := (Nat.primesLE z).filter (y < ·)
  let Q (p : ℕ) := (Nat.primesLE (x/p)).filter (p ≤ ·)
  have memR (n) : n ∈ R ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ Nat.primesLE y, ¬ p ∣ n := by simp [R]
  have memT (n) : n ∈ T ↔ n ∈ R ∧ n ≠ 1 ∧ ¬n.Prime := by simp [T]
  have memB (p) : p ∈ B ↔ (p ≤ z ∧ p.Prime) ∧ y < p := by simp [B, Nat.mem_primesLE]
  have memQ (p q) : q ∈ Q p ↔ (q ≤ x/p ∧ q.Prime) ∧ p ≤ q := by simp [Q, Nat.mem_primesLE]
  have least {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) : (p*q).minFac = p := by
    have hn : p*q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hm := Nat.minFac_prime hn
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a | b
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp a).symm.le
    · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp b).symm
  have pair : (B.sigma Q).card = T.card := by
    apply card_bij (fun a _ => a.1 * a.2)
    · intro ⟨p,q⟩ h
      obtain ⟨hb,hq⟩ := mem_sigma.mp h
      obtain ⟨⟨_,pp⟩,yp⟩ := (memB p).mp hb
      obtain ⟨⟨ub,qp⟩,ord⟩ := (memQ p q).mp hq
      have pos := Nat.mul_pos pp.pos qp.pos
      have bound : p*q ≤ x := by simpa [mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp ub
      apply (memT _).mpr
      refine ⟨(memR _).mpr ⟨⟨pos,bound⟩, ?_⟩, ?_, ?_⟩
      · intro r hr hd
        obtain ⟨ry,rp⟩ := Nat.mem_primesLE.mp hr
        rcases rp.dvd_mul.mp hd with a | b
        · have := (Nat.prime_dvd_prime_iff_eq rp pp).mp a; omega
        · have := (Nat.prime_dvd_prime_iff_eq rp qp).mp b; omega
      · have := pp.two_le; have := qp.two_le; dsimp; nlinarith
      · intro prime
        have := (Nat.prime_dvd_prime_iff_eq pp prime).mp (dvd_mul_right p q)
        have := pp.two_le; have := qp.two_le; dsimp at *; nlinarith
    · intro ⟨p,q⟩ ha ⟨r,s⟩ hb eq
      obtain ⟨ha,hq⟩ := mem_sigma.mp ha
      obtain ⟨hb,hs⟩ := mem_sigma.mp hb
      obtain ⟨⟨_,pp⟩,_⟩ := (memB p).mp ha
      obtain ⟨⟨_,rp⟩,_⟩ := (memB r).mp hb
      obtain ⟨⟨_,qp⟩,a⟩ := (memQ p q).mp hq
      obtain ⟨⟨_,sp⟩,b⟩ := (memQ r s).mp hs
      change p*q=r*s at eq
      have same := (least pp qp a).symm.trans ((congrArg Nat.minFac eq).trans (least rp sp b))
      subst r
      obtain rfl := Nat.eq_of_mul_eq_mul_left pp.pos eq
      rfl
    · intro n hn
      obtain ⟨hr,ne,np⟩ := (memT n).mp hn
      obtain ⟨⟨pos,bound⟩,rough⟩ := (memR n).mp hr
      let p := n.minFac
      let q := n / p
      have pp : p.Prime := Nat.minFac_prime ne
      have product : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have ord : p ≤ q := Nat.minFac_le_div pos np
      have yp : y < p := by
        by_contra! h
        exact rough _ (Nat.mem_primesLE.mpr ⟨h,pp⟩) (Nat.minFac_dvd n)
      have qp : q.Prime := by
        by_contra hq
        have qpos : 0 < q := pp.pos.trans_le ord
        have qq := Nat.minFac_sq_le_self qpos hq
        have qne : q ≠ 1 := by have := pp.two_le; omega
        have rprime := Nat.minFac_prime qne
        have yr : y < q.minFac := by
          by_contra! h
          apply rough _ (Nat.mem_primesLE.mpr ⟨h,rprime⟩)
          rw [← product]
          exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
        have b := Nat.mul_le_mul (show y+1 ≤ p by omega)
          (le_trans (Nat.pow_le_pow_left (show y+1 ≤ q.minFac by omega) 2) qq)
        nlinarith only [product,b,bound,cube]
      have pz : p ≤ z := by
        by_contra! h
        have a := Nat.mul_le_mul (show z+1≤p by omega) (show z+1≤q by omega)
        nlinarith only [product,a,sq,bound]
      refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨(memB _).mpr ⟨⟨pz,pp⟩,yp⟩,
        (memQ _ _).mpr ⟨⟨(Nat.le_div_iff_mul_le pp.pos).mpr ?_,qp⟩,ord⟩⟩, product⟩
      simpa [mul_comm,product] using (product.le.trans bound)
  have primepart : R.filter Nat.Prime = (Nat.primesLE x).filter (fun n => ¬ n ≤ y) := by
    ext n
    simp only [mem_filter,memR,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,ub⟩,r⟩,np⟩
      exact ⟨⟨ub,np⟩,fun h => r n ⟨h,np⟩ (dvd_refl n)⟩
    · rintro ⟨⟨ub,np⟩,gt⟩
      refine ⟨⟨⟨np.one_le,ub⟩,fun p hp hd => ?_⟩, np⟩
      exact gt (((Nat.prime_dvd_prime_iff_eq hp.2 np).mp hd) ▸ hp.1)
  have low : (Nat.primesLE x).filter (· ≤ y) = Nat.primesLE y := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  have other : R.filter (fun n => ¬n.Prime) = insert 1 T := by
    ext n
    simp only [mem_filter,mem_insert,memT]
    constructor
    · rintro ⟨hr,hp⟩; by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨hr,h,hp⟩
    · rintro (rfl | ⟨hr,_,hp⟩)
      · exact ⟨(memR _).mpr ⟨⟨le_rfl,hx⟩,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩,Nat.not_prime_one⟩
      · exact ⟨hr,hp⟩
  have one : 1 ∉ T := fun h => ((memT 1).mp h).2.1 rfl
  have v := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have w := card_filter_add_card_filter_not (s:=Nat.primesLE x) (· ≤ y)
  rw [primepart,other,card_insert_of_notMem one] at v
  rw [low] at w
  rw [card_sigma] at pair
  change R.card + _ = 1 + _ + ∑ p ∈ B, (Q p).card
  omega

/-- Interval subtraction evaluates each row of the semiprime count using only ordinary prime counts. -/
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1) := by
  have eq : (Nat.primesLE t).filter (fun n => ¬p ≤ n) = Nat.primesLE (p-1) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,pr⟩,lt⟩; exact ⟨by omega,pr⟩
    · rintro ⟨ub,pr⟩; exact ⟨⟨by omega,pr⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s:=Nat.primesLE t) (p ≤ ·)
  rw [eq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  omega

lemma rank_of_parts {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) +
      (Nat.primesLE y).card = a)
    (pairs : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (result : 1+r+b = a) : Nat.primeCounting x = r := by
  have e := meissel hx hy cube sq
  have row (p : ℕ) (hp : p ∈ (Nat.primesLE z).filter (y < ·)) := by
    have bound := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    have pos := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
    exact prime_row pos ((Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_le_mul bound bound).trans zs))
  rw [legendre_range] at sieved
  rw [sum_congr rfl row, pairs, Nat.primesLE_card_eq_primeCounting x] at e
  omega

private def contribution (x y : ℕ) (tab : ℕ → ℕ) (prime : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if prime p then tab (x/p) - tab (p-1) else 0 else 0

private def blockSum (f : ℕ → ℕ) (lo len val : ℕ) : Prop :=
  ((List.range' lo len).map f).sum = val

private theorem join_sums (f : ℕ → ℕ) {lo a b u v : ℕ}
    (h : blockSum f lo a u) (k : blockSum f (lo+a) b v) :
    blockSum f lo (a+b) (u+v) := by
  unfold blockSum at *
  rw [← List.range'_append_1,List.map_append,List.sum_append,h,k]

/-- Count semiprimes by summing over their smaller prime factors in one interval. -/
def semiprimePart (table : ℕ → ℕ) (test : ℕ → Bool) (x y lo len : ℕ) : ℕ :=
  ((List.range' lo len).map (contribution x y table test)).sum

theorem joinSemiprimeParts (table : ℕ → ℕ) (test : ℕ → Bool) (x y lo a b m n : ℕ)
    (left : semiprimePart table test x y lo a = m)
    (right : semiprimePart table test x y (lo+a) b = n) :
    semiprimePart table test x y lo (a+b) = m+n :=
  join_sums (contribution x y table test) left right

end CompactRank10425Wheel

end

section

/-! A common list of primes and their predecessor ranks suffices for every
semiprime sum. These identities also apply to arbitrary tables and tests. -/

namespace W854.IndexedPairs
open CompactRank10425Wheel

def encode (table : ℕ → ℕ) (test : ℕ → Bool) (ns : List ℕ) : List (ℕ × ℕ) :=
  (ns.filter test).map (fun p => (p, table (p-1)))

def rowValue (table : ℕ → ℕ) (x y z : ℕ) (row : ℕ × ℕ) : ℕ :=
  if y < row.1 ∧ row.1 ≤ z then table (x / row.1) - row.2 else 0

def currentSum (table : ℕ → ℕ) (x y z : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  (rows.map (rowValue table x y z)).sum

private def dense (table : ℕ → ℕ) (test : ℕ → Bool) (x y p : ℕ) : ℕ :=
  if y < p then if test p then table (x/p) - table (p-1) else 0 else 0

private theorem encode_sum (table : ℕ → ℕ) (test : ℕ → Bool) (x y z : ℕ) (ns : List ℕ) :
    currentSum table x y z (encode table test ns) =
    (ns.map (fun p => if p ≤ z then dense table test x y p else 0)).sum := by
  induction ns with
  | nil => rfl
  | cons p ps ih =>
    cases h : test p <;> by_cases hy : y < p <;> by_cases hz : p ≤ z <;>
      simp_all [encode, currentSum, rowValue, dense]

private theorem sum_clipped_add (f : ℕ → ℕ) (z d : ℕ) :
    ((List.range (z+1+d)).map (fun p => if p ≤ z then f p else 0)).sum =
    ((List.range (z+1)).map f).sum := by
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact if_pos (Nat.le_of_lt_succ (List.mem_range.mp hp))
  | succ d ih =>
    rw [show z+1+(d+1) = (z+1+d)+1 by omega, List.range_succ, List.map_append,
      List.sum_append, ih]
    simp [show ¬ z+1+d ≤ z by omega]

private theorem sum_clipped (f : ℕ → ℕ) (z n : ℕ) (hz : z+1 ≤ n) :
    ((List.range n).map (fun p => if p ≤ z then f p else 0)).sum =
    ((List.range (z+1)).map f).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  exact sum_clipped_add f z d

theorem encode_interval_join (table : ℕ → ℕ) (test : ℕ → Bool) (lo a b : ℕ)
    (left right : List (ℕ × ℕ))
    (h : encode table test (List.range' lo a) = left)
    (k : encode table test (List.range' (lo+a) b) = right) :
    encode table test (List.range' lo (a+b)) = left ++ right := by
  rw [← List.range'_append_1, ← h, ← k]
  simp [encode]

theorem sum_join (table : ℕ → ℕ) (x y z : ℕ) {left right : List (ℕ × ℕ)}
    {a b : ℕ} (u : currentSum table x y z left = a)
    (v : currentSum table x y z right = b) :
    currentSum table x y z (left ++ right) = a+b := by
  simpa only [currentSum, List.map_append, List.sum_append] using congrArg₂ Nat.add u v

theorem to_semiprime (table : ℕ → ℕ) (test : ℕ → Bool) (x y z n pairs : ℕ)
    {rows : List (ℕ × ℕ)} (hz : z+1 ≤ n)
    (e : encode table test (List.range' 0 n) = rows)
    (v : currentSum table x y z rows = pairs) :
    semiprimePart table test x y 0 (z+1) = pairs := by
  rw [← e, ← List.range_eq_range', encode_sum, sum_clipped _ _ _ hz, List.range_eq_range'] at v
  exact v
end W854.IndexedPairs

end

section

namespace W854.IndexedTable
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b0 : List (ℕ × ℕ) := [(2,0),(3,1),(5,2),(7,3),(11,4),(13,5),(17,6),(19,7),(23,8),(29,9),(31,10),(37,11),(41,12),(43,13),(47,14),(53,15),(59,16),(61,17),(67,18),(71,19),(73,20),(79,21),(83,22),(89,23),(97,24),(101,25),(103,26),(107,27),(109,28),(113,29),(127,30),(131,31),(137,32),(139,33),(149,34),(151,35),(157,36),(163,37),(167,38),(173,39),(179,40),(181,41),(191,42),(193,43),(197,44),(199,45),(211,46),(223,47),(227,48),(229,49),(233,50),(239,51),(241,52),(251,53),(257,54),(263,55),(269,56),(271,57),(277,58),(281,59),(283,60),(293,61),(307,62),(311,63),(313,64),(317,65),(331,66),(337,67),(347,68),(349,69),(353,70),(359,71),(367,72),(373,73),(379,74),(383,75),(389,76),(397,77),(401,78),(409,79),(419,80),(421,81),(431,82),(433,83),(439,84),(443,85),(449,86),(457,87),(461,88),(463,89),(467,90),(479,91),(487,92),(491,93),(499,94),(503,95),(509,96),(521,97),(523,98),(541,99),(547,100),(557,101),(563,102),(569,103),(571,104),(577,105),(587,106),(593,107),(599,108),(601,109),(607,110),(613,111),(617,112),(619,113),(631,114),(641,115),(643,116),(647,117),(653,118),(659,119),(661,120),(673,121),(677,122),(683,123),(691,124),(701,125),(709,126),(719,127),(727,128),(733,129),(739,130),(743,131),(751,132),(757,133),(761,134),(769,135),(773,136),(787,137),(797,138),(809,139),(811,140),(821,141),(823,142),(827,143),(829,144),(839,145),(853,146),(857,147),(859,148),(863,149),(877,150),(881,151),(883,152),(887,153),(907,154),(911,155),(919,156),(929,157),(937,158),(941,159),(947,160),(953,161),(967,162),(971,163),(977,164),(983,165),(991,166),(997,167),(1009,168),(1013,169),(1019,170),(1021,171)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e0 : encode table test (List.range' 0 1024) = b0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix1 := b0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix1 : encode table test (List.range' 0 1024) = prefix1 :=
  e0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b1 : List (ℕ × ℕ) := [(1031,172),(1033,173),(1039,174),(1049,175),(1051,176),(1061,177),(1063,178),(1069,179),(1087,180),(1091,181),(1093,182),(1097,183),(1103,184),(1109,185),(1117,186),(1123,187),(1129,188),(1151,189),(1153,190),(1163,191),(1171,192),(1181,193),(1187,194),(1193,195),(1201,196),(1213,197),(1217,198),(1223,199),(1229,200),(1231,201),(1237,202),(1249,203),(1259,204),(1277,205),(1279,206),(1283,207),(1289,208),(1291,209),(1297,210),(1301,211),(1303,212),(1307,213),(1319,214),(1321,215),(1327,216),(1361,217),(1367,218),(1373,219),(1381,220),(1399,221),(1409,222),(1423,223),(1427,224),(1429,225),(1433,226),(1439,227),(1447,228),(1451,229),(1453,230),(1459,231),(1471,232),(1481,233),(1483,234),(1487,235),(1489,236),(1493,237),(1499,238),(1511,239),(1523,240),(1531,241),(1543,242),(1549,243),(1553,244),(1559,245),(1567,246),(1571,247),(1579,248),(1583,249),(1597,250),(1601,251),(1607,252),(1609,253),(1613,254),(1619,255),(1621,256),(1627,257),(1637,258),(1657,259),(1663,260),(1667,261),(1669,262),(1693,263),(1697,264),(1699,265),(1709,266),(1721,267),(1723,268),(1733,269),(1741,270),(1747,271),(1753,272),(1759,273),(1777,274),(1783,275),(1787,276),(1789,277),(1801,278),(1811,279),(1823,280),(1831,281),(1847,282),(1861,283),(1867,284),(1871,285),(1873,286),(1877,287),(1879,288),(1889,289),(1901,290),(1907,291),(1913,292),(1931,293),(1933,294),(1949,295),(1951,296),(1973,297),(1979,298),(1987,299),(1993,300),(1997,301),(1999,302),(2003,303),(2011,304),(2017,305),(2027,306),(2029,307),(2039,308)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e1 : encode table test (List.range' 1024 1024) = b1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix2 := prefix1 ++ b1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix2 : encode table test (List.range' 0 2048) = prefix2 :=
  encode_interval_join table test 0 1024 1024 _ _ eprefix1 e1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b2 : List (ℕ × ℕ) := [(2053,309),(2063,310),(2069,311),(2081,312),(2083,313),(2087,314),(2089,315),(2099,316),(2111,317),(2113,318),(2129,319),(2131,320),(2137,321),(2141,322),(2143,323),(2153,324),(2161,325),(2179,326),(2203,327),(2207,328),(2213,329),(2221,330),(2237,331),(2239,332),(2243,333),(2251,334),(2267,335),(2269,336),(2273,337),(2281,338),(2287,339),(2293,340),(2297,341),(2309,342),(2311,343),(2333,344),(2339,345),(2341,346),(2347,347),(2351,348),(2357,349),(2371,350),(2377,351),(2381,352),(2383,353),(2389,354),(2393,355),(2399,356),(2411,357),(2417,358),(2423,359),(2437,360),(2441,361),(2447,362),(2459,363),(2467,364),(2473,365),(2477,366),(2503,367),(2521,368),(2531,369),(2539,370),(2543,371),(2549,372),(2551,373),(2557,374),(2579,375),(2591,376),(2593,377),(2609,378),(2617,379),(2621,380),(2633,381),(2647,382),(2657,383),(2659,384),(2663,385),(2671,386),(2677,387),(2683,388),(2687,389),(2689,390),(2693,391),(2699,392),(2707,393),(2711,394),(2713,395),(2719,396),(2729,397),(2731,398),(2741,399),(2749,400),(2753,401),(2767,402),(2777,403),(2789,404),(2791,405),(2797,406),(2801,407),(2803,408),(2819,409),(2833,410),(2837,411),(2843,412),(2851,413),(2857,414),(2861,415),(2879,416),(2887,417),(2897,418),(2903,419),(2909,420),(2917,421),(2927,422),(2939,423),(2953,424),(2957,425),(2963,426),(2969,427),(2971,428),(2999,429),(3001,430),(3011,431),(3019,432),(3023,433),(3037,434),(3041,435),(3049,436),(3061,437),(3067,438)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e2 : encode table test (List.range' 2048 1024) = b2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix3 := prefix2 ++ b2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix3 : encode table test (List.range' 0 3072) = prefix3 :=
  encode_interval_join table test 0 2048 1024 _ _ eprefix2 e2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b3 : List (ℕ × ℕ) := [(3079,439),(3083,440),(3089,441),(3109,442),(3119,443),(3121,444),(3137,445),(3163,446),(3167,447),(3169,448),(3181,449),(3187,450),(3191,451),(3203,452),(3209,453),(3217,454),(3221,455),(3229,456),(3251,457),(3253,458),(3257,459),(3259,460),(3271,461),(3299,462),(3301,463),(3307,464),(3313,465),(3319,466),(3323,467),(3329,468),(3331,469),(3343,470),(3347,471),(3359,472),(3361,473),(3371,474),(3373,475),(3389,476),(3391,477),(3407,478),(3413,479),(3433,480),(3449,481),(3457,482),(3461,483),(3463,484),(3467,485),(3469,486),(3491,487),(3499,488),(3511,489),(3517,490),(3527,491),(3529,492),(3533,493),(3539,494),(3541,495),(3547,496),(3557,497),(3559,498),(3571,499),(3581,500),(3583,501),(3593,502),(3607,503),(3613,504),(3617,505),(3623,506),(3631,507),(3637,508),(3643,509),(3659,510),(3671,511),(3673,512),(3677,513),(3691,514),(3697,515),(3701,516),(3709,517),(3719,518),(3727,519),(3733,520),(3739,521),(3761,522),(3767,523),(3769,524),(3779,525),(3793,526),(3797,527),(3803,528),(3821,529),(3823,530),(3833,531),(3847,532),(3851,533),(3853,534),(3863,535),(3877,536),(3881,537),(3889,538),(3907,539),(3911,540),(3917,541),(3919,542),(3923,543),(3929,544),(3931,545),(3943,546),(3947,547),(3967,548),(3989,549),(4001,550),(4003,551),(4007,552),(4013,553),(4019,554),(4021,555),(4027,556),(4049,557),(4051,558),(4057,559),(4073,560),(4079,561),(4091,562),(4093,563)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e3 : encode table test (List.range' 3072 1024) = b3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix4 := prefix3 ++ b3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix4 : encode table test (List.range' 0 4096) = prefix4 :=
  encode_interval_join table test 0 3072 1024 _ _ eprefix3 e3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b4 : List (ℕ × ℕ) := [(4099,564),(4111,565),(4127,566),(4129,567),(4133,568),(4139,569),(4153,570),(4157,571),(4159,572),(4177,573),(4201,574),(4211,575),(4217,576),(4219,577),(4229,578),(4231,579),(4241,580),(4243,581),(4253,582),(4259,583),(4261,584),(4271,585),(4273,586),(4283,587),(4289,588),(4297,589),(4327,590),(4337,591),(4339,592),(4349,593),(4357,594),(4363,595),(4373,596),(4391,597),(4397,598),(4409,599),(4421,600),(4423,601),(4441,602),(4447,603),(4451,604),(4457,605),(4463,606),(4481,607),(4483,608),(4493,609),(4507,610),(4513,611),(4517,612),(4519,613),(4523,614),(4547,615),(4549,616),(4561,617),(4567,618),(4583,619),(4591,620),(4597,621),(4603,622),(4621,623),(4637,624),(4639,625),(4643,626),(4649,627),(4651,628),(4657,629),(4663,630),(4673,631),(4679,632),(4691,633),(4703,634),(4721,635),(4723,636),(4729,637),(4733,638),(4751,639),(4759,640),(4783,641),(4787,642),(4789,643),(4793,644),(4799,645),(4801,646),(4813,647),(4817,648),(4831,649),(4861,650),(4871,651),(4877,652),(4889,653),(4903,654),(4909,655),(4919,656),(4931,657),(4933,658),(4937,659),(4943,660),(4951,661),(4957,662),(4967,663),(4969,664),(4973,665),(4987,666),(4993,667),(4999,668),(5003,669),(5009,670),(5011,671),(5021,672),(5023,673),(5039,674),(5051,675),(5059,676),(5077,677),(5081,678),(5087,679),(5099,680),(5101,681),(5107,682),(5113,683),(5119,684)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e4 : encode table test (List.range' 4096 1024) = b4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix5 := prefix4 ++ b4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix5 : encode table test (List.range' 0 5120) = prefix5 :=
  encode_interval_join table test 0 4096 1024 _ _ eprefix4 e4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b5 : List (ℕ × ℕ) := [(5147,685),(5153,686),(5167,687),(5171,688),(5179,689),(5189,690),(5197,691),(5209,692),(5227,693),(5231,694),(5233,695),(5237,696),(5261,697),(5273,698),(5279,699),(5281,700),(5297,701),(5303,702),(5309,703),(5323,704),(5333,705),(5347,706),(5351,707),(5381,708),(5387,709),(5393,710),(5399,711),(5407,712),(5413,713),(5417,714),(5419,715),(5431,716),(5437,717),(5441,718),(5443,719),(5449,720),(5471,721),(5477,722),(5479,723),(5483,724),(5501,725),(5503,726),(5507,727),(5519,728),(5521,729),(5527,730),(5531,731),(5557,732),(5563,733),(5569,734),(5573,735),(5581,736),(5591,737),(5623,738),(5639,739),(5641,740),(5647,741),(5651,742),(5653,743),(5657,744),(5659,745),(5669,746),(5683,747),(5689,748),(5693,749),(5701,750),(5711,751),(5717,752),(5737,753),(5741,754),(5743,755),(5749,756),(5779,757),(5783,758),(5791,759),(5801,760),(5807,761),(5813,762),(5821,763),(5827,764),(5839,765),(5843,766),(5849,767),(5851,768),(5857,769),(5861,770),(5867,771),(5869,772),(5879,773),(5881,774),(5897,775),(5903,776),(5923,777),(5927,778),(5939,779),(5953,780),(5981,781),(5987,782),(6007,783),(6011,784),(6029,785),(6037,786),(6043,787),(6047,788),(6053,789),(6067,790),(6073,791),(6079,792),(6089,793),(6091,794),(6101,795),(6113,796),(6121,797),(6131,798),(6133,799),(6143,800)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e5 : encode table test (List.range' 5120 1024) = b5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix6 := prefix5 ++ b5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix6 : encode table test (List.range' 0 6144) = prefix6 :=
  encode_interval_join table test 0 5120 1024 _ _ eprefix5 e5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b6 : List (ℕ × ℕ) := [(6151,801),(6163,802),(6173,803),(6197,804),(6199,805),(6203,806),(6211,807),(6217,808),(6221,809),(6229,810),(6247,811),(6257,812),(6263,813),(6269,814),(6271,815),(6277,816),(6287,817),(6299,818),(6301,819),(6311,820),(6317,821),(6323,822),(6329,823),(6337,824),(6343,825),(6353,826),(6359,827),(6361,828),(6367,829),(6373,830),(6379,831),(6389,832),(6397,833),(6421,834),(6427,835),(6449,836),(6451,837),(6469,838),(6473,839),(6481,840),(6491,841),(6521,842),(6529,843),(6547,844),(6551,845),(6553,846),(6563,847),(6569,848),(6571,849),(6577,850),(6581,851),(6599,852),(6607,853),(6619,854),(6637,855),(6653,856),(6659,857),(6661,858),(6673,859),(6679,860),(6689,861),(6691,862),(6701,863),(6703,864),(6709,865),(6719,866),(6733,867),(6737,868),(6761,869),(6763,870),(6779,871),(6781,872),(6791,873),(6793,874),(6803,875),(6823,876),(6827,877),(6829,878),(6833,879),(6841,880),(6857,881),(6863,882),(6869,883),(6871,884),(6883,885),(6899,886),(6907,887),(6911,888),(6917,889),(6947,890),(6949,891),(6959,892),(6961,893),(6967,894),(6971,895),(6977,896),(6983,897),(6991,898),(6997,899),(7001,900),(7013,901),(7019,902),(7027,903),(7039,904),(7043,905),(7057,906),(7069,907),(7079,908),(7103,909),(7109,910),(7121,911),(7127,912),(7129,913),(7151,914),(7159,915)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e6 : encode table test (List.range' 6144 1024) = b6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix7 := prefix6 ++ b6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix7 : encode table test (List.range' 0 7168) = prefix7 :=
  encode_interval_join table test 0 6144 1024 _ _ eprefix6 e6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b7 : List (ℕ × ℕ) := [(7177,916),(7187,917),(7193,918),(7207,919),(7211,920),(7213,921),(7219,922),(7229,923),(7237,924),(7243,925),(7247,926),(7253,927),(7283,928),(7297,929),(7307,930),(7309,931),(7321,932),(7331,933),(7333,934),(7349,935),(7351,936),(7369,937),(7393,938),(7411,939),(7417,940),(7433,941),(7451,942),(7457,943),(7459,944),(7477,945),(7481,946),(7487,947),(7489,948),(7499,949),(7507,950),(7517,951),(7523,952),(7529,953),(7537,954),(7541,955),(7547,956),(7549,957),(7559,958),(7561,959),(7573,960),(7577,961),(7583,962),(7589,963),(7591,964),(7603,965),(7607,966),(7621,967),(7639,968),(7643,969),(7649,970),(7669,971),(7673,972),(7681,973),(7687,974),(7691,975),(7699,976),(7703,977),(7717,978),(7723,979),(7727,980),(7741,981),(7753,982),(7757,983),(7759,984),(7789,985),(7793,986),(7817,987),(7823,988),(7829,989),(7841,990),(7853,991),(7867,992),(7873,993),(7877,994),(7879,995),(7883,996),(7901,997),(7907,998),(7919,999),(7927,1000),(7933,1001),(7937,1002),(7949,1003),(7951,1004),(7963,1005),(7993,1006),(8009,1007),(8011,1008),(8017,1009),(8039,1010),(8053,1011),(8059,1012),(8069,1013),(8081,1014),(8087,1015),(8089,1016),(8093,1017),(8101,1018),(8111,1019),(8117,1020),(8123,1021),(8147,1022),(8161,1023),(8167,1024),(8171,1025),(8179,1026),(8191,1027)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e7 : encode table test (List.range' 7168 1024) = b7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix8 := prefix7 ++ b7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix8 : encode table test (List.range' 0 8192) = prefix8 :=
  encode_interval_join table test 0 7168 1024 _ _ eprefix7 e7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b8 : List (ℕ × ℕ) := [(8209,1028),(8219,1029),(8221,1030),(8231,1031),(8233,1032),(8237,1033),(8243,1034),(8263,1035),(8269,1036),(8273,1037),(8287,1038),(8291,1039),(8293,1040),(8297,1041),(8311,1042),(8317,1043),(8329,1044),(8353,1045),(8363,1046),(8369,1047),(8377,1048),(8387,1049),(8389,1050),(8419,1051),(8423,1052),(8429,1053),(8431,1054),(8443,1055),(8447,1056),(8461,1057),(8467,1058),(8501,1059),(8513,1060),(8521,1061),(8527,1062),(8537,1063),(8539,1064),(8543,1065),(8563,1066),(8573,1067),(8581,1068),(8597,1069),(8599,1070),(8609,1071),(8623,1072),(8627,1073),(8629,1074),(8641,1075),(8647,1076),(8663,1077),(8669,1078),(8677,1079),(8681,1080),(8689,1081),(8693,1082),(8699,1083),(8707,1084),(8713,1085),(8719,1086),(8731,1087),(8737,1088),(8741,1089),(8747,1090),(8753,1091),(8761,1092),(8779,1093),(8783,1094),(8803,1095),(8807,1096),(8819,1097),(8821,1098),(8831,1099),(8837,1100),(8839,1101),(8849,1102),(8861,1103),(8863,1104),(8867,1105),(8887,1106),(8893,1107),(8923,1108),(8929,1109),(8933,1110),(8941,1111),(8951,1112),(8963,1113),(8969,1114),(8971,1115),(8999,1116),(9001,1117),(9007,1118),(9011,1119),(9013,1120),(9029,1121),(9041,1122),(9043,1123),(9049,1124),(9059,1125),(9067,1126),(9091,1127),(9103,1128),(9109,1129),(9127,1130),(9133,1131),(9137,1132),(9151,1133),(9157,1134),(9161,1135),(9173,1136),(9181,1137),(9187,1138),(9199,1139),(9203,1140),(9209,1141)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e8 : encode table test (List.range' 8192 1024) = b8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix9 := prefix8 ++ b8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix9 : encode table test (List.range' 0 9216) = prefix9 :=
  encode_interval_join table test 0 8192 1024 _ _ eprefix8 e8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b9 : List (ℕ × ℕ) := [(9221,1142),(9227,1143),(9239,1144),(9241,1145),(9257,1146),(9277,1147),(9281,1148),(9283,1149),(9293,1150),(9311,1151),(9319,1152),(9323,1153),(9337,1154),(9341,1155),(9343,1156),(9349,1157),(9371,1158),(9377,1159),(9391,1160),(9397,1161),(9403,1162),(9413,1163),(9419,1164),(9421,1165),(9431,1166),(9433,1167),(9437,1168),(9439,1169),(9461,1170),(9463,1171),(9467,1172),(9473,1173),(9479,1174),(9491,1175),(9497,1176),(9511,1177),(9521,1178),(9533,1179),(9539,1180),(9547,1181),(9551,1182),(9587,1183),(9601,1184),(9613,1185),(9619,1186),(9623,1187),(9629,1188),(9631,1189),(9643,1190),(9649,1191),(9661,1192),(9677,1193),(9679,1194),(9689,1195),(9697,1196),(9719,1197),(9721,1198),(9733,1199),(9739,1200),(9743,1201),(9749,1202),(9767,1203),(9769,1204),(9781,1205),(9787,1206),(9791,1207),(9803,1208),(9811,1209),(9817,1210),(9829,1211),(9833,1212),(9839,1213),(9851,1214),(9857,1215),(9859,1216),(9871,1217),(9883,1218),(9887,1219),(9901,1220),(9907,1221),(9923,1222),(9929,1223),(9931,1224),(9941,1225),(9949,1226),(9967,1227),(9973,1228),(10007,1229),(10009,1230),(10037,1231),(10039,1232),(10061,1233),(10067,1234),(10069,1235),(10079,1236),(10091,1237),(10093,1238),(10099,1239),(10103,1240),(10111,1241),(10133,1242),(10139,1243),(10141,1244),(10151,1245),(10159,1246),(10163,1247),(10169,1248),(10177,1249),(10181,1250),(10193,1251),(10211,1252),(10223,1253)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e9 : encode table test (List.range' 9216 1024) = b9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix10 := prefix9 ++ b9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix10 : encode table test (List.range' 0 10240) = prefix10 :=
  encode_interval_join table test 0 9216 1024 _ _ eprefix9 e9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b10 : List (ℕ × ℕ) := [(10243,1254),(10247,1255),(10253,1256),(10259,1257),(10267,1258),(10271,1259),(10273,1260),(10289,1261),(10301,1262),(10303,1263),(10313,1264),(10321,1265),(10331,1266),(10333,1267),(10337,1268),(10343,1269),(10357,1270),(10369,1271),(10391,1272),(10399,1273),(10427,1274),(10429,1275),(10433,1276),(10453,1277),(10457,1278),(10459,1279),(10463,1280),(10477,1281),(10487,1282),(10499,1283),(10501,1284),(10513,1285),(10529,1286),(10531,1287),(10559,1288),(10567,1289),(10589,1290),(10597,1291),(10601,1292),(10607,1293),(10613,1294),(10627,1295),(10631,1296),(10639,1297),(10651,1298),(10657,1299),(10663,1300),(10667,1301),(10687,1302),(10691,1303),(10709,1304),(10711,1305),(10723,1306),(10729,1307),(10733,1308),(10739,1309),(10753,1310),(10771,1311),(10781,1312),(10789,1313),(10799,1314),(10831,1315),(10837,1316),(10847,1317),(10853,1318),(10859,1319),(10861,1320),(10867,1321),(10883,1322),(10889,1323),(10891,1324),(10903,1325),(10909,1326),(10937,1327),(10939,1328),(10949,1329),(10957,1330),(10973,1331),(10979,1332),(10987,1333),(10993,1334),(11003,1335),(11027,1336),(11047,1337),(11057,1338),(11059,1339),(11069,1340),(11071,1341),(11083,1342),(11087,1343),(11093,1344),(11113,1345),(11117,1346),(11119,1347),(11131,1348),(11149,1349),(11159,1350),(11161,1351),(11171,1352),(11173,1353),(11177,1354),(11197,1355),(11213,1356),(11239,1357),(11243,1358),(11251,1359),(11257,1360),(11261,1361)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e10 : encode table test (List.range' 10240 1024) = b10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix11 := prefix10 ++ b10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix11 : encode table test (List.range' 0 11264) = prefix11 :=
  encode_interval_join table test 0 10240 1024 _ _ eprefix10 e10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b11 : List (ℕ × ℕ) := [(11273,1362),(11279,1363),(11287,1364),(11299,1365),(11311,1366),(11317,1367),(11321,1368),(11329,1369),(11351,1370),(11353,1371),(11369,1372),(11383,1373),(11393,1374),(11399,1375),(11411,1376),(11423,1377),(11437,1378),(11443,1379),(11447,1380),(11467,1381),(11471,1382),(11483,1383),(11489,1384),(11491,1385),(11497,1386),(11503,1387),(11519,1388),(11527,1389),(11549,1390),(11551,1391),(11579,1392),(11587,1393),(11593,1394),(11597,1395),(11617,1396),(11621,1397),(11633,1398),(11657,1399),(11677,1400),(11681,1401),(11689,1402),(11699,1403),(11701,1404),(11717,1405),(11719,1406),(11731,1407),(11743,1408),(11777,1409),(11779,1410),(11783,1411),(11789,1412),(11801,1413),(11807,1414),(11813,1415),(11821,1416),(11827,1417),(11831,1418),(11833,1419),(11839,1420),(11863,1421),(11867,1422),(11887,1423),(11897,1424),(11903,1425),(11909,1426),(11923,1427),(11927,1428),(11933,1429),(11939,1430),(11941,1431),(11953,1432),(11959,1433),(11969,1434),(11971,1435),(11981,1436),(11987,1437),(12007,1438),(12011,1439),(12037,1440),(12041,1441),(12043,1442),(12049,1443),(12071,1444),(12073,1445),(12097,1446),(12101,1447),(12107,1448),(12109,1449),(12113,1450),(12119,1451),(12143,1452),(12149,1453),(12157,1454),(12161,1455),(12163,1456),(12197,1457),(12203,1458),(12211,1459),(12227,1460),(12239,1461),(12241,1462),(12251,1463),(12253,1464),(12263,1465),(12269,1466),(12277,1467),(12281,1468)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e11 : encode table test (List.range' 11264 1024) = b11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix12 := prefix11 ++ b11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix12 : encode table test (List.range' 0 12288) = prefix12 :=
  encode_interval_join table test 0 11264 1024 _ _ eprefix11 e11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b12 : List (ℕ × ℕ) := [(12289,1469),(12301,1470),(12323,1471),(12329,1472),(12343,1473),(12347,1474),(12373,1475),(12377,1476),(12379,1477),(12391,1478),(12401,1479),(12409,1480),(12413,1481),(12421,1482),(12433,1483),(12437,1484),(12451,1485),(12457,1486),(12473,1487),(12479,1488),(12487,1489),(12491,1490),(12497,1491),(12503,1492),(12511,1493),(12517,1494),(12527,1495),(12539,1496),(12541,1497),(12547,1498),(12553,1499),(12569,1500),(12577,1501),(12583,1502),(12589,1503),(12601,1504),(12611,1505),(12613,1506),(12619,1507),(12637,1508),(12641,1509),(12647,1510),(12653,1511),(12659,1512),(12671,1513),(12689,1514),(12697,1515),(12703,1516),(12713,1517),(12721,1518),(12739,1519),(12743,1520),(12757,1521),(12763,1522),(12781,1523),(12791,1524),(12799,1525),(12809,1526),(12821,1527),(12823,1528),(12829,1529),(12841,1530),(12853,1531),(12889,1532),(12893,1533),(12899,1534),(12907,1535),(12911,1536),(12917,1537),(12919,1538),(12923,1539),(12941,1540),(12953,1541),(12959,1542),(12967,1543),(12973,1544),(12979,1545),(12983,1546),(13001,1547),(13003,1548),(13007,1549),(13009,1550),(13033,1551),(13037,1552),(13043,1553),(13049,1554),(13063,1555),(13093,1556),(13099,1557),(13103,1558),(13109,1559),(13121,1560),(13127,1561),(13147,1562),(13151,1563),(13159,1564),(13163,1565),(13171,1566),(13177,1567),(13183,1568),(13187,1569),(13217,1570),(13219,1571),(13229,1572),(13241,1573),(13249,1574),(13259,1575),(13267,1576),(13291,1577),(13297,1578),(13309,1579)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e12 : encode table test (List.range' 12288 1024) = b12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix13 := prefix12 ++ b12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix13 : encode table test (List.range' 0 13312) = prefix13 :=
  encode_interval_join table test 0 12288 1024 _ _ eprefix12 e12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b13 : List (ℕ × ℕ) := [(13313,1580),(13327,1581),(13331,1582),(13337,1583),(13339,1584),(13367,1585),(13381,1586),(13397,1587),(13399,1588),(13411,1589),(13417,1590),(13421,1591),(13441,1592),(13451,1593),(13457,1594),(13463,1595),(13469,1596),(13477,1597),(13487,1598),(13499,1599),(13513,1600),(13523,1601),(13537,1602),(13553,1603),(13567,1604),(13577,1605),(13591,1606),(13597,1607),(13613,1608),(13619,1609),(13627,1610),(13633,1611),(13649,1612),(13669,1613),(13679,1614),(13681,1615),(13687,1616),(13691,1617),(13693,1618),(13697,1619),(13709,1620),(13711,1621),(13721,1622),(13723,1623),(13729,1624),(13751,1625),(13757,1626),(13759,1627),(13763,1628),(13781,1629),(13789,1630),(13799,1631),(13807,1632),(13829,1633),(13831,1634),(13841,1635),(13859,1636),(13873,1637),(13877,1638),(13879,1639),(13883,1640),(13901,1641),(13903,1642),(13907,1643),(13913,1644),(13921,1645),(13931,1646),(13933,1647),(13963,1648),(13967,1649),(13997,1650),(13999,1651),(14009,1652),(14011,1653),(14029,1654),(14033,1655),(14051,1656),(14057,1657),(14071,1658),(14081,1659),(14083,1660),(14087,1661),(14107,1662),(14143,1663),(14149,1664),(14153,1665),(14159,1666),(14173,1667),(14177,1668),(14197,1669),(14207,1670),(14221,1671),(14243,1672),(14249,1673),(14251,1674),(14281,1675),(14293,1676),(14303,1677),(14321,1678),(14323,1679),(14327,1680)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e13 : encode table test (List.range' 13312 1024) = b13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix14 := prefix13 ++ b13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix14 : encode table test (List.range' 0 14336) = prefix14 :=
  encode_interval_join table test 0 13312 1024 _ _ eprefix13 e13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b14 : List (ℕ × ℕ) := [(14341,1681),(14347,1682),(14369,1683),(14387,1684),(14389,1685),(14401,1686),(14407,1687),(14411,1688),(14419,1689),(14423,1690),(14431,1691),(14437,1692),(14447,1693),(14449,1694),(14461,1695),(14479,1696),(14489,1697),(14503,1698),(14519,1699),(14533,1700),(14537,1701),(14543,1702),(14549,1703),(14551,1704),(14557,1705),(14561,1706),(14563,1707),(14591,1708),(14593,1709),(14621,1710),(14627,1711),(14629,1712),(14633,1713),(14639,1714),(14653,1715),(14657,1716),(14669,1717),(14683,1718),(14699,1719),(14713,1720),(14717,1721),(14723,1722),(14731,1723),(14737,1724),(14741,1725),(14747,1726),(14753,1727),(14759,1728),(14767,1729),(14771,1730),(14779,1731),(14783,1732),(14797,1733),(14813,1734),(14821,1735),(14827,1736),(14831,1737),(14843,1738),(14851,1739),(14867,1740),(14869,1741),(14879,1742),(14887,1743),(14891,1744),(14897,1745),(14923,1746),(14929,1747),(14939,1748),(14947,1749),(14951,1750),(14957,1751),(14969,1752),(14983,1753),(15013,1754),(15017,1755),(15031,1756),(15053,1757),(15061,1758),(15073,1759),(15077,1760),(15083,1761),(15091,1762),(15101,1763),(15107,1764),(15121,1765),(15131,1766),(15137,1767),(15139,1768),(15149,1769),(15161,1770),(15173,1771),(15187,1772),(15193,1773),(15199,1774),(15217,1775),(15227,1776),(15233,1777),(15241,1778),(15259,1779),(15263,1780),(15269,1781),(15271,1782),(15277,1783),(15287,1784),(15289,1785),(15299,1786),(15307,1787),(15313,1788),(15319,1789),(15329,1790),(15331,1791),(15349,1792),(15359,1793)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e14 : encode table test (List.range' 14336 1024) = b14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix15 := prefix14 ++ b14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix15 : encode table test (List.range' 0 15360) = prefix15 :=
  encode_interval_join table test 0 14336 1024 _ _ eprefix14 e14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b15 : List (ℕ × ℕ) := [(15361,1794),(15373,1795),(15377,1796),(15383,1797),(15391,1798),(15401,1799),(15413,1800),(15427,1801),(15439,1802),(15443,1803),(15451,1804),(15461,1805),(15467,1806),(15473,1807),(15493,1808),(15497,1809),(15511,1810),(15527,1811),(15541,1812),(15551,1813),(15559,1814),(15569,1815),(15581,1816),(15583,1817),(15601,1818),(15607,1819),(15619,1820),(15629,1821),(15641,1822),(15643,1823),(15647,1824),(15649,1825),(15661,1826),(15667,1827),(15671,1828),(15679,1829),(15683,1830),(15727,1831),(15731,1832),(15733,1833),(15737,1834),(15739,1835),(15749,1836),(15761,1837),(15767,1838),(15773,1839),(15787,1840),(15791,1841),(15797,1842),(15803,1843),(15809,1844),(15817,1845),(15823,1846),(15859,1847),(15877,1848),(15881,1849),(15887,1850),(15889,1851),(15901,1852),(15907,1853),(15913,1854),(15919,1855),(15923,1856),(15937,1857),(15959,1858),(15971,1859),(15973,1860),(15991,1861),(16001,1862),(16007,1863),(16033,1864),(16057,1865),(16061,1866),(16063,1867),(16067,1868),(16069,1869),(16073,1870),(16087,1871),(16091,1872),(16097,1873),(16103,1874),(16111,1875),(16127,1876),(16139,1877),(16141,1878),(16183,1879),(16187,1880),(16189,1881),(16193,1882),(16217,1883),(16223,1884),(16229,1885),(16231,1886),(16249,1887),(16253,1888),(16267,1889),(16273,1890),(16301,1891),(16319,1892),(16333,1893),(16339,1894),(16349,1895),(16361,1896),(16363,1897),(16369,1898),(16381,1899)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e15 : encode table test (List.range' 15360 1024) = b15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix16 := prefix15 ++ b15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix16 : encode table test (List.range' 0 16384) = prefix16 :=
  encode_interval_join table test 0 15360 1024 _ _ eprefix15 e15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b16 : List (ℕ × ℕ) := [(16411,1900),(16417,1901),(16421,1902),(16427,1903),(16433,1904),(16447,1905),(16451,1906),(16453,1907),(16477,1908),(16481,1909),(16487,1910),(16493,1911),(16519,1912),(16529,1913),(16547,1914),(16553,1915),(16561,1916),(16567,1917),(16573,1918),(16603,1919),(16607,1920),(16619,1921),(16631,1922),(16633,1923),(16649,1924),(16651,1925),(16657,1926),(16661,1927),(16673,1928),(16691,1929),(16693,1930),(16699,1931),(16703,1932),(16729,1933),(16741,1934),(16747,1935),(16759,1936),(16763,1937),(16787,1938),(16811,1939),(16823,1940),(16829,1941),(16831,1942),(16843,1943),(16871,1944),(16879,1945),(16883,1946),(16889,1947),(16901,1948),(16903,1949),(16921,1950),(16927,1951),(16931,1952),(16937,1953),(16943,1954),(16963,1955),(16979,1956),(16981,1957),(16987,1958),(16993,1959),(17011,1960),(17021,1961),(17027,1962),(17029,1963),(17033,1964),(17041,1965),(17047,1966),(17053,1967),(17077,1968),(17093,1969),(17099,1970),(17107,1971),(17117,1972),(17123,1973),(17137,1974),(17159,1975),(17167,1976),(17183,1977),(17189,1978),(17191,1979),(17203,1980),(17207,1981),(17209,1982),(17231,1983),(17239,1984),(17257,1985),(17291,1986),(17293,1987),(17299,1988),(17317,1989),(17321,1990),(17327,1991),(17333,1992),(17341,1993),(17351,1994),(17359,1995),(17377,1996),(17383,1997),(17387,1998),(17389,1999),(17393,2000),(17401,2001)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e16 : encode table test (List.range' 16384 1024) = b16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix17 := prefix16 ++ b16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix17 : encode table test (List.range' 0 17408) = prefix17 :=
  encode_interval_join table test 0 16384 1024 _ _ eprefix16 e16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b17 : List (ℕ × ℕ) := [(17417,2002),(17419,2003),(17431,2004),(17443,2005),(17449,2006),(17467,2007),(17471,2008),(17477,2009),(17483,2010),(17489,2011),(17491,2012),(17497,2013),(17509,2014),(17519,2015),(17539,2016),(17551,2017),(17569,2018),(17573,2019),(17579,2020),(17581,2021),(17597,2022),(17599,2023),(17609,2024),(17623,2025),(17627,2026),(17657,2027),(17659,2028),(17669,2029),(17681,2030),(17683,2031),(17707,2032),(17713,2033),(17729,2034),(17737,2035),(17747,2036),(17749,2037),(17761,2038),(17783,2039),(17789,2040),(17791,2041),(17807,2042),(17827,2043),(17837,2044),(17839,2045),(17851,2046),(17863,2047),(17881,2048),(17891,2049),(17903,2050),(17909,2051),(17911,2052),(17921,2053),(17923,2054),(17929,2055),(17939,2056),(17957,2057),(17959,2058),(17971,2059),(17977,2060),(17981,2061),(17987,2062),(17989,2063),(18013,2064),(18041,2065),(18043,2066),(18047,2067),(18049,2068),(18059,2069),(18061,2070),(18077,2071),(18089,2072),(18097,2073),(18119,2074),(18121,2075),(18127,2076),(18131,2077),(18133,2078),(18143,2079),(18149,2080),(18169,2081),(18181,2082),(18191,2083),(18199,2084),(18211,2085),(18217,2086),(18223,2087),(18229,2088),(18233,2089),(18251,2090),(18253,2091),(18257,2092),(18269,2093),(18287,2094),(18289,2095),(18301,2096),(18307,2097),(18311,2098),(18313,2099),(18329,2100),(18341,2101),(18353,2102),(18367,2103),(18371,2104),(18379,2105),(18397,2106),(18401,2107),(18413,2108),(18427,2109)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e17 : encode table test (List.range' 17408 1024) = b17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix18 := prefix17 ++ b17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix18 : encode table test (List.range' 0 18432) = prefix18 :=
  encode_interval_join table test 0 17408 1024 _ _ eprefix17 e17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b18 : List (ℕ × ℕ) := [(18433,2110),(18439,2111),(18443,2112),(18451,2113),(18457,2114),(18461,2115),(18481,2116),(18493,2117),(18503,2118),(18517,2119),(18521,2120),(18523,2121),(18539,2122),(18541,2123),(18553,2124),(18583,2125),(18587,2126),(18593,2127),(18617,2128),(18637,2129),(18661,2130),(18671,2131),(18679,2132),(18691,2133),(18701,2134),(18713,2135),(18719,2136),(18731,2137),(18743,2138),(18749,2139),(18757,2140),(18773,2141),(18787,2142),(18793,2143),(18797,2144),(18803,2145),(18839,2146),(18859,2147),(18869,2148),(18899,2149),(18911,2150),(18913,2151),(18917,2152),(18919,2153),(18947,2154),(18959,2155),(18973,2156),(18979,2157),(19001,2158),(19009,2159),(19013,2160),(19031,2161),(19037,2162),(19051,2163),(19069,2164),(19073,2165),(19079,2166),(19081,2167),(19087,2168),(19121,2169),(19139,2170),(19141,2171),(19157,2172),(19163,2173),(19181,2174),(19183,2175),(19207,2176),(19211,2177),(19213,2178),(19219,2179),(19231,2180),(19237,2181),(19249,2182),(19259,2183),(19267,2184),(19273,2185),(19289,2186),(19301,2187),(19309,2188),(19319,2189),(19333,2190),(19373,2191),(19379,2192),(19381,2193),(19387,2194),(19391,2195),(19403,2196),(19417,2197),(19421,2198),(19423,2199),(19427,2200),(19429,2201),(19433,2202),(19441,2203),(19447,2204)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e18 : encode table test (List.range' 18432 1024) = b18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix19 := prefix18 ++ b18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix19 : encode table test (List.range' 0 19456) = prefix19 :=
  encode_interval_join table test 0 18432 1024 _ _ eprefix18 e18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b19 : List (ℕ × ℕ) := [(19457,2205),(19463,2206),(19469,2207),(19471,2208),(19477,2209),(19483,2210),(19489,2211),(19501,2212),(19507,2213),(19531,2214),(19541,2215),(19543,2216),(19553,2217),(19559,2218),(19571,2219),(19577,2220),(19583,2221),(19597,2222),(19603,2223),(19609,2224),(19661,2225),(19681,2226),(19687,2227),(19697,2228),(19699,2229),(19709,2230),(19717,2231),(19727,2232),(19739,2233),(19751,2234),(19753,2235),(19759,2236),(19763,2237),(19777,2238),(19793,2239),(19801,2240),(19813,2241),(19819,2242),(19841,2243),(19843,2244),(19853,2245),(19861,2246),(19867,2247),(19889,2248),(19891,2249),(19913,2250),(19919,2251),(19927,2252),(19937,2253),(19949,2254),(19961,2255),(19963,2256),(19973,2257),(19979,2258),(19991,2259),(19993,2260),(19997,2261),(20011,2262),(20021,2263),(20023,2264),(20029,2265),(20047,2266),(20051,2267),(20063,2268),(20071,2269),(20089,2270),(20101,2271),(20107,2272),(20113,2273),(20117,2274),(20123,2275),(20129,2276),(20143,2277),(20147,2278),(20149,2279),(20161,2280),(20173,2281),(20177,2282),(20183,2283),(20201,2284),(20219,2285),(20231,2286),(20233,2287),(20249,2288),(20261,2289),(20269,2290),(20287,2291),(20297,2292),(20323,2293),(20327,2294),(20333,2295),(20341,2296),(20347,2297),(20353,2298),(20357,2299),(20359,2300),(20369,2301),(20389,2302),(20393,2303),(20399,2304),(20407,2305),(20411,2306),(20431,2307),(20441,2308),(20443,2309),(20477,2310),(20479,2311)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e19 : encode table test (List.range' 19456 1024) = b19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix20 := prefix19 ++ b19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix20 : encode table test (List.range' 0 20480) = prefix20 :=
  encode_interval_join table test 0 19456 1024 _ _ eprefix19 e19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b20 : List (ℕ × ℕ) := [(20483,2312),(20507,2313),(20509,2314),(20521,2315),(20533,2316),(20543,2317),(20549,2318),(20551,2319),(20563,2320),(20593,2321),(20599,2322),(20611,2323),(20627,2324),(20639,2325),(20641,2326),(20663,2327),(20681,2328),(20693,2329),(20707,2330),(20717,2331),(20719,2332),(20731,2333),(20743,2334),(20747,2335),(20749,2336),(20753,2337),(20759,2338),(20771,2339),(20773,2340),(20789,2341),(20807,2342),(20809,2343),(20849,2344),(20857,2345),(20873,2346),(20879,2347),(20887,2348),(20897,2349),(20899,2350),(20903,2351),(20921,2352),(20929,2353),(20939,2354),(20947,2355),(20959,2356),(20963,2357),(20981,2358),(20983,2359),(21001,2360),(21011,2361),(21013,2362),(21017,2363),(21019,2364),(21023,2365),(21031,2366),(21059,2367),(21061,2368),(21067,2369),(21089,2370),(21101,2371),(21107,2372),(21121,2373),(21139,2374),(21143,2375),(21149,2376),(21157,2377),(21163,2378),(21169,2379),(21179,2380),(21187,2381),(21191,2382),(21193,2383),(21211,2384),(21221,2385),(21227,2386),(21247,2387),(21269,2388),(21277,2389),(21283,2390),(21313,2391),(21317,2392),(21319,2393),(21323,2394),(21341,2395),(21347,2396),(21377,2397),(21379,2398),(21383,2399),(21391,2400),(21397,2401),(21401,2402),(21407,2403),(21419,2404),(21433,2405),(21467,2406),(21481,2407),(21487,2408),(21491,2409),(21493,2410),(21499,2411),(21503,2412)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e20 : encode table test (List.range' 20480 1024) = b20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix21 := prefix20 ++ b20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix21 : encode table test (List.range' 0 21504) = prefix21 :=
  encode_interval_join table test 0 20480 1024 _ _ eprefix20 e20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b21 : List (ℕ × ℕ) := [(21517,2413),(21521,2414),(21523,2415),(21529,2416),(21557,2417),(21559,2418),(21563,2419),(21569,2420),(21577,2421),(21587,2422),(21589,2423),(21599,2424),(21601,2425),(21611,2426),(21613,2427),(21617,2428),(21647,2429),(21649,2430),(21661,2431),(21673,2432),(21683,2433),(21701,2434),(21713,2435),(21727,2436),(21737,2437),(21739,2438),(21751,2439),(21757,2440),(21767,2441),(21773,2442),(21787,2443),(21799,2444),(21803,2445),(21817,2446),(21821,2447),(21839,2448),(21841,2449),(21851,2450),(21859,2451),(21863,2452),(21871,2453),(21881,2454),(21893,2455),(21911,2456),(21929,2457),(21937,2458),(21943,2459),(21961,2460),(21977,2461),(21991,2462),(21997,2463),(22003,2464),(22013,2465),(22027,2466),(22031,2467),(22037,2468),(22039,2469),(22051,2470),(22063,2471),(22067,2472),(22073,2473),(22079,2474),(22091,2475),(22093,2476),(22109,2477),(22111,2478),(22123,2479),(22129,2480),(22133,2481),(22147,2482),(22153,2483),(22157,2484),(22159,2485),(22171,2486),(22189,2487),(22193,2488),(22229,2489),(22247,2490),(22259,2491),(22271,2492),(22273,2493),(22277,2494),(22279,2495),(22283,2496),(22291,2497),(22303,2498),(22307,2499),(22343,2500),(22349,2501),(22367,2502),(22369,2503),(22381,2504),(22391,2505),(22397,2506),(22409,2507),(22433,2508),(22441,2509),(22447,2510),(22453,2511),(22469,2512),(22481,2513),(22483,2514),(22501,2515),(22511,2516)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e21 : encode table test (List.range' 21504 1024) = b21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix22 := prefix21 ++ b21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix22 : encode table test (List.range' 0 22528) = prefix22 :=
  encode_interval_join table test 0 21504 1024 _ _ eprefix21 e21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def b22 : List (ℕ × ℕ) := [(22531,2517),(22541,2518),(22543,2519),(22549,2520),(22567,2521),(22571,2522),(22573,2523),(22613,2524),(22619,2525),(22621,2526),(22637,2527),(22639,2528),(22643,2529),(22651,2530),(22669,2531),(22679,2532),(22691,2533),(22697,2534),(22699,2535),(22709,2536),(22717,2537),(22721,2538),(22727,2539),(22739,2540),(22741,2541),(22751,2542),(22769,2543),(22777,2544),(22783,2545),(22787,2546),(22807,2547),(22811,2548),(22817,2549),(22853,2550),(22859,2551),(22861,2552),(22871,2553),(22877,2554),(22901,2555),(22907,2556),(22921,2557),(22937,2558),(22943,2559),(22961,2560),(22963,2561),(22973,2562),(22993,2563),(23003,2564),(23011,2565),(23017,2566),(23021,2567),(23027,2568),(23029,2569),(23039,2570),(23041,2571),(23053,2572),(23057,2573),(23059,2574),(23063,2575),(23071,2576),(23081,2577),(23087,2578),(23099,2579),(23117,2580),(23131,2581),(23143,2582),(23159,2583),(23167,2584),(23173,2585),(23189,2586),(23197,2587),(23201,2588),(23203,2589),(23209,2590),(23227,2591),(23251,2592),(23269,2593),(23279,2594),(23291,2595),(23293,2596),(23297,2597),(23311,2598),(23321,2599),(23327,2600),(23333,2601),(23339,2602),(23357,2603),(23369,2604),(23371,2605),(23399,2606),(23417,2607),(23431,2608),(23447,2609),(23459,2610),(23473,2611),(23497,2612),(23509,2613),(23531,2614),(23537,2615),(23539,2616),(23549,2617)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e22 : encode table test (List.range' 22528 1024) = b22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def prefix23 := prefix22 ++ b22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem eprefix23 : encode table test (List.range' 0 23552) = prefix23 :=
  encode_interval_join table test 0 22528 1024 _ _ eprefix22 e22

end W854.IndexedTable

end

section

/-!
# One segmented rough-count table for all four forward trajectories

The Meissel decomposition and the exact semiprime contribution come from
the proof used in PR #125387. The odd segmented sieve is due to
@tushargupta-hy. Here all forward queries use the same prime cutoff.
The counterexample is due to Khai-Hoan Nguyen-Dang and the registered
forward reduction is due to @Wrosoly.
-/

open Finset CompactRank10425Wheel H2SegT
namespace W854.FixedCut

private theorem surviving_iff (n y : ℕ) :
    (∀ p ∈ Nat.primesLE y, ¬ p ∣ n) ↔ (∀ m < y+1, 2 ≤ m → ¬ m ∣ n) := by
  constructor
  · intro prime m hm positive divides
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have small := Nat.minFac_le (by omega : 0 < m)
    exact prime _ (Nat.mem_primesLE.mpr ⟨by omega, hp⟩) ((Nat.minFac_dvd m).trans divides)
  · intro all p hp
    have small := Nat.le_of_mem_primesLE hp
    exact all p (by omega) (Nat.prime_of_mem_primesLE hp).two_le

private theorem rough_count (x y : ℕ) (cut : 2 ≤ y) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card =
      Fc (y+1) ((x+1)/2) := by
  rw [← phi_Fc (by omega : 3 ≤ y+1)]
  unfold H2Phi.Φ
  have sets : (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n) =
      (Icc 1 x).filter (fun n => ∀ m < y+1, 2 ≤ m → ¬ m ∣ n) := by
    apply filter_congr
    intro n _
    exact surviving_iff n y
  rw [sets]

private def term (x y : ℕ) (table : ℕ → ℕ) (test : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if test p then table (x/p) - table (p-1) else 0 else 0

private theorem pairs_correct {x y z b value : ℕ} (tab : ℕ → ℕ) (prime : ℕ → Bool)
    (ok : ∀ n, n≤b → tab n = Nat.primeCounting n)
    (prime_ok : ∀ n, n≤b → (prime n=true ↔ n.Prime))
    (hz : z≤b) (hq : x/(y+1)≤b)
    (result : semiprimePart tab prime x y 0 (z+1) = value) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·),
      (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = value := by
  have same : (Nat.primesLE z).filter (y<·) =
      (Finset.range (z+1)).filter (fun p => y<p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    tauto
  rw [same,Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.range (z+1), term x y tab prime p := by
      apply Finset.sum_congr rfl
      intro p member
      have pb : p≤b := by have := Finset.mem_range.mp member; omega
      by_cases large : y<p
      · by_cases hp : p.Prime
        · have ub : x/p ≤ x/(y+1) := Nat.div_le_div_left (show y+1≤p by omega) (by omega)
          simp [term,large,hp,(prime_ok p pb).mpr hp,ok _ (le_trans ub hq),ok _ (by omega : p-1≤b)]
        · have no : prime p=false := Bool.eq_false_iff.mpr (mt (prime_ok p pb).mp hp)
          simp [term,large,hp,no]
      · simp [term,large]
    _ = ((List.range (z+1)).map (term x y tab prime)).sum := by
      have rng : Finset.range (z+1) = (List.range (z+1)).toFinset := by ext p; simp
      rw [rng]
      exact List.sum_toFinset (term x y tab prime) (List.nodup_range (n:=z+1))
    _ = value := by
      rw [List.range_eq_range']
      exact result

theorem from_fixed_cut {bound x y z rough pairs rank : ℕ}
    (table : ℕ → ℕ) (test : ℕ → Bool)
    (table_ok : ∀ n, n ≤ bound → table n = Nat.primeCounting n)
    (test_ok : ∀ n, n ≤ bound → (test n = true ↔ n.Prime))
    (cut : 2 ≤ y) (ystart : y ≤ x) (cube : x < (y+1)^3)
    (square : x < (z+1)^2) (lower_sqrt : z*z ≤ x)
    (small_y : y ≤ bound) (small_z : z ≤ bound) (quotient : x/(y+1) ≤ bound)
    (at_stop : Fc (y+1) ((x+1)/2) = rough)
    (semiprimes : semiprimePart table test x y 0 (z+1) = pairs)
    (balance : 1+rank+pairs = rough+table y) : Nat.primeCounting x = rank := by
  apply rank_of_parts (by omega : 1 ≤ x) ystart cube square lower_sqrt
    (a := rough + table y) (b := pairs)
  · rw [legendre_range, rough_count _ _ cut, at_stop,
      Nat.primesLE_card_eq_primeCounting, table_ok _ small_y]
  · exact pairs_correct table test table_ok test_ok small_z quotient semiprimes
  · exact balance

end W854.FixedCut

end

section

/-! Shared survivor counts for absolute ranks and the four lower trajectories.
The 141 physical sieves use the segment evaluation of @tushargupta-hy.
Each gap between consecutive certified offsets is at most 524286. -/

namespace W854.FixedRough
open H2Masks H2SegT ForwardRanks854.Wide

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829]

private theorem valid : PrimeList (839-1) smallPrimes := by
  have enumerate : (List.range 839).filter (fun p => decide p.Prime) = smallPrimes := by decide +kernel
  rw [← enumerate]
  constructor
  · exact List.nodup_range.filter _
  · intro p
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨lt, hp⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, le⟩
      exact ⟨by omega, hp⟩

private abbrev Good (a : ℕ) (rs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ rs, Fc 839 (a+q.1) = q.2

private theorem checkBlock (a s c : ℕ) (rs : List (ℕ × ℕ))
    (start : Fc 839 a = c)
    (checked : verify (segTab a s smallPrimes) s 0 c rs = true) : Good a rs :=
  verify_correct (A := a) (S := s) (k := 839) (Y := 839) (o := 0) (c := c) valid (by decide : 3 ≤ 839) (Or.inl rfl) rs start checked

private theorem zero : Fc 839 0 = 0 := by simp [Fc]

private def r0 : List (ℕ × ℕ) := [(143083,24787),(249219,41268),(381067,61036),(524286,82662),(539211,84915),(730243,114352),(804166,125832),(965739,151111),(1048572,164123),(1191395,186641),(1544051,242705),(1572858,247313),(1632587,256912),(1746243,275098),(1775818,279784),(1891731,298433),(2078411,328480),(2097144,331516)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock0 : Good 0 r0 :=
  checkBlock 0 2097144 0 r0 zero (by decide +kernel)

private def r1 : List (ℕ × ℕ) := [(29187,336221),(221643,367286),(524286,416329),(532091,417603),(604791,429411),(655907,437713),(1048572,501515),(1095507,509152),(1134251,515472),(1184811,523724),(1250827,534479),(1336867,548546),(1449403,566945),(1572858,587106),(1596595,590983),(1788899,622405),(1876621,636782),(2040275,663573),(2097144,672887)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock1 : Good 2097144 r1 :=
  checkBlock 2097144 2097144 331516 r1 (cutBlock0 (2097144,331516) (by decide)) (by decide +kernel)

private def r2 : List (ℕ × ℕ) := [(272475,717644),(368475,733354),(524286,758975),(830723,809278),(835867,810120),(842603,811225),(851443,812683),(863107,814607),(878499,817142),(898779,820470),(925403,824806),(960091,830532),(976064,833141),(1005899,838055),(1048572,845105),(1066083,847978),(1145467,861074),(1250235,878329),(1388275,901078),(1570267,931047),(1572858,931489),(1810019,970614),(2005227,1002828),(2097144,1017988)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock2 : Good 4194288 r2 :=
  checkBlock 4194288 2097144 672887 r2 (cutBlock1 (2097144,672887) (by decide)) (by decide +kernel)

private def r3 : List (ℕ × ℕ) := [(29411,1022854),(97499,1034134),(447331,1091819),(524286,1104557),(548075,1108498),(665985,1128025),(681507,1130596),(858291,1159775),(1048572,1191238),(1091723,1198416),(1350423,1241197),(1382315,1246487),(1572858,1278051),(1785419,1313248),(1911115,1334020),(2077291,1361572),(2097144,1364866)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock3 : Good 6291432 r3 :=
  checkBlock 6291432 2097144 1017988 r3 (cutBlock2 (2097144,1017988) (by decide)) (by decide +kernel)

private def r4 : List (ℕ × ℕ) := [(200563,1398116),(413206,1433417),(524286,1451843),(775323,1493480),(800253,1497589),(856139,1506831),(936003,1520123),(962947,1524591),(1048572,1538815),(1105027,1548174),(1293691,1579490),(1486115,1611416),(1572858,1625843),(1799627,1663532),(1876907,1676356),(1979499,1693425),(2097144,1712908)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock4 : Good 8388576 r4 :=
  checkBlock 8388576 2097144 1364866 r4 (cutBlock3 (2097144,1364866) (by decide)) (by decide +kernel)

private def r5 : List (ℕ × ℕ) := [(18907,1716093),(23856,1716914),(200251,1746192),(284227,1760171),(524286,1800119),(552875,1804901),(616835,1815439),(701139,1829447),(813203,1848114),(962539,1872961),(1048467,1887264),(1048572,1887285),(1275739,1925072),(1328235,1933822),(1398235,1945406),(1458651,1955460),(1490907,1960835),(1527243,1966908),(1572858,1974482),(1614339,1981394),(1691347,1994226),(1881467,2025905),(1923691,2032919),(1979803,2042224),(2054243,2054629),(2097144,2061763)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock5 : Good 10485720 r5 :=
  checkBlock 10485720 2097144 1712908 r5 (cutBlock4 (2097144,1712908) (by decide)) (by decide +kernel)

private def r6 : List (ℕ × ℕ) := [(56339,2071117),(131267,2083554),(287739,2109584),(321899,2115288),(367531,2122909),(428499,2133065),(509747,2146595),(524286,2149012),(572763,2157073),(701811,2178623),(730403,2183390),(768539,2189714),(819131,2198118),(886363,2209326),(936587,2217671),(1042787,2235367),(1048572,2236331),(1065707,2239183),(1096235,2244252),(1136787,2250991),(1190699,2259995),(1234995,2267389),(1321883,2281872),(1340075,2284872),(1364075,2288859),(1395971,2294207),(1438755,2301374),(1478611,2307986),(1548987,2319695),(1563803,2322191),(1572858,2323716),(1583771,2325547),(1610619,2329993),(1646187,2335905),(1676163,2340921),(1733611,2350502),(1745251,2352438),(1760739,2355053),(1781659,2358511),(1809323,2363127),(1837027,2367713),(1882939,2375378),(1892507,2376954),(1905115,2379073),(1922067,2381858),(1944347,2385596),(1965851,2389165),(2002803,2395306),(2010323,2396573),(2020459,2398249),(2033867,2400473),(2051659,2403445),(2068395,2406283),(2097144,2411119)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock6 : Good 12582864 r6 :=
  checkBlock 12582864 2097144 2061763 r6 (cutBlock5 (2097144,2061763) (by decide)) (by decide +kernel)

private def r7 : List (ℕ × ℕ) := [(995,2411281),(7211,2412313),(15467,2413675),(26363,2415478),(40787,2417864),(54963,2420203),(78587,2424143),(83339,2424932),(89651,2426000),(98195,2427425),(109595,2429321),(121131,2431266),(140323,2434464),(144099,2435098),(149171,2435963),(156091,2437124),(165379,2438677),(174747,2440243),(188463,2442540),(190331,2442845),(193611,2443389),(197963,2444097),(203627,2445028),(211075,2446261),(218339,2447457),(230507,2449483),(232963,2449896),(236267,2450452),(240715,2451182),(246555,2452194),(252163,2453142),(262235,2454823),(264291,2455177),(267123,2455651),(270915,2456287),(276003,2457125),(280683,2457905),(288947,2459274),(290779,2459589),(293299,2460011),(296675,2460564),(301099,2461288),(304283,2461823),(311171,2462979),(312451,2463201),(314227,2463517),(316755,2463933),(320083,2464498),(323659,2465100),(329419,2466077),(330667,2466292),(332387,2466565),(334571,2466934),(337523,2467415),(340035,2467839),(344763,2468631),(345899,2468807),(347307,2469044),(349203,2469355),(351691,2469775),(353243,2470028),(357075,2470671),(358059,2470833),(359355,2471047),(361067,2471346),(363459,2471740),(364051,2471843),(367435,2472399),(367995,2472500),(368803,2472628),(369827,2472796),(371171,2473025),(373003,2473314),(373339,2473380),(375843,2473799),(376435,2473890),(377163,2474003),(378067,2474158),(379307,2474363),(380171,2474520),(382203,2474841),(382523,2474894),(382947,2474959),(383467,2475056),(384243,2475187),(385291,2475373),(385699,2475450),(387395,2475732),(387659,2475782),(388059,2475847),(388579,2475938),(389307,2476055),(390243,2476221),(390531,2476258),(391867,2476497),(392171,2476551),(392603,2476621),(393163,2476713),(393899,2476844),(394627,2476969),(395947,2477178),(396195,2477216),(396499,2477261),(396859,2477320),(397331,2477398),(397955,2477504),(398131,2477536),(399059,2477694),(399275,2477724),(399515,2477761),(399811,2477806),(400171,2477865),(400643,2477946),(400835,2477975),(401523,2478091),(401675,2478113),(401851,2478141),(402075,2478181),(402395,2478231),(402667,2478271),(403115,2478340),(403179,2478353),(403283,2478371),(403427,2478395),(403619,2478428),(403875,2478472),(404235,2478524),(404307,2478535),(404395,2478548),(404499,2478560),(404595,2478577),(404731,2478609),(404763,2478613),(405019,2478653),(405059,2478662),(405131,2478672),(405211,2478687),(405331,2478712),(405531,2478739),(405747,2478778),(405763,2478781),(405787,2478784),(405811,2478787),(405835,2478790),(405859,2478795),(405899,2478802),(405955,2478812),(406035,2478824),(406131,2478843),(406283,2478867),(406387,2478886),(406627,2478923),(406667,2478931),(406731,2478940),(406803,2478954),(406883,2478968),(407027,2478993),(407059,2478999),(407107,2479006),(407163,2479016),(407243,2479029),(407339,2479047),(407491,2479072),(407515,2479078),(407563,2479083),(407603,2479091),(407667,2479101),(407707,2479108),(407803,2479122),(407819,2479124),(407835,2479126),(407851,2479130),(407883,2479135),(407923,2479144),(407931,2479144),(407995,2479157),(408027,2479161),(408059,2479169),(408067,2479173),(408123,2479184),(408163,2479186),(408179,2479188),(408195,2479192),(408227,2479200),(408291,2479212),(408387,2479229),(408427,2479235),(408475,2479242),(408483,2479243),(408539,2479254),(408547,2479257),(408571,2479261),(408603,2479263),(408619,2479267),(408651,2479271),(408683,2479275),(408715,2479280),(408723,2479282),(408739,2479286),(408771,2479293),(408811,2479301),(408891,2479314),(408907,2479318),(408939,2479322),(408971,2479326),(409003,2479333),(409027,2479337),(409091,2479347),(409115,2479349),(409131,2479351),(409147,2479353),(409163,2479355),(409179,2479357),(409195,2479361),(409203,2479363),(409211,2479365),(409235,2479371),(409243,2479373),(409259,2479376),(409283,2479379),(409307,2479383),(409339,2479390),(409395,2479397),(409403,2479398),(409459,2479409),(409475,2479412),(409499,2479415),(409523,2479417),(409539,2479419),(409555,2479421),(409571,2479424),(409595,2479430),(409611,2479432),(409619,2479432),(409627,2479434),(409635,2479435),(524286,2498586),(1048572,2585999),(1572858,2673456),(2004886,2745532),(2097144,2760928)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock7 : Good 14680008 r7 :=
  checkBlock 14680008 2097144 2411119 r7 (cutBlock6 (2097144,2411119) (by decide)) (by decide +kernel)

private def r8 : List (ℕ × ℕ) := [(47040,2768786),(244699,2801740),(524286,2848330),(524808,2848419),(921580,2914613),(1048572,2935827),(1257204,2970646),(1484229,3008614),(1572858,3023370),(2097144,3110961)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock8 : Good 16777152 r8 :=
  checkBlock 16777152 2097144 2760928 r8 (cutBlock7 (2097144,2760928) (by decide)) (by decide +kernel)

private def r9 : List (ℕ × ℕ) := [(186093,3142015),(524286,3198575),(1001084,3278315),(1039196,3284645),(1048572,3286216),(1572858,3373792),(2097144,3461362)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock9 : Good 18874296 r9 :=
  checkBlock 18874296 2097144 3110961 r9 (cutBlock8 (2097144,3110961) (by decide)) (by decide +kernel)

private def r10 : List (ℕ × ℕ) := [(435213,3534123),(524286,3548945),(581328,3558472),(788294,3593069),(1048572,3636547),(1082369,3642178),(1499795,3711992),(1572858,3724234),(2093214,3811304),(2097144,3811967)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock10 : Good 20971440 r10 :=
  checkBlock 20971440 2097144 3461362 r10 (cutBlock9 (2097144,3461362) (by decide)) (by decide +kernel)

private def r11 : List (ℕ × ℕ) := [(211062,3847213),(524286,3899600),(840222,3952402),(1048572,3987193),(1182058,4009527),(1572858,4074883),(2097144,4162679)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock11 : Good 23068584 r11 :=
  checkBlock 23068584 2097144 3811967 r11 (cutBlock10 (2097144,3811967) (by decide)) (by decide +kernel)

private def r12 : List (ℕ × ℕ) := [(427974,4234298),(524286,4250421),(538601,4252826),(696089,4279154),(919877,4316635),(1048572,4338156),(1086438,4344492),(1238466,4369932),(1572858,4425864),(1691490,4445701),(2097144,4513536)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock12 : Good 25165728 r12 :=
  checkBlock 25165728 2097144 4162679 r12 (cutBlock11 (2097144,4162679) (by decide)) (by decide +kernel)

private def r13 : List (ℕ × ℕ) := [(238383,4553441),(524286,4601230),(851462,4656111),(1048572,4689048),(1572858,4776842),(2026868,4852809),(2097144,4864583)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock13 : Good 27262872 r13 :=
  checkBlock 27262872 2097144 4513536 r13 (cutBlock12 (2097144,4513536) (by decide)) (by decide +kernel)

private def r14 : List (ℕ × ℕ) := [(13287,4866840),(132551,4886781),(302049,4915064),(472267,4943573),(524286,4952256),(542455,4955316),(884597,5012643),(1048572,5040041),(1371876,5094165),(1572858,5127811),(2064813,5210174),(2097144,5215591)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock14 : Good 29360016 r14 :=
  checkBlock 29360016 2097144 4864583 r14 (cutBlock13 (2097144,4864583) (by decide)) (by decide +kernel)

private def r15 : List (ℕ × ℕ) := [(12430,5217667),(524286,5303438),(1017436,5385965),(1048572,5391143),(1081246,5396675),(1172281,5411843),(1301209,5433486),(1485174,5464210),(1572858,5478962),(1746328,5508070),(2097144,5566819)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock15 : Good 31457160 r15 :=
  checkBlock 31457160 2097144 5215591 r15 (cutBlock14 (2097144,5215591) (by decide)) (by decide +kernel)

private def r16 : List (ℕ × ℕ) := [(21994,5570477),(524286,5654615),(552454,5659335),(768864,5695614),(1048572,5742424),(1572858,5830273),(1616118,5837530),(1664560,5845672),(1733767,5857270),(1832350,5873738),(1972328,5897143),(2097144,5918088)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock16 : Good 33554304 r16 :=
  checkBlock 33554304 2097144 5566819 r16 (cutBlock15 (2097144,5566819) (by decide)) (by decide +kernel)

private def r17 : List (ℕ × ℕ) := [(74126,5930535),(357958,5978018),(524286,6005967),(761564,6045696),(1048572,6093802),(1066875,6096845),(1572858,6181577),(1771593,6214851),(1807973,6220956),(1859866,6229617),(1933484,6241963),(2038425,6259574),(2097144,6269431)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock17 : Good 35651448 r17 :=
  checkBlock 35651448 2097144 5918088 r17 (cutBlock16 (2097144,5918088) (by decide)) (by decide +kernel)

private def r18 : List (ℕ × ℕ) := [(90975,6284647),(104457,6286922),(304095,6320363),(524286,6357220),(607681,6371157),(955459,6429481),(1048572,6445057),(1535184,6526525),(1563336,6531243),(1572858,6532841),(1603439,6537957),(1660508,6547516),(1741760,6561093),(1857164,6580465),(2021826,6608065),(2097144,6620700)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock18 : Good 37748592 r18 :=
  checkBlock 37748592 2097144 6269431 r18 (cutBlock17 (2097144,6269431) (by decide)) (by decide +kernel)

private def r19 : List (ℕ × ℕ) := [(159282,6647327),(485291,6701979),(524286,6708497),(957551,6781219),(979507,6784916),(1010931,6790162),(1048572,6796459),(1055522,6797606),(1079598,6801672),(1118796,6808247),(1209245,6823417),(1338190,6844953),(1521246,6875660),(1572858,6884346),(1782255,6919370),(1811988,6924349),(2097144,6972192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock19 : Good 39845736 r19 :=
  checkBlock 39845736 2097144 6620700 r19 (cutBlock18 (2097144,6620700) (by decide)) (by decide +kernel)

private def r20 : List (ℕ × ℕ) := [(98968,6988765),(115390,6991487),(138527,6995365),(171490,7000852),(218129,7008702),(284854,7019872),(379799,7035758),(514830,7058435),(524286,7059998),(707585,7090689),(790477,7104635),(1048572,7147857),(1100285,7156519),(1113111,7158655),(1131267,7161664),(1156844,7165956),(1193326,7172047),(1245099,7180735),(1318947,7193137),(1424364,7210811),(1572858,7235751),(1574593,7236046),(1657094,7249834),(1906289,7291552),(1916047,7293183),(1929910,7295518),(1949758,7298839),(1977986,7303576),(2018251,7310321),(2075583,7319979),(2081703,7321010),(2097144,7323613)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock20 : Good 41942880 r20 :=
  checkBlock 41942880 2097144 6972192 r20 (cutBlock19 (2097144,6972192) (by decide)) (by decide +kernel)

private def r21 : List (ℕ × ℕ) := [(60532,7333760),(177671,7353418),(255556,7366388),(455009,7399828),(462106,7401016),(472204,7402710),(486603,7405118),(507071,7408522),(524286,7411414),(536005,7413383),(577324,7420335),(636416,7430250),(720693,7444392),(814397,7460023),(973764,7486728),(980513,7487854),(990084,7489447),(1003624,7491728),(1023013,7494975),(1048572,7499254),(1050612,7499589),(1089831,7506149),(1145591,7515540),(1225415,7528922),(1259015,7534521),(1386753,7555948),(1392287,7556884),(1400243,7558202),(1411446,7560066),(1427290,7562776),(1450325,7566623),(1483024,7572109),(1529655,7579910),(1572858,7587195),(1595964,7591055),(1615174,7594282),(1718126,7611470),(1721483,7612019),(1726150,7612812),(1732890,7613942),(1742495,7615545),(1756121,7617828),(1775526,7621099),(1803330,7625784),(1843152,7632457),(1899873,7641952),(1901224,7642170),(1980580,7655439),(1982680,7655798),(1985731,7656300),(1989998,7657024),(1996152,7658065),(2005001,7659561),(2017717,7661702),(2035915,7664739),(2061730,7669082),(2097144,7674992)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock21 : Good 44040024 r21 :=
  checkBlock 44040024 2097144 7323613 r21 (cutBlock20 (2097144,7323613) (by decide)) (by decide +kernel)

private def r22 : List (ℕ × ℕ) := [(1501,7675251),(30690,7680110),(95239,7690940),(97322,7691284),(100246,7691788),(104530,7692509),(110658,7693535),(119379,7695007),(131891,7697092),(149614,7700083),(175037,7704342),(210567,7710332),(262154,7718969),(264092,7719299),(266897,7719768),(270883,7720438),(276578,7721384),(284619,7722742),(296162,7724665),(312508,7727421),(335934,7731312),(354498,7734413),(395366,7741268),(397329,7741596),(400117,7742062),(404078,7742707),(409561,7743626),(417372,7744936),(428507,7746794),(444300,7749463),(466910,7753251),(499185,7758663),(500689,7758898),(502687,7759233),(505534,7759699),(509495,7760364),(515148,7761316),(523240,7762692),(524286,7762859),(534936,7764636),(551460,7767434),(556398,7768250),(582179,7772552),(583156,7772712),(584516,7772940),(586454,7773266),(589225,7773734),(593203,7774416),(599000,7775371),(607118,7776717),(618559,7778646),(627968,7780233),(648445,7783640),(649286,7783778),(650459,7783976),(652142,7784253),(654497,7784639),(657778,7785210),(662631,7786012),(669448,7787148),(679104,7788776),(684434,7789659),(700448,7792353),(700864,7792425),(701476,7792523),(702309,7792662),(703491,7792857),(705148,7793131),(707477,7793524),(710818,7794087),(715603,7794872),(722276,7796012),(728591,7797074),(740993,7799174),(741307,7799223),(741724,7799293),(742319,7799393),(743169,7799529),(744325,7799727),(746008,7800005),(748371,7800398),(751711,7800948),(756386,7801736),(763084,7802855),(763110,7802859),(772596,7804447),(772842,7804490),(773208,7804552),(773735,7804637),(774457,7804749),(775409,7804920),(776863,7805171),(778996,7805539),(782124,7806058),(786536,7806795),(790284,7807416),(798079,7808702),(798555,7808785),(799260,7808905),(800280,7809064),(801632,7809296),(803604,7809642),(806545,7810104),(810472,7810781),(812053,7811048),(818496,7812121),(818717,7812163),(819074,7812232),(819660,7812329),(820485,7812468),(821666,7812675),(823426,7812953),(825789,7813350),(829163,7813915),(830209,7814100),(835538,7814978),(835725,7815015),(836040,7815069),(836499,7815149),(837179,7815262),(838139,7815411),(839406,7815633),(841293,7815956),(844038,7816418),(844625,7816515),(848790,7817220),(849121,7817280),(849631,7817365),(850354,7817479),(851323,7817627),(852581,7817834),(854340,7818121),(855998,7818396),(859117,7818919),(859270,7818943),(859474,7818977),(859763,7819023),(860154,7819090),(860724,7819184),(861523,7819324),(862713,7819532),(864481,7819819),(864676,7819855),(866920,7820223),(867753,7820365),(868960,7820577),(869572,7820677),(871612,7821016),(871918,7821072),(872394,7821143),(872998,7821250),(873907,7821400),(875182,7821617),(875437,7821661),(877027,7821938),(877783,7822071),(878914,7822262),(879322,7822330),(880537,7822541),(881124,7822644),(881999,7822793),(882849,7822931),(884439,7823203),(884524,7823217),(884643,7823236),(884804,7823269),(885085,7823313),(885459,7823374),(885977,7823459),(886700,7823583),(887142,7823657),(888383,7823857),(888476,7823874),(888621,7823898),(888825,7823935),(889139,7823985),(889564,7824053),(890142,7824151),(890431,7824201),(891400,7824370),(891451,7824374),(891485,7824381),(891545,7824392),(891638,7824404),(891740,7824415),(891834,7824434),(891995,7824462),(892233,7824506),(892607,7824584),(893219,7824687),(894146,7824838),(894171,7824842),(894205,7824847),(894248,7824856),(894324,7824865),(894401,7824875),(894486,7824896),(894664,7824923),(894894,7824963),(895234,7825017),(895693,7825089),(895914,7825129),(896645,7825245),(896721,7825263),(896874,7825285),(897061,7825319),(897350,7825367),(897758,7825435),(898022,7825479),(898710,7825596),(898829,7825613),(898974,7825637),(899178,7825666),(899424,7825708),(899781,7825771),(899815,7825774),(900342,7825871),(900368,7825876),(900410,7825881),(900453,7825888),(900512,7825902),(900631,7825920),(900784,7825945),(900997,7825983),(901226,7826014),(901583,7826079),(901719,7826107),(901957,7826151),(902000,7826161),(902416,7826237),(902544,7826259),(902731,7826290),(902765,7826297),(903054,7826346),(903113,7826356),(903198,7826374),(903351,7826397),(903547,7826428),(903640,7826445),(903955,7826489),(904014,7826500),(904108,7826518),(904201,7826536),(904414,7826573),(904473,7826581),(904541,7826589),(904609,7826603),(904728,7826621),(904737,7826624),(904762,7826627),(904788,7826633),(904839,7826638),(904881,7826646),(904932,7826653),(905009,7826666),(905017,7826667),(905026,7826669),(905043,7826671),(905060,7826673),(905077,7826677),(905111,7826679),(905128,7826681),(905145,7826685),(905162,7826687),(905196,7826694),(905221,7826696),(905238,7826698),(905247,7826700),(905255,7826700),(905264,7826703),(905281,7826710),(905289,7826712),(905306,7826715),(905332,7826717),(905349,7826719),(905357,7826720),(905374,7826725),(905400,7826727),(905417,7826731),(905451,7826738),(905476,7826742),(905485,7826744),(905493,7826746),(905510,7826748),(905527,7826749),(905536,7826750),(905544,7826752),(1048572,7850719),(1572858,7938631),(2097144,8026512)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock22 : Good 46137168 r22 :=
  checkBlock 46137168 2097144 7674992 r22 (cutBlock21 (2097144,7674992) (by decide)) (by decide +kernel)

private def r23 : List (ℕ × ℕ) := [(524286,8114420),(1048572,8202293),(1572858,8290082),(2097144,8377945)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock23 : Good 48234312 r23 :=
  checkBlock 48234312 2097144 8026512 r23 (cutBlock22 (2097144,8026512) (by decide)) (by decide +kernel)

private def r24 : List (ℕ × ℕ) := [(92262,8393339),(524286,8465803),(1048572,8553792),(1078374,8558756),(1572858,8641616),(2097144,8729523)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock24 : Good 50331456 r24 :=
  checkBlock 50331456 2097144 8377945 r24 (cutBlock23 (2097144,8377945) (by decide)) (by decide +kernel)

private def r25 : List (ℕ × ℕ) := [(524286,8817412),(1048572,8905285),(1572858,8993199),(2097144,9081185)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock25 : Good 52428600 r25 :=
  checkBlock 52428600 2097144 8729523 r25 (cutBlock24 (2097144,8729523) (by decide)) (by decide +kernel)

private def r26 : List (ℕ × ℕ) := [(170112,9109653),(524286,9169095),(1048572,9256917),(1572858,9344865),(1649145,9357639),(2097144,9432636)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock26 : Good 54525744 r26 :=
  checkBlock 54525744 2097144 9081185 r26 (cutBlock25 (2097144,9081185) (by decide)) (by decide +kernel)

private def r27 : List (ℕ × ℕ) := [(524286,9520525),(1048572,9608342),(1275330,9646344),(1572858,9696293),(2097144,9784138)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock27 : Good 56622888 r27 :=
  checkBlock 56622888 2097144 9432636 r27 (cutBlock26 (2097144,9432636) (by decide)) (by decide +kernel)

private def r28 : List (ℕ × ℕ) := [(524286,9872053),(1048572,9959891),(1572858,10047797),(2097144,10135707)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock28 : Good 58720032 r28 :=
  checkBlock 58720032 2097144 9784138 r28 (cutBlock27 (2097144,9784138) (by decide)) (by decide +kernel)

private def r29 : List (ℕ × ℕ) := [(187932,10167203),(271893,10181266),(398460,10202439),(524286,10223486),(589017,10234385),(876531,10282581),(1048572,10311429),(1310295,10355316),(1572858,10399332),(1964910,10465091),(2097144,10487252)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock29 : Good 60817176 r29 :=
  checkBlock 60817176 2097144 10135707 r29 (cutBlock28 (2097144,10135707) (by decide)) (by decide +kernel)

private def r30 : List (ℕ × ℕ) := [(524286,10575114),(855741,10630735),(1048572,10663021),(1572858,10751038),(2059641,10832646),(2097144,10838890)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock30 : Good 62914320 r30 :=
  checkBlock 62914320 2097144 10487252 r30 (cutBlock29 (2097144,10487252) (by decide)) (by decide +kernel)

private def r31 : List (ℕ × ℕ) := [(249393,10880657),(524286,10926837),(1048572,11014685),(1364602,11067674),(1572858,11102643),(2097144,11190476)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock31 : Good 65011464 r31 :=
  checkBlock 65011464 2097144 10838890 r31 (cutBlock30 (2097144,10838890) (by decide)) (by decide +kernel)

private def r32 : List (ℕ × ℕ) := [(524286,11278402),(1048572,11366171),(1572858,11454146),(2084700,11539891),(2097144,11541952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock32 : Good 67108608 r32 :=
  checkBlock 67108608 2097144 11190476 r32 (cutBlock31 (2097144,11190476) (by decide)) (by decide +kernel)

private def r33 : List (ℕ × ℕ) := [(262749,11585961),(524286,11629864),(677379,11655558),(1048572,11717721),(1303752,11760439),(1572858,11805570),(2097144,11893578)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock33 : Good 69205752 r33 :=
  checkBlock 69205752 2097144 11541952 r33 (cutBlock32 (2097144,11541952) (by decide)) (by decide +kernel)

private def r34 : List (ℕ × ℕ) := [(81399,11907178),(150537,11918806),(524286,11981470),(1048572,12069435),(1572858,12157230),(1575840,12157725),(2097144,12245162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock34 : Good 71302896 r34 :=
  checkBlock 71302896 2097144 11893578 r34 (cutBlock33 (2097144,11893578) (by decide)) (by decide +kernel)

private def r35 : List (ℕ × ℕ) := [(217021,12281533),(524286,12332972),(1048572,12420876),(1572858,12508692),(2097144,12596574)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock35 : Good 73400040 r35 :=
  checkBlock 73400040 2097144 12245162 r35 (cutBlock34 (2097144,12245162) (by decide)) (by decide +kernel)

private def r36 : List (ℕ × ℕ) := [(524286,12684420),(646095,12704817),(1033059,12769730),(1048572,12772336),(1572858,12860182),(1617276,12867616),(1899585,12914942),(2097144,12948113)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock36 : Good 75497184 r36 :=
  checkBlock 75497184 2097144 12596574 r36 (cutBlock35 (2097144,12596574) (by decide)) (by decide +kernel)

private def r37 : List (ℕ × ℕ) := [(401106,13015300),(524286,13035971),(1048572,13123833),(1572858,13211771),(1730262,13238068),(2097144,13299571)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock37 : Good 77594328 r37 :=
  checkBlock 77594328 2097144 12948113 r37 (cutBlock36 (2097144,12948113) (by decide)) (by decide +kernel)

private def r38 : List (ℕ × ℕ) := [(104322,13317051),(524286,13387428),(1048572,13475344),(1572858,13563195),(2097144,13651141)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock38 : Good 79691472 r38 :=
  checkBlock 79691472 2097144 13299571 r38 (cutBlock37 (2097144,13299571) (by decide)) (by decide +kernel)

private def r39 : List (ℕ × ℕ) := [(251733,13693347),(524286,13739025),(1048572,13826774),(1197732,13851771),(1569175,13914132),(1572858,13914773),(2097144,14002618)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock39 : Good 81788616 r39 :=
  checkBlock 81788616 2097144 13651141 r39 (cutBlock38 (2097144,13651141) (by decide)) (by decide +kernel)

private def r40 : List (ℕ × ℕ) := [(293169,14051771),(524286,14090488),(1048572,14178447),(1572858,14266302),(2097144,14354227)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock40 : Good 83885760 r40 :=
  checkBlock 83885760 2097144 14002618 r40 (cutBlock39 (2097144,14002618) (by decide)) (by decide +kernel)

private def r41 : List (ℕ × ℕ) := [(229260,14392646),(524286,14442069),(1048572,14530011),(1080012,14535261),(1572858,14617794),(2097144,14705742)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock41 : Good 85982904 r41 :=
  checkBlock 85982904 2097144 14354227 r41 (cutBlock40 (2097144,14354227) (by decide)) (by decide +kernel)

private def r42 : List (ℕ × ℕ) := [(64902,14716612),(524286,14793635),(1048572,14881608),(1572858,14969393),(1898562,15024085),(2097144,15057373)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock42 : Good 88080048 r42 :=
  checkBlock 88080048 2097144 14705742 r42 (cutBlock41 (2097144,14705742) (by decide)) (by decide +kernel)

private def r43 : List (ℕ × ℕ) := [(96646,15073537),(524286,15145125),(561477,15151402),(1048572,15232957),(1540956,15315360),(1572858,15320707),(2097144,15408650)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock43 : Good 90177192 r43 :=
  checkBlock 90177192 2097144 15057373 r43 (cutBlock42 (2097144,15057373) (by decide)) (by decide +kernel)

private def r44 : List (ℕ × ℕ) := [(524286,15496606),(1048572,15584423),(1085808,15590672),(1572858,15672287),(1764021,15704349),(2097144,15760074)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock44 : Good 92274336 r44 :=
  checkBlock 92274336 2097144 15408650 r44 (cutBlock43 (2097144,15408650) (by decide)) (by decide +kernel)

private def r45 : List (ℕ × ℕ) := [(524286,15847997),(544242,15851337),(1048572,15935860),(1572858,16023611),(2012862,16097372),(2097144,16111504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock45 : Good 94371480 r45 :=
  checkBlock 94371480 2097144 15760074 r45 (cutBlock44 (2097144,15760074) (by decide)) (by decide +kernel)

private def r46 : List (ℕ × ℕ) := [(360556,16172009),(517647,16198371),(524286,16199481),(1048572,16287360),(1300287,16329566),(1572858,16375201),(2097144,16463069)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock46 : Good 96468624 r46 :=
  checkBlock 96468624 2097144 16111504 r46 (cutBlock45 (2097144,16111504) (by decide)) (by decide +kernel)

private def r47 : List (ℕ × ℕ) := [(510249,16548441),(524286,16550792),(1044435,16637957),(1048572,16638657),(1572858,16726530),(1738956,16754337),(2097144,16814357)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock47 : Good 98565768 r47 :=
  checkBlock 98565768 2097144 16463069 r47 (cutBlock46 (2097144,16463069) (by decide)) (by decide +kernel)

private def r48 : List (ℕ × ℕ) := [(524286,16902178),(800355,16948416),(931917,16970543),(1048572,16990120),(1131060,17003931),(1431552,17054240),(1572858,17077921),(1884333,17130073),(2097144,17165734)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock48 : Good 100662912 r48 :=
  checkBlock 100662912 2097144 16814357 r48 (cutBlock47 (2097144,16814357) (by decide)) (by decide +kernel)

private def r49 : List (ℕ × ℕ) := [(392248,17231473),(524286,17253515),(1048572,17341373),(1382286,17397300),(1569819,17428726),(1572858,17429236),(1852653,17476092),(2097144,17517151)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock49 : Good 102760056 r49 :=
  checkBlock 102760056 2097144 17165734 r49 (cutBlock48 (2097144,17165734) (by decide)) (by decide +kernel)

private def r50 : List (ℕ × ℕ) := [(181803,17547563),(524286,17604931),(591870,17616252),(1048572,17692811),(1443243,17758941),(1572858,17780635),(1786782,17816484),(2097144,17868424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock50 : Good 104857200 r50 :=
  checkBlock 104857200 2097144 17517151 r50 (cutBlock49 (2097144,17517151) (by decide)) (by decide +kernel)

private def r51 : List (ℕ × ℕ) := [(145452,17892834),(524286,17956374),(894675,18018350),(1048572,18044155),(1196625,18068976),(1572858,18131943),(1598979,18136309),(2097144,18219843)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock51 : Good 106954344 r51 :=
  checkBlock 106954344 2097144 17868424 r51 (cutBlock50 (2097144,17868424) (by decide)) (by decide +kernel)

private def r52 : List (ℕ × ℕ) := [(161112,18246859),(426765,18291381),(524286,18307703),(779259,18350353),(1048572,18395462),(1358211,18447282),(1456220,18463765),(1572858,18483316),(1590024,18486219),(1899120,18537998),(2097144,18571198)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock52 : Good 109051488 r52 :=
  checkBlock 109051488 2097144 18219843 r52 (cutBlock51 (2097144,18219843) (by decide)) (by decide +kernel)

private def r53 : List (ℕ × ℕ) := [(309324,18622954),(513912,18657306),(524286,18659027),(785100,18702760),(1048572,18746880),(1232166,18777627),(1410537,18807516),(1572858,18834646),(1650684,18847717),(2041347,18913171),(2097144,18922539)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock53 : Good 111148632 r53 :=
  checkBlock 111148632 2097144 18571198 r53 (cutBlock52 (2097144,18571198) (by decide)) (by decide +kernel)

private def r54 : List (ℕ × ℕ) := [(100947,18939443),(310098,18974497),(524286,19010388),(652881,19031881),(789276,19054688),(972309,19085400),(1048572,19098159),(1270947,19135422),(1389450,19155281),(1551171,19182386),(1572858,19185975),(1812126,19226120),(1916832,19243651),(2057007,19267125),(2097144,19273885)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock54 : Good 113245776 r54 :=
  checkBlock 113245776 2097144 18922539 r54 (cutBlock53 (2097144,18922539) (by decide)) (by decide +kernel)

private def r55 : List (ℕ × ℕ) := [(188733,19305466),(280731,19320872),(403176,19341426),(524286,19361696),(604371,19375119),(684525,19388515),(791967,19406503),(966981,19435831),(1036794,19447527),(1048572,19449511),(1129791,19463156),(1282719,19488734),(1342965,19498744),(1424487,19512428),(1556211,19534479),(1572858,19537271),(1607799,19543086),(1679169,19555053),(1792965,19574125),(1838469,19581736),(1899588,19591934),(1998750,19608549),(2038809,19615316),(2091351,19624170),(2097144,19625142)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock55 : Good 115342920 r55 :=
  checkBlock 115342920 2097144 19273885 r55 (cutBlock54 (2097144,19273885) (by decide)) (by decide +kernel)

private def r56 : List (ℕ × ℕ) := [(82254,19638889),(84467,19639250),(117147,19644748),(164298,19652625),(240771,19665451),(249546,19666930),(262857,19669152),(282855,19672500),(312987,19677517),(351873,19684044),(416883,19694938),(428538,19696874),(445962,19699832),(472584,19704281),(501420,19709058),(524286,19712903),(555618,19718139),(577488,19721811),(606162,19726599),(653628,19734647),(672807,19737879),(698448,19742139),(740235,19749158),(756615,19751905),(779349,19755703),(815520,19761709),(829938,19764132),(848883,19767335),(880572,19772636),(893208,19774752),(910200,19777560),(937524,19782145),(948252,19783961),(962940,19786437),(986880,19790436),(996222,19792005),(1009551,19794263),(1030665,19797799),(1039440,19799277),(1048572,19800818),(1050501,19801142),(1069527,19804338),(1077132,19805609),(1087158,19807303),(1103817,19810072),(1110324,19811169),(1119162,19812635),(1133391,19815035),(1139097,19815984),(1146909,19817306),(1159536,19819424),(1164540,19820259),(1171425,19821433),(1182621,19823297),(1187067,19824049),(1193232,19825061),(1202943,19826695),(1206651,19827334),(1211970,19828217),(1220349,19829622),(1223544,19830155),(1228143,19830941),(1235415,19832153),(1238250,19832630),(1242309,19833335),(1248888,19834425),(1251543,19834866),(1254657,19835378),(1260120,19836290),(1262343,19836667),(1265304,19837178),(1270335,19838005),(1272207,19838310),(1274952,19838786),(1274961,19838787),(1279236,19839509),(1280856,19839783),(1283322,19840187),(1286958,19840809),(1288461,19841048),(1290270,19841357),(1293393,19841872),(1294590,19842072),(1296237,19842354),(1298928,19842802),(1300026,19842972),(1301439,19843202),(1303626,19843574),(1304697,19843754),(1305750,19843927),(1307874,19844294),(1308639,19844425),(1309818,19844618),(1309827,19844618),(1311555,19844900),(1312212,19845013),(1313184,19845177),(1314705,19845442),(1315362,19845555),(1316190,19845684),(1317540,19845917),(1318125,19846019),(1318899,19846150),(1320222,19846376),(1320789,19846468),(1321518,19846591),(1322724,19846795),(1323156,19846866),(1323795,19846976),(1324785,19847133),(1325172,19847201),(1325721,19847299),(1326666,19847459),(1327080,19847526),(1327548,19847609),(1328430,19847747),(1328763,19847807),(1329249,19847887),(1330023,19848022),(1330383,19848082),(1330842,19848161),(1331634,19848296),(1332003,19848359),(1332408,19848422),(1333137,19848536),(1333398,19848581),(1333740,19848644),(1334370,19848755),(1334424,19848765),(1334514,19848782),(1334667,19848805),(1334874,19848840),(1335189,19848888),(1335522,19848938),(1336071,19849032),(1336260,19849065),(1336557,19849121),(1336575,19849125),(1337061,19849204),(1337232,19849232),(1337484,19849275),(1337583,19849289),(1337997,19849362),(1338114,19849379),(1338267,19849403),(1338375,19849418),(1338618,19849461),(1338708,19849480),(1338843,19849506),(1339113,19849549),(1339158,19849555),(1339212,19849564),(1339293,19849581),(1339311,19849582),(1339446,19849606),(1339509,19849615),(1339581,19849628),(1339707,19849649),(1339743,19849655),(1339797,19849664),(1339815,19849667),(1339878,19849679),(1339905,19849683),(1339959,19849690),(1339968,19849692),(1339986,19849694),(1339995,19849696),(1340022,19849702),(1340031,19849703),(1340040,19849704),(1340049,19849706),(1340067,19849709),(1340094,19849713),(1340103,19849716),(1340130,19849720),(1340157,19849722),(1340184,19849727),(1340193,19849729),(1340211,19849730),(1340220,19849732),(1340238,19849738),(1340247,19849739),(1340256,19849742),(1340265,19849744),(1340301,19849749),(1340319,19849753),(1340328,19849754),(1340337,19849757),(1340364,19849760),(1340391,19849767),(1340409,19849768),(1340418,19849769),(1340427,19849771),(1340445,19849774),(1340472,19849779),(1340490,19849781),(1340508,19849786),(1340553,19849795),(1340634,19849812),(1340661,19849819),(1340724,19849828),(1340805,19849839),(1340823,19849841),(1340922,19849853),(1340931,19849856),(1340958,19849861),(1340985,19849866),(1341048,19849878),(1341084,19849884),(1341120,19849892),(1341210,19849908),(1341255,19849914),(1341309,19849927),(1341426,19849947),(1341489,19849953),(1341543,19849965),(1341552,19849965),(1341651,19849987),(1341669,19849989),(1341687,19849993),(1341723,19850001),(1341795,19850012),(1341894,19850025),(1342011,19850042),(1342164,19850069),(1342200,19850077),(1342272,19850095),(1342299,19850098),(1342434,19850122),(1342506,19850131),(1342587,19850143),(1342623,19850151),(1342767,19850178),(1342857,19850197),(1342956,19850213),(1343172,19850250),(1343271,19850263),(1343388,19850284),(1343451,19850296),(1343685,19850333),(1343721,19850340),(1343784,19850349),(1343865,19850364),(1343901,19850370),(1344054,19850393),(1344090,19850401),(1344162,19850413),(1344189,19850416),(1344270,19850432),(1344315,19850441),(1344396,19850453),(1344441,19850456),(1344531,19850473),(1344594,19850488),(1344666,19850500),(1344837,19850528),(1344900,19850539),(1344972,19850550),(1345098,19850576),(1345116,19850579),(1345143,19850584),(1345188,19850595),(1345278,19850611),(1345431,19850633),(1345485,19850640),(1345548,19850651),(1345647,19850663),(1345665,19850665),(1345683,19850667),(1345701,19850668),(1345710,19850670),(1572858,19888735),(2097144,19976559)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock56 : Good 117440064 r56 :=
  checkBlock 117440064 2097144 19625142 r56 (cutBlock55 (2097144,19625142) (by decide)) (by decide +kernel)

private def r57 : List (ℕ × ℕ) := [(524286,20064347),(1048572,20152243),(1572858,20240028),(2097144,20327814)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock57 : Good 119537208 r57 :=
  checkBlock 119537208 2097144 19976559 r57 (cutBlock56 (2097144,19976559) (by decide)) (by decide +kernel)

private def r58 : List (ℕ × ℕ) := [(524286,20415645),(1048572,20503489),(1572858,20591214),(2097144,20679017)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock58 : Good 121634352 r58 :=
  checkBlock 121634352 2097144 20327814 r58 (cutBlock57 (2097144,20327814) (by decide)) (by decide +kernel)

private def r59 : List (ℕ × ℕ) := [(524286,20766792),(939781,20836451),(1048572,20854695),(1572858,20942506),(2097144,21030310)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock59 : Good 123731496 r59 :=
  checkBlock 123731496 2097144 20679017 r59 (cutBlock58 (2097144,20679017) (by decide)) (by decide +kernel)

private def r60 : List (ℕ × ℕ) := [(524286,21118064),(1048572,21205826),(1420813,21268108),(1572858,21293630),(2097144,21381459)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock60 : Good 125828640 r60 :=
  checkBlock 125828640 2097144 21030310 r60 (cutBlock59 (2097144,21030310) (by decide)) (by decide +kernel)

private def r61 : List (ℕ × ℕ) := [(524286,21469239),(1048572,21557056),(1572858,21644840),(2097144,21732604)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock61 : Good 127925784 r61 :=
  checkBlock 127925784 2097144 21381459 r61 (cutBlock60 (2097144,21381459) (by decide)) (by decide +kernel)

private def r62 : List (ℕ × ℕ) := [(524286,21820357),(1048572,21908230),(1327267,21954954),(1572858,21996070),(2041686,22074426),(2097144,22083708)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock62 : Good 130022928 r62 :=
  checkBlock 130022928 2097144 21732604 r62 (cutBlock61 (2097144,21732604) (by decide)) (by decide +kernel)

private def r63 : List (ℕ × ℕ) := [(524286,22171548),(1048572,22259393),(1572858,22347042),(2097144,22434871)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock63 : Good 132120072 r63 :=
  checkBlock 132120072 2097144 22083708 r63 (cutBlock62 (2097144,22083708) (by decide)) (by decide +kernel)

private def r64 : List (ℕ × ℕ) := [(524286,22522693),(1048572,22610427),(1572858,22698162),(2097144,22786043)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock64 : Good 134217216 r64 :=
  checkBlock 134217216 2097144 22434871 r64 (cutBlock63 (2097144,22434871) (by decide)) (by decide +kernel)

private def r65 : List (ℕ × ℕ) := [(524286,22873749),(1048572,22961699),(1560872,23047476),(1572858,23049474),(2097144,23137313)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock65 : Good 136314360 r65 :=
  checkBlock 136314360 2097144 22786043 r65 (cutBlock64 (2097144,22786043) (by decide)) (by decide +kernel)

private def r66 : List (ℕ × ℕ) := [(524286,23225147),(1048572,23312832),(1411750,23373665),(1572858,23400683),(2097144,23488450)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock66 : Good 138411504 r66 :=
  checkBlock 138411504 2097144 23137313 r66 (cutBlock65 (2097144,23137313) (by decide)) (by decide +kernel)

private def r67 : List (ℕ × ℕ) := [(524286,23576213),(1048572,23664007),(1572858,23751794),(2097144,23839463)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock67 : Good 140508648 r67 :=
  checkBlock 140508648 2097144 23488450 r67 (cutBlock66 (2097144,23488450) (by decide)) (by decide +kernel)

private def r68 : List (ℕ × ℕ) := [(316258,23892348),(524286,23927224),(1048572,24015025),(1572858,24102784),(2097144,24190569)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock68 : Good 142605792 r68 :=
  checkBlock 142605792 2097144 23839463 r68 (cutBlock67 (2097144,23839463) (by decide)) (by decide +kernel)

private def r69 : List (ℕ × ℕ) := [(524286,24278300),(1048572,24366050),(1104416,24375395),(1572858,24453853),(2097144,24541596)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock69 : Good 144702936 r69 :=
  checkBlock 144702936 2097144 24190569 r69 (cutBlock68 (2097144,24190569) (by decide)) (by decide +kernel)

private def r70 : List (ℕ × ℕ) := [(524286,24629518),(1048572,24717278),(1572858,24805036),(2097144,24892755)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock70 : Good 146800080 r70 :=
  checkBlock 146800080 2097144 24541596 r70 (cutBlock69 (2097144,24541596) (by decide)) (by decide +kernel)

private def r71 : List (ℕ × ℕ) := [(524286,24980568),(1048572,25068366),(1572858,25156188),(2097144,25243951)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock71 : Good 148897224 r71 :=
  checkBlock 148897224 2097144 24892755 r71 (cutBlock70 (2097144,24892755) (by decide)) (by decide +kernel)

private def r72 : List (ℕ × ℕ) := [(524286,25331567),(1048572,25419387),(1444117,25485646),(1572858,25507171),(2097144,25594902)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock72 : Good 150994368 r72 :=
  checkBlock 150994368 2097144 25243951 r72 (cutBlock71 (2097144,25243951) (by decide)) (by decide +kernel)

private def r73 : List (ℕ × ℕ) := [(524286,25682681),(1048572,25770405),(1572858,25858217),(1812071,25898305),(2097144,25946014)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock73 : Good 153091512 r73 :=
  checkBlock 153091512 2097144 25594902 r73 (cutBlock72 (2097144,25594902) (by decide)) (by decide +kernel)

private def r74 : List (ℕ × ℕ) := [(524286,26033796),(1048572,26121477),(1572858,26209264),(2097144,26297049)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock74 : Good 155188656 r74 :=
  checkBlock 155188656 2097144 25946014 r74 (cutBlock73 (2097144,25946014) (by decide)) (by decide +kernel)

private def r75 : List (ℕ × ℕ) := [(524286,26384757),(1048572,26472463),(1538043,26554359),(1572858,26560184),(1610310,26566463),(2097144,26647871)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock75 : Good 157285800 r75 :=
  checkBlock 157285800 2097144 26297049 r75 (cutBlock74 (2097144,26297049) (by decide)) (by decide +kernel)

private def r76 : List (ℕ × ℕ) := [(524286,26735619),(1048572,26823373),(1572858,26911050),(2097144,26998826)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock76 : Good 159382944 r76 :=
  checkBlock 159382944 2097144 26647871 r76 (cutBlock75 (2097144,26647871) (by decide)) (by decide +kernel)

private def r77 : List (ℕ × ℕ) := [(524286,27086529),(1048572,27174336),(1572858,27262059),(2097144,27349792)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock77 : Good 161480088 r77 :=
  checkBlock 161480088 2097144 26998826 r77 (cutBlock76 (2097144,26998826) (by decide)) (by decide +kernel)

private def r78 : List (ℕ × ℕ) := [(524286,27437555),(1048572,27525253),(1479124,27597307),(1572858,27612987),(2097144,27700722)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock78 : Good 163577232 r78 :=
  checkBlock 163577232 2097144 27349792 r78 (cutBlock77 (2097144,27349792) (by decide)) (by decide +kernel)

private def r79 : List (ℕ × ℕ) := [(524286,27788391),(1048572,27876188),(1572858,27963871),(1615136,27970952),(2097144,28051712)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock79 : Good 165674376 r79 :=
  checkBlock 165674376 2097144 27700722 r79 (cutBlock78 (2097144,27700722) (by decide)) (by decide +kernel)

private def r80 : List (ℕ × ℕ) := [(524286,28139390),(1048572,28227081),(1572858,28314741),(2097144,28402475)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock80 : Good 167771520 r80 :=
  checkBlock 167771520 2097144 28051712 r80 (cutBlock79 (2097144,28051712) (by decide)) (by decide +kernel)

private def r81 : List (ℕ × ℕ) := [(524286,28490254),(970475,28564922),(1048572,28577999),(1383915,28634050),(1572858,28665688),(2097144,28753374)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock81 : Good 169868664 r81 :=
  checkBlock 169868664 2097144 28402475 r81 (cutBlock80 (2097144,28402475) (by decide)) (by decide +kernel)

private def r82 : List (ℕ × ℕ) := [(524286,28841155),(1048572,28928820),(1572858,29016566),(2097144,29104225)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock82 : Good 171965808 r82 :=
  checkBlock 171965808 2097144 28753374 r82 (cutBlock81 (2097144,28753374) (by decide)) (by decide +kernel)

private def r83 : List (ℕ × ℕ) := [(524286,29191892),(1048572,29279691),(1572858,29367423),(2097144,29454993)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock83 : Good 174062952 r83 :=
  checkBlock 174062952 2097144 29104225 r83 (cutBlock82 (2097144,29104225) (by decide)) (by decide +kernel)

private def r84 : List (ℕ × ℕ) := [(321758,29508908),(524286,29542779),(1048572,29630414),(1572858,29718226),(2067022,29800843),(2097144,29805911)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock84 : Good 176160096 r84 :=
  checkBlock 176160096 2097144 29454993 r84 (cutBlock83 (2097144,29454993) (by decide)) (by decide +kernel)

private def r85 : List (ℕ × ℕ) := [(524286,29893528),(1048572,29981235),(1572858,30068975),(2097144,30156523)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock85 : Good 178257240 r85 :=
  checkBlock 178257240 2097144 29805911 r85 (cutBlock84 (2097144,29805911) (by decide)) (by decide +kernel)

private def r86 : List (ℕ × ℕ) := [(524286,30244366),(646117,30264721),(1048572,30332024),(1572858,30419733),(2097144,30507327)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock86 : Good 180354384 r86 :=
  checkBlock 180354384 2097144 30156523 r86 (cutBlock85 (2097144,30156523) (by decide)) (by decide +kernel)

private def r87 : List (ℕ × ℕ) := [(372612,30569831),(524286,30595174),(1048572,30682894),(1572858,30770570),(2097144,30858244)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock87 : Good 182451528 r87 :=
  checkBlock 182451528 2097144 30507327 r87 (cutBlock86 (2097144,30507327) (by decide)) (by decide +kernel)

private def r88 : List (ℕ × ℕ) := [(524286,30945974),(1048572,31033585),(1572858,31121289),(2097144,31209014)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock88 : Good 184548672 r88 :=
  checkBlock 184548672 2097144 30858244 r88 (cutBlock87 (2097144,30858244) (by decide)) (by decide +kernel)

private def r89 : List (ℕ × ℕ) := [(524286,31296718),(1048572,31384455),(1572858,31472146),(1660071,31486704),(2097144,31559879)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock89 : Good 186645816 r89 :=
  checkBlock 186645816 2097144 31209014 r89 (cutBlock88 (2097144,31209014) (by decide)) (by decide +kernel)

private def r90 : List (ℕ × ℕ) := [(524286,31647629),(1048572,31735274),(1532096,31816284),(1572858,31823121),(2097144,31910782)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock90 : Good 188742960 r90 :=
  checkBlock 188742960 2097144 31559879 r90 (cutBlock89 (2097144,31559879) (by decide)) (by decide +kernel)

private def r91 : List (ℕ × ℕ) := [(524286,31998417),(1048572,32086129),(1572858,32173813),(2097144,32261346)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock91 : Good 190840104 r91 :=
  checkBlock 190840104 2097144 31910782 r91 (cutBlock90 (2097144,31910782) (by decide)) (by decide +kernel)

private def r92 : List (ℕ × ℕ) := [(468818,32339762),(524286,32349028),(647570,32369664),(1048572,32436761),(1572858,32524410),(2097144,32612090)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock92 : Good 192937248 r92 :=
  checkBlock 192937248 2097144 32261346 r92 (cutBlock91 (2097144,32261346) (by decide)) (by decide +kernel)

private def r93 : List (ℕ × ℕ) := [(524286,32699710),(1048572,32787409),(1572858,32875082),(2097144,32962761)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock93 : Good 195034392 r93 :=
  checkBlock 195034392 2097144 32612090 r93 (cutBlock92 (2097144,32612090) (by decide)) (by decide +kernel)

private def r94 : List (ℕ × ℕ) := [(524286,33050366),(1048572,33138028),(1247571,33171295),(1572858,33225657),(2097144,33313401)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock94 : Good 197131536 r94 :=
  checkBlock 197131536 2097144 32962761 r94 (cutBlock93 (2097144,32962761) (by decide)) (by decide +kernel)

private def r95 : List (ℕ × ℕ) := [(524286,33400996),(791714,33445757),(1048572,33488676),(1572858,33576390),(2097144,33664062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock95 : Good 199228680 r95 :=
  checkBlock 199228680 2097144 33313401 r95 (cutBlock94 (2097144,33313401) (by decide)) (by decide +kernel)

private def r96 : List (ℕ × ℕ) := [(524286,33751716),(1048572,33839376),(1301959,33881775),(1572858,33927016),(2097144,34014580)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock96 : Good 201325824 r96 :=
  checkBlock 201325824 2097144 33664062 r96 (cutBlock95 (2097144,33664062) (by decide)) (by decide +kernel)

private def r97 : List (ℕ × ℕ) := [(114259,34033691),(524286,34102255),(1048572,34189890),(1572858,34277594),(2097144,34365282)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock97 : Good 203422968 r97 :=
  checkBlock 203422968 2097144 34014580 r97 (cutBlock96 (2097144,34014580) (by decide)) (by decide +kernel)

private def r98 : List (ℕ × ℕ) := [(524286,34452952),(1048572,34540684),(1572858,34628310),(2097144,34715997)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock98 : Good 205520112 r98 :=
  checkBlock 205520112 2097144 34365282 r98 (cutBlock97 (2097144,34365282) (by decide)) (by decide +kernel)

private def r99 : List (ℕ × ℕ) := [(524286,34803633),(595900,34815609),(1048572,34891265),(1572858,34978904),(2097144,35066514)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock99 : Good 207617256 r99 :=
  checkBlock 207617256 2097144 34715997 r99 (cutBlock98 (2097144,34715997) (by decide)) (by decide +kernel)

private def r100 : List (ℕ × ℕ) := [(149742,35091561),(524286,35154113),(1048572,35241832),(1572858,35329502),(2097144,35417147)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock100 : Good 209714400 r100 :=
  checkBlock 209714400 2097144 35066514 r100 (cutBlock99 (2097144,35066514) (by decide)) (by decide +kernel)

private def r101 : List (ℕ × ℕ) := [(524286,35504868),(674142,35529838),(879522,35564220),(1048572,35592491),(1572858,35680094),(2097144,35767694)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock101 : Good 211811544 r101 :=
  checkBlock 211811544 2097144 35417147 r101 (cutBlock100 (2097144,35417147) (by decide)) (by decide +kernel)

private def r102 : List (ℕ × ℕ) := [(524286,35855346),(1048572,35942931),(1572858,36030673),(2097144,36118262)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock102 : Good 213908688 r102 :=
  checkBlock 213908688 2097144 35767694 r102 (cutBlock101 (2097144,35767694) (by decide)) (by decide +kernel)

private def r103 : List (ℕ × ℕ) := [(524286,36205935),(643485,36225811),(1048572,36293477),(1572858,36381072),(1955616,36445103),(2097144,36468758)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock103 : Good 216005832 r103 :=
  checkBlock 216005832 2097144 36118262 r103 (cutBlock102 (2097144,36118262) (by decide)) (by decide +kernel)

private def r104 : List (ℕ × ℕ) := [(524286,36556440),(1048572,36644044),(1572858,36731673),(1941746,36793231),(2097144,36819249)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock104 : Good 218102976 r104 :=
  checkBlock 218102976 2097144 36468758 r104 (cutBlock103 (2097144,36468758) (by decide)) (by decide +kernel)

private def r105 : List (ℕ × ℕ) := [(524286,36906955),(868322,36964452),(1048572,36994621),(1572858,37082297),(2097144,37169971)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock105 : Good 220200120 r105 :=
  checkBlock 220200120 2097144 36819249 r105 (cutBlock104 (2097144,36819249) (by decide)) (by decide +kernel)

private def r106 : List (ℕ × ℕ) := [(524286,37257483),(1048572,37345111),(1572858,37432737),(2097144,37520358)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock106 : Good 222297264 r106 :=
  checkBlock 222297264 2097144 37169971 r106 (cutBlock105 (2097144,37169971) (by decide)) (by decide +kernel)

private def r107 : List (ℕ × ℕ) := [(524286,37607996),(584129,37618001),(1048572,37695551),(1572858,37783199),(1948025,37845840),(2097144,37870797)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock107 : Good 224394408 r107 :=
  checkBlock 224394408 2097144 37520358 r107 (cutBlock106 (2097144,37520358) (by decide)) (by decide +kernel)

private def r108 : List (ℕ × ℕ) := [(524286,37958433),(1048572,38046056),(1572858,38133687),(2015352,38207733),(2097144,38221395)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock108 : Good 226491552 r108 :=
  checkBlock 226491552 2097144 37870797 r108 (cutBlock107 (2097144,37870797) (by decide)) (by decide +kernel)

private def r109 : List (ℕ × ℕ) := [(120890,38241535),(524286,38309036),(1048572,38396616),(1572858,38484255),(2097144,38571841)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock109 : Good 228588696 r109 :=
  checkBlock 228588696 2097144 38221395 r109 (cutBlock108 (2097144,38221395) (by decide)) (by decide +kernel)

private def r110 : List (ℕ × ℕ) := [(524286,38659378),(1048572,38747042),(1259047,38782178),(1572858,38834632),(2097144,38922210)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock110 : Good 230685840 r110 :=
  checkBlock 230685840 2097144 38571841 r110 (cutBlock109 (2097144,38571841) (by decide)) (by decide +kernel)

private def r111 : List (ℕ × ℕ) := [(208490,38957066),(524286,39009872),(1048572,39097502),(1572858,39185142),(1869926,39234678),(2097144,39272680)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock111 : Good 232782984 r111 :=
  checkBlock 232782984 2097144 38922210 r111 (cutBlock110 (2097144,38922210) (by decide)) (by decide +kernel)

private def r112 : List (ℕ × ℕ) := [(524286,39360236),(773151,39401841),(1048572,39447850),(1572858,39535435),(2097144,39623055)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock112 : Good 234880128 r112 :=
  checkBlock 234880128 2097144 39272680 r112 (cutBlock111 (2097144,39272680) (by decide)) (by decide +kernel)

private def r113 : List (ℕ × ℕ) := [(524286,39710611),(1048572,39798109),(1572858,39885735),(1901000,39940629),(2097144,39973446)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock113 : Good 236977272 r113 :=
  checkBlock 236977272 2097144 39623055 r113 (cutBlock112 (2097144,39623055) (by decide)) (by decide +kernel)

private def r114 : List (ℕ × ℕ) := [(524286,40061064),(917940,40126884),(1048572,40148701),(1572858,40236270),(2097144,40323781)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock114 : Good 239074416 r114 :=
  checkBlock 239074416 2097144 39973446 r114 (cutBlock113 (2097144,39973446) (by decide)) (by decide +kernel)

private def r115 : List (ℕ × ℕ) := [(524286,40411475),(590219,40422521),(772106,40452852),(1048572,40499089),(1572858,40586653),(2097144,40674240)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock115 : Good 241171560 r115 :=
  checkBlock 241171560 2097144 40323781 r115 (cutBlock114 (2097144,40323781) (by decide)) (by decide +kernel)

private def r116 : List (ℕ × ℕ) := [(524286,40761804),(1048572,40849292),(1301626,40891639),(1572858,40936939),(2097144,41024579)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock116 : Good 243268704 r116 :=
  checkBlock 243268704 2097144 40674240 r116 (cutBlock115 (2097144,40674240) (by decide)) (by decide +kernel)

private def r117 : List (ℕ × ℕ) := [(38164,41030923),(524286,41112132),(1048572,41199700),(1361362,41251951),(1572858,41287384),(2097144,41374936)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock117 : Good 245365848 r117 :=
  checkBlock 245365848 2097144 41024579 r117 (cutBlock116 (2097144,41024579) (by decide)) (by decide +kernel)

private def r118 : List (ℕ × ℕ) := [(163640,41402293),(524286,41462595),(1048572,41550199),(1572858,41637689),(2097144,41725233)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock118 : Good 247462992 r118 :=
  checkBlock 247462992 2097144 41374936 r118 (cutBlock117 (2097144,41374936) (by decide)) (by decide +kernel)

private def r119 : List (ℕ × ℕ) := [(524286,41812781),(695089,41841354),(1048572,41900335),(1572858,41987876),(1592811,41991210),(2097144,42075500)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock119 : Good 249560136 r119 :=
  checkBlock 249560136 2097144 41725233 r119 (cutBlock118 (2097144,41725233) (by decide)) (by decide +kernel)

private def r120 : List (ℕ × ℕ) := [(524286,42163006),(919299,42228993),(1048572,42250510),(1092028,42257830),(1572858,42338137),(2097144,42425672)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock120 : Good 251657280 r120 :=
  checkBlock 251657280 2097144 42075500 r120 (cutBlock119 (2097144,42075500) (by decide)) (by decide +kernel)

private def r121 : List (ℕ × ℕ) := [(524286,42513186),(1048572,42600883),(1081093,42606261),(1572858,42688363),(1724870,42713654),(2097144,42775876)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock121 : Good 253754424 r121 :=
  checkBlock 253754424 2097144 42425672 r121 (cutBlock120 (2097144,42425672) (by decide)) (by decide +kernel)

private def r122 : List (ℕ × ℕ) := [(524286,42863482),(647960,42884099),(1048572,42950893),(1493631,43025278),(1572858,43038467),(2097144,43126084)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock122 : Good 255851568 r122 :=
  checkBlock 255851568 2097144 42775876 r122 (cutBlock121 (2097144,42775876) (by decide)) (by decide +kernel)

private def r123 : List (ℕ × ℕ) := [(524286,43213679),(1048572,43301358),(1511244,43378602),(1572858,43388932),(2097144,43476559)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock123 : Good 257948712 r123 :=
  checkBlock 257948712 2097144 43126084 r123 (cutBlock122 (2097144,43126084) (by decide)) (by decide +kernel)

private def r124 : List (ℕ × ℕ) := [(135748,43499180),(524286,43564048),(1048572,43651577),(1281239,43690342),(1418866,43713360),(1572858,43739116),(2097144,43826709)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock124 : Good 260045856 r124 :=
  checkBlock 260045856 2097144 43476559 r124 (cutBlock123 (2097144,43476559) (by decide)) (by decide +kernel)

private def r125 : List (ℕ × ℕ) := [(524286,43914273),(1000134,43993694),(1048572,44001787),(1517989,44080162),(1572858,44089350),(2097144,44176975)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock125 : Good 262143000 r125 :=
  checkBlock 262143000 2097144 43826709 r125 (cutBlock124 (2097144,43826709) (by decide)) (by decide +kernel)

private def r126 : List (ℕ × ℕ) := [(242291,44217373),(524286,44264524),(917085,44330152),(1048572,44352056),(1572858,44439632),(2097144,44527179)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock126 : Good 264240144 r126 :=
  checkBlock 264240144 2097144 44176975 r126 (cutBlock125 (2097144,44176975) (by decide)) (by decide +kernel)

private def r127 : List (ℕ × ℕ) := [(520052,44614046),(524286,44614758),(1048572,44702290),(1099295,44710787),(1572858,44789832),(2018335,44864209),(2097144,44877374)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock127 : Good 266337288 r127 :=
  checkBlock 266337288 2097144 44527179 r127 (cutBlock126 (2097144,44527179) (by decide)) (by decide +kernel)

private def r128 : List (ℕ × ℕ) := [(29158,44882223),(524286,44964940),(1048572,45052377),(1378700,45107563),(1572858,45139948),(1792111,45176567),(2097144,45227546)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock128 : Good 268434432 r128 :=
  checkBlock 268434432 2097144 44877374 r128 (cutBlock127 (2097144,44877374) (by decide)) (by decide +kernel)

private def r129 : List (ℕ × ℕ) := [(350505,45286043),(524286,45315069),(889725,45376067),(1048572,45402554),(1572858,45490115),(2097144,45577572)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock129 : Good 270531576 r129 :=
  checkBlock 270531576 2097144 45227546 r129 (cutBlock128 (2097144,45227546) (by decide)) (by decide +kernel)

private def r130 : List (ℕ × ℕ) := [(148611,45602387),(524286,45665135),(607889,45679093),(1048572,45752700),(1336596,45800786),(1427530,45815955),(1572858,45840203),(2097144,45927710)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock130 : Good 272628720 r130 :=
  checkBlock 272628720 2097144 45577572 r130 (cutBlock129 (2097144,45577572) (by decide)) (by decide +kernel)

private def r131 : List (ℕ × ℕ) := [(395535,45993856),(524286,46015362),(721072,46048267),(1048572,46102880),(1237976,46134540),(1572858,46190497),(1683051,46208916),(2097144,46278107)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock131 : Good 274725864 r131 :=
  checkBlock 274725864 2097144 45927710 r131 (cutBlock130 (2097144,45927710) (by decide)) (by decide +kernel)

private def r132 : List (ℕ × ℕ) := [(524286,46365508),(666998,46389358),(1031750,46450224),(1048572,46453040),(1572858,46540503),(1609977,46546704),(1686566,46559512),(2097144,46628065)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock132 : Good 276823008 r132 :=
  checkBlock 276823008 2097144 46278107 r132 (cutBlock131 (2097144,46278107) (by decide)) (by decide +kernel)

private def r133 : List (ℕ × ℕ) := [(429393,46699796),(524286,46715659),(681713,46741908),(1048572,46803113),(1081777,46808663),(1459174,46871723),(1572858,46890629),(2097144,46978205)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock133 : Good 278920152 r133 :=
  checkBlock 278920152 2097144 46628065 r133 (cutBlock132 (2097144,46628065) (by decide)) (by decide +kernel)

private def r134 : List (ℕ × ℕ) := [(217876,47014522),(505460,47062581),(524286,47065739),(962020,47138798),(1025471,47149397),(1048572,47153254),(1572858,47240758),(1686082,47259644),(1883007,47292562),(2097144,47328263)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock134 : Good 281017296 r134 :=
  checkBlock 281017296 2097144 46978205 r134 (cutBlock133 (2097144,46978205) (by decide)) (by decide +kernel)

private def r135 : List (ℕ × ℕ) := [(98584,47344727),(406318,47396108),(524286,47415800),(1048572,47503352),(1082271,47508996),(1309682,47546947),(1572858,47590941),(1670217,47607198),(1719465,47615356),(2097144,47678305)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock135 : Good 283114440 r135 :=
  checkBlock 283114440 2097144 47328263 r135 (cutBlock134 (2097144,47328263) (by decide)) (by decide +kernel)

private def r136 : List (ℕ × ℕ) := [(145457,47702619),(301409,47728654),(524286,47765836),(548742,47769933),(787363,47809746),(1048572,47853394),(1319116,47898554),(1497982,47928438),(1572858,47940972),(1781880,47975866),(1821276,47982419),(2097144,48028422)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock136 : Good 285211584 r136 :=
  checkBlock 285211584 2097144 47678305 r136 (cutBlock135 (2097144,47678305) (by decide)) (by decide +kernel)

private def r137 : List (ℕ × ℕ) := [(135302,48051026),(257025,48071330),(449913,48103543),(524286,48115956),(643504,48135853),(1048572,48203562),(1062882,48205962),(1203824,48229467),(1427121,48266720),(1458813,48272032),(1572858,48291038),(1781025,48325769),(1876471,48341662),(2027455,48366870),(2097144,48378457)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock137 : Good 287308728 r137 :=
  checkBlock 287308728 2097144 48028422 r137 (cutBlock136 (2097144,48028422) (by decide)) (by decide +kernel)

private def r138 : List (ℕ × ℕ) := [(84534,48392595),(414174,48447575),(524286,48465995),(525068,48466126),(701302,48495462),(725784,48499510),(979994,48542036),(1048572,48553503),(1054873,48554547),(1173728,48574367),(1295081,48594552),(1553775,48637829),(1572858,48641005),(1641403,48652423),(1780046,48675549),(1798163,48678561),(1999743,48712253),(2060752,48722434),(2097144,48728500)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock138 : Good 289405872 r138 :=
  checkBlock 289405872 2097144 48378457 r138 (cutBlock137 (2097144,48378457) (by decide)) (by decide +kernel)

private def r139 : List (ℕ × ℕ) := [(60328,48738498),(148640,48753283),(353393,48787449),(421632,48798793),(524286,48815965),(529400,48816810),(547583,48819851),(700561,48845363),(744983,48852800),(815635,48864582),(899529,48878580),(1048572,48903467),(1060545,48905462),(1113612,48914352),(1198067,48928408),(1210939,48930573),(1331599,48950736),(1366644,48956568),(1422048,48965779),(1486316,48976509),(1572858,48990914),(1611488,48997373),(1653345,49004371),(1719826,49015408),(1728499,49016873),(1824677,49032988),(1853671,49037813),(1899509,49045501),(1943304,49052776),(2041657,49069202),(2074071,49074618),(2097144,49078460)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock139 : Good 291503016 r139 :=
  checkBlock 291503016 2097144 48728500 r139 (cutBlock138 (2097144,48728500) (by decide)) (by decide +kernel)

private def r140 : List (ℕ × ℕ) := [(28379,49083219),(36711,49084572),(110089,49096895),(131701,49100478),(165740,49106211),(204585,49112692),(281773,49125578),(308078,49129969),(349793,49136887),(353811,49137551),(415514,49147823),(433906,49150906),(463194,49155815),(484816,49159434),(524286,49165962),(544210,49169301),(564217,49172643),(595966,49177911),(599909,49178588),(646012,49186242),(659217,49188463),(680317,49191952),(701967,49195553),(747672,49203172),(762710,49205684),(786574,49209660),(790270,49210288),(824346,49215986),(834473,49217699),(850747,49220427),(868198,49223339),(904327,49229400),(916933,49231472),(936617,49234761),(938783,49235109),(967863,49239965),(977173,49241516),(991907,49243976),(1001835,49245654),(1031218,49250532),(1040918,49252159),(1048572,49253432),(1056374,49254759),(1059015,49255194),(1081074,49258857),(1087601,49259938),(1097870,49261636),(1109470,49263595),(1132612,49267479),(1140155,49268764),(1152362,49270787),(1154490,49271136),(1171581,49273976),(1176378,49274796),(1184168,49276124),(1194020,49277763),(1212355,49280788),(1218302,49281776),(1227688,49283351),(1229236,49283616),(1242650,49285846),(1246697,49286512),(1253024,49287550),(1260235,49288771),(1274485,49291133),(1279596,49291976),(1287604,49293312),(1287794,49293338),(1300296,49295428),(1304638,49296156),(1311554,49297316),(1312399,49297458),(1322574,49299178),(1325842,49299724),(1331029,49300602),(1334848,49301232),(1345355,49302976),(1348936,49303554),(1354427,49304477),(1355282,49304631),(1363196,49305950),(1365419,49306325),(1368981,49306919),(1373446,49307684),(1381892,49309103),(1384894,49309604),(1389587,49310387),(1397092,49311631),(1399913,49312098),(1404179,49312820),(1411209,49314002),(1413489,49314378),(1417061,49314969),(1417593,49315061),(1422675,49315900),(1424186,49316151),(1426570,49316543),(1429021,49316956),(1434218,49317826),(1436004,49318123),(1438825,49318585),(1439167,49318654),(1443214,49319334),(1444392,49319520),(1446159,49319830),(1448344,49320199),(1452610,49320892),(1453911,49321103),(1455916,49321440),(1456305,49321506),(1459117,49321990),(1460086,49322153),(1461635,49322388),(1463193,49322641),(1466271,49323157),(1467373,49323342),(1469130,49323628),(1469216,49323643),(1471847,49324091),(1472664,49324224),(1473928,49324432),(1474612,49324542),(1476949,49324924),(1477747,49325050),(1478944,49325253),(1479181,49325297),(1480872,49325589),(1481528,49325696),(1482544,49325865),(1483390,49325997),(1485404,49326319),(1485974,49326412),(1486857,49326566),(1487266,49326647),(1489090,49326956),(1489650,49327044),(1490486,49327184),(1490724,49327226),(1492215,49327478),(1492557,49327535),(1493099,49327628),(1493631,49327732),(1494970,49327961),(1495531,49328045),(1496310,49328173),(1497545,49328376),(1497849,49328420),(1498267,49328491),(1498666,49328564),(1499635,49328731),(1499986,49328791),(1500509,49328878),(1501383,49329026),(1501668,49329064),(1502029,49329138),(1502276,49329181),(1503140,49329321),(1503587,49329395),(1504014,49329456),(1504869,49329601),(1505230,49329664),(1505715,49329738),(1506532,49329869),(1506741,49329911),(1507140,49329978),(1507263,49329998),(1507966,49330122),(1508204,49330167),(1508631,49330239),(1508717,49330252),(1509315,49330362),(1509515,49330393),(1509809,49330441),(1510132,49330498),(1510807,49330600),(1511063,49330648),(1511358,49330692),(1511937,49330788),(1512108,49330812),(1512336,49330849),(1512422,49330864),(1512830,49330938),(1512963,49330961),(1513182,49331003),(1513248,49331014),(1513685,49331081),(1513837,49331107),(1514046,49331141),(1514407,49331204),(1514483,49331216),(1514597,49331236),(1514730,49331259),(1515006,49331298),(1515044,49331307),(1515129,49331324),(1515224,49331340),(1515443,49331376),(1515471,49331381),(1515519,49331386),(1515566,49331396),(1515661,49331412),(1515813,49331432),(1515842,49331438),(1516060,49331468),(1516108,49331475),(1516174,49331487),(1516241,49331496),(1516374,49331520),(1516459,49331531),(1516516,49331544),(1516687,49331569),(1516773,49331581),(1516820,49331591),(1516982,49331614),(1517039,49331624),(1517115,49331639),(1517276,49331664),(1517314,49331671),(1517381,49331685),(1517419,49331693),(1517590,49331723),(1517599,49331725),(1517618,49331729),(1517656,49331734),(1517704,49331740),(1517761,49331751),(1517770,49331754),(1517894,49331770),(1517903,49331772),(1517922,49331776),(1517960,49331782),(1517979,49331786),(1518055,49331797),(1518074,49331800),(1518103,49331805),(1518150,49331812),(1518198,49331823),(1518321,49331842),(1518359,49331848),(1518407,49331856),(1518492,49331867),(1518511,49331871),(1518530,49331872),(1518559,49331879),(1518568,49331883),(1518587,49331883),(1518606,49331887)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cutBlock140 : Good 293600160 r140 :=
  checkBlock 293600160 1518606 49078460 r140 (cutBlock139 (2097144,49078460) (by decide)) (by decide +kernel)

theorem getFixed {a : ℕ} {rows : List (ℕ × ℕ)} (checked : Good a rows)
    (i : ℕ) (hi : i < rows.length := by decide) : Fc 839 (a + rows[i].1) = rows[i].2 :=
  checked _ (List.getElem_mem ..)

end W854.FixedRough

end

section

/-! Absolute prime ranks for the four registered lower trajectories.
The 838-cut physical sieve uses 144 odd primes. The semiprime correction uses
the certified wheel rank through 710000 and the reusable indexed prime lists
of W854. The Meissel count and the source contributors are cited in SharedRanks. -/

namespace W854.FixedAnchors
open W854.FixedRough
open H2SegT CompactRank10425Wheel W854.IndexedPairs W854.IndexedTable

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

private def b23 : List (ℕ × ℕ) := [(23557,2618),(23561,2619),(23563,2620),(23567,2621),(23581,2622),(23593,2623),(23599,2624),(23603,2625),(23609,2626),(23623,2627),(23627,2628),(23629,2629),(23633,2630),(23663,2631),(23669,2632),(23671,2633),(23677,2634),(23687,2635),(23689,2636),(23719,2637),(23741,2638),(23743,2639),(23747,2640),(23753,2641),(23761,2642),(23767,2643),(23773,2644),(23789,2645),(23801,2646),(23813,2647),(23819,2648),(23827,2649),(23831,2650),(23833,2651),(23857,2652),(23869,2653),(23873,2654),(23879,2655),(23887,2656),(23893,2657),(23899,2658),(23909,2659),(23911,2660),(23917,2661),(23929,2662),(23957,2663),(23971,2664),(23977,2665),(23981,2666),(23993,2667),(24001,2668),(24007,2669),(24019,2670),(24023,2671),(24029,2672),(24043,2673),(24049,2674),(24061,2675),(24071,2676),(24077,2677),(24083,2678),(24091,2679),(24097,2680),(24103,2681),(24107,2682),(24109,2683),(24113,2684),(24121,2685),(24133,2686),(24137,2687),(24151,2688),(24169,2689),(24179,2690),(24181,2691),(24197,2692),(24203,2693),(24223,2694),(24229,2695),(24239,2696),(24247,2697),(24251,2698),(24281,2699),(24317,2700),(24329,2701),(24337,2702),(24359,2703),(24371,2704),(24373,2705),(24379,2706),(24391,2707),(24407,2708),(24413,2709),(24419,2710),(24421,2711),(24439,2712),(24443,2713),(24469,2714),(24473,2715),(24481,2716),(24499,2717),(24509,2718),(24517,2719),(24527,2720),(24533,2721),(24547,2722),(24551,2723),(24571,2724)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e23 : encode table test (List.range' 23552 1024) = b23 := by decide +kernel
private def prefix24 := prefix23 ++ b23
private theorem eprefix24 : encode table test (List.range' 0 24576) = prefix24 :=
  encode_interval_join table test 0 23552 1024 _ _ eprefix23 e23

private theorem cutRank : table 838 = 145 := by decide +kernel

private theorem derive (x z rough pairs rank n : ℕ) {ps : List (ℕ × ℕ)}
    (encoded : encode table test (List.range' 0 n) = ps)
    (bounds : 838 ≤ x ∧ x < 839^3 ∧ x < (z+1)^2 ∧ z*z ≤ x ∧ z ≤ 710000 ∧ x/839 ≤ 710000 ∧ z+1 ≤ n)
    (sieved : Fc 839 ((x+1)/2) = rough)
    (counted : currentSum table x 838 z ps = pairs)
    (balance : 1+rank+pairs = rough+145) : Nat.primeCounting x = rank := by
  obtain ⟨start, cube, upper, lower, small, quotient, length⟩ := bounds
  apply W854.FixedCut.from_fixed_cut table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide : 2 ≤ 838) start cube upper lower (by decide) small quotient sieved
    (to_semiprime table test x 838 z n pairs length encoded counted)
  simpa only [cutRank] using balance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank2382790 : Nat.primeCounting 2382790 = 175121 :=
  derive 2382790 1543 186641 11664 175121 2048
    eprefix2 (by decide) (getFixed cutBlock0 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank5506102 : Nat.primeCounting 5506102 = 381196 :=
  derive 5506102 2346 437713 56661 381196 3072
    eprefix3 (by decide) (getFixed cutBlock1 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank9125526 : Nat.primeCounting 9125526 = 610241 :=
  derive 9125526 3020 733354 123257 610241 3072
    eprefix3 (by decide) (getFixed cutBlock2 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank12777862 : Nat.primeCounting 12777862 = 835740 :=
  derive 12777862 3574 1034134 198538 835740 4096
    eprefix4 (by decide) (getFixed cutBlock3 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank15347494 : Nat.primeCounting 15347494 = 991721 :=
  derive 15347494 3917 1246487 254910 991721 4096
    eprefix4 (by decide) (getFixed cutBlock3 11) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank17603563 : Nat.primeCounting 17603563 = 1127602 :=
  derive 17603563 4195 1433417 305959 1127602 5120
    eprefix5 (by decide) (getFixed cutBlock4 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank19749382 : Nat.primeCounting 19749382 = 1255640 :=
  derive 19749382 4444 1611416 355920 1255640 5120
    eprefix5 (by decide) (getFixed cutBlock4 11) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank21539894 : Nat.primeCounting 21539894 = 1361939 :=
  derive 21539894 4641 1760171 398376 1361939 5120
    eprefix5 (by decide) (getFixed cutBlock5 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank23068374 : Nat.primeCounting 23068374 = 1452297 :=
  derive 23068374 4802 1887264 435111 1452297 5120
    eprefix5 (by decide) (getFixed cutBlock5 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank24354134 : Nat.primeCounting 24354134 = 1528013 :=
  derive 24354134 4934 1994226 466357 1528013 5120
    eprefix5 (by decide) (getFixed cutBlock5 20) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank25428262 : Nat.primeCounting 25428262 = 1590940 :=
  derive 25428262 5042 2083554 492758 1590940 5120
    eprefix5 (by decide) (getFixed cutBlock6 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank26311254 : Nat.primeCounting 26311254 = 1642699 :=
  derive 26311254 5129 2157073 514518 1642699 6144
    eprefix6 (by decide) (getFixed cutBlock6 8) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank27038902 : Nat.primeCounting 27038902 = 1685321 :=
  derive 27038902 5199 2217671 532494 1685321 6144
    eprefix6 (by decide) (getFixed cutBlock6 14) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank27635718 : Nat.primeCounting 27635718 = 1720208 :=
  derive 27635718 5256 2267389 547325 1720208 6144
    eprefix6 (by decide) (getFixed cutBlock6 21) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank28122950 : Nat.primeCounting 28122950 = 1748596 :=
  derive 28122950 5303 2307986 559534 1748596 6144
    eprefix6 (by decide) (getFixed cutBlock6 27) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank28518054 : Nat.primeCounting 28518054 = 1771674 :=
  derive 28518054 5340 2340921 569391 1771674 6144
    eprefix6 (by decide) (getFixed cutBlock6 34) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank28839782 : Nat.primeCounting 28839782 = 1790340 :=
  derive 28839782 5370 2367713 577517 1790340 6144
    eprefix6 (by decide) (getFixed cutBlock6 40) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29097430 : Nat.primeCounting 29097430 = 1805323 :=
  derive 29097430 5394 2389165 583986 1805323 6144
    eprefix6 (by decide) (getFixed cutBlock6 46) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29302518 : Nat.primeCounting 29302518 = 1817240 :=
  derive 29302518 5413 2406283 589187 1817240 6144
    eprefix6 (by decide) (getFixed cutBlock6 52) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29469942 : Nat.primeCounting 29469942 = 1826939 :=
  derive 29469942 5428 2420203 593408 1826939 6144
    eprefix6 (by decide) (getFixed cutBlock7 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29602278 : Nat.primeCounting 29602278 = 1834656 :=
  derive 29602278 5440 2431266 596754 1834656 6144
    eprefix6 (by decide) (getFixed cutBlock7 11) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29709510 : Nat.primeCounting 29709510 = 1840907 :=
  derive 29709510 5450 2440243 599480 1840907 6144
    eprefix6 (by decide) (getFixed cutBlock7 17) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29796694 : Nat.primeCounting 29796694 = 1845929 :=
  derive 29796694 5458 2447457 601672 1845929 6144
    eprefix6 (by decide) (getFixed cutBlock7 24) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29864342 : Nat.primeCounting 29864342 = 1849895 :=
  derive 29864342 5464 2453142 603391 1849895 6144
    eprefix6 (by decide) (getFixed cutBlock7 30) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29921382 : Nat.primeCounting 29921382 = 1853234 :=
  derive 29921382 5470 2457905 604815 1853234 6144
    eprefix6 (by decide) (getFixed cutBlock7 36) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank29968582 : Nat.primeCounting 29968582 = 1856012 :=
  derive 29968582 5474 2461823 605955 1856012 6144
    eprefix6 (by decide) (getFixed cutBlock7 42) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30007334 : Nat.primeCounting 30007334 = 1858293 :=
  derive 30007334 5477 2465100 606951 1858293 6144
    eprefix6 (by decide) (getFixed cutBlock7 48) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30040086 : Nat.primeCounting 30040086 = 1860211 :=
  derive 30040086 5480 2467839 607772 1860211 6144
    eprefix6 (by decide) (getFixed cutBlock7 54) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30066502 : Nat.primeCounting 30066502 = 1861750 :=
  derive 30066502 5483 2470028 608422 1861750 6144
    eprefix6 (by decide) (getFixed cutBlock7 60) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30088118 : Nat.primeCounting 30088118 = 1863045 :=
  derive 30088118 5485 2471843 608942 1863045 6144
    eprefix6 (by decide) (getFixed cutBlock7 66) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30106694 : Nat.primeCounting 30106694 = 1864096 :=
  derive 30106694 5486 2473380 609428 1864096 6144
    eprefix6 (by decide) (getFixed cutBlock7 73) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30120358 : Nat.primeCounting 30120358 = 1864891 :=
  derive 30120358 5488 2474520 609773 1864891 6144
    eprefix6 (by decide) (getFixed cutBlock7 79) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30131414 : Nat.primeCounting 30131414 = 1865540 :=
  derive 30131414 5489 2475450 610054 1865540 6144
    eprefix6 (by decide) (getFixed cutBlock7 86) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30141078 : Nat.primeCounting 30141078 = 1866099 :=
  derive 30141078 5490 2476258 610303 1866099 6144
    eprefix6 (by decide) (getFixed cutBlock7 93) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30149270 : Nat.primeCounting 30149270 = 1866609 :=
  derive 30149270 5490 2476969 610504 1866609 6144
    eprefix6 (by decide) (getFixed cutBlock7 99) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30156278 : Nat.primeCounting 30156278 = 1866998 :=
  derive 30156278 5491 2477536 610682 1866998 6144
    eprefix6 (by decide) (getFixed cutBlock7 106) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30161686 : Nat.primeCounting 30161686 = 1867306 :=
  derive 30161686 5491 2477975 610813 1867306 6144
    eprefix6 (by decide) (getFixed cutBlock7 113) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30165350 : Nat.primeCounting 30165350 = 1867505 :=
  derive 30165350 5492 2478271 610910 1867505 6144
    eprefix6 (by decide) (getFixed cutBlock7 119) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30167766 : Nat.primeCounting 30167766 = 1867645 :=
  derive 30167766 5492 2478472 610971 1867645 6144
    eprefix6 (by decide) (getFixed cutBlock7 125) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30169542 : Nat.primeCounting 30169542 = 1867743 :=
  derive 30169542 5492 2478613 611014 1867743 6144
    eprefix6 (by decide) (getFixed cutBlock7 132) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30171078 : Nat.primeCounting 30171078 = 1867834 :=
  derive 30171078 5492 2478739 611049 1867834 6144
    eprefix6 (by decide) (getFixed cutBlock7 138) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30172790 : Nat.primeCounting 30172790 = 1867944 :=
  derive 30172790 5492 2478886 611086 1867944 6144
    eprefix6 (by decide) (getFixed cutBlock7 150) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30173782 : Nat.primeCounting 30173782 = 1867994 :=
  derive 30173782 5493 2478968 611118 1867994 6144
    eprefix6 (by decide) (getFixed cutBlock7 155) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30174694 : Nat.primeCounting 30174694 = 1868052 :=
  derive 30174694 5493 2479047 611139 1868052 6144
    eprefix6 (by decide) (getFixed cutBlock7 161) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30175430 : Nat.primeCounting 30175430 = 1868091 :=
  derive 30175430 5493 2479108 611161 1868091 6144
    eprefix6 (by decide) (getFixed cutBlock7 167) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30175878 : Nat.primeCounting 30175878 = 1868115 :=
  derive 30175878 5493 2479144 611173 1868115 6144
    eprefix6 (by decide) (getFixed cutBlock7 174) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30176150 : Nat.primeCounting 30176150 = 1868135 :=
  derive 30176150 5493 2479173 611182 1868135 6144
    eprefix6 (by decide) (getFixed cutBlock7 178) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30176598 : Nat.primeCounting 30176598 = 1868164 :=
  derive 30176598 5493 2479212 611192 1868164 6144
    eprefix6 (by decide) (getFixed cutBlock7 184) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30176982 : Nat.primeCounting 30176982 = 1868183 :=
  derive 30176982 5493 2479243 611204 1868183 6144
    eprefix6 (by decide) (getFixed cutBlock7 188) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30177382 : Nat.primeCounting 30177382 = 1868205 :=
  derive 30177382 5493 2479275 611214 1868205 6144
    eprefix6 (by decide) (getFixed cutBlock7 195) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30177638 : Nat.primeCounting 30177638 = 1868227 :=
  derive 30177638 5493 2479301 611218 1868227 6144
    eprefix6 (by decide) (getFixed cutBlock7 200) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30178070 : Nat.primeCounting 30178070 = 1868252 :=
  derive 30178070 5493 2479337 611229 1868252 6144
    eprefix6 (by decide) (getFixed cutBlock7 206) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30178374 : Nat.primeCounting 30178374 = 1868265 :=
  derive 30178374 5493 2479357 611236 1868265 6144
    eprefix6 (by decide) (getFixed cutBlock7 212) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30178438 : Nat.primeCounting 30178438 = 1868270 :=
  derive 30178438 5493 2479365 611239 1868270 6144
    eprefix6 (by decide) (getFixed cutBlock7 215) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30178822 : Nat.primeCounting 30178822 = 1868298 :=
  derive 30178822 5493 2479398 611244 1868298 6144
    eprefix6 (by decide) (getFixed cutBlock7 223) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30179158 : Nat.primeCounting 30179158 = 1868315 :=
  derive 30179158 5493 2479424 611253 1868315 6144
    eprefix6 (by decide) (getFixed cutBlock7 230) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30179254 : Nat.primeCounting 30179254 = 1868319 :=
  derive 30179254 5493 2479432 611257 1868319 6144
    eprefix6 (by decide) (getFixed cutBlock7 233) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank30179286 : Nat.primeCounting 30179286 = 1868321 :=
  derive 30179286 5493 2479435 611258 1868321 6144
    eprefix6 (by decide) (getFixed cutBlock7 235) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank39826983 : Nat.primeCounting 39826983 = 2423822 :=
  derive 39826983 6310 3284645 860967 2423822 7168
    eprefix7 (by decide) (getFixed cutBlock9 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank48501284 : Nat.primeCounting 48501284 = 2916416 :=
  derive 48501284 6964 4009527 1093255 2916416 7168
    eprefix7 (by decide) (getFixed cutBlock11 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank56228668 : Nat.primeCounting 56228668 = 3351244 :=
  derive 56228668 7498 4656111 1305011 3351244 8192
    eprefix8 (by decide) (getFixed cutBlock13 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank62939180 : Nat.primeCounting 62939180 = 3725933 :=
  derive 62939180 7933 5217667 1491878 3725933 8192
    eprefix8 (by decide) (getFixed cutBlock15 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank68646335 : Nat.primeCounting 68646335 = 4043089 :=
  derive 68646335 8285 5695614 1652669 4043089 9216
    eprefix9 (by decide) (getFixed cutBlock16 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank73436646 : Nat.primeCounting 73436646 = 4308103 :=
  derive 73436646 8569 6096845 1788886 4308103 9216
    eprefix9 (by decide) (getFixed cutBlock17 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank77408101 : Nat.primeCounting 77408101 = 4527013 :=
  derive 77408101 8798 6429481 1902612 4527013 9216
    eprefix9 (by decide) (getFixed cutBlock18 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank80662054 : Nat.primeCounting 80662054 = 4705779 :=
  derive 80662054 8981 6701979 1996344 4705779 9216
    eprefix9 (by decide) (getFixed cutBlock19 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank83315448 : Nat.primeCounting 83315448 = 4851492 :=
  derive 83315448 9127 6924349 2073001 4851492 9216
    eprefix9 (by decide) (getFixed cutBlock19 15) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank85466713 : Nat.primeCounting 85466713 = 4969294 :=
  derive 85466713 9244 7104635 2135485 4969294 10240
    eprefix10 (by decide) (getFixed cutBlock20 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank87199948 : Nat.primeCounting 87199948 = 5064118 :=
  derive 87199948 9338 7249834 2185860 5064118 10240
    eprefix10 (by decide) (getFixed cutBlock20 22) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank88591160 : Nat.primeCounting 88591160 = 5140102 :=
  derive 88591160 9412 7366388 2226430 5140102 10240
    eprefix10 (by decide) (getFixed cutBlock21 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank89708842 : Nat.primeCounting 89708842 = 5201132 :=
  derive 89708842 9471 7460023 2259035 5201132 10240
    eprefix10 (by decide) (getFixed cutBlock21 13) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank90598078 : Nat.primeCounting 90598078 = 5249719 :=
  derive 90598078 9518 7534521 2284946 5249719 10240
    eprefix10 (by decide) (getFixed cutBlock21 24) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank91310395 : Nat.primeCounting 91310395 = 5288704 :=
  derive 91310395 9555 7594282 2305722 5288704 10240
    eprefix10 (by decide) (getFixed cutBlock21 35) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank91882496 : Nat.primeCounting 91882496 = 5319799 :=
  derive 91882496 9585 7642170 2322515 5319799 10240
    eprefix10 (by decide) (getFixed cutBlock21 46) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank92335716 : Nat.primeCounting 92335716 = 5344499 :=
  derive 92335716 9609 7680110 2335755 5344499 10240
    eprefix10 (by decide) (getFixed cutBlock22 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank92695470 : Nat.primeCounting 92695470 = 5364136 :=
  derive 92695470 9627 7710332 2346340 5364136 10240
    eprefix10 (by decide) (getFixed cutBlock22 11) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank92983331 : Nat.primeCounting 92983331 = 5379808 :=
  derive 92983331 9642 7734413 2354749 5379808 10240
    eprefix10 (by decide) (getFixed cutBlock22 21) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93208156 : Nat.primeCounting 93208156 = 5392022 :=
  derive 93208156 9654 7753251 2361373 5392022 10240
    eprefix10 (by decide) (getFixed cutBlock22 30) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93387132 : Nat.primeCounting 93387132 = 5401786 :=
  derive 93387132 9663 7768250 2366608 5401786 10240
    eprefix10 (by decide) (getFixed cutBlock22 41) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93530272 : Nat.primeCounting 93530272 = 5409582 :=
  derive 93530272 9671 7780233 2370795 5409582 10240
    eprefix10 (by decide) (getFixed cutBlock22 51) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93643203 : Nat.primeCounting 93643203 = 5415700 :=
  derive 93643203 9676 7789659 2374103 5415700 10240
    eprefix10 (by decide) (getFixed cutBlock22 61) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93731518 : Nat.primeCounting 93731518 = 5420470 :=
  derive 93731518 9681 7797074 2376748 5420470 10240
    eprefix10 (by decide) (getFixed cutBlock22 72) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93800555 : Nat.primeCounting 93800555 = 5424192 :=
  derive 93800555 9685 7802859 2378811 5424192 10240
    eprefix10 (by decide) (getFixed cutBlock22 84) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93854904 : Nat.primeCounting 93854904 = 5427186 :=
  derive 93854904 9687 7807416 2380374 5427186 10240
    eprefix10 (by decide) (getFixed cutBlock22 95) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93898441 : Nat.primeCounting 93898441 = 5429588 :=
  derive 93898441 9690 7811048 2381604 5429588 10240
    eprefix10 (by decide) (getFixed cutBlock22 104) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93934753 : Nat.primeCounting 93934753 = 5431593 :=
  derive 93934753 9691 7814100 2382651 5431593 10240
    eprefix10 (by decide) (getFixed cutBlock22 114) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93963585 : Nat.primeCounting 93963585 = 5433152 :=
  derive 93963585 9693 7816515 2383507 5433152 10240
    eprefix10 (by decide) (getFixed cutBlock22 124) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank93986331 : Nat.primeCounting 93986331 = 5434367 :=
  derive 93986331 9694 7818396 2384173 5434367 10240
    eprefix10 (by decide) (getFixed cutBlock22 132) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94003688 : Nat.primeCounting 94003688 = 5435321 :=
  derive 94003688 9695 7819855 2384678 5435321 10240
    eprefix10 (by decide) (getFixed cutBlock22 142) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94013480 : Nat.primeCounting 94013480 = 5435837 :=
  derive 94013480 9696 7820677 2384984 5435837 10240
    eprefix10 (by decide) (getFixed cutBlock22 146) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94025210 : Nat.primeCounting 94025210 = 5436518 :=
  derive 94025210 9696 7821661 2385287 5436518 10240
    eprefix10 (by decide) (getFixed cutBlock22 153) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94032979 : Nat.primeCounting 94032979 = 5436955 :=
  derive 94032979 9697 7822330 2385519 5436955 10240
    eprefix10 (by decide) (getFixed cutBlock22 157) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94040034 : Nat.primeCounting 94040034 = 5437346 :=
  derive 94040034 9697 7822931 2385729 5437346 10240
    eprefix10 (by decide) (getFixed cutBlock22 161) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94048619 : Nat.primeCounting 94048619 = 5437810 :=
  derive 94048619 9697 7823657 2385991 5437810 10240
    eprefix10 (by decide) (getFixed cutBlock22 170) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94055198 : Nat.primeCounting 94055198 = 5438165 :=
  derive 94055198 9698 7824201 2386180 5438165 10240
    eprefix10 (by decide) (getFixed cutBlock22 178) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94060774 : Nat.primeCounting 94060774 = 5438488 :=
  derive 94060774 9698 7824687 2386343 5438488 10240
    eprefix10 (by decide) (getFixed cutBlock22 189) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94066163 : Nat.primeCounting 94066163 = 5438782 :=
  derive 94066163 9698 7825129 2386491 5438782 10240
    eprefix10 (by decide) (getFixed cutBlock22 201) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94070379 : Nat.primeCounting 94070379 = 5439025 :=
  derive 94070379 9698 7825479 2386598 5439025 10240
    eprefix10 (by decide) (getFixed cutBlock22 208) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94073966 : Nat.primeCounting 94073966 = 5439217 :=
  derive 94073966 9699 7825774 2386701 5439217 10240
    eprefix10 (by decide) (getFixed cutBlock22 215) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94076788 : Nat.primeCounting 94076788 = 5439363 :=
  derive 94076788 9699 7826014 2386795 5439363 10240
    eprefix10 (by decide) (getFixed cutBlock22 224) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94078335 : Nat.primeCounting 94078335 = 5439461 :=
  derive 94078335 9699 7826161 2386844 5439461 10240
    eprefix10 (by decide) (getFixed cutBlock22 228) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94079865 : Nat.primeCounting 94079865 = 5439536 :=
  derive 94079865 9699 7826297 2386905 5439536 10240
    eprefix10 (by decide) (getFixed cutBlock22 232) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94081616 : Nat.primeCounting 94081616 = 5439642 :=
  derive 94081616 9699 7826445 2386947 5439642 10240
    eprefix10 (by decide) (getFixed cutBlock22 238) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94082738 : Nat.primeCounting 94082738 = 5439696 :=
  derive 94082738 9699 7826536 2386984 5439696 10240
    eprefix10 (by decide) (getFixed cutBlock22 242) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94083554 : Nat.primeCounting 94083554 = 5439733 :=
  derive 94083554 9699 7826603 2387014 5439733 10240
    eprefix10 (by decide) (getFixed cutBlock22 246) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94084200 : Nat.primeCounting 94084200 = 5439766 :=
  derive 94084200 9699 7826653 2387031 5439766 10240
    eprefix10 (by decide) (getFixed cutBlock22 253) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94084659 : Nat.primeCounting 94084659 = 5439788 :=
  derive 94084659 9699 7826687 2387043 5439788 10240
    eprefix10 (by decide) (getFixed cutBlock22 263) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94084778 : Nat.primeCounting 94084778 = 5439793 :=
  derive 94084778 9699 7826696 2387047 5439793 10240
    eprefix10 (by decide) (getFixed cutBlock22 265) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94084846 : Nat.primeCounting 94084846 = 5439796 :=
  derive 94084846 9699 7826700 2387048 5439796 10240
    eprefix10 (by decide) (getFixed cutBlock22 268) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94084863 : Nat.primeCounting 94084863 = 5439798 :=
  derive 94084863 9699 7826703 2387049 5439798 10240
    eprefix10 (by decide) (getFixed cutBlock22 269) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085050 : Nat.primeCounting 94085050 = 5439809 :=
  derive 94085050 9699 7826720 2387055 5439809 10240
    eprefix10 (by decide) (getFixed cutBlock22 275) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085169 : Nat.primeCounting 94085169 = 5439818 :=
  derive 94085169 9699 7826731 2387057 5439818 10240
    eprefix10 (by decide) (getFixed cutBlock22 278) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085237 : Nat.primeCounting 94085237 = 5439821 :=
  derive 94085237 9699 7826738 2387061 5439821 10240
    eprefix10 (by decide) (getFixed cutBlock22 279) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085288 : Nat.primeCounting 94085288 = 5439822 :=
  derive 94085288 9699 7826742 2387064 5439822 10240
    eprefix10 (by decide) (getFixed cutBlock22 280) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085407 : Nat.primeCounting 94085407 = 5439829 :=
  derive 94085407 9699 7826750 2387065 5439829 10240
    eprefix10 (by decide) (getFixed cutBlock22 285) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085424 : Nat.primeCounting 94085424 = 5439830 :=
  derive 94085424 9699 7826752 2387066 5439830 10240
    eprefix10 (by decide) (getFixed cutBlock22 286) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank102819660 : Nat.primeCounting 102819660 = 5914512 :=
  derive 102819660 10140 8558756 2644388 5914512 10240
    eprefix10 (by decide) (getFixed cutBlock24 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank115796436 : Nat.primeCounting 115796436 = 6615540 :=
  derive 115796436 10760 9646344 3030948 6615540 11264
    eprefix11 (by decide) (getFixed cutBlock27 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank132752131 : Nat.primeCounting 132752131 = 7525340 :=
  derive 132752131 11521 11067674 3542478 7525340 12288
    eprefix12 (by decide) (getFixed cutBlock31 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank147234121 : Nat.primeCounting 147234121 = 8297559 :=
  derive 147234121 12134 12281533 3984118 8297559 12288
    eprefix12 (by decide) (getFixed cutBlock35 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank159591588 : Nat.primeCounting 159591588 = 8952789 :=
  derive 159591588 12632 13317051 4364406 8952789 13312
    eprefix13 (by decide) (getFixed cutBlock38 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank168357858 : Nat.primeCounting 168357858 = 9416324 :=
  derive 168357858 12975 14051771 4635591 9416324 13312
    eprefix13 (by decide) (getFixed cutBlock40 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank176289900 : Nat.primeCounting 176289900 = 9834818 :=
  derive 176289900 13277 14716612 4881938 9834818 13312
    eprefix13 (by decide) (getFixed cutBlock42 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank183436296 : Nat.primeCounting 183436296 = 10210544 :=
  derive 183436296 13543 15315360 5104960 10210544 14336
    eprefix14 (by decide) (getFixed cutBlock43 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank189831444 : Nat.primeCounting 189831444 = 10546566 :=
  derive 189831444 13777 15851337 5304915 10546566 14336
    eprefix14 (by decide) (getFixed cutBlock45 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank195537822 : Nat.primeCounting 195537822 = 10845641 :=
  derive 195537822 13983 16329566 5484069 10845641 14336
    eprefix14 (by decide) (getFixed cutBlock46 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank200609448 : Nat.primeCounting 200609448 = 11110891 :=
  derive 200609448 14163 16754337 5643590 11110891 14336
    eprefix14 (by decide) (getFixed cutBlock47 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank206304608 : Nat.primeCounting 206304608 = 11408566 :=
  derive 206304608 14363 17231473 5823051 11408566 15360
    eprefix15 (by decide) (getFixed cutBlock49 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank210898140 : Nat.primeCounting 210898140 = 11648355 :=
  derive 210898140 14522 17616252 5968041 11648355 15360
    eprefix15 (by decide) (getFixed cutBlock50 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank214199592 : Nat.primeCounting 214199592 = 11820419 :=
  derive 214199592 14635 17892834 6072559 11820419 15360
    eprefix15 (by decide) (getFixed cutBlock51 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank217106646 : Nat.primeCounting 217106646 = 11971928 :=
  derive 217106646 14734 18136309 6164525 11971928 15360
    eprefix15 (by decide) (getFixed cutBlock51 6) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank219661494 : Nat.primeCounting 219661494 = 12104939 :=
  derive 219661494 14820 18350353 6245558 12104939 15360
    eprefix15 (by decide) (getFixed cutBlock52 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank221901216 : Nat.primeCounting 221901216 = 12221412 :=
  derive 221901216 14896 18537998 6316730 12221412 15360
    eprefix15 (by decide) (getFixed cutBlock52 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank223867464 : Nat.primeCounting 223867464 = 12323950 :=
  derive 223867464 14962 18702760 6378954 12323950 15360
    eprefix15 (by decide) (getFixed cutBlock53 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank225598632 : Nat.primeCounting 225598632 = 12413859 :=
  derive 225598632 15019 18847717 6434002 12413859 15360
    eprefix15 (by decide) (getFixed cutBlock53 8) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank227111748 : Nat.primeCounting 227111748 = 12492601 :=
  derive 227111748 15070 18974497 6482040 12492601 15360
    eprefix15 (by decide) (getFixed cutBlock54 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank228436170 : Nat.primeCounting 228436170 = 12561275 :=
  derive 228436170 15114 19085400 6524269 12561275 15360
    eprefix15 (by decide) (getFixed cutBlock54 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank229593894 : Nat.primeCounting 229593894 = 12621406 :=
  derive 229593894 15152 19182386 6561124 12621406 15360
    eprefix15 (by decide) (getFixed cutBlock54 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank230605566 : Nat.primeCounting 230605566 = 12674045 :=
  derive 230605566 15185 19267125 6593224 12674045 15360
    eprefix15 (by decide) (getFixed cutBlock54 13) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank231492192 : Nat.primeCounting 231492192 = 12720227 :=
  derive 231492192 15214 19341426 6621343 12720227 15360
    eprefix15 (by decide) (getFixed cutBlock55 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank232269774 : Nat.primeCounting 232269774 = 12760517 :=
  derive 232269774 15240 19406503 6646130 12760517 15360
    eprefix15 (by decide) (getFixed cutBlock55 6) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank232945422 : Nat.primeCounting 232945422 = 12795599 :=
  derive 232945422 15262 19463156 6667701 12795599 15360
    eprefix15 (by decide) (getFixed cutBlock55 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank233534814 : Nat.primeCounting 233534814 = 12825987 :=
  derive 233534814 15281 19512428 6686585 12825987 15360
    eprefix15 (by decide) (getFixed cutBlock55 13) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank234044178 : Nat.primeCounting 234044178 = 12852293 :=
  derive 234044178 15298 19555053 6702904 12852293 15360
    eprefix15 (by decide) (getFixed cutBlock55 17) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank234485016 : Nat.primeCounting 234485016 = 12875158 :=
  derive 234485016 15312 19591934 6716920 12875158 15360
    eprefix15 (by decide) (getFixed cutBlock55 20) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank234868542 : Nat.primeCounting 234868542 = 12895230 :=
  derive 234868542 15325 19624170 6729084 12895230 15360
    eprefix15 (by decide) (getFixed cutBlock55 23) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank235208724 : Nat.primeCounting 235208724 = 12912843 :=
  derive 235208724 15336 19652625 6739926 12912843 15360
    eprefix15 (by decide) (getFixed cutBlock56 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank235583874 : Nat.primeCounting 235583874 = 12932411 :=
  derive 235583874 15348 19684044 6751777 12932411 15360
    eprefix15 (by decide) (getFixed cutBlock56 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank235882968 : Nat.primeCounting 235882968 = 12947826 :=
  derive 235882968 15358 19709058 6761376 12947826 15360
    eprefix15 (by decide) (getFixed cutBlock56 14) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236092452 : Nat.primeCounting 236092452 = 12958716 :=
  derive 236092452 15365 19726599 6768027 12958716 16384
    eprefix16 (by decide) (getFixed cutBlock56 18) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236277024 : Nat.primeCounting 236277024 = 12968339 :=
  derive 236277024 15371 19742139 6773944 12968339 16384
    eprefix16 (by decide) (getFixed cutBlock56 21) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236438826 : Nat.primeCounting 236438826 = 12976704 :=
  derive 236438826 15376 19755703 6779143 12976704 16384
    eprefix16 (by decide) (getFixed cutBlock56 24) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236577894 : Nat.primeCounting 236577894 = 12983932 :=
  derive 236577894 15381 19767335 6783547 12983932 16384
    eprefix16 (by decide) (getFixed cutBlock56 27) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236700528 : Nat.primeCounting 236700528 = 12990260 :=
  derive 236700528 15385 19777560 6787444 12990260 16384
    eprefix16 (by decide) (getFixed cutBlock56 30) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236806008 : Nat.primeCounting 236806008 = 12995744 :=
  derive 236806008 15388 19786437 6790837 12995744 16384
    eprefix16 (by decide) (getFixed cutBlock56 33) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236899230 : Nat.primeCounting 236899230 = 13000609 :=
  derive 236899230 15391 19794263 6793798 13000609 16384
    eprefix16 (by decide) (getFixed cutBlock56 36) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236981130 : Nat.primeCounting 236981130 = 13004927 :=
  derive 236981130 15394 19801142 6796359 13004927 16384
    eprefix16 (by decide) (getFixed cutBlock56 40) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237054444 : Nat.primeCounting 237054444 = 13008737 :=
  derive 237054444 15396 19807303 6798710 13008737 16384
    eprefix16 (by decide) (getFixed cutBlock56 43) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237118452 : Nat.primeCounting 237118452 = 13012023 :=
  derive 237118452 15398 19812635 6800756 13012023 16384
    eprefix16 (by decide) (getFixed cutBlock56 46) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237173946 : Nat.primeCounting 237173946 = 13014928 :=
  derive 237173946 15400 19817306 6802522 13014928 16384
    eprefix16 (by decide) (getFixed cutBlock56 49) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237222978 : Nat.primeCounting 237222978 = 13017493 :=
  derive 237222978 15402 19821433 6804084 13017493 16384
    eprefix16 (by decide) (getFixed cutBlock56 52) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237266592 : Nat.primeCounting 237266592 = 13019751 :=
  derive 237266592 15403 19825061 6805454 13019751 16384
    eprefix16 (by decide) (getFixed cutBlock56 55) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237304068 : Nat.primeCounting 237304068 = 13021685 :=
  derive 237304068 15404 19828217 6806676 13021685 16384
    eprefix16 (by decide) (getFixed cutBlock56 58) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237336414 : Nat.primeCounting 237336414 = 13023359 :=
  derive 237336414 15405 19830941 6807726 13023359 16384
    eprefix16 (by decide) (getFixed cutBlock56 61) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237364746 : Nat.primeCounting 237364746 = 13024856 :=
  derive 237364746 15406 19833335 6808623 13024856 16384
    eprefix16 (by decide) (getFixed cutBlock56 64) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237389442 : Nat.primeCounting 237389442 = 13026104 :=
  derive 237389442 15407 19835378 6809418 13026104 16384
    eprefix16 (by decide) (getFixed cutBlock56 67) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237410736 : Nat.primeCounting 237410736 = 13027239 :=
  derive 237410736 15408 19837178 6810083 13027239 16384
    eprefix16 (by decide) (getFixed cutBlock56 70) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237430050 : Nat.primeCounting 237430050 = 13028229 :=
  derive 237430050 15408 19838787 6810702 13028229 16384
    eprefix16 (by decide) (getFixed cutBlock56 74) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237446772 : Nat.primeCounting 237446772 = 13029086 :=
  derive 237446772 15409 19840187 6811245 13029086 16384
    eprefix16 (by decide) (getFixed cutBlock56 77) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237460668 : Nat.primeCounting 237460668 = 13029801 :=
  derive 237460668 15409 19841357 6811700 13029801 16384
    eprefix16 (by decide) (getFixed cutBlock56 80) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237472602 : Nat.primeCounting 237472602 = 13030416 :=
  derive 237472602 15410 19842354 6812082 13030416 16384
    eprefix16 (by decide) (getFixed cutBlock56 83) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237483006 : Nat.primeCounting 237483006 = 13030938 :=
  derive 237483006 15410 19843202 6812408 13030938 16384
    eprefix16 (by decide) (getFixed cutBlock56 86) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237491628 : Nat.primeCounting 237491628 = 13031410 :=
  derive 237491628 15410 19843927 6812661 13031410 16384
    eprefix16 (by decide) (getFixed cutBlock56 89) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237499782 : Nat.primeCounting 237499782 = 13031819 :=
  derive 237499782 15411 19844618 6812943 13031819 16384
    eprefix16 (by decide) (getFixed cutBlock56 93) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237506496 : Nat.primeCounting 237506496 = 13032169 :=
  derive 237506496 15411 19845177 6813152 13032169 16384
    eprefix16 (by decide) (getFixed cutBlock56 96) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237512508 : Nat.primeCounting 237512508 = 13032484 :=
  derive 237512508 15411 19845684 6813344 13032484 16384
    eprefix16 (by decide) (getFixed cutBlock56 99) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237517926 : Nat.primeCounting 237517926 = 13032782 :=
  derive 237517926 15411 19846150 6813512 13032782 16384
    eprefix16 (by decide) (getFixed cutBlock56 102) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237523164 : Nat.primeCounting 237523164 = 13033060 :=
  derive 237523164 15411 19846591 6813675 13033060 16384
    eprefix16 (by decide) (getFixed cutBlock56 105) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237527718 : Nat.primeCounting 237527718 = 13033289 :=
  derive 237527718 15411 19846976 6813831 13033289 16384
    eprefix16 (by decide) (getFixed cutBlock56 108) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237531570 : Nat.primeCounting 237531570 = 13033498 :=
  derive 237531570 15412 19847299 6813945 13033498 16384
    eprefix16 (by decide) (getFixed cutBlock56 111) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237535224 : Nat.primeCounting 237535224 = 13033694 :=
  derive 237535224 15412 19847609 6814059 13033694 16384
    eprefix16 (by decide) (getFixed cutBlock56 114) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237538626 : Nat.primeCounting 237538626 = 13033871 :=
  derive 237538626 15412 19847887 6814160 13033871 16384
    eprefix16 (by decide) (getFixed cutBlock56 117) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237541812 : Nat.primeCounting 237541812 = 13034050 :=
  derive 237541812 15412 19848161 6814255 13034050 16384
    eprefix16 (by decide) (getFixed cutBlock56 120) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237544944 : Nat.primeCounting 237544944 = 13034217 :=
  derive 237544944 15412 19848422 6814349 13034217 16384
    eprefix16 (by decide) (getFixed cutBlock56 123) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237547608 : Nat.primeCounting 237547608 = 13034354 :=
  derive 237547608 15412 19848644 6814434 13034354 16384
    eprefix16 (by decide) (getFixed cutBlock56 126) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237551172 : Nat.primeCounting 237551172 = 13034543 :=
  derive 237551172 15412 19848938 6814539 13034543 16384
    eprefix16 (by decide) (getFixed cutBlock56 133) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237553278 : Nat.primeCounting 237553278 = 13034657 :=
  derive 237553278 15412 19849125 6814612 13034657 16384
    eprefix16 (by decide) (getFixed cutBlock56 137) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237555294 : Nat.primeCounting 237555294 = 13034757 :=
  derive 237555294 15412 19849289 6814676 13034757 16384
    eprefix16 (by decide) (getFixed cutBlock56 141) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237556878 : Nat.primeCounting 237556878 = 13034826 :=
  derive 237556878 15412 19849418 6814736 13034826 16384
    eprefix16 (by decide) (getFixed cutBlock56 145) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237557814 : Nat.primeCounting 237557814 = 13034881 :=
  derive 237557814 15412 19849506 6814769 13034881 16384
    eprefix16 (by decide) (getFixed cutBlock56 148) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237558750 : Nat.primeCounting 237558750 = 13034919 :=
  derive 237558750 15412 19849582 6814807 13034919 16384
    eprefix16 (by decide) (getFixed cutBlock56 153) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237559290 : Nat.primeCounting 237559290 = 13034947 :=
  derive 237559290 15412 19849628 6814825 13034947 16384
    eprefix16 (by decide) (getFixed cutBlock56 156) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237559758 : Nat.primeCounting 237559758 = 13034969 :=
  derive 237559758 15412 19849667 6814842 13034969 16384
    eprefix16 (by decide) (getFixed cutBlock56 160) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237559938 : Nat.primeCounting 237559938 = 13034975 :=
  derive 237559938 15412 19849683 6814852 13034975 16384
    eprefix16 (by decide) (getFixed cutBlock56 162) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560118 : Nat.primeCounting 237560118 = 13034982 :=
  derive 237560118 15412 19849696 6814858 13034982 16384
    eprefix16 (by decide) (getFixed cutBlock56 166) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560262 : Nat.primeCounting 237560262 = 13034990 :=
  derive 237560262 15412 19849709 6814863 13034990 16384
    eprefix16 (by decide) (getFixed cutBlock56 171) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560442 : Nat.primeCounting 237560442 = 13035000 :=
  derive 237560442 15412 19849722 6814866 13035000 16384
    eprefix16 (by decide) (getFixed cutBlock56 175) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560568 : Nat.primeCounting 237560568 = 13035006 :=
  derive 237560568 15412 19849732 6814870 13035006 16384
    eprefix16 (by decide) (getFixed cutBlock56 179) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560658 : Nat.primeCounting 237560658 = 13035013 :=
  derive 237560658 15413 19849744 6814875 13035013 16384
    eprefix16 (by decide) (getFixed cutBlock56 183) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560730 : Nat.primeCounting 237560730 = 13035015 :=
  derive 237560730 15413 19849749 6814878 13035015 16384
    eprefix16 (by decide) (getFixed cutBlock56 184) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560856 : Nat.primeCounting 237560856 = 13035023 :=
  derive 237560856 15413 19849760 6814881 13035023 16384
    eprefix16 (by decide) (getFixed cutBlock56 188) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237561018 : Nat.primeCounting 237561018 = 13035032 :=
  derive 237561018 15413 19849774 6814886 13035032 16384
    eprefix16 (by decide) (getFixed cutBlock56 193) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237561234 : Nat.primeCounting 237561234 = 13035050 :=
  derive 237561234 15413 19849795 6814889 13035050 16384
    eprefix16 (by decide) (getFixed cutBlock56 197) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237561774 : Nat.primeCounting 237561774 = 13035082 :=
  derive 237561774 15413 19849841 6814903 13035082 16384
    eprefix16 (by decide) (getFixed cutBlock56 202) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237562098 : Nat.primeCounting 237562098 = 13035096 :=
  derive 237562098 15413 19849866 6814914 13035096 16384
    eprefix16 (by decide) (getFixed cutBlock56 206) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237562368 : Nat.primeCounting 237562368 = 13035114 :=
  derive 237562368 15413 19849892 6814922 13035114 16384
    eprefix16 (by decide) (getFixed cutBlock56 209) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237562746 : Nat.primeCounting 237562746 = 13035138 :=
  derive 237562746 15413 19849927 6814933 13035138 16384
    eprefix16 (by decide) (getFixed cutBlock56 212) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237563232 : Nat.primeCounting 237563232 = 13035163 :=
  derive 237563232 15413 19849965 6814946 13035163 16384
    eprefix16 (by decide) (getFixed cutBlock56 216) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237564150 : Nat.primeCounting 237564150 = 13035220 :=
  derive 237564150 15413 19850042 6814966 13035220 16384
    eprefix16 (by decide) (getFixed cutBlock56 223) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237564726 : Nat.primeCounting 237564726 = 13035253 :=
  derive 237564726 15413 19850098 6814989 13035253 16384
    eprefix16 (by decide) (getFixed cutBlock56 227) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237565374 : Nat.primeCounting 237565374 = 13035287 :=
  derive 237565374 15413 19850151 6815008 13035287 16384
    eprefix16 (by decide) (getFixed cutBlock56 231) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237566040 : Nat.primeCounting 237566040 = 13035332 :=
  derive 237566040 15413 19850213 6815025 13035332 16384
    eprefix16 (by decide) (getFixed cutBlock56 234) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237567030 : Nat.primeCounting 237567030 = 13035389 :=
  derive 237567030 15413 19850296 6815051 13035389 16384
    eprefix16 (by decide) (getFixed cutBlock56 238) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237567930 : Nat.primeCounting 237567930 = 13035430 :=
  derive 237567930 15413 19850370 6815084 13035430 16384
    eprefix16 (by decide) (getFixed cutBlock56 243) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237568506 : Nat.primeCounting 237568506 = 13035457 :=
  derive 237568506 15413 19850416 6815103 13035457 16384
    eprefix16 (by decide) (getFixed cutBlock56 247) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237569010 : Nat.primeCounting 237569010 = 13035483 :=
  derive 237569010 15413 19850456 6815117 13035483 16384
    eprefix16 (by decide) (getFixed cutBlock56 251) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237569460 : Nat.primeCounting 237569460 = 13035517 :=
  derive 237569460 15413 19850500 6815127 13035517 16384
    eprefix16 (by decide) (getFixed cutBlock56 254) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237570072 : Nat.primeCounting 237570072 = 13035546 :=
  derive 237570072 15413 19850550 6815148 13035546 16384
    eprefix16 (by decide) (getFixed cutBlock56 257) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237570684 : Nat.primeCounting 237570684 = 13035583 :=
  derive 237570684 15413 19850611 6815172 13035583 16384
    eprefix16 (by decide) (getFixed cutBlock56 262) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237571224 : Nat.primeCounting 237571224 = 13035607 :=
  derive 237571224 15413 19850651 6815188 13035607 16384
    eprefix16 (by decide) (getFixed cutBlock56 265) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237571548 : Nat.primeCounting 237571548 = 13035616 :=
  derive 237571548 15413 19850670 6815198 13035616 16384
    eprefix16 (by decide) (getFixed cutBlock56 270) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank264129227 : Nat.primeCounting 264129227 = 14408830 :=
  derive 264129227 16252 22074426 7665740 14408830 16384
    eprefix16 (by decide) (getFixed cutBlock62 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank291614703 : Nat.primeCounting 291614703 = 15822332 :=
  derive 291614703 17076 24375395 8553207 15822332 17408
    eprefix17 (by decide) (getFixed cutBlock69 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank317792219 : Nat.primeCounting 317792219 = 17162633 :=
  derive 317792219 17826 26566463 9403974 17162633 18432
    eprefix18 (by decide) (getFixed cutBlock75 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank342505158 : Nat.primeCounting 342505158 = 18422341 :=
  derive 342505158 18506 28634050 10211853 18422341 19456
    eprefix19 (by decide) (getFixed cutBlock81 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank365648279 : Nat.primeCounting 365648279 = 19597848 :=
  derive 365648279 19121 30569831 10972127 19597848 19456
    eprefix19 (by decide) (getFixed cutBlock87 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank387169636 : Nat.primeCounting 387169636 = 20688089 :=
  derive 387169636 19676 32369664 11681719 20688089 20480
    eprefix20 (by decide) (getFixed cutBlock92 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank407074454 : Nat.primeCounting 407074454 = 21693350 :=
  derive 407074454 20176 34033691 12340485 21693350 20480
    eprefix20 (by decide) (getFixed cutBlock97 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank425382132 : Nat.primeCounting 425382132 = 22615749 :=
  derive 425382132 20624 35564220 12948615 22615749 21504
    eprefix21 (by decide) (getFixed cutBlock101 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank442136883 : Nat.primeCounting 442136883 = 23458127 :=
  derive 442136883 21027 36964452 13506469 23458127 21504
    eprefix21 (by decide) (getFixed cutBlock105 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank457419172 : Nat.primeCounting 457419172 = 24225229 :=
  derive 457419172 21387 38241535 14016450 24225229 21504
    eprefix21 (by decide) (getFixed cutBlock109 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank471306557 : Nat.primeCounting 471306557 = 24921257 :=
  derive 471306557 21709 39401841 14480728 24921257 22528
    eprefix22 (by decide) (getFixed cutBlock112 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank483887331 : Nat.primeCounting 483887331 = 25550752 :=
  derive 483887331 21997 40452852 14902244 25550752 22528
    eprefix22 (by decide) (getFixed cutBlock115 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank495253264 : Nat.primeCounting 495253264 = 26118831 :=
  derive 495253264 22254 41402293 15283606 26118831 22528
    eprefix22 (by decide) (getFixed cutBlock118 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank505498615 : Nat.primeCounting 505498615 = 26629804 :=
  derive 505498615 22483 42257830 15628170 26629804 22528
    eprefix22 (by decide) (getFixed cutBlock120 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank514690397 : Nat.primeCounting 514690397 = 27087750 :=
  derive 514690397 22686 43025278 15937672 27087750 23552
    eprefix23 (by decide) (getFixed cutBlock122 3) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank522929443 : Nat.primeCounting 522929443 = 27498471 :=
  derive 522929443 22867 43713360 16215033 27498471 23552
    eprefix23 (by decide) (getFixed cutBlock124 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank530314458 : Nat.primeCounting 530314458 = 27866422 :=
  derive 530314458 23028 44330152 16463874 27866422 23552
    eprefix23 (by decide) (getFixed cutBlock126 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank536927180 : Nat.primeCounting 536927180 = 28195572 :=
  derive 536927180 23171 44882223 16686795 28195572 23552
    eprefix23 (by decide) (getFixed cutBlock128 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank542842602 : Nat.primeCounting 542842602 = 28489579 :=
  derive 542842602 23298 45376067 16886632 28489579 23552
    eprefix23 (by decide) (getFixed cutBlock129 2) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank548112499 : Nat.primeCounting 548112499 = 28751492 :=
  derive 548112499 23411 45815955 17064607 28751492 23552
    eprefix23 (by decide) (getFixed cutBlock130 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank552817830 : Nat.primeCounting 552817830 = 28985650 :=
  derive 552817830 23512 46208916 17223410 28985650 23552
    eprefix23 (by decide) (getFixed cutBlock131 6) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank557019148 : Nat.primeCounting 557019148 = 29194199 :=
  derive 557019148 23601 46559512 17365457 29194199 24576
    eprefix24 (by decide) (getFixed cutBlock132 6) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank560758652 : Nat.primeCounting 560758652 = 29379878 :=
  derive 560758652 23680 46871723 17491989 29379878 24576
    eprefix24 (by decide) (getFixed cutBlock133 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank564085533 : Nat.primeCounting 564085533 = 29545025 :=
  derive 564085533 23750 47149397 17604516 29545025 24576
    eprefix24 (by decide) (getFixed cutBlock134 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank567041515 : Nat.primeCounting 567041515 = 29691619 :=
  derive 567041515 23812 47396108 17704633 29691619 24576
    eprefix24 (by decide) (getFixed cutBlock135 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank569667809 : Nat.primeCounting 569667809 = 29821917 :=
  derive 569667809 23867 47615356 17793583 29821917 24576
    eprefix24 (by decide) (getFixed cutBlock135 8) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank571997893 : Nat.primeCounting 571997893 = 29937302 :=
  derive 571997893 23916 47809746 17872588 29937302 24576
    eprefix24 (by decide) (getFixed cutBlock136 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank574065720 : Nat.primeCounting 574065720 = 30039995 :=
  derive 574065720 23959 47982419 17942568 30039995 24576
    eprefix24 (by decide) (getFixed cutBlock136 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank575904464 : Nat.primeCounting 575904464 = 30131082 :=
  derive 575904464 23998 48135853 18004915 30131082 24576
    eprefix24 (by decide) (getFixed cutBlock137 4) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank577535082 : Nat.primeCounting 577535082 = 30211988 :=
  derive 577535082 24031 48272032 18060188 30211988 24576
    eprefix24 (by decide) (getFixed cutBlock137 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank578980811 : Nat.primeCounting 578980811 = 30283549 :=
  derive 578980811 24062 48392595 18109190 30283549 24576
    eprefix24 (by decide) (getFixed cutBlock138 0) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank580263311 : Nat.primeCounting 580263311 = 30347157 :=
  derive 580263311 24088 48499510 18152497 30347157 24576
    eprefix24 (by decide) (getFixed cutBlock138 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank581401905 : Nat.primeCounting 581401905 = 30403507 :=
  derive 581401905 24112 48594552 18191189 30403507 24576
    eprefix24 (by decide) (getFixed cutBlock138 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank582408069 : Nat.primeCounting 582408069 = 30453463 :=
  derive 582408069 24133 48678561 18225242 30453463 24576
    eprefix24 (by decide) (getFixed cutBlock138 15) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank583303311 : Nat.primeCounting 583303311 = 30497903 :=
  derive 583303311 24151 48753283 18255524 30497903 24576
    eprefix24 (by decide) (getFixed cutBlock139 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank584101197 : Nat.primeCounting 584101197 = 30537488 :=
  derive 584101197 24168 48819851 18282507 30537488 24576
    eprefix24 (by decide) (getFixed cutBlock139 6) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank584805090 : Nat.primeCounting 584805090 = 30572340 :=
  derive 584805090 24182 48878580 18306384 30572340 24576
    eprefix24 (by decide) (getFixed cutBlock139 10) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank585427910 : Nat.primeCounting 585427910 = 30603037 :=
  derive 585427910 24195 48930573 18327680 30603037 24576
    eprefix24 (by decide) (getFixed cutBlock139 15) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank585978663 : Nat.primeCounting 585978663 = 30630334 :=
  derive 585978663 24206 48976509 18346319 30630334 24576
    eprefix24 (by decide) (getFixed cutBlock139 19) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank586463030 : Nat.primeCounting 586463030 = 30654240 :=
  derive 586463030 24216 49016873 18362777 30654240 24576
    eprefix24 (by decide) (getFixed cutBlock139 24) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank586892639 : Nat.primeCounting 586892639 = 30675615 :=
  derive 586892639 24225 49052776 18377305 30675615 24576
    eprefix24 (by decide) (getFixed cutBlock139 28) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank587273741 : Nat.primeCounting 587273741 = 30694397 :=
  derive 587273741 24233 49084572 18390319 30694397 24576
    eprefix24 (by decide) (getFixed cutBlock140 1) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank587609490 : Nat.primeCounting 587609490 = 30711116 :=
  derive 587609490 24240 49112692 18401720 30711116 24576
    eprefix24 (by decide) (getFixed cutBlock140 5) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank587907942 : Nat.primeCounting 587907942 = 30725858 :=
  derive 587907942 24246 49137551 18411837 30725858 24576
    eprefix24 (by decide) (getFixed cutBlock140 9) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588169952 : Nat.primeCounting 588169952 = 30738741 :=
  derive 588169952 24252 49159434 18420837 30738741 24576
    eprefix24 (by decide) (getFixed cutBlock140 13) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588400137 : Nat.primeCounting 588400137 = 30750134 :=
  derive 588400137 24256 49178588 18428598 30750134 24576
    eprefix24 (by decide) (getFixed cutBlock140 18) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588604254 : Nat.primeCounting 588604254 = 30760158 :=
  derive 588604254 24261 49195553 18435539 30760158 24576
    eprefix24 (by decide) (getFixed cutBlock140 22) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588780859 : Nat.primeCounting 588780859 = 30768857 :=
  derive 588780859 24264 49210288 18441575 30768857 24576
    eprefix24 (by decide) (getFixed cutBlock140 26) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588936716 : Nat.primeCounting 588936716 = 30776648 :=
  derive 588936716 24268 49223339 18446835 30776648 24576
    eprefix24 (by decide) (getFixed cutBlock140 30) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589077886 : Nat.primeCounting 589077886 = 30783684 :=
  derive 589077886 24270 49235109 18451569 30783684 24576
    eprefix24 (by decide) (getFixed cutBlock140 34) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589203989 : Nat.primeCounting 589203989 = 30790005 :=
  derive 589203989 24273 49245654 18455793 30790005 24576
    eprefix24 (by decide) (getFixed cutBlock140 38) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589318350 : Nat.primeCounting 589318350 = 30795688 :=
  derive 589318350 24275 49255194 18459650 30795688 24576
    eprefix24 (by decide) (getFixed cutBlock140 43) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589419259 : Nat.primeCounting 589419259 = 30800678 :=
  derive 589419259 24277 49263595 18463061 30800678 24576
    eprefix24 (by decide) (getFixed cutBlock140 47) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589509300 : Nat.primeCounting 589509300 = 30805129 :=
  derive 589509300 24279 49271136 18466151 30805129 24576
    eprefix24 (by decide) (getFixed cutBlock140 51) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589588359 : Nat.primeCounting 589588359 = 30809072 :=
  derive 589588359 24281 49277763 18468835 30809072 24576
    eprefix24 (by decide) (getFixed cutBlock140 55) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589658792 : Nat.primeCounting 589658792 = 30812526 :=
  derive 589658792 24282 49283616 18471234 30812526 24576
    eprefix24 (by decide) (getFixed cutBlock140 59) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589720789 : Nat.primeCounting 589720789 = 30815612 :=
  derive 589720789 24284 49288771 18473303 30815612 24576
    eprefix24 (by decide) (getFixed cutBlock140 63) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589775908 : Nat.primeCounting 589775908 = 30818355 :=
  derive 589775908 24285 49293338 18475127 30818355 24576
    eprefix24 (by decide) (getFixed cutBlock140 67) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589825118 : Nat.primeCounting 589825118 = 30820816 :=
  derive 589825118 24286 49297458 18476786 30820816 24576
    eprefix24 (by decide) (getFixed cutBlock140 71) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589870015 : Nat.primeCounting 589870015 = 30823072 :=
  derive 589870015 24287 49301232 18478304 30823072 24576
    eprefix24 (by decide) (getFixed cutBlock140 75) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589910884 : Nat.primeCounting 589910884 = 30825104 :=
  derive 589910884 24288 49304631 18479671 30825104 24576
    eprefix24 (by decide) (getFixed cutBlock140 79) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589947212 : Nat.primeCounting 589947212 = 30826918 :=
  derive 589947212 24288 49307684 18480910 30826918 24576
    eprefix24 (by decide) (getFixed cutBlock140 83) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589979493 : Nat.primeCounting 589979493 = 30828518 :=
  derive 589979493 24289 49310387 18482013 30828518 24576
    eprefix24 (by decide) (getFixed cutBlock140 86) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590008677 : Nat.primeCounting 590008677 = 30830004 :=
  derive 590008677 24290 49312820 18482960 30830004 24576
    eprefix24 (by decide) (getFixed cutBlock140 89) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590035505 : Nat.primeCounting 590035505 = 30831303 :=
  derive 590035505 24290 49315061 18483902 30831303 24576
    eprefix24 (by decide) (getFixed cutBlock140 93) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590058362 : Nat.primeCounting 590058362 = 30832426 :=
  derive 590058362 24291 49316956 18484674 30832426 24576
    eprefix24 (by decide) (getFixed cutBlock140 97) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590078654 : Nat.primeCounting 590078654 = 30833442 :=
  derive 590078654 24291 49318654 18485356 30833442 24576
    eprefix24 (by decide) (getFixed cutBlock140 101) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590097008 : Nat.primeCounting 590097008 = 30834362 :=
  derive 590097008 24291 49320199 18485981 30834362 24576
    eprefix24 (by decide) (getFixed cutBlock140 105) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590112930 : Nat.primeCounting 590112930 = 30835113 :=
  derive 590112930 24292 49321506 18486537 30835113 24576
    eprefix24 (by decide) (getFixed cutBlock140 109) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590126705 : Nat.primeCounting 590126705 = 30835800 :=
  derive 590126705 24292 49322641 18486985 30835800 24576
    eprefix24 (by decide) (getFixed cutBlock140 113) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590138751 : Nat.primeCounting 590138751 = 30836402 :=
  derive 590138751 24292 49323643 18487385 30836402 24576
    eprefix24 (by decide) (getFixed cutBlock140 117) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590149543 : Nat.primeCounting 590149543 = 30836924 :=
  derive 590149543 24292 49324542 18487762 30836924 24576
    eprefix24 (by decide) (getFixed cutBlock140 121) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590158682 : Nat.primeCounting 590158682 = 30837381 :=
  derive 590158682 24293 49325297 18488060 30837381 24576
    eprefix24 (by decide) (getFixed cutBlock140 125) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590167099 : Nat.primeCounting 590167099 = 30837814 :=
  derive 590167099 24293 49325997 18488327 30837814 24576
    eprefix24 (by decide) (getFixed cutBlock140 129) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590174851 : Nat.primeCounting 590174851 = 30838202 :=
  derive 590174851 24293 49326647 18488589 30838202 24576
    eprefix24 (by decide) (getFixed cutBlock140 133) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590181767 : Nat.primeCounting 590181767 = 30838531 :=
  derive 590181767 24293 49327226 18488839 30838531 24576
    eprefix24 (by decide) (getFixed cutBlock140 137) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590187581 : Nat.primeCounting 590187581 = 30838821 :=
  derive 590187581 24293 49327732 18489055 30838821 24576
    eprefix24 (by decide) (getFixed cutBlock140 141) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590192939 : Nat.primeCounting 590192939 = 30839092 :=
  derive 590192939 24293 49328173 18489225 30839092 24576
    eprefix24 (by decide) (getFixed cutBlock140 144) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590197651 : Nat.primeCounting 590197651 = 30839312 :=
  derive 590197651 24293 49328564 18489396 30839312 24576
    eprefix24 (by decide) (getFixed cutBlock140 148) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590201337 : Nat.primeCounting 590201337 = 30839496 :=
  derive 590201337 24294 49328878 18489526 30839496 24576
    eprefix24 (by decide) (getFixed cutBlock140 151) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590204871 : Nat.primeCounting 590204871 = 30839681 :=
  derive 590204871 24294 49329181 18489644 30839681 24576
    eprefix24 (by decide) (getFixed cutBlock140 155) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590208348 : Nat.primeCounting 590208348 = 30839863 :=
  derive 590208348 24294 49329456 18489737 30839863 24576
    eprefix24 (by decide) (getFixed cutBlock140 158) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590211749 : Nat.primeCounting 590211749 = 30840038 :=
  derive 590211749 24294 49329738 18489844 30840038 24576
    eprefix24 (by decide) (getFixed cutBlock140 161) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590214846 : Nat.primeCounting 590214846 = 30840189 :=
  derive 590214846 24294 49329998 18489953 30840189 24576
    eprefix24 (by decide) (getFixed cutBlock140 165) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590217753 : Nat.primeCounting 590217753 = 30840344 :=
  derive 590217753 24294 49330252 18490052 30840344 24576
    eprefix24 (by decide) (getFixed cutBlock140 169) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590220584 : Nat.primeCounting 590220584 = 30840488 :=
  derive 590220584 24294 49330498 18490154 30840488 24576
    eprefix24 (by decide) (getFixed cutBlock140 173) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590223035 : Nat.primeCounting 590223035 = 30840607 :=
  derive 590223035 24294 49330692 18490229 30840607 24576
    eprefix24 (by decide) (getFixed cutBlock140 176) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590225163 : Nat.primeCounting 590225163 = 30840701 :=
  derive 590225163 24294 49330864 18490307 30840701 24576
    eprefix24 (by decide) (getFixed cutBlock140 180) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590226816 : Nat.primeCounting 590226816 = 30840791 :=
  derive 590226816 24294 49331014 18490367 30840791 24576
    eprefix24 (by decide) (getFixed cutBlock140 184) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590228412 : Nat.primeCounting 590228412 = 30840867 :=
  derive 590228412 24294 49331141 18490418 30840867 24576
    eprefix24 (by decide) (getFixed cutBlock140 187) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590229780 : Nat.primeCounting 590229780 = 30840930 :=
  derive 590229780 24294 49331259 18490473 30840930 24576
    eprefix24 (by decide) (getFixed cutBlock140 191) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590230768 : Nat.primeCounting 590230768 = 30840976 :=
  derive 590230768 24294 49331340 18490508 30840976 24576
    eprefix24 (by decide) (getFixed cutBlock140 195) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590232003 : Nat.primeCounting 590232003 = 30841041 :=
  derive 590232003 24294 49331438 18490541 30841041 24576
    eprefix24 (by decide) (getFixed cutBlock140 202) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590232801 : Nat.primeCounting 590232801 = 30841074 :=
  derive 590232801 24294 49331496 18490566 30841074 24576
    eprefix24 (by decide) (getFixed cutBlock140 206) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590233352 : Nat.primeCounting 590233352 = 30841107 :=
  derive 590233352 24294 49331544 18490581 30841107 24576
    eprefix24 (by decide) (getFixed cutBlock140 209) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590233960 : Nat.primeCounting 590233960 = 30841138 :=
  derive 590233960 24294 49331591 18490597 30841138 24576
    eprefix24 (by decide) (getFixed cutBlock140 212) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590234549 : Nat.primeCounting 590234549 = 30841169 :=
  derive 590234549 24294 49331639 18490614 30841169 24576
    eprefix24 (by decide) (getFixed cutBlock140 215) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590235157 : Nat.primeCounting 590235157 = 30841202 :=
  derive 590235157 24294 49331693 18490635 30841202 24576
    eprefix24 (by decide) (getFixed cutBlock140 219) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590235860 : Nat.primeCounting 590235860 = 30841234 :=
  derive 590235860 24294 49331754 18490664 30841234 24576
    eprefix24 (by decide) (getFixed cutBlock140 226) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590236278 : Nat.primeCounting 590236278 = 30841251 :=
  derive 590236278 24294 49331786 18490679 30841251 24576
    eprefix24 (by decide) (getFixed cutBlock140 231) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590236715 : Nat.primeCounting 590236715 = 30841279 :=
  derive 590236715 24294 49331823 18490688 30841279 24576
    eprefix24 (by decide) (getFixed cutBlock140 236) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237133 : Nat.primeCounting 590237133 = 30841297 :=
  derive 590237133 24294 49331856 18490703 30841297 24576
    eprefix24 (by decide) (getFixed cutBlock140 239) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237380 : Nat.primeCounting 590237380 = 30841304 :=
  derive 590237380 24294 49331872 18490712 30841304 24576
    eprefix24 (by decide) (getFixed cutBlock140 242) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237494 : Nat.primeCounting 590237494 = 30841309 :=
  derive 590237494 24294 49331883 18490718 30841309 24576
    eprefix24 (by decide) (getFixed cutBlock140 245) (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237532 : Nat.primeCounting 590237532 = 30841310 :=
  derive 590237532 24294 49331887 18490721 30841310 24576
    eprefix24 (by decide) (getFixed cutBlock140 246) (by decide +kernel) (by decide)

end W854.FixedAnchors

end

section

/-! Bound an earlier strict prime rank from a later anchor and two counts for one sieve. -/

namespace W854.SparseRanks
open Finset

theorem interval_le_sieve {k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) :
    Nat.primeCounting' b + H2SegT.Fc k (a / 2) ≤
      Nat.primeCounting' a + H2SegT.Fc k (b / 2) := by
  let S (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun x => ∀ d < k, 2 ≤ d → ¬d ∣ x)
  have memS {n x : ℕ} : x ∈ S n ↔
      (1 ≤ x ∧ x ≤ n-1) ∧ (∀ d < k, 2 ≤ d → ¬d ∣ x) := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
  have cardS (n : ℕ) (hn : 0 < n) : (S n).card = H2SegT.Fc k (n / 2) := by
    change H2Phi.Φ (n-1) k = _
    have restore : n-1+1 = n := by omega
    rw [H2SegT.phi_Fc hk, restore]
  have ss : S a ⊆ S b := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := memS.mp hx
    exact memS.mpr ⟨⟨h1, by omega⟩, h3⟩
  have pp : Nat.primesBelow a ⊆ Nat.primesBelow b := Nat.primesBelow_mono hab
  have difference : Nat.primesBelow b \ Nat.primesBelow a ⊆ S b \ S a := by
    intro x hx
    obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxb, hp⟩ := Nat.mem_primesBelow.mp hb
    have hax : a ≤ x := by
      by_contra h
      exact ha (Nat.mem_primesBelow.mpr ⟨by omega, hp⟩)
    apply Finset.mem_sdiff.mpr
    constructor
    · refine memS.mpr ⟨⟨hp.one_lt.le, by omega⟩, ?_⟩
      intro d hd hd2 hdiv
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    · intro h
      have upper := (memS.mp h).1.2
      omega
  have bound := Finset.card_le_card difference
  rw [Finset.card_sdiff_of_subset pp, Finset.card_sdiff_of_subset ss,
    Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_card_eq_primeCounting',
    cardS b (by omega), cardS a (by omega)] at bound
  have sieveMono := Finset.card_le_card ss
  rw [cardS a (by omega), cardS b (by omega)] at sieveMono
  have primeMono := Nat.monotone_primeCounting' hab
  omega

theorem lower_from_anchor {k a b lower left right : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (rank : lower ≤ Nat.primeCounting' b)
    (ha : H2SegT.Fc k (a / 2) = left) (hb : H2SegT.Fc k (b / 2) = right) :
    lower - (right - left) ≤ Nat.primeCounting' a := by
  have bound := interval_le_sieve hk hka hab
  rw [ha, hb] at bound
  omega

end W854.SparseRanks

end

section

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

end

section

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

end

section

namespace W854.RoughTrajectory
open H2SegT W854.SparseRanks W854.FixedRough W854.FixedAnchors W854.Forward

private theorem later (q : ℕ) {b r : ℕ} (h : Nat.primeCounting b = r)
    (order : b+1 ≤ q := by decide) : r ≤ Nat.primeCounting' q := by
  change Nat.primeCounting' (b+1) = r at h
  exact h.ge.trans (Nat.monotone_primeCounting' order)

private theorem earlier {b rank hi : ℕ} (absolute : Nat.primeCounting b = rank)
    (right : Fc 839 ((b+1)/2) = hi)
    (q lo : ℕ) (left : Fc 839 (q/2) = lo)
    (cut : 839 ≤ q := by decide) (order : q ≤ b+1 := by decide) :
    rank - (hi-lo) ≤ Nat.primeCounting' q := by
  change Nat.primeCounting' (b+1) = rank at absolute
  have total := interval_le_sieve (k := 839) (a := q) (b := b+1) (by decide) cut order
  omega

private abbrev up2382790 := earlier rank2382790 (getFixed cutBlock0 9)
private abbrev up5506102 := earlier rank5506102 (getFixed cutBlock1 5)
private abbrev up9125526 := earlier rank9125526 (getFixed cutBlock2 1)
private abbrev up12777862 := earlier rank12777862 (getFixed cutBlock3 1)
private abbrev up15347494 := earlier rank15347494 (getFixed cutBlock3 11)
private abbrev up17603563 := earlier rank17603563 (getFixed cutBlock4 1)
private abbrev up19749382 := earlier rank19749382 (getFixed cutBlock4 11)
private abbrev up21539894 := earlier rank21539894 (getFixed cutBlock5 3)
private abbrev up23068374 := earlier rank23068374 (getFixed cutBlock5 10)
private abbrev up24354134 := earlier rank24354134 (getFixed cutBlock5 20)
private abbrev up25428262 := earlier rank25428262 (getFixed cutBlock6 1)
private abbrev up26311254 := earlier rank26311254 (getFixed cutBlock6 8)
private abbrev up27038902 := earlier rank27038902 (getFixed cutBlock6 14)
private abbrev up27635718 := earlier rank27635718 (getFixed cutBlock6 21)
private abbrev up28122950 := earlier rank28122950 (getFixed cutBlock6 27)
private abbrev up28518054 := earlier rank28518054 (getFixed cutBlock6 34)
private abbrev up28839782 := earlier rank28839782 (getFixed cutBlock6 40)
private abbrev up29097430 := earlier rank29097430 (getFixed cutBlock6 46)
private abbrev up29302518 := earlier rank29302518 (getFixed cutBlock6 52)
private abbrev up29469942 := earlier rank29469942 (getFixed cutBlock7 5)
private abbrev up29602278 := earlier rank29602278 (getFixed cutBlock7 11)
private abbrev up29709510 := earlier rank29709510 (getFixed cutBlock7 17)
private abbrev up29796694 := earlier rank29796694 (getFixed cutBlock7 24)
private abbrev up29864342 := earlier rank29864342 (getFixed cutBlock7 30)
private abbrev up29921382 := earlier rank29921382 (getFixed cutBlock7 36)
private abbrev up29968582 := earlier rank29968582 (getFixed cutBlock7 42)
private abbrev up30007334 := earlier rank30007334 (getFixed cutBlock7 48)
private abbrev up30040086 := earlier rank30040086 (getFixed cutBlock7 54)
private abbrev up30066502 := earlier rank30066502 (getFixed cutBlock7 60)
private abbrev up30088118 := earlier rank30088118 (getFixed cutBlock7 66)
private abbrev up30106694 := earlier rank30106694 (getFixed cutBlock7 73)
private abbrev up30120358 := earlier rank30120358 (getFixed cutBlock7 79)
private abbrev up30131414 := earlier rank30131414 (getFixed cutBlock7 86)
private abbrev up30141078 := earlier rank30141078 (getFixed cutBlock7 93)
private abbrev up30149270 := earlier rank30149270 (getFixed cutBlock7 99)
private abbrev up30156278 := earlier rank30156278 (getFixed cutBlock7 106)
private abbrev up30161686 := earlier rank30161686 (getFixed cutBlock7 113)
private abbrev up30165350 := earlier rank30165350 (getFixed cutBlock7 119)
private abbrev up30167766 := earlier rank30167766 (getFixed cutBlock7 125)
private abbrev up30169542 := earlier rank30169542 (getFixed cutBlock7 132)
private abbrev up30171078 := earlier rank30171078 (getFixed cutBlock7 138)
private abbrev up30172790 := earlier rank30172790 (getFixed cutBlock7 150)
private abbrev up30173782 := earlier rank30173782 (getFixed cutBlock7 155)
private abbrev up30174694 := earlier rank30174694 (getFixed cutBlock7 161)
private abbrev up30175430 := earlier rank30175430 (getFixed cutBlock7 167)
private abbrev up30175878 := earlier rank30175878 (getFixed cutBlock7 174)
private abbrev up30176150 := earlier rank30176150 (getFixed cutBlock7 178)
private abbrev up30176598 := earlier rank30176598 (getFixed cutBlock7 184)
private abbrev up30176982 := earlier rank30176982 (getFixed cutBlock7 188)
private abbrev up30177382 := earlier rank30177382 (getFixed cutBlock7 195)
private abbrev up30177638 := earlier rank30177638 (getFixed cutBlock7 200)
private abbrev up30178070 := earlier rank30178070 (getFixed cutBlock7 206)
private abbrev up30178374 := earlier rank30178374 (getFixed cutBlock7 212)
private abbrev up30178438 := earlier rank30178438 (getFixed cutBlock7 215)
private abbrev up30178822 := earlier rank30178822 (getFixed cutBlock7 223)
private abbrev up30179158 := earlier rank30179158 (getFixed cutBlock7 230)
private abbrev up30179254 := earlier rank30179254 (getFixed cutBlock7 233)
private abbrev up30179286 := earlier rank30179286 (getFixed cutBlock7 235)
private abbrev up39826983 := earlier rank39826983 (getFixed cutBlock9 3)
private abbrev up48501284 := earlier rank48501284 (getFixed cutBlock11 4)
private abbrev up56228668 := earlier rank56228668 (getFixed cutBlock13 2)
private abbrev up62939180 := earlier rank62939180 (getFixed cutBlock15 0)
private abbrev up68646335 := earlier rank68646335 (getFixed cutBlock16 3)
private abbrev up73436646 := earlier rank73436646 (getFixed cutBlock17 5)
private abbrev up77408101 := earlier rank77408101 (getFixed cutBlock18 5)
private abbrev up80662054 := earlier rank80662054 (getFixed cutBlock19 1)
private abbrev up83315448 := earlier rank83315448 (getFixed cutBlock19 15)
private abbrev up85466713 := earlier rank85466713 (getFixed cutBlock20 10)
private abbrev up87199948 := earlier rank87199948 (getFixed cutBlock20 22)
private abbrev up88591160 := earlier rank88591160 (getFixed cutBlock21 2)
private abbrev up89708842 := earlier rank89708842 (getFixed cutBlock21 13)
private abbrev up90598078 := earlier rank90598078 (getFixed cutBlock21 24)
private abbrev up91310395 := earlier rank91310395 (getFixed cutBlock21 35)
private abbrev up91882496 := earlier rank91882496 (getFixed cutBlock21 46)
private abbrev up92335716 := earlier rank92335716 (getFixed cutBlock22 1)
private abbrev up92695470 := earlier rank92695470 (getFixed cutBlock22 11)
private abbrev up92983331 := earlier rank92983331 (getFixed cutBlock22 21)
private abbrev up93208156 := earlier rank93208156 (getFixed cutBlock22 30)
private abbrev up93387132 := earlier rank93387132 (getFixed cutBlock22 41)
private abbrev up93530272 := earlier rank93530272 (getFixed cutBlock22 51)
private abbrev up93643203 := earlier rank93643203 (getFixed cutBlock22 61)
private abbrev up93731518 := earlier rank93731518 (getFixed cutBlock22 72)
private abbrev up93800555 := earlier rank93800555 (getFixed cutBlock22 84)
private abbrev up93854904 := earlier rank93854904 (getFixed cutBlock22 95)
private abbrev up93898441 := earlier rank93898441 (getFixed cutBlock22 104)
private abbrev up93934753 := earlier rank93934753 (getFixed cutBlock22 114)
private abbrev up93963585 := earlier rank93963585 (getFixed cutBlock22 124)
private abbrev up93986331 := earlier rank93986331 (getFixed cutBlock22 132)
private abbrev up94003688 := earlier rank94003688 (getFixed cutBlock22 142)
private abbrev up94013480 := earlier rank94013480 (getFixed cutBlock22 146)
private abbrev up94025210 := earlier rank94025210 (getFixed cutBlock22 153)
private abbrev up94032979 := earlier rank94032979 (getFixed cutBlock22 157)
private abbrev up94040034 := earlier rank94040034 (getFixed cutBlock22 161)
private abbrev up94048619 := earlier rank94048619 (getFixed cutBlock22 170)
private abbrev up94055198 := earlier rank94055198 (getFixed cutBlock22 178)
private abbrev up94060774 := earlier rank94060774 (getFixed cutBlock22 189)
private abbrev up94066163 := earlier rank94066163 (getFixed cutBlock22 201)
private abbrev up94070379 := earlier rank94070379 (getFixed cutBlock22 208)
private abbrev up94073966 := earlier rank94073966 (getFixed cutBlock22 215)
private abbrev up94076788 := earlier rank94076788 (getFixed cutBlock22 224)
private abbrev up94078335 := earlier rank94078335 (getFixed cutBlock22 228)
private abbrev up94079865 := earlier rank94079865 (getFixed cutBlock22 232)
private abbrev up94081616 := earlier rank94081616 (getFixed cutBlock22 238)
private abbrev up94082738 := earlier rank94082738 (getFixed cutBlock22 242)
private abbrev up94083554 := earlier rank94083554 (getFixed cutBlock22 246)
private abbrev up94084200 := earlier rank94084200 (getFixed cutBlock22 253)
private abbrev up94084659 := earlier rank94084659 (getFixed cutBlock22 263)
private abbrev up94084778 := earlier rank94084778 (getFixed cutBlock22 265)
private abbrev up94084846 := earlier rank94084846 (getFixed cutBlock22 268)
private abbrev up94085050 := earlier rank94085050 (getFixed cutBlock22 275)
private abbrev up94085169 := earlier rank94085169 (getFixed cutBlock22 278)
private abbrev up94085407 := earlier rank94085407 (getFixed cutBlock22 285)
private abbrev up102819660 := earlier rank102819660 (getFixed cutBlock24 3)
private abbrev up115796436 := earlier rank115796436 (getFixed cutBlock27 2)
private abbrev up132752131 := earlier rank132752131 (getFixed cutBlock31 3)
private abbrev up147234121 := earlier rank147234121 (getFixed cutBlock35 0)
private abbrev up159591588 := earlier rank159591588 (getFixed cutBlock38 0)
private abbrev up168357858 := earlier rank168357858 (getFixed cutBlock40 0)
private abbrev up176289900 := earlier rank176289900 (getFixed cutBlock42 0)
private abbrev up183436296 := earlier rank183436296 (getFixed cutBlock43 4)
private abbrev up189831444 := earlier rank189831444 (getFixed cutBlock45 1)
private abbrev up195537822 := earlier rank195537822 (getFixed cutBlock46 4)
private abbrev up200609448 := earlier rank200609448 (getFixed cutBlock47 5)
private abbrev up206304608 := earlier rank206304608 (getFixed cutBlock49 0)
private abbrev up210898140 := earlier rank210898140 (getFixed cutBlock50 2)
private abbrev up214199592 := earlier rank214199592 (getFixed cutBlock51 0)
private abbrev up217106646 := earlier rank217106646 (getFixed cutBlock51 6)
private abbrev up219661494 := earlier rank219661494 (getFixed cutBlock52 3)
private abbrev up221901216 := earlier rank221901216 (getFixed cutBlock52 9)
private abbrev up223867464 := earlier rank223867464 (getFixed cutBlock53 3)
private abbrev up225598632 := earlier rank225598632 (getFixed cutBlock53 8)
private abbrev up227111748 := earlier rank227111748 (getFixed cutBlock54 1)
private abbrev up228436170 := earlier rank228436170 (getFixed cutBlock54 5)
private abbrev up229593894 := earlier rank229593894 (getFixed cutBlock54 9)
private abbrev up230605566 := earlier rank230605566 (getFixed cutBlock54 13)
private abbrev up231492192 := earlier rank231492192 (getFixed cutBlock55 2)
private abbrev up232269774 := earlier rank232269774 (getFixed cutBlock55 6)
private abbrev up232945422 := earlier rank232945422 (getFixed cutBlock55 10)
private abbrev up233534814 := earlier rank233534814 (getFixed cutBlock55 13)
private abbrev up234044178 := earlier rank234044178 (getFixed cutBlock55 17)
private abbrev up234485016 := earlier rank234485016 (getFixed cutBlock55 20)
private abbrev up234868542 := earlier rank234868542 (getFixed cutBlock55 23)
private abbrev up235208724 := earlier rank235208724 (getFixed cutBlock56 3)
private abbrev up235583874 := earlier rank235583874 (getFixed cutBlock56 9)
private abbrev up235882968 := earlier rank235882968 (getFixed cutBlock56 14)
private abbrev up236092452 := earlier rank236092452 (getFixed cutBlock56 18)
private abbrev up236277024 := earlier rank236277024 (getFixed cutBlock56 21)
private abbrev up236438826 := earlier rank236438826 (getFixed cutBlock56 24)
private abbrev up236577894 := earlier rank236577894 (getFixed cutBlock56 27)
private abbrev up236700528 := earlier rank236700528 (getFixed cutBlock56 30)
private abbrev up236806008 := earlier rank236806008 (getFixed cutBlock56 33)
private abbrev up236899230 := earlier rank236899230 (getFixed cutBlock56 36)
private abbrev up236981130 := earlier rank236981130 (getFixed cutBlock56 40)
private abbrev up237054444 := earlier rank237054444 (getFixed cutBlock56 43)
private abbrev up237118452 := earlier rank237118452 (getFixed cutBlock56 46)
private abbrev up237173946 := earlier rank237173946 (getFixed cutBlock56 49)
private abbrev up237222978 := earlier rank237222978 (getFixed cutBlock56 52)
private abbrev up237266592 := earlier rank237266592 (getFixed cutBlock56 55)
private abbrev up237304068 := earlier rank237304068 (getFixed cutBlock56 58)
private abbrev up237336414 := earlier rank237336414 (getFixed cutBlock56 61)
private abbrev up237364746 := earlier rank237364746 (getFixed cutBlock56 64)
private abbrev up237389442 := earlier rank237389442 (getFixed cutBlock56 67)
private abbrev up237410736 := earlier rank237410736 (getFixed cutBlock56 70)
private abbrev up237430050 := earlier rank237430050 (getFixed cutBlock56 74)
private abbrev up237446772 := earlier rank237446772 (getFixed cutBlock56 77)
private abbrev up237460668 := earlier rank237460668 (getFixed cutBlock56 80)
private abbrev up237472602 := earlier rank237472602 (getFixed cutBlock56 83)
private abbrev up237483006 := earlier rank237483006 (getFixed cutBlock56 86)
private abbrev up237491628 := earlier rank237491628 (getFixed cutBlock56 89)
private abbrev up237499782 := earlier rank237499782 (getFixed cutBlock56 93)
private abbrev up237506496 := earlier rank237506496 (getFixed cutBlock56 96)
private abbrev up237512508 := earlier rank237512508 (getFixed cutBlock56 99)
private abbrev up237517926 := earlier rank237517926 (getFixed cutBlock56 102)
private abbrev up237523164 := earlier rank237523164 (getFixed cutBlock56 105)
private abbrev up237527718 := earlier rank237527718 (getFixed cutBlock56 108)
private abbrev up237531570 := earlier rank237531570 (getFixed cutBlock56 111)
private abbrev up237535224 := earlier rank237535224 (getFixed cutBlock56 114)
private abbrev up237538626 := earlier rank237538626 (getFixed cutBlock56 117)
private abbrev up237541812 := earlier rank237541812 (getFixed cutBlock56 120)
private abbrev up237544944 := earlier rank237544944 (getFixed cutBlock56 123)
private abbrev up237547608 := earlier rank237547608 (getFixed cutBlock56 126)
private abbrev up237551172 := earlier rank237551172 (getFixed cutBlock56 133)
private abbrev up237553278 := earlier rank237553278 (getFixed cutBlock56 137)
private abbrev up237555294 := earlier rank237555294 (getFixed cutBlock56 141)
private abbrev up237556878 := earlier rank237556878 (getFixed cutBlock56 145)
private abbrev up237557814 := earlier rank237557814 (getFixed cutBlock56 148)
private abbrev up237558750 := earlier rank237558750 (getFixed cutBlock56 153)
private abbrev up237559290 := earlier rank237559290 (getFixed cutBlock56 156)
private abbrev up237559758 := earlier rank237559758 (getFixed cutBlock56 160)
private abbrev up237559938 := earlier rank237559938 (getFixed cutBlock56 162)
private abbrev up237560118 := earlier rank237560118 (getFixed cutBlock56 166)
private abbrev up237560262 := earlier rank237560262 (getFixed cutBlock56 171)
private abbrev up237560442 := earlier rank237560442 (getFixed cutBlock56 175)
private abbrev up237560568 := earlier rank237560568 (getFixed cutBlock56 179)
private abbrev up237560658 := earlier rank237560658 (getFixed cutBlock56 183)
private abbrev up237560856 := earlier rank237560856 (getFixed cutBlock56 188)
private abbrev up237561018 := earlier rank237561018 (getFixed cutBlock56 193)
private abbrev up237561234 := earlier rank237561234 (getFixed cutBlock56 197)
private abbrev up237561774 := earlier rank237561774 (getFixed cutBlock56 202)
private abbrev up237562098 := earlier rank237562098 (getFixed cutBlock56 206)
private abbrev up237562368 := earlier rank237562368 (getFixed cutBlock56 209)
private abbrev up237562746 := earlier rank237562746 (getFixed cutBlock56 212)
private abbrev up237563232 := earlier rank237563232 (getFixed cutBlock56 216)
private abbrev up237564150 := earlier rank237564150 (getFixed cutBlock56 223)
private abbrev up237564726 := earlier rank237564726 (getFixed cutBlock56 227)
private abbrev up237565374 := earlier rank237565374 (getFixed cutBlock56 231)
private abbrev up237566040 := earlier rank237566040 (getFixed cutBlock56 234)
private abbrev up237567030 := earlier rank237567030 (getFixed cutBlock56 238)
private abbrev up237567930 := earlier rank237567930 (getFixed cutBlock56 243)
private abbrev up237568506 := earlier rank237568506 (getFixed cutBlock56 247)
private abbrev up237569010 := earlier rank237569010 (getFixed cutBlock56 251)
private abbrev up237569460 := earlier rank237569460 (getFixed cutBlock56 254)
private abbrev up237570072 := earlier rank237570072 (getFixed cutBlock56 257)
private abbrev up237570684 := earlier rank237570684 (getFixed cutBlock56 262)
private abbrev up237571224 := earlier rank237571224 (getFixed cutBlock56 265)
private abbrev up237571548 := earlier rank237571548 (getFixed cutBlock56 270)
private abbrev up264129227 := earlier rank264129227 (getFixed cutBlock62 4)
private abbrev up291614703 := earlier rank291614703 (getFixed cutBlock69 2)
private abbrev up317792219 := earlier rank317792219 (getFixed cutBlock75 4)
private abbrev up342505158 := earlier rank342505158 (getFixed cutBlock81 3)
private abbrev up365648279 := earlier rank365648279 (getFixed cutBlock87 0)
private abbrev up387169636 := earlier rank387169636 (getFixed cutBlock92 2)
private abbrev up407074454 := earlier rank407074454 (getFixed cutBlock97 0)
private abbrev up425382132 := earlier rank425382132 (getFixed cutBlock101 2)
private abbrev up442136883 := earlier rank442136883 (getFixed cutBlock105 1)
private abbrev up457419172 := earlier rank457419172 (getFixed cutBlock109 0)
private abbrev up471306557 := earlier rank471306557 (getFixed cutBlock112 1)
private abbrev up483887331 := earlier rank483887331 (getFixed cutBlock115 2)
private abbrev up495253264 := earlier rank495253264 (getFixed cutBlock118 0)
private abbrev up505498615 := earlier rank505498615 (getFixed cutBlock120 3)
private abbrev up514690397 := earlier rank514690397 (getFixed cutBlock122 3)
private abbrev up522929443 := earlier rank522929443 (getFixed cutBlock124 4)
private abbrev up530314458 := earlier rank530314458 (getFixed cutBlock126 2)
private abbrev up536927180 := earlier rank536927180 (getFixed cutBlock128 0)
private abbrev up542842602 := earlier rank542842602 (getFixed cutBlock129 2)
private abbrev up548112499 := earlier rank548112499 (getFixed cutBlock130 5)
private abbrev up552817830 := earlier rank552817830 (getFixed cutBlock131 6)
private abbrev up557019148 := earlier rank557019148 (getFixed cutBlock132 6)
private abbrev up560758652 := earlier rank560758652 (getFixed cutBlock133 5)
private abbrev up564085533 := earlier rank564085533 (getFixed cutBlock134 4)
private abbrev up567041515 := earlier rank567041515 (getFixed cutBlock135 1)
private abbrev up569667809 := earlier rank569667809 (getFixed cutBlock135 8)
private abbrev up571997893 := earlier rank571997893 (getFixed cutBlock136 4)
private abbrev up574065720 := earlier rank574065720 (getFixed cutBlock136 10)
private abbrev up575904464 := earlier rank575904464 (getFixed cutBlock137 4)
private abbrev up577535082 := earlier rank577535082 (getFixed cutBlock137 9)
private abbrev up578980811 := earlier rank578980811 (getFixed cutBlock138 0)
private abbrev up580263311 := earlier rank580263311 (getFixed cutBlock138 5)
private abbrev up581401905 := earlier rank581401905 (getFixed cutBlock138 10)
private abbrev up582408069 := earlier rank582408069 (getFixed cutBlock138 15)
private abbrev up583303311 := earlier rank583303311 (getFixed cutBlock139 1)
private abbrev up584101197 := earlier rank584101197 (getFixed cutBlock139 6)
private abbrev up584805090 := earlier rank584805090 (getFixed cutBlock139 10)
private abbrev up585427910 := earlier rank585427910 (getFixed cutBlock139 15)
private abbrev up585978663 := earlier rank585978663 (getFixed cutBlock139 19)
private abbrev up586463030 := earlier rank586463030 (getFixed cutBlock139 24)
private abbrev up586892639 := earlier rank586892639 (getFixed cutBlock139 28)
private abbrev up587273741 := earlier rank587273741 (getFixed cutBlock140 1)
private abbrev up587609490 := earlier rank587609490 (getFixed cutBlock140 5)
private abbrev up587907942 := earlier rank587907942 (getFixed cutBlock140 9)
private abbrev up588169952 := earlier rank588169952 (getFixed cutBlock140 13)
private abbrev up588400137 := earlier rank588400137 (getFixed cutBlock140 18)
private abbrev up588604254 := earlier rank588604254 (getFixed cutBlock140 22)
private abbrev up588780859 := earlier rank588780859 (getFixed cutBlock140 26)
private abbrev up588936716 := earlier rank588936716 (getFixed cutBlock140 30)
private abbrev up589077886 := earlier rank589077886 (getFixed cutBlock140 34)
private abbrev up589203989 := earlier rank589203989 (getFixed cutBlock140 38)
private abbrev up589318350 := earlier rank589318350 (getFixed cutBlock140 43)
private abbrev up589419259 := earlier rank589419259 (getFixed cutBlock140 47)
private abbrev up589509300 := earlier rank589509300 (getFixed cutBlock140 51)
private abbrev up589588359 := earlier rank589588359 (getFixed cutBlock140 55)
private abbrev up589658792 := earlier rank589658792 (getFixed cutBlock140 59)
private abbrev up589720789 := earlier rank589720789 (getFixed cutBlock140 63)
private abbrev up589775908 := earlier rank589775908 (getFixed cutBlock140 67)
private abbrev up589825118 := earlier rank589825118 (getFixed cutBlock140 71)
private abbrev up589870015 := earlier rank589870015 (getFixed cutBlock140 75)
private abbrev up589910884 := earlier rank589910884 (getFixed cutBlock140 79)
private abbrev up589947212 := earlier rank589947212 (getFixed cutBlock140 83)
private abbrev up589979493 := earlier rank589979493 (getFixed cutBlock140 86)
private abbrev up590008677 := earlier rank590008677 (getFixed cutBlock140 89)
private abbrev up590035505 := earlier rank590035505 (getFixed cutBlock140 93)
private abbrev up590058362 := earlier rank590058362 (getFixed cutBlock140 97)
private abbrev up590078654 := earlier rank590078654 (getFixed cutBlock140 101)
private abbrev up590097008 := earlier rank590097008 (getFixed cutBlock140 105)
private abbrev up590112930 := earlier rank590112930 (getFixed cutBlock140 109)
private abbrev up590126705 := earlier rank590126705 (getFixed cutBlock140 113)
private abbrev up590138751 := earlier rank590138751 (getFixed cutBlock140 117)
private abbrev up590149543 := earlier rank590149543 (getFixed cutBlock140 121)
private abbrev up590158682 := earlier rank590158682 (getFixed cutBlock140 125)
private abbrev up590167099 := earlier rank590167099 (getFixed cutBlock140 129)
private abbrev up590174851 := earlier rank590174851 (getFixed cutBlock140 133)
private abbrev up590181767 := earlier rank590181767 (getFixed cutBlock140 137)
private abbrev up590187581 := earlier rank590187581 (getFixed cutBlock140 141)
private abbrev up590192939 := earlier rank590192939 (getFixed cutBlock140 144)
private abbrev up590197651 := earlier rank590197651 (getFixed cutBlock140 148)
private abbrev up590201337 := earlier rank590201337 (getFixed cutBlock140 151)
private abbrev up590204871 := earlier rank590204871 (getFixed cutBlock140 155)
private abbrev up590208348 := earlier rank590208348 (getFixed cutBlock140 158)
private abbrev up590211749 := earlier rank590211749 (getFixed cutBlock140 161)
private abbrev up590214846 := earlier rank590214846 (getFixed cutBlock140 165)
private abbrev up590217753 := earlier rank590217753 (getFixed cutBlock140 169)
private abbrev up590220584 := earlier rank590220584 (getFixed cutBlock140 173)
private abbrev up590223035 := earlier rank590223035 (getFixed cutBlock140 176)
private abbrev up590225163 := earlier rank590225163 (getFixed cutBlock140 180)
private abbrev up590226816 := earlier rank590226816 (getFixed cutBlock140 184)
private abbrev up590228412 := earlier rank590228412 (getFixed cutBlock140 187)
private abbrev up590229780 := earlier rank590229780 (getFixed cutBlock140 191)
private abbrev up590230768 := earlier rank590230768 (getFixed cutBlock140 195)
private abbrev up590232003 := earlier rank590232003 (getFixed cutBlock140 202)
private abbrev up590232801 := earlier rank590232801 (getFixed cutBlock140 206)
private abbrev up590233352 := earlier rank590233352 (getFixed cutBlock140 209)
private abbrev up590233960 := earlier rank590233960 (getFixed cutBlock140 212)
private abbrev up590234549 := earlier rank590234549 (getFixed cutBlock140 215)
private abbrev up590235157 := earlier rank590235157 (getFixed cutBlock140 219)
private abbrev up590235860 := earlier rank590235860 (getFixed cutBlock140 226)
private abbrev up590236278 := earlier rank590236278 (getFixed cutBlock140 231)
private abbrev up590236715 := earlier rank590236715 (getFixed cutBlock140 236)
private abbrev up590237133 := earlier rank590237133 (getFixed cutBlock140 239)
private abbrev up590237380 := earlier rank590237380 (getFixed cutBlock140 242)
private abbrev up590237494 := earlier rank590237494 (getFixed cutBlock140 245)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private def values16 : List ℕ := [13268,29749,49517,73396,102833,139592,175122,186189,200396,218582,241917,271964,310770,361087,381197,386040,392360,400612,411367,425434,443833,467871,499293,540461,594532,610242,610885,611727,612832,614290,616214,618749,622077,626413,632139,639662,649585,662681,679936,702685,732654,772221,824461,837054,853733,875831,905010,943651,991722,1007434,1028206,1055758,1092302,1127603,1137705,1151056,1168816,1192399,1223715,1255641,1265301,1278125,1295194,1317862,1347961,1361940,1369935,1380473,1394481,1413148,1437995,1452298,1458860,1467610,1479194,1494623,1515182,1528014,1533292,1540306,1549611,1562016,1578504,1590941,1595211,1600915,1608536,1618692,1632222,1642700,1646274,1651041,1657365,1665769,1676977,1685322,1688187,1692003,1697072,1703811,1712815,1720209,1722483,1725483,1729470,1734818,1741985,1748597,1750449,1752945,1756301,1760747,1766659,1771675,1773130,1775066,1777681,1781139,1785755,1790341,1791537,1793113,1795232,1798017,1801755,1805324,1806264,1807531,1809207,1811431,1814403,1817241,1818018,1819050,1820412,1822215,1824601,1826940,1827534,1828323,1829391,1830816,1832712,1834657,1835129,1835763,1836628,1837789,1839342,1840908,1841318,1841862,1842570,1843501,1844734,1845930,1846237,1846650,1847206,1847936,1848948,1849896,1850153,1850507,1850981,1851617,1852455,1853235,1853464,1853779,1854201,1854754,1855478,1856013,1856173,1856395,1856711,1857127,1857692,1858294,1858450,1858665,1858938,1859307,1859788,1860212,1860354,1860530,1860767,1861078,1861498,1861751,1861874,1862036,1862250,1862549,1862943,1863046,1863116,1863217,1863345,1863513,1863742,1864031,1864097,1864171,1864262,1864375,1864530,1864735,1864892,1864932,1864985,1865050,1865147,1865278,1865464,1865541,1865574,1865624,1865689,1865780,1865897,1866063,1866100,1866138,1866192,1866262,1866354,1866485,1866610,1866641,1866679,1866724,1866783,1866861,1866967,1866999,1867026,1867056,1867093,1867138,1867197,1867278,1867307,1867326,1867348,1867376,1867416,1867466,1867506,1867514,1867527,1867545,1867569,1867602,1867646,1867655,1867666,1867679,1867691,1867708,1867740,1867744,1867749,1867758,1867768,1867783,1867808,1867835,1867837,1867840,1867843,1867846,1867849,1867854,1867861,1867871,1867883,1867902,1867926,1867945,1867950,1867958,1867967,1867981,1867995,1867999,1868005,1868012,1868022,1868035,1868053,1868056,1868062,1868067,1868075,1868085,1868092,1868094,1868096,1868098,1868102,1868107,1868116,1868120,1868124,1868132,1868137,1868139,1868141,1868145,1868153,1868165,1868170,1868176,1868183,1868184,1868185,1868188,1868192,1868194,1868198,1868202,1868206,1868207,1868209,1868213,1868220,1868228,1868230,1868234,1868238,1868242,1868249,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868267,1868269,1868271,1868272,1868274,1868277,1868280,1868284,1868291,1868298,1868299,1868301,1868304,1868307,1868309,1868311,1868313,1868316,1868318,1868320,1868321,1868322]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨up2382790 286167 24787 (getFixed cutBlock0 0),
   up2382790 498439 41268 (getFixed cutBlock0 1),
   up2382790 762135 61036 (getFixed cutBlock0 2),
   up2382790 1078423 84915 (getFixed cutBlock0 4),
   up2382790 1460487 114352 (getFixed cutBlock0 5),
   up2382790 1931479 151111 (getFixed cutBlock0 7),
   later 2519623 rank2382790,
   up5506102 3088103 242705 (getFixed cutBlock0 10),
   up5506102 3265175 256912 (getFixed cutBlock0 12),
   up5506102 3492487 275098 (getFixed cutBlock0 13),
   up5506102 3783463 298433 (getFixed cutBlock0 15),
   up5506102 4156823 328480 (getFixed cutBlock0 16),
   up5506102 4637575 367286 (getFixed cutBlock1 1),
   up5506102 5258471 417603 (getFixed cutBlock1 3),
   later 6063543 rank5506102,
   up9125526 6385303 509152 (getFixed cutBlock1 7),
   up9125526 6462791 515472 (getFixed cutBlock1 8),
   up9125526 6563911 523724 (getFixed cutBlock1 9),
   up9125526 6695943 534479 (getFixed cutBlock1 10),
   up9125526 6868023 548546 (getFixed cutBlock1 11),
   up9125526 7093095 566945 (getFixed cutBlock1 12),
   up9125526 7387479 590983 (getFixed cutBlock1 14),
   up9125526 7772087 622405 (getFixed cutBlock1 15),
   up9125526 8274839 663573 (getFixed cutBlock1 17),
   up9125526 8933527 717644 (getFixed cutBlock2 0),
   later 9798663 rank9125526,
   up12777862 10050023 809278 (getFixed cutBlock2 3),
   up12777862 10060311 810120 (getFixed cutBlock2 4),
   up12777862 10073783 811225 (getFixed cutBlock2 5),
   up12777862 10091463 812683 (getFixed cutBlock2 6),
   up12777862 10114791 814607 (getFixed cutBlock2 7),
   up12777862 10145575 817142 (getFixed cutBlock2 8),
   up12777862 10186135 820470 (getFixed cutBlock2 9),
   up12777862 10239383 824806 (getFixed cutBlock2 10),
   up12777862 10308759 830532 (getFixed cutBlock2 11),
   up12777862 10400375 838055 (getFixed cutBlock2 13),
   up12777862 10520743 847978 (getFixed cutBlock2 15),
   up12777862 10679511 861074 (getFixed cutBlock2 16),
   up12777862 10889047 878329 (getFixed cutBlock2 17),
   up12777862 11165127 901078 (getFixed cutBlock2 18),
   up12777862 11529111 931047 (getFixed cutBlock2 19),
   up12777862 12008615 970614 (getFixed cutBlock2 21),
   up12777862 12641687 1022854 (getFixed cutBlock3 0),
   up15347494 13477527 1091819 (getFixed cutBlock3 2),
   up15347494 13679015 1108498 (getFixed cutBlock3 4),
   up15347494 13945879 1130596 (getFixed cutBlock3 6),
   up15347494 14299447 1159775 (getFixed cutBlock3 7),
   up15347494 14766311 1198416 (getFixed cutBlock3 9),
   later 15384567 rank15347494,
   up17603563 16153703 1313248 (getFixed cutBlock3 13),
   up17603563 16405095 1334020 (getFixed cutBlock3 14),
   up17603563 16737447 1361572 (getFixed cutBlock3 15),
   up17603563 17178279 1398116 (getFixed cutBlock4 0),
   later 17762983 rank17603563,
   up19749382 18327799 1493480 (getFixed cutBlock4 3),
   up19749382 18489431 1506831 (getFixed cutBlock4 5),
   up19749382 18703047 1524591 (getFixed cutBlock4 7),
   up19749382 18987207 1548174 (getFixed cutBlock4 9),
   up19749382 19364535 1579490 (getFixed cutBlock4 10),
   later 19865591 rank19749382,
   up21539894 20376407 1663532 (getFixed cutBlock4 13),
   up21539894 20530967 1676356 (getFixed cutBlock4 14),
   up21539894 20736151 1693425 (getFixed cutBlock4 15),
   up21539894 21009255 1716093 (getFixed cutBlock5 0),
   up21539894 21371943 1746192 (getFixed cutBlock5 2),
   later 21853527 rank21539894,
   up23068374 22077191 1804901 (getFixed cutBlock5 5),
   up23068374 22205111 1815439 (getFixed cutBlock5 6),
   up23068374 22373719 1829447 (getFixed cutBlock5 7),
   up23068374 22597847 1848114 (getFixed cutBlock5 8),
   up23068374 22896519 1872961 (getFixed cutBlock5 9),
   later 23294071 rank23068374,
   up24354134 23522919 1925072 (getFixed cutBlock5 12),
   up24354134 23627911 1933822 (getFixed cutBlock5 13),
   up24354134 23767911 1945406 (getFixed cutBlock5 14),
   up24354134 23953255 1960835 (getFixed cutBlock5 16),
   up24354134 24200119 1981394 (getFixed cutBlock5 19),
   later 24529063 rank24354134,
   up25428262 24734375 2025905 (getFixed cutBlock5 21),
   up25428262 24818823 2032919 (getFixed cutBlock5 22),
   up25428262 24931047 2042224 (getFixed cutBlock5 23),
   up25428262 25079927 2054629 (getFixed cutBlock5 24),
   up25428262 25278407 2071117 (getFixed cutBlock6 0),
   later 25542215 rank25428262,
   up26311254 25741207 2109584 (getFixed cutBlock6 2),
   up26311254 25809527 2115288 (getFixed cutBlock6 3),
   up26311254 25900791 2122909 (getFixed cutBlock6 4),
   up26311254 26022727 2133065 (getFixed cutBlock6 5),
   up26311254 26185223 2146595 (getFixed cutBlock6 6),
   later 26401703 rank26311254,
   up27038902 26569351 2178623 (getFixed cutBlock6 9),
   up27038902 26626535 2183390 (getFixed cutBlock6 10),
   up27038902 26702807 2189714 (getFixed cutBlock6 11),
   up27038902 26803991 2198118 (getFixed cutBlock6 12),
   up27038902 26938455 2209326 (getFixed cutBlock6 13),
   later 27117783 rank27038902,
   up27635718 27251303 2235367 (getFixed cutBlock6 15),
   up27635718 27297143 2239183 (getFixed cutBlock6 17),
   up27635718 27358199 2244252 (getFixed cutBlock6 18),
   up27635718 27439303 2250991 (getFixed cutBlock6 19),
   up27635718 27547127 2259995 (getFixed cutBlock6 20),
   later 27691191 rank27635718,
   up28122950 27809495 2281872 (getFixed cutBlock6 22),
   up28122950 27845879 2284872 (getFixed cutBlock6 23),
   up28122950 27893879 2288859 (getFixed cutBlock6 24),
   up28122950 27957671 2294207 (getFixed cutBlock6 25),
   up28122950 28043239 2301374 (getFixed cutBlock6 26),
   later 28157911 rank28122950,
   up28518054 28263703 2319695 (getFixed cutBlock6 28),
   up28518054 28293335 2322191 (getFixed cutBlock6 29),
   up28518054 28333271 2325547 (getFixed cutBlock6 31),
   up28518054 28386967 2329993 (getFixed cutBlock6 32),
   up28518054 28458103 2335905 (getFixed cutBlock6 33),
   later 28552695 rank28518054,
   up28839782 28632951 2350502 (getFixed cutBlock6 35),
   up28839782 28656231 2352438 (getFixed cutBlock6 36),
   up28839782 28687207 2355053 (getFixed cutBlock6 37),
   up28839782 28729047 2358511 (getFixed cutBlock6 38),
   up28839782 28784375 2363127 (getFixed cutBlock6 39),
   later 28858231 rank28839782,
   up29097430 28931607 2375378 (getFixed cutBlock6 41),
   up29097430 28950743 2376954 (getFixed cutBlock6 42),
   up29097430 28975959 2379073 (getFixed cutBlock6 43),
   up29097430 29009863 2381858 (getFixed cutBlock6 44),
   up29097430 29054423 2385596 (getFixed cutBlock6 45),
   later 29114231 rank29097430,
   up29302518 29171335 2395306 (getFixed cutBlock6 47),
   up29302518 29186375 2396573 (getFixed cutBlock6 48),
   up29302518 29206647 2398249 (getFixed cutBlock6 49),
   up29302518 29233463 2400473 (getFixed cutBlock6 50),
   up29302518 29269047 2403445 (getFixed cutBlock6 51),
   later 29316599 rank29302518,
   up29469942 29362007 2411281 (getFixed cutBlock7 0),
   up29469942 29374439 2412313 (getFixed cutBlock7 1),
   up29469942 29390951 2413675 (getFixed cutBlock7 2),
   up29469942 29412743 2415478 (getFixed cutBlock7 3),
   up29469942 29441591 2417864 (getFixed cutBlock7 4),
   later 29479767 rank29469942,
   up29602278 29517191 2424143 (getFixed cutBlock7 6),
   up29602278 29526695 2424932 (getFixed cutBlock7 7),
   up29602278 29539319 2426000 (getFixed cutBlock7 8),
   up29602278 29556407 2427425 (getFixed cutBlock7 9),
   up29602278 29579207 2429321 (getFixed cutBlock7 10),
   later 29609543 rank29602278,
   up29709510 29640663 2434464 (getFixed cutBlock7 12),
   up29709510 29648215 2435098 (getFixed cutBlock7 13),
   up29709510 29658359 2435963 (getFixed cutBlock7 14),
   up29709510 29672199 2437124 (getFixed cutBlock7 15),
   up29709510 29690775 2438677 (getFixed cutBlock7 16),
   later 29715623 rank29709510,
   up29796694 29740679 2442845 (getFixed cutBlock7 19),
   up29796694 29747239 2443389 (getFixed cutBlock7 20),
   up29796694 29755943 2444097 (getFixed cutBlock7 21),
   up29796694 29767271 2445028 (getFixed cutBlock7 22),
   up29796694 29782167 2446261 (getFixed cutBlock7 23),
   later 29801895 rank29796694,
   up29864342 29821031 2449483 (getFixed cutBlock7 25),
   up29864342 29825943 2449896 (getFixed cutBlock7 26),
   up29864342 29832551 2450452 (getFixed cutBlock7 27),
   up29864342 29841447 2451182 (getFixed cutBlock7 28),
   up29864342 29853127 2452194 (getFixed cutBlock7 29),
   later 29869319 rank29864342,
   up29921382 29884487 2454823 (getFixed cutBlock7 31),
   up29921382 29888599 2455177 (getFixed cutBlock7 32),
   up29921382 29894263 2455651 (getFixed cutBlock7 33),
   up29921382 29901847 2456287 (getFixed cutBlock7 34),
   up29921382 29912023 2457125 (getFixed cutBlock7 35),
   later 29925431 rank29921382,
   up29968582 29937911 2459274 (getFixed cutBlock7 37),
   up29968582 29941575 2459589 (getFixed cutBlock7 38),
   up29968582 29946615 2460011 (getFixed cutBlock7 39),
   up29968582 29953367 2460564 (getFixed cutBlock7 40),
   up29968582 29962215 2461288 (getFixed cutBlock7 41),
   later 29973799 rank29968582,
   up30007334 29982359 2462979 (getFixed cutBlock7 43),
   up30007334 29984919 2463201 (getFixed cutBlock7 44),
   up30007334 29988471 2463517 (getFixed cutBlock7 45),
   up30007334 29993527 2463933 (getFixed cutBlock7 46),
   up30007334 30000183 2464498 (getFixed cutBlock7 47),
   later 30009223 rank30007334,
   up30040086 30018855 2466077 (getFixed cutBlock7 49),
   up30040086 30021351 2466292 (getFixed cutBlock7 50),
   up30040086 30024791 2466565 (getFixed cutBlock7 51),
   up30040086 30029159 2466934 (getFixed cutBlock7 52),
   up30040086 30035063 2467415 (getFixed cutBlock7 53),
   later 30042759 rank30040086,
   up30066502 30049543 2468631 (getFixed cutBlock7 55),
   up30066502 30051815 2468807 (getFixed cutBlock7 56),
   up30066502 30054631 2469044 (getFixed cutBlock7 57),
   up30066502 30058423 2469355 (getFixed cutBlock7 58),
   up30066502 30063399 2469775 (getFixed cutBlock7 59),
   later 30070119 rank30066502,
   up30088118 30074167 2470671 (getFixed cutBlock7 61),
   up30088118 30076135 2470833 (getFixed cutBlock7 62),
   up30088118 30078727 2471047 (getFixed cutBlock7 63),
   up30088118 30082151 2471346 (getFixed cutBlock7 64),
   up30088118 30086935 2471740 (getFixed cutBlock7 65),
   later 30093239 rank30088118,
   up30106694 30094887 2472399 (getFixed cutBlock7 67),
   up30106694 30096007 2472500 (getFixed cutBlock7 68),
   up30106694 30097623 2472628 (getFixed cutBlock7 69),
   up30106694 30099671 2472796 (getFixed cutBlock7 70),
   up30106694 30102359 2473025 (getFixed cutBlock7 71),
   up30106694 30106023 2473314 (getFixed cutBlock7 72),
   later 30110647 rank30106694,
   up30120358 30111703 2473799 (getFixed cutBlock7 74),
   up30120358 30112887 2473890 (getFixed cutBlock7 75),
   up30120358 30114343 2474003 (getFixed cutBlock7 76),
   up30120358 30116151 2474158 (getFixed cutBlock7 77),
   up30120358 30118631 2474363 (getFixed cutBlock7 78),
   later 30121911 rank30120358,
   up30131414 30124423 2474841 (getFixed cutBlock7 80),
   up30131414 30125063 2474894 (getFixed cutBlock7 81),
   up30131414 30125911 2474959 (getFixed cutBlock7 82),
   up30131414 30126951 2475056 (getFixed cutBlock7 83),
   up30131414 30128503 2475187 (getFixed cutBlock7 84),
   up30131414 30130599 2475373 (getFixed cutBlock7 85),
   later 30133575 rank30131414,
   up30141078 30134807 2475732 (getFixed cutBlock7 87),
   up30141078 30135335 2475782 (getFixed cutBlock7 88),
   up30141078 30136135 2475847 (getFixed cutBlock7 89),
   up30141078 30137175 2475938 (getFixed cutBlock7 90),
   up30141078 30138631 2476055 (getFixed cutBlock7 91),
   up30141078 30140503 2476221 (getFixed cutBlock7 92),
   later 30143159 rank30141078,
   up30149270 30143751 2476497 (getFixed cutBlock7 94),
   up30149270 30144359 2476551 (getFixed cutBlock7 95),
   up30149270 30145223 2476621 (getFixed cutBlock7 96),
   up30149270 30146343 2476713 (getFixed cutBlock7 97),
   up30149270 30147815 2476844 (getFixed cutBlock7 98),
   later 30149911 rank30149270,
   up30156278 30151911 2477178 (getFixed cutBlock7 100),
   up30156278 30152407 2477216 (getFixed cutBlock7 101),
   up30156278 30153015 2477261 (getFixed cutBlock7 102),
   up30156278 30153735 2477320 (getFixed cutBlock7 103),
   up30156278 30154679 2477398 (getFixed cutBlock7 104),
   up30156278 30155927 2477504 (getFixed cutBlock7 105),
   later 30157623 rank30156278,
   up30161686 30158135 2477694 (getFixed cutBlock7 107),
   up30161686 30158567 2477724 (getFixed cutBlock7 108),
   up30161686 30159047 2477761 (getFixed cutBlock7 109),
   up30161686 30159639 2477806 (getFixed cutBlock7 110),
   up30161686 30160359 2477865 (getFixed cutBlock7 111),
   up30161686 30161303 2477946 (getFixed cutBlock7 112),
   later 30162599 rank30161686,
   up30165350 30163063 2478091 (getFixed cutBlock7 114),
   up30165350 30163367 2478113 (getFixed cutBlock7 115),
   up30165350 30163719 2478141 (getFixed cutBlock7 116),
   up30165350 30164167 2478181 (getFixed cutBlock7 117),
   up30165350 30164807 2478231 (getFixed cutBlock7 118),
   later 30165607 rank30165350,
   up30167766 30166247 2478340 (getFixed cutBlock7 120),
   up30167766 30166375 2478353 (getFixed cutBlock7 121),
   up30167766 30166583 2478371 (getFixed cutBlock7 122),
   up30167766 30166871 2478395 (getFixed cutBlock7 123),
   up30167766 30167255 2478428 (getFixed cutBlock7 124),
   later 30167783 rank30167766,
   up30169542 30168487 2478524 (getFixed cutBlock7 126),
   up30169542 30168631 2478535 (getFixed cutBlock7 127),
   up30169542 30168807 2478548 (getFixed cutBlock7 128),
   up30169542 30169015 2478560 (getFixed cutBlock7 129),
   up30169542 30169207 2478577 (getFixed cutBlock7 130),
   up30169542 30169479 2478609 (getFixed cutBlock7 131),
   later 30169991 rank30169542,
   up30171078 30170055 2478653 (getFixed cutBlock7 133),
   up30171078 30170135 2478662 (getFixed cutBlock7 134),
   up30171078 30170279 2478672 (getFixed cutBlock7 135),
   up30171078 30170439 2478687 (getFixed cutBlock7 136),
   up30171078 30170679 2478712 (getFixed cutBlock7 137),
   later 30171079 rank30171078,
   up30172790 30171511 2478778 (getFixed cutBlock7 139),
   up30172790 30171543 2478781 (getFixed cutBlock7 140),
   up30172790 30171591 2478784 (getFixed cutBlock7 141),
   up30172790 30171639 2478787 (getFixed cutBlock7 142),
   up30172790 30171687 2478790 (getFixed cutBlock7 143),
   up30172790 30171735 2478795 (getFixed cutBlock7 144),
   up30172790 30171815 2478802 (getFixed cutBlock7 145),
   up30172790 30171927 2478812 (getFixed cutBlock7 146),
   up30172790 30172087 2478824 (getFixed cutBlock7 147),
   up30172790 30172279 2478843 (getFixed cutBlock7 148),
   up30172790 30172583 2478867 (getFixed cutBlock7 149),
   later 30172967 rank30172790,
   up30173782 30173271 2478923 (getFixed cutBlock7 151),
   up30173782 30173351 2478931 (getFixed cutBlock7 152),
   up30173782 30173479 2478940 (getFixed cutBlock7 153),
   up30173782 30173623 2478954 (getFixed cutBlock7 154),
   later 30173847 rank30173782,
   up30174694 30174071 2478993 (getFixed cutBlock7 156),
   up30174694 30174135 2478999 (getFixed cutBlock7 157),
   up30174694 30174231 2479006 (getFixed cutBlock7 158),
   up30174694 30174343 2479016 (getFixed cutBlock7 159),
   up30174694 30174503 2479029 (getFixed cutBlock7 160),
   later 30174711 rank30174694,
   up30175430 30174999 2479072 (getFixed cutBlock7 162),
   up30175430 30175047 2479078 (getFixed cutBlock7 163),
   up30175430 30175143 2479083 (getFixed cutBlock7 164),
   up30175430 30175223 2479091 (getFixed cutBlock7 165),
   up30175430 30175351 2479101 (getFixed cutBlock7 166),
   later 30175511 rank30175430,
   up30175878 30175623 2479122 (getFixed cutBlock7 168),
   up30175878 30175655 2479124 (getFixed cutBlock7 169),
   up30175878 30175687 2479126 (getFixed cutBlock7 170),
   up30175878 30175719 2479130 (getFixed cutBlock7 171),
   up30175878 30175783 2479135 (getFixed cutBlock7 172),
   up30175878 30175863 2479144 (getFixed cutBlock7 173),
   up30176150 30176007 2479157 (getFixed cutBlock7 175),
   up30176150 30176071 2479161 (getFixed cutBlock7 176),
   up30176150 30176135 2479169 (getFixed cutBlock7 177),
   up30176598 30176263 2479184 (getFixed cutBlock7 179),
   up30176598 30176343 2479186 (getFixed cutBlock7 180),
   up30176598 30176375 2479188 (getFixed cutBlock7 181),
   up30176598 30176407 2479192 (getFixed cutBlock7 182),
   up30176598 30176471 2479200 (getFixed cutBlock7 183),
   later 30176599 rank30176598,
   up30176982 30176791 2479229 (getFixed cutBlock7 185),
   up30176982 30176871 2479235 (getFixed cutBlock7 186),
   up30176982 30176967 2479242 (getFixed cutBlock7 187),
   later 30177079 rank30176982,
   up30177382 30177095 2479254 (getFixed cutBlock7 189),
   up30177382 30177111 2479257 (getFixed cutBlock7 190),
   up30177382 30177159 2479261 (getFixed cutBlock7 191),
   up30177382 30177223 2479263 (getFixed cutBlock7 192),
   up30177382 30177255 2479267 (getFixed cutBlock7 193),
   up30177382 30177319 2479271 (getFixed cutBlock7 194),
   later 30177383 rank30177382,
   up30177638 30177447 2479280 (getFixed cutBlock7 196),
   up30177638 30177463 2479282 (getFixed cutBlock7 197),
   up30177638 30177495 2479286 (getFixed cutBlock7 198),
   up30177638 30177559 2479293 (getFixed cutBlock7 199),
   later 30177671 rank30177638,
   up30178070 30177799 2479314 (getFixed cutBlock7 201),
   up30178070 30177831 2479318 (getFixed cutBlock7 202),
   up30178070 30177895 2479322 (getFixed cutBlock7 203),
   up30178070 30177959 2479326 (getFixed cutBlock7 204),
   up30178070 30178023 2479333 (getFixed cutBlock7 205),
   later 30178135 rank30178070,
   up30178374 30178199 2479347 (getFixed cutBlock7 207),
   up30178374 30178247 2479349 (getFixed cutBlock7 208),
   up30178374 30178279 2479351 (getFixed cutBlock7 209),
   up30178374 30178311 2479353 (getFixed cutBlock7 210),
   up30178374 30178343 2479355 (getFixed cutBlock7 211),
   later 30178375 rank30178374,
   up30178438 30178407 2479361 (getFixed cutBlock7 213),
   up30178438 30178423 2479363 (getFixed cutBlock7 214),
   later 30178455 rank30178438,
   up30178822 30178487 2479371 (getFixed cutBlock7 216),
   up30178822 30178503 2479373 (getFixed cutBlock7 217),
   up30178822 30178535 2479376 (getFixed cutBlock7 218),
   up30178822 30178583 2479379 (getFixed cutBlock7 219),
   up30178822 30178631 2479383 (getFixed cutBlock7 220),
   up30178822 30178695 2479390 (getFixed cutBlock7 221),
   up30178822 30178807 2479397 (getFixed cutBlock7 222),
   later 30178919 rank30178822,
   up30179158 30178935 2479409 (getFixed cutBlock7 224),
   up30179158 30178967 2479412 (getFixed cutBlock7 225),
   up30179158 30179015 2479415 (getFixed cutBlock7 226),
   up30179158 30179063 2479417 (getFixed cutBlock7 227),
   up30179158 30179095 2479419 (getFixed cutBlock7 228),
   up30179158 30179127 2479421 (getFixed cutBlock7 229),
   later 30179159 rank30179158,
   up30179254 30179207 2479430 (getFixed cutBlock7 231),
   up30179254 30179239 2479432 (getFixed cutBlock7 232),
   up30179286 30179271 2479434 (getFixed cutBlock7 234),
   later 30179287 rank30179286, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope16 : 1868322 ≤ (step 16)^[850] 1 :=
  certified values16 (fromRanks 16 values16 (by decide +kernel) (allRanks_sound counts16))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private def values17 : List ℕ := [114313,223268,372895,513670,634748,804435,986432,1141814,1318683,1500696,1685322,1868322,1884710,1907964,1940918,1987597,2053791,2147792,2281193,2423823,2441013,2465362,2499959,2549068,2618882,2718194,2859292,2916417,2929432,2947960,2974288,3011769,3065066,3140835,3248575,3351245,3361076,3375107,3395048,3423331,3463583,3520910,3602432,3718441,3725934,3733441,3744151,3759319,3780962,3811686,3855546,3917953,4006811,4043090,4048789,4056931,4068529,4084997,4108402,4141794,4189277,4256955,4308104,4312384,4318489,4327150,4339496,4357107,4382180,4417896,4468690,4527014,4530326,4535044,4541758,4551317,4564894,4584266,4611866,4651128,4705780,4708363,4712060,4717306,4724750,4735391,4750561,4772097,4802804,4846514,4851493,4853425,4856147,4860025,4865512,4873362,4884532,4900418,4923095,4955349,4969295,4970804,4972940,4975949,4980241,4986332,4995020,5007422,5025096,5050331,5064119,5065267,5066898,5069233,5072554,5077291,5084036,5093694,5107475,5127133,5140103,5140938,5142126,5143820,5146228,5149632,5154493,5161445,5171360,5185502,5201133,5201927,5203053,5204646,5206927,5210174,5214788,5221348,5230739,5244121,5249720,5250371,5251307,5252625,5254489,5257199,5261046,5266532,5274333,5285478,5288705,5289100,5289649,5290442,5291572,5293175,5295458,5298729,5303414,5310087,5319582,5319829,5320188,5320690,5321414,5322455,5323951,5326092,5329129,5333472,5339641,5344500,5344745,5345089,5345593,5346314,5347340,5348812,5350897,5353888,5358147,5364137,5364365,5364695,5365164,5365834,5366780,5368138,5370061,5372817,5376708,5379809,5380040,5380368,5380834,5381479,5382398,5383708,5385566,5388235,5392023,5392200,5392435,5392770,5393236,5393901,5394853,5396229,5398173,5400971,5401787,5401902,5402062,5402290,5402616,5403084,5403766,5404721,5406067,5407996,5409583,5409682,5409820,5410018,5410295,5410681,5411252,5412054,5413190,5414818,5415701,5415750,5415822,5415920,5416059,5416254,5416528,5416921,5417484,5418269,5419409,5420471,5420508,5420557,5420627,5420727,5420863,5421061,5421339,5421732,5422282,5423070,5424189,5424218,5424261,5424323,5424408,5424520,5424691,5424942,5425310,5425829,5426566,5427187,5427243,5427326,5427446,5427605,5427837,5428183,5428645,5429322,5429589,5429615,5429657,5429726,5429823,5429962,5430169,5430447,5430844,5431409,5431594,5431616,5431653,5431707,5431787,5431900,5432049,5432271,5432594,5433056,5433153,5433192,5433252,5433337,5433451,5433599,5433806,5434093,5434368,5434386,5434410,5434444,5434490,5434557,5434651,5434791,5434999,5435286,5435384,5435526,5435738,5435838,5435874,5435930,5436001,5436108,5436258,5436475,5436564,5436697,5436888,5436957,5437060,5437209,5437347,5437357,5437371,5437390,5437423,5437467,5437528,5437613,5437737,5437811,5437822,5437839,5437863,5437900,5437950,5438018,5438116,5438166,5438172,5438176,5438183,5438194,5438206,5438217,5438236,5438264,5438308,5438386,5438489,5438492,5438496,5438501,5438510,5438519,5438529,5438550,5438577,5438617,5438671,5438743,5438783,5438792,5438810,5438832,5438866,5438914,5438982,5439026,5439040,5439057,5439081,5439110,5439152,5439215,5439218,5439221,5439226,5439231,5439238,5439252,5439270,5439295,5439333,5439364,5439380,5439408,5439452,5439462,5439477,5439499,5439530,5439537,5439544,5439554,5439572,5439595,5439626,5439643,5439650,5439661,5439679,5439697,5439704,5439712,5439720,5439734,5439735,5439738,5439741,5439747,5439752,5439760,5439767,5439768,5439769,5439771,5439773,5439775,5439779,5439781,5439783,5439787,5439789,5439792,5439794,5439795,5439797,5439799,5439800,5439802,5439805,5439807,5439809,5439810,5439813,5439815,5439819,5439822,5439823,5439824,5439826,5439828,5439829,5439830,5439831]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private theorem counts17 : AllRanks (requirements 17 1 values17) :=
  ⟨up2382790 1608332 125832 (getFixed cutBlock0 6),
   up5506102 3551636 279784 (getFixed cutBlock0 14),
   up5506102 5403871 429411 (getFixed cutBlock1 4),
   up9125526 7947530 636782 (getFixed cutBlock1 16),
   up12777862 10340705 833141 (getFixed cutBlock2 12),
   up12777862 12399031 1002828 (getFixed cutBlock2 22),
   up15347494 15283710 1241197 (getFixed cutBlock3 10),
   up19749382 18377659 1497589 (getFixed cutBlock4 4),
   up21539894 21019153 1716914 (getFixed cutBlock5 1),
   up24354134 24025926 1966908 (getFixed cutBlock5 17),
   later 27120147 rank27038902,
   later 30258789 rank30179286,
   up39826983 33369789 2745532 (getFixed cutBlock7 239),
   up39826983 33648385 2768786 (getFixed cutBlock8 0),
   up39826983 34043703 2801740 (getFixed cutBlock8 1),
   up39826983 34603921 2848419 (getFixed cutBlock8 3),
   up39826983 35397464 2914613 (getFixed cutBlock8 4),
   up39826983 36522762 3008614 (getFixed cutBlock8 7),
   up39826983 38120779 3142015 (getFixed cutBlock9 0),
   later 40388596 rank39826983,
   up48501284 42813306 3534123 (getFixed cutBlock10 0),
   up48501284 43105536 3558472 (getFixed cutBlock10 2),
   up48501284 43519469 3593069 (getFixed cutBlock10 3),
   up48501284 44107618 3642178 (getFixed cutBlock10 5),
   up48501284 44942471 3711992 (getFixed cutBlock10 6),
   up48501284 46129309 3811304 (getFixed cutBlock10 8),
   up48501284 47817613 3952402 (getFixed cutBlock11 2),
   later 50216279 rank48501284,
   up56228668 51187404 4234298 (getFixed cutBlock12 0),
   up56228668 51408659 4252826 (getFixed cutBlock12 2),
   up56228668 51723635 4279154 (getFixed cutBlock12 3),
   up56228668 52171211 4316635 (getFixed cutBlock12 4),
   up56228668 52808388 4369932 (getFixed cutBlock12 7),
   up56228668 53714437 4445701 (getFixed cutBlock12 9),
   up56228668 55002510 4553441 (getFixed cutBlock13 0),
   later 56834090 rank56228668,
   up62939180 58579480 4852809 (getFixed cutBlock13 5),
   up62939180 58746607 4866840 (getFixed cutBlock14 0),
   up62939180 58985134 4886781 (getFixed cutBlock14 1),
   up62939180 59324131 4915064 (getFixed cutBlock14 2),
   up62939180 59804942 4955316 (getFixed cutBlock14 5),
   up62939180 60489226 5012643 (getFixed cutBlock14 6),
   up62939180 61463785 5094165 (getFixed cutBlock14 8),
   up62939180 62849659 5210174 (getFixed cutBlock14 10),
   later 64821812 rank62939180,
   up68646335 64949193 5385965 (getFixed cutBlock15 2),
   up68646335 65076812 5396675 (getFixed cutBlock15 4),
   up68646335 65258882 5411843 (getFixed cutBlock15 5),
   up68646335 65516738 5433486 (getFixed cutBlock15 6),
   up68646335 65884669 5464210 (getFixed cutBlock15 7),
   up68646335 66406977 5508070 (getFixed cutBlock15 9),
   up68646335 67152597 5570477 (getFixed cutBlock16 0),
   up68646335 68213516 5659335 (getFixed cutBlock16 2),
   later 69724102 rank68646335,
   up73436646 70340845 5837530 (getFixed cutBlock16 6),
   up73436646 70437728 5845672 (getFixed cutBlock16 7),
   up73436646 70576142 5857270 (getFixed cutBlock16 8),
   up73436646 70773308 5873738 (getFixed cutBlock16 9),
   up73436646 71053264 5897143 (getFixed cutBlock16 10),
   up73436646 71451149 5930535 (getFixed cutBlock17 0),
   up73436646 72018813 5978018 (getFixed cutBlock17 1),
   up73436646 72826024 6045696 (getFixed cutBlock17 3),
   later 73976550 rank73436646,
   up77408101 74846083 6214851 (getFixed cutBlock17 7),
   up77408101 74918843 6220956 (getFixed cutBlock17 8),
   up77408101 75022628 6229617 (getFixed cutBlock17 9),
   up77408101 75169865 6241963 (getFixed cutBlock17 10),
   up77408101 75379747 6259574 (getFixed cutBlock17 11),
   up77408101 75679134 6284647 (getFixed cutBlock18 0),
   up77408101 76105375 6320363 (getFixed cutBlock18 2),
   up77408101 76712547 6371157 (getFixed cutBlock18 4),
   later 77576045 rank77408101,
   up80662054 78567553 6526525 (getFixed cutBlock18 7),
   up80662054 78623857 6531243 (getFixed cutBlock18 8),
   up80662054 78704063 6537957 (getFixed cutBlock18 10),
   up80662054 78818201 6547516 (getFixed cutBlock18 11),
   up80662054 78980704 6561093 (getFixed cutBlock18 12),
   up80662054 79211513 6580465 (getFixed cutBlock18 13),
   up80662054 79540837 6608065 (getFixed cutBlock18 14),
   up80662054 80010037 6647327 (getFixed cutBlock19 0),
   later 80677491 rank80662054,
   up83315448 81606575 6781219 (getFixed cutBlock19 3),
   up83315448 81650486 6784916 (getFixed cutBlock19 4),
   up83315448 81713335 6790162 (getFixed cutBlock19 5),
   up83315448 81802517 6797606 (getFixed cutBlock19 7),
   up83315448 81929065 6808247 (getFixed cutBlock19 9),
   up83315448 82109962 6823417 (getFixed cutBlock19 10),
   up83315448 82367852 6844953 (getFixed cutBlock19 11),
   up83315448 82733964 6875660 (getFixed cutBlock19 12),
   up83315448 83255983 6919370 (getFixed cutBlock19 14),
   later 83999053 rank83315448,
   up85466713 84083696 6988765 (getFixed cutBlock20 0),
   up85466713 84116540 6991487 (getFixed cutBlock20 1),
   up85466713 84162814 6995365 (getFixed cutBlock20 2),
   up85466713 84228740 7000852 (getFixed cutBlock20 3),
   up85466713 84322019 7008702 (getFixed cutBlock20 4),
   up85466713 84455469 7019872 (getFixed cutBlock20 5),
   up85466713 84645359 7035758 (getFixed cutBlock20 6),
   up85466713 84915421 7058435 (getFixed cutBlock20 7),
   up85466713 85300930 7090689 (getFixed cutBlock20 9),
   later 85849248 rank85466713,
   up87199948 86086330 7156519 (getFixed cutBlock20 12),
   up87199948 86111983 7158655 (getFixed cutBlock20 13),
   up87199948 86148295 7161664 (getFixed cutBlock20 14),
   up87199948 86199448 7165956 (getFixed cutBlock20 15),
   up87199948 86272412 7172047 (getFixed cutBlock20 16),
   up87199948 86375959 7180735 (getFixed cutBlock20 17),
   up87199948 86523655 7193137 (getFixed cutBlock20 18),
   up87199948 86734489 7210811 (getFixed cutBlock20 19),
   up87199948 87034947 7236046 (getFixed cutBlock20 21),
   later 87463942 rank87199948,
   up88591160 87698338 7291552 (getFixed cutBlock20 23),
   up88591160 87717854 7293183 (getFixed cutBlock20 24),
   up88591160 87745581 7295518 (getFixed cutBlock20 25),
   up88591160 87785276 7298839 (getFixed cutBlock20 26),
   up88591160 87841733 7303576 (getFixed cutBlock20 27),
   up88591160 87922262 7310321 (getFixed cutBlock20 28),
   up88591160 88036927 7319979 (getFixed cutBlock20 29),
   up88591160 88201113 7333760 (getFixed cutBlock21 0),
   up88591160 88435390 7353418 (getFixed cutBlock21 1),
   later 88769576 rank88591160,
   up89708842 88990066 7399828 (getFixed cutBlock21 3),
   up89708842 89004261 7401016 (getFixed cutBlock21 4),
   up89708842 89024457 7402710 (getFixed cutBlock21 5),
   up89708842 89053255 7405118 (getFixed cutBlock21 6),
   up89708842 89094191 7408522 (getFixed cutBlock21 7),
   up89708842 89152059 7413383 (getFixed cutBlock21 9),
   up89708842 89234696 7420335 (getFixed cutBlock21 10),
   up89708842 89352880 7430250 (getFixed cutBlock21 11),
   up89708842 89521435 7444392 (getFixed cutBlock21 12),
   later 89761849 rank89708842,
   up90598078 90027576 7486728 (getFixed cutBlock21 14),
   up90598078 90041074 7487854 (getFixed cutBlock21 15),
   up90598078 90060216 7489447 (getFixed cutBlock21 16),
   up90598078 90087297 7491728 (getFixed cutBlock21 17),
   up90598078 90126074 7494975 (getFixed cutBlock21 18),
   up90598078 90181273 7499589 (getFixed cutBlock21 20),
   up90598078 90259711 7506149 (getFixed cutBlock21 21),
   up90598078 90371231 7515540 (getFixed cutBlock21 22),
   up90598078 90530878 7528922 (getFixed cutBlock21 23),
   later 90758372 rank90598078,
   up91310395 90853555 7555948 (getFixed cutBlock21 25),
   up91310395 90864622 7556884 (getFixed cutBlock21 26),
   up91310395 90880534 7558202 (getFixed cutBlock21 27),
   up91310395 90902940 7560066 (getFixed cutBlock21 28),
   up91310395 90934628 7562776 (getFixed cutBlock21 29),
   up91310395 90980698 7566623 (getFixed cutBlock21 30),
   up91310395 91046097 7572109 (getFixed cutBlock21 31),
   up91310395 91139359 7579910 (getFixed cutBlock21 32),
   up91310395 91271976 7591055 (getFixed cutBlock21 34),
   later 91461441 rank91310395,
   up91882496 91516300 7611470 (getFixed cutBlock21 36),
   up91882496 91523015 7612019 (getFixed cutBlock21 37),
   up91882496 91532348 7612812 (getFixed cutBlock21 38),
   up91882496 91545829 7613942 (getFixed cutBlock21 39),
   up91882496 91565039 7615545 (getFixed cutBlock21 40),
   up91882496 91592290 7617828 (getFixed cutBlock21 41),
   up91882496 91631101 7621099 (getFixed cutBlock21 42),
   up91882496 91686708 7625784 (getFixed cutBlock21 43),
   up91882496 91766353 7632457 (getFixed cutBlock21 44),
   up91882496 91879794 7641952 (getFixed cutBlock21 45),
   up92335716 92041209 7655439 (getFixed cutBlock21 47),
   up92335716 92045408 7655798 (getFixed cutBlock21 48),
   up92335716 92051511 7656300 (getFixed cutBlock21 49),
   up92335716 92060045 7657024 (getFixed cutBlock21 50),
   up92335716 92072353 7658065 (getFixed cutBlock21 51),
   up92335716 92090050 7659561 (getFixed cutBlock21 52),
   up92335716 92115482 7661702 (getFixed cutBlock21 53),
   up92335716 92151879 7664739 (getFixed cutBlock21 54),
   up92335716 92203508 7669082 (getFixed cutBlock21 55),
   up92335716 92277339 7675251 (getFixed cutBlock22 0),
   later 92382212 rank92335716,
   up92695470 92464815 7690940 (getFixed cutBlock22 2),
   up92695470 92468980 7691284 (getFixed cutBlock22 3),
   up92695470 92474828 7691788 (getFixed cutBlock22 4),
   up92695470 92483396 7692509 (getFixed cutBlock22 5),
   up92695470 92495653 7693535 (getFixed cutBlock22 6),
   up92695470 92513095 7695007 (getFixed cutBlock22 7),
   up92695470 92538119 7697092 (getFixed cutBlock22 8),
   up92695470 92573564 7700083 (getFixed cutBlock22 9),
   up92695470 92624411 7704342 (getFixed cutBlock22 10),
   later 92696814 rank92695470,
   up92983331 92798644 7718969 (getFixed cutBlock22 12),
   up92983331 92802520 7719299 (getFixed cutBlock22 13),
   up92983331 92808130 7719768 (getFixed cutBlock22 14),
   up92983331 92816103 7720438 (getFixed cutBlock22 15),
   up92983331 92827493 7721384 (getFixed cutBlock22 16),
   up92983331 92843575 7722742 (getFixed cutBlock22 17),
   up92983331 92866661 7724665 (getFixed cutBlock22 18),
   up92983331 92899352 7727421 (getFixed cutBlock22 19),
   up92983331 92946204 7731312 (getFixed cutBlock22 20),
   later 93012351 rank92983331,
   up93208156 93065068 7741268 (getFixed cutBlock22 22),
   up93208156 93068995 7741596 (getFixed cutBlock22 23),
   up93208156 93074571 7742062 (getFixed cutBlock22 24),
   up93208156 93082493 7742707 (getFixed cutBlock22 25),
   up93208156 93093458 7743626 (getFixed cutBlock22 26),
   up93208156 93109081 7744936 (getFixed cutBlock22 27),
   up93208156 93131351 7746794 (getFixed cutBlock22 28),
   up93208156 93162937 7749463 (getFixed cutBlock22 29),
   later 93208310 rank93208156,
   up93387132 93272706 7758663 (getFixed cutBlock22 31),
   up93387132 93275715 7758898 (getFixed cutBlock22 32),
   up93387132 93279710 7759233 (getFixed cutBlock22 33),
   up93387132 93285405 7759699 (getFixed cutBlock22 34),
   up93387132 93293327 7760364 (getFixed cutBlock22 35),
   up93387132 93304632 7761316 (getFixed cutBlock22 36),
   up93387132 93320816 7762692 (getFixed cutBlock22 37),
   up93387132 93344208 7764636 (getFixed cutBlock22 39),
   up93387132 93377256 7767434 (getFixed cutBlock22 40),
   later 93424822 rank93387132,
   up93530272 93438694 7772552 (getFixed cutBlock22 42),
   up93530272 93440649 7772712 (getFixed cutBlock22 43),
   up93530272 93443369 7772940 (getFixed cutBlock22 44),
   up93530272 93447245 7773266 (getFixed cutBlock22 45),
   up93530272 93452787 7773734 (getFixed cutBlock22 46),
   up93530272 93460743 7774416 (getFixed cutBlock22 47),
   up93530272 93472337 7775371 (getFixed cutBlock22 48),
   up93530272 93488572 7776717 (getFixed cutBlock22 49),
   up93530272 93511454 7778646 (getFixed cutBlock22 50),
   later 93544247 rank93530272,
   up93643203 93571226 7783640 (getFixed cutBlock22 52),
   up93643203 93572909 7783778 (getFixed cutBlock22 53),
   up93643203 93575255 7783976 (getFixed cutBlock22 54),
   up93643203 93578621 7784253 (getFixed cutBlock22 55),
   up93643203 93583330 7784639 (getFixed cutBlock22 56),
   up93643203 93589892 7785210 (getFixed cutBlock22 57),
   up93643203 93599599 7786012 (getFixed cutBlock22 58),
   up93643203 93613233 7787148 (getFixed cutBlock22 59),
   up93643203 93632545 7788776 (getFixed cutBlock22 60),
   later 93660221 rank93643203,
   up93731518 93675232 7792353 (getFixed cutBlock22 62),
   up93731518 93676065 7792425 (getFixed cutBlock22 63),
   up93731518 93677289 7792523 (getFixed cutBlock22 64),
   up93731518 93678955 7792662 (getFixed cutBlock22 65),
   up93731518 93681318 7792857 (getFixed cutBlock22 66),
   up93731518 93684633 7793131 (getFixed cutBlock22 67),
   up93731518 93689291 7793524 (getFixed cutBlock22 68),
   up93731518 93695972 7794087 (getFixed cutBlock22 69),
   up93731518 93705543 7794872 (getFixed cutBlock22 70),
   up93731518 93718888 7796012 (getFixed cutBlock22 71),
   later 93738268 rank93731518,
   up93800555 93756322 7799174 (getFixed cutBlock22 73),
   up93800555 93756951 7799223 (getFixed cutBlock22 74),
   up93800555 93757784 7799293 (getFixed cutBlock22 75),
   up93800555 93758974 7799393 (getFixed cutBlock22 76),
   up93800555 93760674 7799529 (getFixed cutBlock22 77),
   up93800555 93762986 7799727 (getFixed cutBlock22 78),
   up93800555 93766352 7800005 (getFixed cutBlock22 79),
   up93800555 93771078 7800398 (getFixed cutBlock22 80),
   up93800555 93777759 7800948 (getFixed cutBlock22 81),
   up93800555 93787109 7801736 (getFixed cutBlock22 82),
   up93800555 93800505 7802855 (getFixed cutBlock22 83),
   up93854904 93819528 7804447 (getFixed cutBlock22 85),
   up93854904 93820021 7804490 (getFixed cutBlock22 86),
   up93854904 93820752 7804552 (getFixed cutBlock22 87),
   up93854904 93821806 7804637 (getFixed cutBlock22 88),
   up93854904 93823251 7804749 (getFixed cutBlock22 89),
   up93854904 93825155 7804920 (getFixed cutBlock22 90),
   up93854904 93828062 7805171 (getFixed cutBlock22 91),
   up93854904 93832329 7805539 (getFixed cutBlock22 92),
   up93854904 93838585 7806058 (getFixed cutBlock22 93),
   up93854904 93847408 7806795 (getFixed cutBlock22 94),
   later 93859937 rank93854904,
   up93898441 93870494 7808702 (getFixed cutBlock22 96),
   up93898441 93871446 7808785 (getFixed cutBlock22 97),
   up93898441 93872857 7808905 (getFixed cutBlock22 98),
   up93898441 93874897 7809064 (getFixed cutBlock22 99),
   up93898441 93877600 7809296 (getFixed cutBlock22 100),
   up93898441 93881544 7809642 (getFixed cutBlock22 101),
   up93898441 93887426 7810104 (getFixed cutBlock22 102),
   up93898441 93895280 7810781 (getFixed cutBlock22 103),
   later 93906789 rank93898441,
   up93934753 93911328 7812121 (getFixed cutBlock22 105),
   up93934753 93911770 7812163 (getFixed cutBlock22 106),
   up93934753 93912484 7812232 (getFixed cutBlock22 107),
   up93934753 93913657 7812329 (getFixed cutBlock22 108),
   up93934753 93915306 7812468 (getFixed cutBlock22 109),
   up93934753 93917669 7812675 (getFixed cutBlock22 110),
   up93934753 93921188 7812953 (getFixed cutBlock22 111),
   up93934753 93925914 7813350 (getFixed cutBlock22 112),
   up93934753 93932663 7813915 (getFixed cutBlock22 113),
   later 93942268 rank93934753,
   up93963585 93945413 7814978 (getFixed cutBlock22 115),
   up93963585 93945787 7815015 (getFixed cutBlock22 116),
   up93963585 93946416 7815069 (getFixed cutBlock22 117),
   up93963585 93947334 7815149 (getFixed cutBlock22 118),
   up93963585 93948694 7815262 (getFixed cutBlock22 119),
   up93963585 93950615 7815411 (getFixed cutBlock22 120),
   up93963585 93953148 7815633 (getFixed cutBlock22 121),
   up93963585 93956922 7815956 (getFixed cutBlock22 122),
   up93963585 93962413 7816418 (getFixed cutBlock22 123),
   later 93970267 rank93963585,
   up93986331 93971916 7817220 (getFixed cutBlock22 125),
   up93986331 93972579 7817280 (getFixed cutBlock22 126),
   up93986331 93973599 7817365 (getFixed cutBlock22 127),
   up93986331 93975044 7817479 (getFixed cutBlock22 128),
   up93986331 93976982 7817627 (getFixed cutBlock22 129),
   up93986331 93979498 7817834 (getFixed cutBlock22 130),
   up93986331 93983017 7818121 (getFixed cutBlock22 131),
   later 93987896 rank93986331,
   up94003688 93992571 7818919 (getFixed cutBlock22 133),
   up94003688 93992877 7818943 (getFixed cutBlock22 134),
   up94003688 93993285 7818977 (getFixed cutBlock22 135),
   up94003688 93993863 7819023 (getFixed cutBlock22 136),
   up94003688 93994645 7819090 (getFixed cutBlock22 137),
   up94003688 93995784 7819184 (getFixed cutBlock22 138),
   up94003688 93997382 7819324 (getFixed cutBlock22 139),
   up94003688 93999762 7819532 (getFixed cutBlock22 140),
   up94003688 94003298 7819819 (getFixed cutBlock22 141),
   up94013480 94008177 7820223 (getFixed cutBlock22 143),
   up94013480 94009843 7820365 (getFixed cutBlock22 144),
   up94013480 94012257 7820577 (getFixed cutBlock22 145),
   later 94015861 rank94013480,
   up94025210 94017561 7821016 (getFixed cutBlock22 147),
   up94025210 94018173 7821072 (getFixed cutBlock22 148),
   up94025210 94019125 7821143 (getFixed cutBlock22 149),
   up94025210 94020332 7821250 (getFixed cutBlock22 150),
   up94025210 94022151 7821400 (getFixed cutBlock22 151),
   up94025210 94024701 7821617 (getFixed cutBlock22 152),
   up94032979 94028390 7821938 (getFixed cutBlock22 154),
   up94032979 94029903 7822071 (getFixed cutBlock22 155),
   up94032979 94032164 7822262 (getFixed cutBlock22 156),
   up94040034 94035411 7822541 (getFixed cutBlock22 158),
   up94040034 94036584 7822644 (getFixed cutBlock22 159),
   up94040034 94038335 7822793 (getFixed cutBlock22 160),
   later 94040868 rank94040034,
   up94048619 94043214 7823203 (getFixed cutBlock22 162),
   up94048619 94043384 7823217 (getFixed cutBlock22 163),
   up94048619 94043622 7823236 (getFixed cutBlock22 164),
   up94048619 94043945 7823269 (getFixed cutBlock22 165),
   up94048619 94044506 7823313 (getFixed cutBlock22 166),
   up94048619 94045254 7823374 (getFixed cutBlock22 167),
   up94048619 94046291 7823459 (getFixed cutBlock22 168),
   up94048619 94047736 7823583 (getFixed cutBlock22 169),
   later 94049844 rank94048619,
   up94055198 94051102 7823857 (getFixed cutBlock22 171),
   up94055198 94051289 7823874 (getFixed cutBlock22 172),
   up94055198 94051578 7823898 (getFixed cutBlock22 173),
   up94055198 94051986 7823935 (getFixed cutBlock22 174),
   up94055198 94052615 7823985 (getFixed cutBlock22 175),
   up94055198 94053465 7824053 (getFixed cutBlock22 176),
   up94055198 94054621 7824151 (getFixed cutBlock22 177),
   later 94056287 rank94055198,
   up94060774 94057137 7824370 (getFixed cutBlock22 179),
   up94060774 94057239 7824374 (getFixed cutBlock22 180),
   up94060774 94057307 7824381 (getFixed cutBlock22 181),
   up94060774 94057426 7824392 (getFixed cutBlock22 182),
   up94060774 94057613 7824404 (getFixed cutBlock22 183),
   up94060774 94057817 7824415 (getFixed cutBlock22 184),
   up94060774 94058004 7824434 (getFixed cutBlock22 185),
   up94060774 94058327 7824462 (getFixed cutBlock22 186),
   up94060774 94058803 7824506 (getFixed cutBlock22 187),
   up94060774 94059551 7824584 (getFixed cutBlock22 188),
   later 94060877 rank94060774,
   up94066163 94062628 7824838 (getFixed cutBlock22 190),
   up94066163 94062679 7824842 (getFixed cutBlock22 191),
   up94066163 94062747 7824847 (getFixed cutBlock22 192),
   up94066163 94062832 7824856 (getFixed cutBlock22 193),
   up94066163 94062985 7824865 (getFixed cutBlock22 194),
   up94066163 94063138 7824875 (getFixed cutBlock22 195),
   up94066163 94063308 7824896 (getFixed cutBlock22 196),
   up94066163 94063665 7824923 (getFixed cutBlock22 197),
   up94066163 94064124 7824963 (getFixed cutBlock22 198),
   up94066163 94064804 7825017 (getFixed cutBlock22 199),
   up94066163 94065722 7825089 (getFixed cutBlock22 200),
   later 94066946 rank94066163,
   up94070379 94067626 7825245 (getFixed cutBlock22 202),
   up94070379 94067779 7825263 (getFixed cutBlock22 203),
   up94070379 94068085 7825285 (getFixed cutBlock22 204),
   up94070379 94068459 7825319 (getFixed cutBlock22 205),
   up94070379 94069037 7825367 (getFixed cutBlock22 206),
   up94070379 94069853 7825435 (getFixed cutBlock22 207),
   later 94071009 rank94070379,
   up94073966 94071757 7825596 (getFixed cutBlock22 209),
   up94073966 94071995 7825613 (getFixed cutBlock22 210),
   up94073966 94072284 7825637 (getFixed cutBlock22 211),
   up94073966 94072692 7825666 (getFixed cutBlock22 212),
   up94073966 94073185 7825708 (getFixed cutBlock22 213),
   up94073966 94073899 7825771 (getFixed cutBlock22 214),
   later 94074970 rank94073966,
   up94076788 94075021 7825871 (getFixed cutBlock22 216),
   up94076788 94075072 7825876 (getFixed cutBlock22 217),
   up94076788 94075157 7825881 (getFixed cutBlock22 218),
   up94076788 94075242 7825888 (getFixed cutBlock22 219),
   up94076788 94075361 7825902 (getFixed cutBlock22 220),
   up94076788 94075599 7825920 (getFixed cutBlock22 221),
   up94076788 94075905 7825945 (getFixed cutBlock22 222),
   up94076788 94076330 7825983 (getFixed cutBlock22 223),
   later 94076976 rank94076788,
   up94078335 94077503 7826079 (getFixed cutBlock22 225),
   up94078335 94077775 7826107 (getFixed cutBlock22 226),
   up94078335 94078251 7826151 (getFixed cutBlock22 227),
   later 94078999 rank94078335,
   up94079865 94079169 7826237 (getFixed cutBlock22 229),
   up94079865 94079424 7826259 (getFixed cutBlock22 230),
   up94079865 94079798 7826290 (getFixed cutBlock22 231),
   later 94080325 rank94079865,
   up94081616 94080444 7826346 (getFixed cutBlock22 233),
   up94081616 94080563 7826356 (getFixed cutBlock22 234),
   up94081616 94080733 7826374 (getFixed cutBlock22 235),
   up94081616 94081039 7826397 (getFixed cutBlock22 236),
   up94081616 94081430 7826428 (getFixed cutBlock22 237),
   later 94081957 rank94081616,
   up94082738 94082246 7826489 (getFixed cutBlock22 239),
   up94082738 94082365 7826500 (getFixed cutBlock22 240),
   up94082738 94082552 7826518 (getFixed cutBlock22 241),
   later 94082858 rank94082738,
   up94083554 94083164 7826573 (getFixed cutBlock22 243),
   up94083554 94083283 7826581 (getFixed cutBlock22 244),
   up94083554 94083419 7826589 (getFixed cutBlock22 245),
   later 94083555 rank94083554,
   up94084200 94083793 7826621 (getFixed cutBlock22 247),
   up94084200 94083810 7826624 (getFixed cutBlock22 248),
   up94084200 94083861 7826627 (getFixed cutBlock22 249),
   up94084200 94083912 7826633 (getFixed cutBlock22 250),
   up94084200 94084014 7826638 (getFixed cutBlock22 251),
   up94084200 94084099 7826646 (getFixed cutBlock22 252),
   later 94084235 rank94084200,
   up94084659 94084354 7826666 (getFixed cutBlock22 254),
   up94084659 94084371 7826667 (getFixed cutBlock22 255),
   up94084659 94084388 7826669 (getFixed cutBlock22 256),
   up94084659 94084422 7826671 (getFixed cutBlock22 257),
   up94084659 94084456 7826673 (getFixed cutBlock22 258),
   up94084659 94084490 7826677 (getFixed cutBlock22 259),
   up94084659 94084558 7826679 (getFixed cutBlock22 260),
   up94084659 94084592 7826681 (getFixed cutBlock22 261),
   up94084659 94084626 7826685 (getFixed cutBlock22 262),
   later 94084694 rank94084659,
   up94084778 94084728 7826694 (getFixed cutBlock22 264),
   later 94084779 rank94084778,
   up94084846 94084813 7826698 (getFixed cutBlock22 266),
   up94084846 94084830 7826700 (getFixed cutBlock22 267),
   later 94084864 rank94084863,
   up94085050 94084898 7826710 (getFixed cutBlock22 270),
   up94085050 94084915 7826712 (getFixed cutBlock22 271),
   up94085050 94084949 7826715 (getFixed cutBlock22 272),
   up94085050 94085000 7826717 (getFixed cutBlock22 273),
   up94085050 94085034 7826719 (getFixed cutBlock22 274),
   later 94085068 rank94085050,
   up94085169 94085085 7826725 (getFixed cutBlock22 276),
   up94085169 94085136 7826727 (getFixed cutBlock22 277),
   later 94085170 rank94085169,
   later 94085238 rank94085237,
   later 94085289 rank94085288,
   up94085407 94085306 7826744 (getFixed cutBlock22 281),
   up94085407 94085323 7826746 (getFixed cutBlock22 282),
   up94085407 94085357 7826748 (getFixed cutBlock22 283),
   up94085407 94085391 7826749 (getFixed cutBlock22 284),
   later 94085408 rank94085407,
   later 94085425 rank94085424, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope17 : 5439831 ≤ (step 17)^[850] 1 :=
  certified values17 (fromRanks 17 values17 (by decide +kernel) (allRanks_sound counts17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private def values18 : List ℕ := [175122,381197,610242,873260,1164348,1489248,1841013,2109824,2423823,2754103,3039626,3351245,3725934,4043090,4384455,4728816,5094725,5439831,5749096,5914513,6078850,6326836,6615541,6624870,6638933,6660106,6692052,6740248,6812983,6922758,7088402,7338324,7525341,7555918,7601988,7671585,7776466,7934833,8173752,8297560,8340556,8405469,8503355,8651039,8873807,8952790,9057901,9216325,9416325,9510853,9653468,9834819,9919270,10046587,10210545,10285902,10399579,10546567,10613448,10714447,10845642,10904996,10994512,11110892,11125510,11147637,11181025,11231334,11307167,11408567,11429404,11460830,11508196,11579667,11648356,11686527,11744070,11820420,11853970,11904596,11971929,12001446,12045968,12104940,12130697,12169634,12221413,12244145,12278497,12323951,12343770,12373659,12413860,12431276,12457548,12492602,12507757,12530564,12561276,12574443,12594302,12621407,12633041,12650572,12674046,12684268,12699674,12720228,12729134,12742530,12760518,12768275,12779971,12795600,12802294,12812304,12825988,12831720,12840327,12852294,12857350,12864961,12875159,12879610,12886377,12895231,12899108,12904967,12912844,12913819,12915298,12917520,12920868,12925885,12932412,12933707,12935643,12938601,12943050,12947827,12950257,12953929,12958717,12960848,12964080,12968340,12970160,12972907,12976705,12978307,12980730,12983933,12985337,12987453,12990261,12991453,12993269,12995745,12996783,12998352,13000610,13001585,13003063,13004928,13005773,13007044,13008738,13009461,13010558,13012024,13012658,13013607,13014929,13015485,13016320,13017494,13017988,13018740,13019752,13020164,13020803,13021686,13022041,13022574,13023360,13023675,13024152,13024857,13025152,13025593,13026105,13026352,13026729,13027240,13027448,13027753,13028229,13028409,13028683,13029087,13029254,13029493,13029802,13029935,13030135,13030417,13030539,13030709,13030939,13031058,13031238,13031411,13031496,13031627,13031820,13031893,13032006,13032170,13032243,13032356,13032485,13032550,13032652,13032783,13032846,13032938,13033061,13033109,13033180,13033290,13033333,13033401,13033499,13033545,13033612,13033695,13033732,13033792,13033872,13033912,13033972,13034051,13034092,13034155,13034218,13034247,13034292,13034355,13034361,13034371,13034388,13034411,13034446,13034494,13034544,13034565,13034598,13034654,13034673,13034701,13034744,13034758,13034771,13034788,13034812,13034827,13034837,13034856,13034882,13034887,13034893,13034902,13034919,13034926,13034935,13034948,13034952,13034958,13034967,13034972,13034976,13034977,13034979,13034981,13034983,13034984,13034985,13034986,13034988,13034991,13034992,13034995,13034999,13035001,13035002,13035004,13035005,13035007,13035008,13035009,13035012,13035014,13035016,13035017,13035018,13035021,13035024,13035026,13035027,13035028,13035030,13035033,13035035,13035037,13035042,13035051,13035054,13035061,13035070,13035081,13035083,13035084,13035087,13035092,13035097,13035101,13035107,13035115,13035120,13035126,13035139,13035146,13035152,13035164,13035166,13035168,13035172,13035180,13035191,13035204,13035221,13035225,13035233,13035251,13035259,13035268,13035280,13035288,13035298,13035317,13035333,13035344,13035357,13035378,13035390,13035394,13035401,13035410,13035425,13035431,13035435,13035443,13035455,13035460,13035469,13035481,13035484,13035491,13035506,13035518,13035525,13035536,13035547,13035549,13035552,13035557,13035568,13035584,13035590,13035597,13035608,13035610,13035612,13035614,13035615,13035617]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private theorem counts18 : AllRanks (requirements 18 1 values18) :=
  ⟨later 2930497 rank2382790,
   later 6082675 rank5506102,
   later 9792025 rank9125526,
   up15347494 13914835 1128025 (getFixed cutBlock3 5),
   up19749382 18649159 1520123 (getFixed cutBlock4 6),
   up24354134 23888743 1955460 (getFixed cutBlock5 15),
   up29796694 29736943 2442540 (getFixed cutBlock7 18),
   up39826983 36068713 2970646 (getFixed cutBlock8 6),
   later 40907311 rank39826983,
   up48501284 46559293 3847213 (getFixed cutBlock11 0),
   up56228668 52504333 4344492 (getFixed cutBlock12 6),
   later 57643747 rank56228668,
   later 63252889 rank62939180,
   later 69997291 rank68646335,
   up77408101 75706099 6286922 (getFixed cutBlock18 1),
   up83315448 81850669 6801672 (getFixed cutBlock19 8),
   up88591160 88049167 7321010 (getFixed cutBlock20 30),
   later 94635529 rank94085424,
   up102819660 100847437 8393339 (getFixed cutBlock24 0),
   later 106414207 rank102819660,
   up115796436 109391713 9109653 (getFixed cutBlock26 0),
   up115796436 112349779 9357639 (getFixed cutBlock26 4),
   later 116813527 rank115796436,
   up132752131 122010217 10167203 (getFixed cutBlock29 0),
   up132752131 122178139 10181266 (getFixed cutBlock29 1),
   up132752131 122431273 10202439 (getFixed cutBlock29 2),
   up132752131 122812387 10234385 (getFixed cutBlock29 4),
   up132752131 123387415 10282581 (getFixed cutBlock29 5),
   up132752131 124254943 10355316 (getFixed cutBlock29 7),
   up132752131 125564173 10465091 (getFixed cutBlock29 9),
   up132752131 127540123 10630735 (getFixed cutBlock30 1),
   up132752131 130521715 10880657 (getFixed cutBlock31 0),
   later 135020311 rank132752131,
   up147234121 138386617 11539891 (getFixed cutBlock32 3),
   up147234121 138937003 11585961 (getFixed cutBlock33 0),
   up147234121 139766263 11655558 (getFixed cutBlock33 2),
   up147234121 141019009 11760439 (getFixed cutBlock33 4),
   up147234121 142906867 11918806 (getFixed cutBlock34 1),
   up147234121 145757473 12157725 (getFixed cutBlock34 5),
   later 150058015 rank147234121,
   up159591588 152286559 12704817 (getFixed cutBlock36 1),
   up159591588 153060487 12769730 (getFixed cutBlock36 2),
   up159591588 154228921 12867616 (getFixed cutBlock36 5),
   up159591588 155990869 13015300 (getFixed cutBlock37 0),
   up159591588 158649181 13238068 (getFixed cutBlock37 4),
   later 162659005 rank159591588,
   up168357858 164080699 13693347 (getFixed cutBlock39 0),
   up168357858 165972697 13851771 (getFixed cutBlock39 3),
   later 168824329 rank168357858,
   up176289900 172424329 14392646 (getFixed cutBlock41 0),
   up176289900 174125833 14535261 (getFixed cutBlock41 3),
   later 176692903 rank176289900,
   up183436296 179957221 15024085 (getFixed cutBlock42 4),
   up183436296 181477339 15151402 (getFixed cutBlock43 2),
   later 183769045 rank183436296,
   up189831444 186720289 15590672 (getFixed cutBlock44 2),
   up189831444 188076715 15704349 (getFixed cutBlock44 4),
   later 190122901 rank189831444,
   up195537822 192768685 16097372 (getFixed cutBlock45 4),
   up195537822 193972543 16198371 (getFixed cutBlock46 1),
   later 195790525 rank195537822,
   up200609448 198152035 16548441 (getFixed cutBlock47 0),
   up200609448 199220407 16637957 (getFixed cutBlock47 2),
   later 200831695 rank200609448,
   up206304608 202926535 16948416 (getFixed cutBlock48 1),
   up206304608 203189659 16970543 (getFixed cutBlock48 2),
   up206304608 203587945 17003931 (getFixed cutBlock48 4),
   up206304608 204188929 17054240 (getFixed cutBlock48 5),
   up206304608 205094491 17130073 (getFixed cutBlock48 7),
   later 206459485 rank206304608,
   up210898140 208284685 17397300 (getFixed cutBlock49 3),
   up210898140 208659751 17428726 (getFixed cutBlock49 4),
   up210898140 209225419 17476092 (getFixed cutBlock49 6),
   up210898140 210078007 17547563 (getFixed cutBlock50 0),
   later 211364485 rank210898140,
   up214199592 212600887 17758941 (getFixed cutBlock50 4),
   up214199592 213287965 17816484 (getFixed cutBlock50 6),
   later 214323739 rank214199592,
   up217106646 215698039 18018350 (getFixed cutBlock51 2),
   up217106646 216301939 18068976 (getFixed cutBlock51 4),
   later 217213207 rank217106646,
   up219661494 218425201 18246859 (getFixed cutBlock52 0),
   up219661494 218956507 18291381 (getFixed cutBlock52 1),
   later 219757903 rank219661494,
   up221901216 220819399 18447282 (getFixed cutBlock52 5),
   up221901216 221283025 18486219 (getFixed cutBlock52 8),
   later 221983891 rank221901216,
   up223867464 222915913 18622954 (getFixed cutBlock53 0),
   up223867464 223325089 18657306 (getFixed cutBlock53 1),
   later 223943425 rank223867464,
   up225598632 224761597 18777627 (getFixed cutBlock53 5),
   up225598632 225118339 18807516 (getFixed cutBlock53 6),
   later 225656341 rank225598632,
   up227111748 226379959 18913171 (getFixed cutBlock53 9),
   up227111748 226693447 18939443 (getFixed cutBlock54 0),
   later 227166343 rank227111748,
   up228436170 227797315 19031881 (getFixed cutBlock54 3),
   up228436170 228070105 19054688 (getFixed cutBlock54 4),
   later 228480631 rank228436170,
   up229593894 229033447 19135422 (getFixed cutBlock54 7),
   up229593894 229270453 19155281 (getFixed cutBlock54 8),
   later 229627915 rank229593894,
   up230605566 230115805 19226120 (getFixed cutBlock54 11),
   up230605566 230325217 19243651 (getFixed cutBlock54 12),
   later 230640775 rank230605566,
   up231492192 231063307 19305466 (getFixed cutBlock55 0),
   up231492192 231247303 19320872 (getFixed cutBlock55 1),
   later 231524611 rank231492192,
   up232269774 231894583 19375119 (getFixed cutBlock55 4),
   up232269774 232054891 19388515 (getFixed cutBlock55 5),
   later 232296019 rank232269774,
   up232945422 232619803 19435831 (getFixed cutBlock55 7),
   up232945422 232759429 19447527 (getFixed cutBlock55 8),
   later 232969957 rank232945422,
   up233534814 233251279 19488734 (getFixed cutBlock55 11),
   up233534814 233371771 19498744 (getFixed cutBlock55 12),
   later 233551951 rank233534814,
   up234044178 233798263 19534479 (getFixed cutBlock55 14),
   up234044178 233901439 19543086 (getFixed cutBlock55 16),
   later 234056365 rank234044178,
   up234485016 234271771 19574125 (getFixed cutBlock55 18),
   up234485016 234362779 19581736 (getFixed cutBlock55 19),
   later 234499777 rank234485016,
   up234868542 234683341 19608549 (getFixed cutBlock55 21),
   up234868542 234763459 19615316 (getFixed cutBlock55 22),
   later 234885265 rank234868542,
   up235208724 235044637 19638889 (getFixed cutBlock56 0),
   up235208724 235114423 19644748 (getFixed cutBlock56 2),
   later 235219885 rank235208724,
   up235583874 235361671 19665451 (getFixed cutBlock56 4),
   up235583874 235379221 19666930 (getFixed cutBlock56 5),
   up235583874 235405843 19669152 (getFixed cutBlock56 6),
   up235583874 235445839 19672500 (getFixed cutBlock56 7),
   up235583874 235506103 19677517 (getFixed cutBlock56 8),
   later 235596409 rank235583874,
   up235882968 235713895 19694938 (getFixed cutBlock56 10),
   up235882968 235737205 19696874 (getFixed cutBlock56 11),
   up235882968 235772053 19699832 (getFixed cutBlock56 12),
   up235882968 235825297 19704281 (getFixed cutBlock56 13),
   later 235905379 rank235882968,
   up236092452 235991365 19718139 (getFixed cutBlock56 16),
   up236092452 236035105 19721811 (getFixed cutBlock56 17),
   later 236101201 rank236092452,
   up236277024 236187385 19734647 (getFixed cutBlock56 19),
   up236277024 236225743 19737879 (getFixed cutBlock56 20),
   later 236283919 rank236277024,
   up236438826 236360599 19749158 (getFixed cutBlock56 22),
   up236438826 236393359 19751905 (getFixed cutBlock56 23),
   later 236442805 rank236438826,
   up236577894 236511169 19761709 (getFixed cutBlock56 25),
   up236577894 236540005 19764132 (getFixed cutBlock56 26),
   later 236583619 rank236577894,
   up236700528 236641273 19772636 (getFixed cutBlock56 28),
   up236700528 236666545 19774752 (getFixed cutBlock56 29),
   later 236704633 rank236700528,
   up236806008 236755177 19782145 (getFixed cutBlock56 31),
   up236806008 236776633 19783961 (getFixed cutBlock56 32),
   later 236809321 rank236806008,
   up236899230 236853889 19790436 (getFixed cutBlock56 34),
   up236899230 236872573 19792005 (getFixed cutBlock56 35),
   later 236900815 rank236899230,
   up236981130 236941459 19797799 (getFixed cutBlock56 37),
   up236981130 236959009 19799277 (getFixed cutBlock56 38),
   later 236985613 rank236981130,
   up237054444 237019183 19804338 (getFixed cutBlock56 41),
   up237054444 237034393 19805609 (getFixed cutBlock56 42),
   later 237057271 rank237054444,
   up237118452 237087763 19810072 (getFixed cutBlock56 44),
   up237118452 237100777 19811169 (getFixed cutBlock56 45),
   later 237120523 rank237118452,
   up237173946 237146911 19815035 (getFixed cutBlock56 47),
   up237173946 237158323 19815984 (getFixed cutBlock56 48),
   later 237175405 rank237173946,
   up237222978 237199201 19819424 (getFixed cutBlock56 50),
   up237222978 237209209 19820259 (getFixed cutBlock56 51),
   later 237224239 rank237222978,
   up237266592 237245371 19823297 (getFixed cutBlock56 53),
   up237266592 237254263 19824049 (getFixed cutBlock56 54),
   later 237267799 rank237266592,
   up237304068 237286015 19826695 (getFixed cutBlock56 56),
   up237304068 237293431 19827334 (getFixed cutBlock56 57),
   later 237304933 rank237304068,
   up237336414 237320827 19829622 (getFixed cutBlock56 59),
   up237336414 237327217 19830155 (getFixed cutBlock56 60),
   later 237336811 rank237336414,
   up237364746 237350959 19832153 (getFixed cutBlock56 62),
   up237364746 237356629 19832630 (getFixed cutBlock56 63),
   later 237365215 rank237364746,
   up237389442 237377905 19834425 (getFixed cutBlock56 65),
   up237389442 237383215 19834866 (getFixed cutBlock56 66),
   later 237391153 rank237389442,
   up237410736 237400369 19836290 (getFixed cutBlock56 68),
   up237410736 237404815 19836667 (getFixed cutBlock56 69),
   later 237411601 rank237410736,
   up237430050 237420799 19838005 (getFixed cutBlock56 71),
   up237430050 237424543 19838310 (getFixed cutBlock56 72),
   up237430050 237430033 19838786 (getFixed cutBlock56 73),
   up237446772 237438601 19839509 (getFixed cutBlock56 75),
   up237446772 237441841 19839783 (getFixed cutBlock56 76),
   later 237446773 rank237446772,
   up237460668 237454045 19840809 (getFixed cutBlock56 78),
   up237460668 237457051 19841048 (getFixed cutBlock56 79),
   later 237461353 rank237460668,
   up237472602 237466915 19841872 (getFixed cutBlock56 81),
   up237472602 237469309 19842072 (getFixed cutBlock56 82),
   later 237472909 rank237472602,
   up237483006 237477985 19842802 (getFixed cutBlock56 84),
   up237483006 237480181 19842972 (getFixed cutBlock56 85),
   later 237483241 rank237483006,
   up237491628 237487381 19843574 (getFixed cutBlock56 87),
   up237491628 237489523 19843754 (getFixed cutBlock56 88),
   later 237492763 rank237491628,
   up237499782 237495877 19844294 (getFixed cutBlock56 90),
   up237499782 237497407 19844425 (getFixed cutBlock56 91),
   up237499782 237499765 19844618 (getFixed cutBlock56 92),
   up237506496 237503239 19844900 (getFixed cutBlock56 94),
   up237506496 237504553 19845013 (getFixed cutBlock56 95),
   later 237506587 rank237506496,
   up237512508 237509539 19845442 (getFixed cutBlock56 97),
   up237512508 237510853 19845555 (getFixed cutBlock56 98),
   later 237512887 rank237512508,
   up237517926 237515209 19845917 (getFixed cutBlock56 100),
   up237517926 237516379 19846019 (getFixed cutBlock56 101),
   later 237518215 rank237517926,
   up237523164 237520573 19846376 (getFixed cutBlock56 103),
   up237523164 237521707 19846468 (getFixed cutBlock56 104),
   later 237523363 rank237523164,
   up237527718 237525577 19846795 (getFixed cutBlock56 106),
   up237527718 237526441 19846866 (getFixed cutBlock56 107),
   later 237527719 rank237527718,
   up237531570 237529699 19847133 (getFixed cutBlock56 109),
   up237531570 237530473 19847201 (getFixed cutBlock56 110),
   later 237531697 rank237531570,
   up237535224 237533461 19847459 (getFixed cutBlock56 112),
   up237535224 237534289 19847526 (getFixed cutBlock56 113),
   later 237535495 rank237535224,
   up237538626 237536989 19847747 (getFixed cutBlock56 115),
   up237538626 237537655 19847807 (getFixed cutBlock56 116),
   later 237538735 rank237538626,
   up237541812 237540175 19848022 (getFixed cutBlock56 118),
   up237541812 237540895 19848082 (getFixed cutBlock56 119),
   later 237541975 rank237541812,
   up237544944 237543397 19848296 (getFixed cutBlock56 121),
   up237544944 237544135 19848359 (getFixed cutBlock56 122),
   later 237545269 rank237544944,
   up237547608 237546403 19848536 (getFixed cutBlock56 124),
   up237547608 237546925 19848581 (getFixed cutBlock56 125),
   later 237547735 rank237547608,
   up237551172 237548869 19848755 (getFixed cutBlock56 127),
   up237551172 237548977 19848765 (getFixed cutBlock56 128),
   up237551172 237549157 19848782 (getFixed cutBlock56 129),
   up237551172 237549463 19848805 (getFixed cutBlock56 130),
   up237551172 237549877 19848840 (getFixed cutBlock56 131),
   up237551172 237550507 19848888 (getFixed cutBlock56 132),
   later 237551371 rank237551172,
   up237553278 237552271 19849032 (getFixed cutBlock56 134),
   up237553278 237552649 19849065 (getFixed cutBlock56 135),
   up237553278 237553243 19849121 (getFixed cutBlock56 136),
   up237555294 237554251 19849204 (getFixed cutBlock56 138),
   up237555294 237554593 19849232 (getFixed cutBlock56 139),
   up237555294 237555097 19849275 (getFixed cutBlock56 140),
   later 237555871 rank237555294,
   up237556878 237556123 19849362 (getFixed cutBlock56 142),
   up237556878 237556357 19849379 (getFixed cutBlock56 143),
   up237556878 237556663 19849403 (getFixed cutBlock56 144),
   later 237557095 rank237556878,
   up237557814 237557365 19849461 (getFixed cutBlock56 146),
   up237557814 237557545 19849480 (getFixed cutBlock56 147),
   later 237557887 rank237557814,
   up237558750 237558355 19849549 (getFixed cutBlock56 149),
   up237558750 237558445 19849555 (getFixed cutBlock56 150),
   up237558750 237558553 19849564 (getFixed cutBlock56 151),
   up237558750 237558715 19849581 (getFixed cutBlock56 152),
   up237559290 237559021 19849606 (getFixed cutBlock56 154),
   up237559290 237559147 19849615 (getFixed cutBlock56 155),
   later 237559309 rank237559290,
   up237559758 237559543 19849649 (getFixed cutBlock56 157),
   up237559758 237559615 19849655 (getFixed cutBlock56 158),
   up237559758 237559723 19849664 (getFixed cutBlock56 159),
   up237559938 237559885 19849679 (getFixed cutBlock56 161),
   later 237559975 rank237559938,
   up237560118 237560047 19849690 (getFixed cutBlock56 163),
   up237560118 237560065 19849692 (getFixed cutBlock56 164),
   up237560118 237560101 19849694 (getFixed cutBlock56 165),
   later 237560137 rank237560118,
   up237560262 237560173 19849702 (getFixed cutBlock56 167),
   up237560262 237560191 19849703 (getFixed cutBlock56 168),
   up237560262 237560209 19849704 (getFixed cutBlock56 169),
   up237560262 237560227 19849706 (getFixed cutBlock56 170),
   later 237560263 rank237560262,
   up237560442 237560317 19849713 (getFixed cutBlock56 172),
   up237560442 237560335 19849716 (getFixed cutBlock56 173),
   up237560442 237560389 19849720 (getFixed cutBlock56 174),
   later 237560461 rank237560442,
   up237560568 237560497 19849727 (getFixed cutBlock56 176),
   up237560568 237560515 19849729 (getFixed cutBlock56 177),
   up237560568 237560551 19849730 (getFixed cutBlock56 178),
   later 237560569 rank237560568,
   up237560658 237560605 19849738 (getFixed cutBlock56 180),
   up237560658 237560623 19849739 (getFixed cutBlock56 181),
   up237560658 237560641 19849742 (getFixed cutBlock56 182),
   later 237560695 rank237560658,
   later 237560731 rank237560730,
   up237560856 237560767 19849753 (getFixed cutBlock56 185),
   up237560856 237560785 19849754 (getFixed cutBlock56 186),
   up237560856 237560803 19849757 (getFixed cutBlock56 187),
   later 237560857 rank237560856,
   up237561018 237560911 19849767 (getFixed cutBlock56 189),
   up237561018 237560947 19849768 (getFixed cutBlock56 190),
   up237561018 237560965 19849769 (getFixed cutBlock56 191),
   up237561018 237560983 19849771 (getFixed cutBlock56 192),
   later 237561019 rank237561018,
   up237561234 237561073 19849779 (getFixed cutBlock56 194),
   up237561234 237561109 19849781 (getFixed cutBlock56 195),
   up237561234 237561145 19849786 (getFixed cutBlock56 196),
   later 237561235 rank237561234,
   up237561774 237561397 19849812 (getFixed cutBlock56 198),
   up237561774 237561451 19849819 (getFixed cutBlock56 199),
   up237561774 237561577 19849828 (getFixed cutBlock56 200),
   up237561774 237561739 19849839 (getFixed cutBlock56 201),
   later 237561937 rank237561774,
   up237562098 237561973 19849853 (getFixed cutBlock56 203),
   up237562098 237561991 19849856 (getFixed cutBlock56 204),
   up237562098 237562045 19849861 (getFixed cutBlock56 205),
   later 237562135 rank237562098,
   up237562368 237562225 19849878 (getFixed cutBlock56 207),
   up237562368 237562297 19849884 (getFixed cutBlock56 208),
   later 237562405 rank237562368,
   up237562746 237562549 19849908 (getFixed cutBlock56 210),
   up237562746 237562639 19849914 (getFixed cutBlock56 211),
   later 237562747 rank237562746,
   up237563232 237562981 19849947 (getFixed cutBlock56 213),
   up237563232 237563107 19849953 (getFixed cutBlock56 214),
   up237563232 237563215 19849965 (getFixed cutBlock56 215),
   up237564150 237563431 19849987 (getFixed cutBlock56 217),
   up237564150 237563467 19849989 (getFixed cutBlock56 218),
   up237564150 237563503 19849993 (getFixed cutBlock56 219),
   up237564150 237563575 19850001 (getFixed cutBlock56 220),
   up237564150 237563719 19850012 (getFixed cutBlock56 221),
   up237564150 237563917 19850025 (getFixed cutBlock56 222),
   later 237564151 rank237564150,
   up237564726 237564457 19850069 (getFixed cutBlock56 224),
   up237564726 237564529 19850077 (getFixed cutBlock56 225),
   up237564726 237564673 19850095 (getFixed cutBlock56 226),
   up237565374 237564997 19850122 (getFixed cutBlock56 228),
   up237565374 237565141 19850131 (getFixed cutBlock56 229),
   up237565374 237565303 19850143 (getFixed cutBlock56 230),
   later 237565519 rank237565374,
   up237566040 237565663 19850178 (getFixed cutBlock56 232),
   up237566040 237565843 19850197 (getFixed cutBlock56 233),
   later 237566185 rank237566040,
   up237567030 237566473 19850250 (getFixed cutBlock56 235),
   up237567030 237566671 19850263 (getFixed cutBlock56 236),
   up237567030 237566905 19850284 (getFixed cutBlock56 237),
   later 237567283 rank237567030,
   up237567930 237567499 19850333 (getFixed cutBlock56 239),
   up237567930 237567571 19850340 (getFixed cutBlock56 240),
   up237567930 237567697 19850349 (getFixed cutBlock56 241),
   up237567930 237567859 19850364 (getFixed cutBlock56 242),
   later 237568129 rank237567930,
   up237568506 237568237 19850393 (getFixed cutBlock56 244),
   up237568506 237568309 19850401 (getFixed cutBlock56 245),
   up237568506 237568453 19850413 (getFixed cutBlock56 246),
   up237569010 237568669 19850432 (getFixed cutBlock56 248),
   up237569010 237568759 19850441 (getFixed cutBlock56 249),
   up237569010 237568921 19850453 (getFixed cutBlock56 250),
   later 237569137 rank237569010,
   up237569460 237569191 19850473 (getFixed cutBlock56 252),
   up237569460 237569317 19850488 (getFixed cutBlock56 253),
   later 237569587 rank237569460,
   up237570072 237569803 19850528 (getFixed cutBlock56 255),
   up237570072 237569929 19850539 (getFixed cutBlock56 256),
   later 237570127 rank237570072,
   up237570684 237570325 19850576 (getFixed cutBlock56 258),
   up237570684 237570361 19850579 (getFixed cutBlock56 259),
   up237570684 237570415 19850584 (getFixed cutBlock56 260),
   up237570684 237570505 19850595 (getFixed cutBlock56 261),
   later 237570703 rank237570684,
   up237571224 237570991 19850633 (getFixed cutBlock56 263),
   up237571224 237571099 19850640 (getFixed cutBlock56 264),
   later 237571225 rank237571224,
   up237571548 237571423 19850663 (getFixed cutBlock56 266),
   up237571548 237571459 19850665 (getFixed cutBlock56 267),
   up237571548 237571495 19850667 (getFixed cutBlock56 268),
   up237571548 237571531 19850668 (getFixed cutBlock56 269),
   later 237571549 rank237571548, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=
  certified values18 (fromRanks 18 values18 (by decide +kernel) (allRanks_sound counts18))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private def values19 : List ℕ := [279705,610242,991722,1452298,1868322,2417493,2916417,3451840,4043090,4705780,5415701,5914513,6615541,7290313,7923205,8550681,9278686,9968722,10688085,11408567,12147180,12899469,13170856,13602513,14289359,14494414,14820603,15339286,15822333,16081817,16494476,17150530,17385599,17759244,18353214,18536926,18828861,19292739,19597849,19805130,20134710,20658188,20830955,21105417,21541435,21693351,21867139,22143091,22581368,22719487,22938779,23286907,23458128,23601696,23829535,24191428,24301595,24476483,24754095,24921258,25038530,25224785,25520422,25608178,25747462,25968490,26118832,26213329,26363185,26600968,26668734,26776127,26946572,27087751,27163714,27284292,27475454,27529965,27616433,27753644,27866423,27927396,28024137,28177559,28221076,28290080,28399556,28489580,28537925,28614631,28736324,28770591,28825002,28911275,28985651,29024046,29084912,29181392,29207952,29250064,29316819,29379879,29410151,29458210,29534427,29555156,29588074,29640239,29691620,29715558,29753509,29813760,29830176,29856211,29897490,29937303,29956131,29986015,30033443,30046256,30066560,30098773,30131083,30145919,30169424,30206677,30216724,30232617,30257825,30283550,30295223,30313774,30343110,30350992,30363503,30383323,30403508,30412732,30427326,30450452,30456874,30467055,30483119,30497904,30505087,30516431,30534448,30539124,30546561,30558343,30572341,30577927,30586817,30600873,30604562,30610394,30619605,30630335,30634741,30641739,30652776,30655828,30660653,30668341,30675616,30679028,30684444,30693045,30695320,30698903,30704636,30711117,30713886,30718277,30725195,30727131,30730214,30735123,30738742,30740848,30744190,30749458,30750848,30753069,30756558,30760159,30761742,30764254,30768230,30769296,30771009,30773737,30776649,30777976,30780048,30783337,30784317,30785868,30788328,30790006,30791027,30792654,30795254,30795941,30797022,30798720,30800679,30801473,30802758,30804781,30805286,30806106,30807434,30809073,30809699,30810687,30812262,30812688,30813354,30814392,30815613,30816151,30816994,30818330,30818787,30819515,30820675,30821019,30821565,30822443,30823073,30823450,30824028,30824951,30825185,30825560,30826154,30826919,30827235,30827736,30828519,30828816,30829283,30830005,30830245,30830621,30831212,30831371,30831622,30832014,30832427,30832615,30832912,30833374,30833498,30833684,30833994,30834363,30834500,30834711,30835048,30835150,30835313,30835548,30835801,30835917,30836102,30836388,30836474,30836607,30836815,30836925,30837009,30837135,30837338,30837407,30837514,30837683,30837815,30837875,30837968,30838122,30838203,30838262,30838350,30838490,30838532,30838568,30838625,30838718,30838822,30838881,30838965,30839093,30839125,30839169,30839240,30839313,30839350,30839410,30839497,30839527,30839565,30839639,30839682,30839729,30839803,30839864,30839902,30839965,30840039,30840061,30840103,30840170,30840190,30840215,30840260,30840332,30840353,30840384,30840432,30840489,30840516,30840564,30840608,30840626,30840650,30840687,30840702,30840716,30840739,30840781,30840792,30840808,30840834,30840868,30840876,30840888,30840908,30840931,30840935,30840944,30840961,30840977,30840980,30840985,30840990,30841000,30841016,30841036,30841042,30841047,30841054,30841066,30841075,30841084,30841095,30841108,30841117,30841129,30841139,30841145,30841155,30841170,30841174,30841181,30841195,30841203,30841204,30841206,30841210,30841215,30841221,30841232,30841235,30841236,30841238,30841242,30841248,30841252,30841254,30841257,30841262,30841269,30841280,30841284,30841290,30841298,30841300,30841304,30841305,30841306,30841310,30841311]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private theorem counts19 : AllRanks (requirements 19 1 values19) :=
  ⟨up5506102 4252662 336221 (getFixed cutBlock1 0),
   later 9567038 rank9125526,
   later 15847241 rank15347494,
   later 23095361 rank23068374,
   later 31846305 rank30179286,
   up39826983 39750761 3278315 (getFixed cutBlock9 2),
   later 50185010 rank48501284,
   up62939180 59664566 4943573 (getFixed cutBlock14 3),
   later 69837603 rank68646335,
   later 81071353 rank80662054,
   later 93662463 rank93643203,
   later 107150962 rank102819660,
   later 116628390 rank115796436,
   up132752131 129947922 10832646 (getFixed cutBlock30 4),
   up147234121 142768590 11907178 (getFixed cutBlock34 0),
   up159591588 154793538 12914942 (getFixed cutBlock36 6),
   up168357858 166715582 13914132 (getFixed cutBlock39 4),
   up183436296 180547677 15073537 (getFixed cutBlock43 0),
   up195537822 193658361 16172009 (getFixed cutBlock46 0),
   later 207326258 rank206304608,
   up221901216 221015416 18463765 (getFixed cutBlock52 6),
   up235208724 235049063 19639250 (getFixed cutBlock56 1),
   up264129227 249342554 20836451 (getFixed cutBlock59 1),
   up264129227 254498907 21268108 (getFixed cutBlock60 2),
   up264129227 262700390 21954954 (getFixed cutBlock62 2),
   up291614703 275750464 23047476 (getFixed cutBlock65 2),
   up291614703 279646509 23373665 (getFixed cutBlock66 2),
   up291614703 285844100 23892348 (getFixed cutBlock68 0),
   later 295699077 rank291614703,
   up317792219 304876970 25485646 (getFixed cutBlock72 2),
   up317792219 309807166 25898305 (getFixed cutBlock73 3),
   up317792219 317647687 26554359 (getFixed cutBlock75 2),
   up342505158 330112713 27597307 (getFixed cutBlock78 2),
   up342505158 334579024 27970952 (getFixed cutBlock79 3),
   up342505158 341678279 28564922 (getFixed cutBlock81 1),
   up365648279 352963709 29508908 (getFixed cutBlock84 0),
   up365648279 356454237 29800843 (getFixed cutBlock84 4),
   up365648279 362001002 30264721 (getFixed cutBlock86 1),
   later 370814684 rank365648279,
   up387169636 376611774 31486704 (getFixed cutBlock89 3),
   up387169636 380550113 31816284 (getFixed cutBlock90 2),
   up387169636 386812133 32339762 (getFixed cutBlock92 0),
   up407074454 396758215 33171295 (getFixed cutBlock94 2),
   up407074454 400040788 33445757 (getFixed cutBlock95 1),
   up407074454 405255566 33881775 (getFixed cutBlock96 2),
   later 413539908 rank407074454,
   up425382132 416426312 34815609 (getFixed cutBlock99 1),
   up425382132 419728284 35091561 (getFixed cutBlock100 0),
   up425382132 424971372 35529838 (getFixed cutBlock101 1),
   up442136883 433298635 36225811 (getFixed cutBlock103 1),
   up442136883 435922896 36445103 (getFixed cutBlock103 4),
   up442136883 440089444 36793231 (getFixed cutBlock104 3),
   later 446703876 rank442136883,
   up457419172 449957075 37618001 (getFixed cutBlock107 1),
   up457419172 452684867 37845840 (getFixed cutBlock107 4),
   up457419172 457013808 38207733 (getFixed cutBlock108 3),
   up471306557 463889775 38782178 (getFixed cutBlock110 2),
   up471306557 465982948 38957066 (getFixed cutBlock111 0),
   up471306557 469305820 39234678 (getFixed cutBlock111 4),
   later 474580448 rank471306557,
   up483887331 477756545 39940629 (getFixed cutBlock113 3),
   up483887331 479984713 40126884 (getFixed cutBlock114 1),
   up483887331 483523558 40422521 (getFixed cutBlock115 1),
   up495253264 489140661 40891639 (getFixed cutBlock116 2),
   up495253264 490808025 41030923 (getFixed cutBlock117 0),
   up495253264 493454421 41251951 (getFixed cutBlock117 3),
   later 497653953 rank495253264,
   up505498615 500510451 41841354 (getFixed cutBlock119 1),
   up505498615 502305894 41991210 (getFixed cutBlock119 4),
   up505498615 505153158 42228993 (getFixed cutBlock120 1),
   up514690397 509671035 42606261 (getFixed cutBlock121 2),
   up514690397 510958589 42713654 (getFixed cutBlock121 4),
   up514690397 512999056 42884099 (getFixed cutBlock122 1),
   later 516237511 rank514690397,
   up522929443 518919912 43378602 (getFixed cutBlock123 2),
   up522929443 520363209 43499180 (getFixed cutBlock124 0),
   up522929443 522654191 43690342 (getFixed cutBlock124 3),
   up530314458 526286269 43993694 (getFixed cutBlock125 1),
   up530314458 527321978 44080162 (getFixed cutBlock125 3),
   up530314458 528964870 44217373 (getFixed cutBlock126 0),
   later 531571879 rank530314458,
   up536927180 533714680 44614046 (getFixed cutBlock127 0),
   up536927180 534873167 44710787 (getFixed cutBlock127 3),
   up536927180 536711246 44864209 (getFixed cutBlock127 5),
   up542842602 539626264 45107563 (getFixed cutBlock128 3),
   up542842602 540453087 45176567 (getFixed cutBlock128 5),
   up542842602 541764163 45286043 (getFixed cutBlock129 0),
   later 543844207 rank542842602,
   up548112499 545554663 45602387 (getFixed cutBlock130 0),
   up548112499 546473218 45679093 (getFixed cutBlock130 2),
   up548112499 547930632 45800786 (getFixed cutBlock130 4),
   up552817830 550242799 45993856 (getFixed cutBlock131 0),
   up552817830 550893872 46048267 (getFixed cutBlock131 2),
   up552817830 551927681 46134540 (getFixed cutBlock131 4),
   later 553566868 rank552817830,
   up557019148 554980012 46389358 (getFixed cutBlock132 1),
   up557019148 555709517 46450224 (getFixed cutBlock132 2),
   up557019148 556865971 46546704 (getFixed cutBlock132 5),
   up560758652 558699091 46699796 (getFixed cutBlock133 0),
   up560758652 559203731 46741908 (getFixed cutBlock133 2),
   up560758652 560003859 46808663 (getFixed cutBlock133 4),
   later 561272204 rank560758652,
   up564085533 562470344 47014522 (getFixed cutBlock134 0),
   up564085533 563045512 47062581 (getFixed cutBlock134 1),
   up564085533 563958633 47138798 (getFixed cutBlock134 3),
   up567041515 565406756 47259644 (getFixed cutBlock134 7),
   up567041515 565800607 47292562 (getFixed cutBlock134 8),
   up567041515 566426049 47344727 (getFixed cutBlock135 0),
   later 567417184 rank567041515,
   up569667809 568393423 47508996 (getFixed cutBlock135 4),
   up569667809 568848245 47546947 (getFixed cutBlock135 5),
   up569667809 569569314 47607198 (getFixed cutBlock135 7),
   up571997893 570714083 47702619 (getFixed cutBlock136 0),
   up571997893 571025987 47728654 (getFixed cutBlock136 1),
   up571997893 571520652 47769933 (getFixed cutBlock136 3),
   later 572304953 rank571997893,
   up574065720 573061400 47898554 (getFixed cutBlock136 6),
   up574065720 573419132 47928438 (getFixed cutBlock136 7),
   up574065720 573986928 47975866 (getFixed cutBlock136 9),
   up575904464 574888060 48051026 (getFixed cutBlock137 0),
   up575904464 575131507 48071330 (getFixed cutBlock137 1),
   up575904464 575517283 48103543 (getFixed cutBlock137 2),
   later 576129330 rank575904464,
   up577535082 576743220 48205962 (getFixed cutBlock137 6),
   up577535082 577025104 48229467 (getFixed cutBlock137 7),
   up577535082 577471699 48266720 (getFixed cutBlock137 8),
   up578980811 578179506 48325769 (getFixed cutBlock137 11),
   up578980811 578370399 48341662 (getFixed cutBlock137 12),
   up578980811 578672366 48366870 (getFixed cutBlock137 13),
   later 579151318 rank578980811,
   up580263311 579640093 48447575 (getFixed cutBlock138 1),
   up580263311 579861880 48466126 (getFixed cutBlock138 3),
   up580263311 580214349 48495462 (getFixed cutBlock138 4),
   up581401905 580771733 48542036 (getFixed cutBlock138 6),
   up581401905 580921491 48554547 (getFixed cutBlock138 8),
   up581401905 581159200 48574367 (getFixed cutBlock138 9),
   later 581535780 rank581401905,
   up582408069 581919295 48637829 (getFixed cutBlock138 11),
   up582408069 582094551 48652423 (getFixed cutBlock138 13),
   up582408069 582371837 48675549 (getFixed cutBlock138 14),
   up583303311 582811231 48712253 (getFixed cutBlock138 16),
   up583303311 582933249 48722434 (getFixed cutBlock138 17),
   up583303311 583126688 48738498 (getFixed cutBlock139 0),
   later 583431904 rank583303311,
   up584101197 583712819 48787449 (getFixed cutBlock139 2),
   up584101197 583849296 48798793 (getFixed cutBlock139 3),
   up584101197 584064832 48816810 (getFixed cutBlock139 5),
   up584805090 584407155 48845363 (getFixed cutBlock139 7),
   up584805090 584495999 48852800 (getFixed cutBlock139 8),
   up584805090 584637302 48864582 (getFixed cutBlock139 9),
   later 584861160 rank584805090,
   up585427910 585127122 48905462 (getFixed cutBlock139 12),
   up585427910 585233256 48914352 (getFixed cutBlock139 13),
   up585427910 585402166 48928408 (getFixed cutBlock139 14),
   up585978663 585669230 48950736 (getFixed cutBlock139 16),
   up585978663 585739321 48956568 (getFixed cutBlock139 17),
   up585978663 585850129 48965779 (getFixed cutBlock139 18),
   later 586025138 rank585978663,
   up586463030 586229008 48997373 (getFixed cutBlock139 21),
   up586463030 586312722 49004371 (getFixed cutBlock139 22),
   up586463030 586445684 49015408 (getFixed cutBlock139 23),
   up586892639 586655387 49032988 (getFixed cutBlock139 25),
   up586892639 586713375 49037813 (getFixed cutBlock139 26),
   up586892639 586805050 49045501 (getFixed cutBlock139 27),
   later 586951122 rank586892639,
   up587273741 587089347 49069202 (getFixed cutBlock139 29),
   up587273741 587154175 49074618 (getFixed cutBlock139 30),
   up587273741 587257079 49083219 (getFixed cutBlock140 0),
   up587609490 587420498 49096895 (getFixed cutBlock140 2),
   up587609490 587463723 49100478 (getFixed cutBlock140 3),
   up587609490 587531800 49106211 (getFixed cutBlock140 4),
   later 587640727 rank587609490,
   up587907942 587763866 49125578 (getFixed cutBlock140 6),
   up587907942 587816477 49129969 (getFixed cutBlock140 7),
   up587907942 587899906 49136887 (getFixed cutBlock140 8),
   up588169952 588031348 49147823 (getFixed cutBlock140 10),
   up588169952 588068132 49150906 (getFixed cutBlock140 11),
   up588169952 588126709 49155815 (getFixed cutBlock140 12),
   later 588219980 rank588169952,
   up588400137 588288741 49169301 (getFixed cutBlock140 15),
   up588400137 588328755 49172643 (getFixed cutBlock140 16),
   up588400137 588392253 49177911 (getFixed cutBlock140 17),
   up588604254 588492345 49186242 (getFixed cutBlock140 19),
   up588604254 588518755 49188463 (getFixed cutBlock140 20),
   up588604254 588560954 49191952 (getFixed cutBlock140 21),
   later 588627245 rank588604254,
   up588780859 588695664 49203172 (getFixed cutBlock140 23),
   up588780859 588725741 49205684 (getFixed cutBlock140 24),
   up588780859 588773469 49209660 (getFixed cutBlock140 25),
   up588936716 588849013 49215986 (getFixed cutBlock140 27),
   up588936716 588869267 49217699 (getFixed cutBlock140 28),
   up588936716 588901814 49220427 (getFixed cutBlock140 29),
   later 588953646 rank588936716,
   up589077886 589008974 49229400 (getFixed cutBlock140 31),
   up589077886 589034187 49231472 (getFixed cutBlock140 32),
   up589077886 589073555 49234761 (getFixed cutBlock140 33),
   up589203989 589136046 49239965 (getFixed cutBlock140 35),
   up589203989 589154666 49241516 (getFixed cutBlock140 36),
   up589203989 589184135 49243976 (getFixed cutBlock140 37),
   later 589230875 rank589203989,
   up589318350 589262757 49250532 (getFixed cutBlock140 39),
   up589318350 589282156 49252159 (getFixed cutBlock140 40),
   up589318350 589313069 49254759 (getFixed cutBlock140 42),
   up589419259 589362469 49258857 (getFixed cutBlock140 44),
   up589419259 589375522 49259938 (getFixed cutBlock140 45),
   up589419259 589396061 49261636 (getFixed cutBlock140 46),
   later 589428323 rank589419259,
   up589509300 589465544 49267479 (getFixed cutBlock140 48),
   up589509300 589480630 49268764 (getFixed cutBlock140 49),
   up589509300 589505045 49270787 (getFixed cutBlock140 50),
   up589588359 589543482 49273976 (getFixed cutBlock140 52),
   up589588359 589553077 49274796 (getFixed cutBlock140 53),
   up589588359 589568657 49276124 (getFixed cutBlock140 54),
   later 589593889 rank589588359,
   up589658792 589625030 49280788 (getFixed cutBlock140 56),
   up589658792 589636924 49281776 (getFixed cutBlock140 57),
   up589658792 589655696 49283351 (getFixed cutBlock140 58),
   up589720789 589685621 49285846 (getFixed cutBlock140 60),
   up589720789 589693715 49286512 (getFixed cutBlock140 61),
   up589720789 589706369 49287550 (getFixed cutBlock140 62),
   later 589726091 rank589720789,
   up589775908 589749290 49291133 (getFixed cutBlock140 64),
   up589775908 589759512 49291976 (getFixed cutBlock140 65),
   up589775908 589775529 49293312 (getFixed cutBlock140 66),
   up589825118 589800913 49295428 (getFixed cutBlock140 68),
   up589825118 589809596 49296156 (getFixed cutBlock140 69),
   up589825118 589823428 49297316 (getFixed cutBlock140 70),
   up589870015 589845468 49299178 (getFixed cutBlock140 72),
   up589870015 589852004 49299724 (getFixed cutBlock140 73),
   up589870015 589862378 49300602 (getFixed cutBlock140 74),
   later 589879060 rank589870015,
   up589910884 589891030 49302976 (getFixed cutBlock140 76),
   up589910884 589898193 49303554 (getFixed cutBlock140 77),
   up589910884 589909175 49304477 (getFixed cutBlock140 78),
   up589947212 589926712 49305950 (getFixed cutBlock140 80),
   up589947212 589931158 49306325 (getFixed cutBlock140 81),
   up589947212 589938283 49306919 (getFixed cutBlock140 82),
   later 589949569 rank589947212,
   up589979493 589964104 49309103 (getFixed cutBlock140 84),
   up589979493 589970108 49309604 (getFixed cutBlock140 85),
   later 589979627 rank589979493,
   up590008677 589994504 49311631 (getFixed cutBlock140 87),
   up590008677 590000147 49312098 (getFixed cutBlock140 88),
   later 590009020 rank590008677,
   up590035505 590022738 49314002 (getFixed cutBlock140 90),
   up590035505 590027298 49314378 (getFixed cutBlock140 91),
   up590035505 590034442 49314969 (getFixed cutBlock140 92),
   up590058362 590045671 49315900 (getFixed cutBlock140 94),
   up590058362 590048692 49316151 (getFixed cutBlock140 95),
   up590058362 590053461 49316543 (getFixed cutBlock140 96),
   later 590060909 rank590058362,
   up590078654 590068756 49317826 (getFixed cutBlock140 98),
   up590078654 590072328 49318123 (getFixed cutBlock140 99),
   up590078654 590077971 49318585 (getFixed cutBlock140 100),
   up590097008 590086749 49319334 (getFixed cutBlock140 102),
   up590097008 590089105 49319520 (getFixed cutBlock140 103),
   up590097008 590092639 49319830 (getFixed cutBlock140 104),
   later 590098529 rank590097008,
   up590112930 590105540 49320892 (getFixed cutBlock140 106),
   up590112930 590108143 49321103 (getFixed cutBlock140 107),
   up590112930 590112152 49321440 (getFixed cutBlock140 108),
   up590126705 590118555 49321990 (getFixed cutBlock140 110),
   up590126705 590120493 49322153 (getFixed cutBlock140 111),
   up590126705 590123590 49322388 (getFixed cutBlock140 112),
   later 590128055 rank590126705,
   up590138751 590132862 49323157 (getFixed cutBlock140 114),
   up590138751 590135066 49323342 (getFixed cutBlock140 115),
   up590138751 590138581 49323628 (getFixed cutBlock140 116),
   up590149543 590144015 49324091 (getFixed cutBlock140 118),
   up590149543 590145649 49324224 (getFixed cutBlock140 119),
   up590149543 590148176 49324432 (getFixed cutBlock140 120),
   later 590152128 rank590149543,
   up590158682 590154218 49324924 (getFixed cutBlock140 122),
   up590158682 590155814 49325050 (getFixed cutBlock140 123),
   up590158682 590158208 49325253 (getFixed cutBlock140 124),
   up590167099 590162065 49325589 (getFixed cutBlock140 126),
   up590167099 590163376 49325696 (getFixed cutBlock140 127),
   up590167099 590165409 49325865 (getFixed cutBlock140 128),
   later 590168620 rank590167099,
   up590174851 590171128 49326319 (getFixed cutBlock140 130),
   up590174851 590172268 49326412 (getFixed cutBlock140 131),
   up590174851 590174035 49326566 (getFixed cutBlock140 132),
   later 590176961 rank590174851,
   up590181767 590178500 49326956 (getFixed cutBlock140 134),
   up590181767 590179621 49327044 (getFixed cutBlock140 135),
   up590181767 590181293 49327184 (getFixed cutBlock140 136),
   later 590183953 rank590181767,
   up590187581 590184751 49327478 (getFixed cutBlock140 138),
   up590187581 590185435 49327535 (getFixed cutBlock140 139),
   up590187581 590186518 49327628 (getFixed cutBlock140 140),
   later 590188285 rank590187581,
   up590192939 590190261 49327961 (getFixed cutBlock140 142),
   up590192939 590191382 49328045 (getFixed cutBlock140 143),
   later 590192978 rank590192939,
   up590197651 590195410 49328376 (getFixed cutBlock140 145),
   up590197651 590196018 49328420 (getFixed cutBlock140 146),
   up590197651 590196854 49328491 (getFixed cutBlock140 147),
   later 590198203 rank590197651,
   up590201337 590199590 49328731 (getFixed cutBlock140 149),
   up590201337 590200293 49328791 (getFixed cutBlock140 150),
   later 590201433 rank590201337,
   up590204871 590203086 49329026 (getFixed cutBlock140 152),
   up590204871 590203656 49329064 (getFixed cutBlock140 153),
   up590204871 590204378 49329138 (getFixed cutBlock140 154),
   later 590205784 rank590204871,
   up590208348 590206601 49329321 (getFixed cutBlock140 156),
   up590208348 590207494 49329395 (getFixed cutBlock140 157),
   later 590208900 rank590208348,
   up590211749 590210059 49329601 (getFixed cutBlock140 159),
   up590211749 590210781 49329664 (getFixed cutBlock140 160),
   later 590211978 rank590211749,
   up590214846 590213384 49329869 (getFixed cutBlock140 162),
   up590214846 590213802 49329911 (getFixed cutBlock140 163),
   up590214846 590214600 49329978 (getFixed cutBlock140 164),
   later 590215873 rank590214846,
   up590217753 590216253 49330122 (getFixed cutBlock140 166),
   up590217753 590216728 49330167 (getFixed cutBlock140 167),
   up590217753 590217583 49330239 (getFixed cutBlock140 168),
   up590220584 590218951 49330362 (getFixed cutBlock140 170),
   up590220584 590219350 49330393 (getFixed cutBlock140 171),
   up590220584 590219939 49330441 (getFixed cutBlock140 172),
   later 590220851 rank590220584,
   up590223035 590221934 49330600 (getFixed cutBlock140 174),
   up590223035 590222447 49330648 (getFixed cutBlock140 175),
   later 590223359 rank590223035,
   up590225163 590224195 49330788 (getFixed cutBlock140 177),
   up590225163 590224537 49330812 (getFixed cutBlock140 178),
   up590225163 590224993 49330849 (getFixed cutBlock140 179),
   later 590225696 rank590225163,
   up590226816 590225981 49330938 (getFixed cutBlock140 181),
   up590226816 590226247 49330961 (getFixed cutBlock140 182),
   up590226816 590226684 49331003 (getFixed cutBlock140 183),
   later 590227482 rank590226816,
   up590228412 590227691 49331081 (getFixed cutBlock140 185),
   up590228412 590227995 49331107 (getFixed cutBlock140 186),
   later 590228489 rank590228412,
   up590229780 590229135 49331204 (getFixed cutBlock140 188),
   up590229780 590229287 49331216 (getFixed cutBlock140 189),
   up590229780 590229515 49331236 (getFixed cutBlock140 190),
   later 590229895 rank590229780,
   up590230768 590230332 49331298 (getFixed cutBlock140 192),
   up590230768 590230408 49331307 (getFixed cutBlock140 193),
   up590230768 590230579 49331324 (getFixed cutBlock140 194),
   later 590230902 rank590230768,
   up590232003 590231206 49331376 (getFixed cutBlock140 196),
   up590232003 590231263 49331381 (getFixed cutBlock140 197),
   up590232003 590231358 49331386 (getFixed cutBlock140 198),
   up590232003 590231453 49331396 (getFixed cutBlock140 199),
   up590232003 590231643 49331412 (getFixed cutBlock140 200),
   up590232003 590231947 49331432 (getFixed cutBlock140 201),
   later 590232327 rank590232003,
   up590232801 590232441 49331468 (getFixed cutBlock140 203),
   up590232801 590232536 49331475 (getFixed cutBlock140 204),
   up590232801 590232669 49331487 (getFixed cutBlock140 205),
   later 590232897 rank590232801,
   up590233352 590233068 49331520 (getFixed cutBlock140 207),
   up590233352 590233239 49331531 (getFixed cutBlock140 208),
   later 590233448 rank590233352,
   up590233960 590233695 49331569 (getFixed cutBlock140 210),
   up590233960 590233866 49331581 (getFixed cutBlock140 211),
   later 590234094 rank590233960,
   up590234549 590234284 49331614 (getFixed cutBlock140 213),
   up590234549 590234398 49331624 (getFixed cutBlock140 214),
   later 590234588 rank590234549,
   up590235157 590234873 49331664 (getFixed cutBlock140 216),
   up590235157 590234949 49331671 (getFixed cutBlock140 217),
   up590235157 590235082 49331685 (getFixed cutBlock140 218),
   later 590235348 rank590235157,
   up590235860 590235500 49331723 (getFixed cutBlock140 220),
   up590235860 590235519 49331725 (getFixed cutBlock140 221),
   up590235860 590235557 49331729 (getFixed cutBlock140 222),
   up590235860 590235633 49331734 (getFixed cutBlock140 223),
   up590235860 590235728 49331740 (getFixed cutBlock140 224),
   up590235860 590235842 49331751 (getFixed cutBlock140 225),
   later 590236051 rank590235860,
   up590236278 590236108 49331770 (getFixed cutBlock140 227),
   up590236278 590236127 49331772 (getFixed cutBlock140 228),
   up590236278 590236165 49331776 (getFixed cutBlock140 229),
   up590236278 590236241 49331782 (getFixed cutBlock140 230),
   later 590236355 rank590236278,
   up590236715 590236431 49331797 (getFixed cutBlock140 232),
   up590236715 590236469 49331800 (getFixed cutBlock140 233),
   up590236715 590236526 49331805 (getFixed cutBlock140 234),
   up590236715 590236621 49331812 (getFixed cutBlock140 235),
   later 590236754 rank590236715,
   up590237133 590236963 49331842 (getFixed cutBlock140 237),
   up590237133 590237039 49331848 (getFixed cutBlock140 238),
   later 590237153 rank590237133,
   up590237380 590237305 49331867 (getFixed cutBlock140 240),
   up590237380 590237343 49331871 (getFixed cutBlock140 241),
   later 590237419 rank590237380,
   up590237494 590237438 49331879 (getFixed cutBlock140 243),
   up590237494 590237457 49331883 (getFixed cutBlock140 244),
   later 590237533 rank590237532, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certified values19 (fromRanks 19 values19 (by decide +kernel) (allRanks_sound counts19))
    (by decide +kernel) (by decide +kernel)

end W854.RoughTrajectory

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact W854.RoughTrajectory.slope16
  · exact W854.RoughTrajectory.slope17
  · exact W854.RoughTrajectory.slope18
  · exact W854.RoughTrajectory.slope19

end
