import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Lower bounds for the four slopes of the registered forward barrier.
The counterexample is due to Khai-Hoan Nguyen-Dang. The underlying reductions
are by @steveDOTdigital, @connoranderson and @Wrosoly. The segmented sieve is
due to @tushargupta-hy, the wheel includes the Colton sieve, and the
fixed-anchor count uses the Meissel identities credited below. -/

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

/-! The period-30030 certificate is from upstream PR #125387, blob 9b8cfcbb02906c12a8b0a857bf51089d6a14823b. The proof credits VestigeClub, Physbuzz, Daniel Veljjanoski, rleshner, and Genbox. -/

namespace ShortPeriod30030

open Finset

def cop (n : ℕ) : Bool := decide (n%2≠0 ∧ n%3≠0 ∧ n%5≠0 ∧ n%7≠0 ∧ n%11≠0 ∧ n%13≠0)

private def pop (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56)%256

private def packet (i : ℕ) : ℕ := (if i < 7 then (if i < 3 then (if i < 1 then 0x17c808228220808a208017108200220a080288201648228200a00a288200159228800a08a080200014c2882020882882820013f0a20a00a2802802801328202082208282282012520808a08808220a201190808228028228a00010c800a28808228800a010108800820228a202000f58020828008a20a0800e7a28008028220a08a00dc208202282008088200d08808020a2020822800c4820220a00a00a28000b628228820a082088200ab0208a20200808828009f208a20008a280280009228a20a00a0080822008702208088288082200079a20808220828208a006d00a00a208282280200620a08208820028a000056208828808008a202004a08a28028020220a0003e88208282280208080031228800220a20a082002608028228800800a2001a8028208820a00a08000d800228a202088288000028208a20a08a0002 else (if i < 2 then 0x30728808200a20a000202fa8828228a00200a2002ec828208820a08a08802e0202202202088288202d40208a00808a2802802c7028a00208a20828202bc202208082288080202af0820a0822880822802a2a00a00a088282280029620808808020228a2028c0200828800208a20027ea08828028028820a027208a208282082208002660a288082202202080258228820228a00a00a024d08828020820208a002418820220a200088280236828208800a082200022928028a20a0820082021d8028220808a280080210220a20a002288082020328200a008288282201f78820a08a0082020801eba20208828028208001df20a08a28020008a001d30a00a2082802822001c5008a28808220a20a01ba08208828220800a001ad022882822882080801a1a08820228a000088019520028208a20a002201898008028a20a08820 else 0x48f8228028228a00a000482a20808228820a080047608820028a202088204680808208a20a08a28045c028028220a088208045020228200808a288004450020a202082280280438220800a00a288282042d08820a002088202204208a202088088282080413a20808a08028020a040620a00a208082282203fb0808828808220a0003eda08220828208a00a03e200228828028020a003d68a08800228a0020803ca828828008220208803bc28028020a20a08a203b1082022802080822803a6008220820a082088039a28208a00800a2802038f8228820200a088000381228a202088088282037600a20a08a200280003678a20808a20828228035c200808a20800220a034f00a08228828028a003440200a288082208200337a08a088202280202032a08028828208a20a0031e8a08020028a208080312a20028228020800a)) else (if i < 5 then (if i < 4 then 0x616a008088282288208060a08a08020228a202005ff0828008208820a0805f2828028008a20a00a05e620828208220008a205da8808220220a0820805cd820220a00a00a28805c128028820008a088205b60220a0020882082805aa208820a082280280059c28a20a08a008082205908220808a280082200583220a00028808228a057700a0082882022882056d0a08a00020208820055f208828828208220a055500a28020028a002005498a20828028220008053ba08808220a20a082052f288282288008002205228828228800a08a000517820228a200080280050b28008a20a00a280004fd8028a20a0882082804f1228220808820808204e400a20a082288202204d88200a00a2802022804cc800a08a08820008a04c020200828828200a204b40208a2802802882004a8a082008282202208049c08a08808220a2080 else 0x79f20208208820228a207940208808828200a200786808a28028028a208077c00a2080822820080076f8820808220a20a080763220828008a00a00a075628808228020a08a0074a8820228200208828073d828008a20208a280073120020a20a08a2002072582280208082288080719200a20a002088282070d28a00000a280282207028820a00a0880022006f3a20208828828208a06e820808a20028008a006da0a08a2082822822006cf808228800020a00a06c408228808028a002006b70a28828220020a0806ac8088202288202080069e28820208a20a08a006928028028820808a200686028208220800a288067a08220a2020802882066d8228a00a00a008280661200820a08a0882020656282200088288202006498a00a08a20028028063da202082208280202063020808a288082208206230a08228828228200) else (if i < 6 then 0x92a0a20208028828008091d820a08228008028a090f20a08a008282282209040808828008220a2008f7a00228800228a00a08eb00828028228820a008e08a00820208a2020008d2828828208220208a08c628020028a00a08a008bb0828020220008a2808ae808220a20808228808a228228800a002208208958228820a08208820088a028a200088280082087e08a20a00a280080208708220a088208282280865220808a20800200a085920a0822802822800084e0a00a288202088000841a00a08820028a202083408828828200a20a008288a08028020820a08081a220828228220808a080f08808220a008082208030028228a00a0022807f7808028820a08808807eb00228a202088208207de8208220a0882802807d1028220a08a20820207c628200808a280080207bb082020822882820007aca00a00a288282288 else 0xab0008a20208a2802800aa320820a08a20828200a9980208002288082200a8aa20208208828228a0a8000800a08028220820a740a00a08800228a200a67008828828208a00a0a5b08a20028008a20a00a4f82208280282208080a42a28800220a00a0820a3728828028200200820a298828220820a08a080a1e82022882020802800a1128208820a08a08020a068008a20800a2002809fa228220000a28808209ed20a20a080088282209e10a00a00a2082820809d4820808a08820228209ca00208820820208a009bd0a08228028028a2009b1208a20808220220809a508a28808220020a009988028828228a00a00098aa08820228820808a0980080202288202008209738808208a20a008280966028028a20208a208095a28208220808a0880094d8220220a082288200940228a00800a288280093528800208a0082022))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xc3b20020a00a08a20820c2f8028220008a288080c22220a00a0822082820c1628800a00228828020c098820a08a088002280bfda2000882802820820bf120a00828008028a20be50a088208202282200bda808a20008200820a0bce08228828208200a00bc20a288202288002080bb5a08820028a2020880ba708828200a20a08a20b9c80280288208082200b90828228200808a0080b8408220a20808228020b778028a00a00a288080b6a228820a0880882020b5e28220208820828200b508a20a08a280200280b44220a08a2002022800b3900808a28808000a20b2e0200228828220a000b1f200a28828228820a0b1408208820220a20200b078808828208a208080af9a28028028a00a00a0aee20808228220808020ae28808020a20a082200ad5808208a00a00a2880ac828228020a08808820abc0228a00208828820 else 0xdc10808228220808a280db7800220200a0802880daa28028a00200a28820d9f0220820a08a080200d9222882020802882820d8608a20a00a08028020d798a20008a200282280d6d220800a08808220a0d5f20a08028828228a00d550800a208282088000d48a08a0082022822020d3e08028820008a00a00d318a28008028a202080d24a2082822022080880d1728808220820a08220d0a8820228a00a00a080cfe028228820808a0800cf320208a20200828800ce68208a202088280280cd8028a20a08a0082820ccc00220808a28808220cc002208082288202280cb3a00a00a2082802880ca820208208820020a20c9d02088288082088200c8fa08228028028220a0c8408800828228220800c788a28000220a20a000c6d228008228800a0080c6028828208820a00a00c540820208a202088280c47828208220a08a080) else (if i < 10 then 0xf4da20808200a20a0020f4028828228200200a20f338820228800a08a080f27820020a2020882880f1a28200a20808a28020f0e8028800a082208280f0322822080820880800ef720a20808228008220ee98a00a00a288082280edc020a08808820228a0ed020208820820208a20ec40a08a280280280200eb8a08a2082020820080ead00a28808020a20200ea08228828220a00a000e92a08828220820a0820e8708820228a20008800e7a8828208a00808a200e6e028028a20a0022080e6308028220808828800e558220a20a082208280e49208200a0082882820e3c28020a08a08820220e318a002088280280080e25820208a28028000a0e1820a00a20828228020e0d0008228808220a200e00a08208828220a0080df400a28028228820800de90a08800228a002080ddb820828208a20a0820dce20028008a20a08a2 else 0x10d408028828228a00a010c70a20828208820a0810bc208820028220208810af28800208a00a08a210a480280282202088201096828220220808a288108b00220820a0822802107e8228800a00a088281074208820800a080202106828a2020082880820105c8a20a08808028020104da20a08a208282082104120808a288082202010350a08220820228a001028a002288280288202101d08a08800220a202010108828828208020a081002028028028a20a08a0ff600820228220808a20feb8008220820a002280fdf808208a00a0082880fd228228820208a00820fc60208a202088088280fbb200220a08a2802000fae28a00808a20828020fa48200008a208082200f95a20a0822882802880f8900a00228808228820f7c0a08a088202282200f6f008828028208a20a0f6400a28000028a20a00f598820028228020808)) else (if i < 13 then (if i < 12 then 0x125e0a008288082288201250a08808820228a202124508820028208820a012398a28028008220a00122da20820228200008a122228808020a202082012148828220a00a00a281207828228820808208811fc20228a002088008211ef8208a2080822802811e2028a20a00a20808211d5282208088288082211ca0220a0802082820811bda00a00a28820228011b120a08a080202288011a50208828828008a201199200a28028020a202118d08a208282280208011808208808220a20a081173208828228a00800a116728028228800a00a0115c0800228a20208028114f828008a20a08a200114208008a20a08a208211368228220808828800112a220a00a082288200111d28a00200a280282211110820a08a088202081105820200028828208a10f820208a08028028a210ee0808a0002822022010e1800a28808220a208 else 0x13e5820008a08020228a13db20200808808200a213ce0a08828028028a2013c2808a20828208200813b608a20808220220a013aa8228820028a00a00139ca28808028820208a1391088202202202088213838828208820a082281378020028a20a08a000136c28228020808a280013608200a20a002288081353228a002008288282134728820a08a0082020133a0a20208828828208132d220808a28020028a132000a08a208280282213160008228808020a201308a08228808228800a12fc00228828228020a012f08808820228a2000812e3828020208a20a00a12d728008028820a088212cc0828208220800a2012c0808200a20208228812b328228200a00a088212a80220800a08a08820129b028a200088288282129000a00a08a200280212838820a082208280281276220808a08808220a126a2080822802822820) else (if i < 14 then 0x157228a202080088280015658a20808a280080281557a20a00a208082282154a20808828808220a2153f0a08220820208a001531a00a28028228020a152608a08820208a0020151a0828828008a20208150ba28028020a20a08a1501008282200208082214f58808220a2080820814e9828228a00800a20014dd28228820a002088014d10028a2020882880814c4208a20a08a20028014b708220a088208282214ab8220808a28800220149ea00a082280280288149300200a288282008214870a00a088202288201479208028828208a20a146e08a08028020a208014628a200282282208001455a28808220a00a080144820828228a00a0022143c0828008820a08a0814308002282202088288142520208200a088280214188028a20208a20820140c220220808a28008213ff20820a082288282013f18a00a00a08828228 else 0x167f0000000000002000167028828228820a08a016638820228a200088281657028208820a00a280164c08008a20a008208216408228220008a208081633200a20a082088282162720200a00a2882022161c8800808a088200281610a00208820828200a160320a082280280288215f70a0822080822822015eb808a08808220220815df08028028228a00a015d20a28800228820a0815c7808020228820208815b920828208a20a00a215ad8028028220208a2015a1820228200808a088159508020a202082288215888220a00800a28828157d228800a082008202))))
private def withinPeriod (n : ℕ) : ℕ :=
  let word := (packet (n/2048) >>> (80*((n%2048)/64)))%(2^80)
  (word >>> 64)+pop (word%(2^(n%64+1)))

def wheel (n : ℕ) : ℕ := (n/30030)*5760+withinPeriod (n%30030)
private def check (r : ℕ) : Bool :=
  wheel (r+1) == wheel r + (if cop (r+1) then 1 else 0)

private def valid (lo len : ℕ) : Prop := (List.range' lo len).all check=true
private theorem glue {lo a b : ℕ} (u : valid lo a) (v : valid (lo+a) b) : valid lo (a+b) := by
  unfold valid at *
  rw [← List.range'_append_1,List.all_append,u,v]
  rfl

private theorem halve (lo n : ℕ) (h : valid lo (n/2))
    (k : valid (lo+n/2) (n-n/2)) : valid lo n := by
  simpa only [show n/2+(n-n/2)=n by omega] using glue h k
private def covered (lo hi : ℕ) : Prop := ∀ j, lo≤j → j < hi → check j=true
private theorem checked {lo hi : ℕ} (h : valid lo (hi-lo)) : covered lo hi := by
  intro j lower upper
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨lower,by omega⟩)
private theorem joinCoverage {lo mid hi : ℕ} (l : covered lo mid) (r : covered mid hi) :
    covered lo hi := by
  intro j lower upper
  by_cases h : j < mid
  · exact l j lower h
  · exact r j (by omega) upper

private theorem c0 : covered 0 938 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c938 : covered 938 1876 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c1876 : covered 1876 2814 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c2814 : covered 2814 3753 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c3753 : covered 3753 4691 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c4691 : covered 4691 5630 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c5630 : covered 5630 6568 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c6568 : covered 6568 7507 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c7507 : covered 7507 8445 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c8445 : covered 8445 9384 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c9384 : covered 9384 10322 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c10322 : covered 10322 11261 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c11261 : covered 11261 12199 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c12199 : covered 12199 13138 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c13138 : covered 13138 14076 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c14076 : covered 14076 15015 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15015 : covered 15015 15953 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c15953 : covered 15953 16891 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c16891 : covered 16891 17829 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c17829 : covered 17829 18768 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c18768 : covered 18768 19706 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c19706 : covered 19706 20645 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c20645 : covered 20645 21583 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c21583 : covered 21583 22522 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c22522 : covered 22522 23460 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c23460 : covered 23460 24399 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c24399 : covered 24399 25337 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c25337 : covered 25337 26276 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c26276 : covered 26276 27214 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c27214 : covered 27214 28153 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c28153 : covered 28153 29091 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

private theorem c29091 : covered 29091 30030 := checked (by apply halve <;> apply halve <;> apply halve <;> apply halve <;> unfold valid <;> decide +kernel)

set_option maxRecDepth 16000 in
private theorem allrows : covered 0 30030 := (joinCoverage (joinCoverage (joinCoverage (joinCoverage (joinCoverage c0 c938) (joinCoverage c1876 c2814)) (joinCoverage (joinCoverage c3753 c4691) (joinCoverage c5630 c6568))) (joinCoverage (joinCoverage (joinCoverage c7507 c8445) (joinCoverage c9384 c10322)) (joinCoverage (joinCoverage c11261 c12199) (joinCoverage c13138 c14076)))) (joinCoverage (joinCoverage (joinCoverage (joinCoverage c15015 c15953) (joinCoverage c16891 c17829)) (joinCoverage (joinCoverage c18768 c19706) (joinCoverage c20645 c21583))) (joinCoverage (joinCoverage (joinCoverage c22522 c23460) (joinCoverage c24399 c25337)) (joinCoverage (joinCoverage c26276 c27214) (joinCoverage c28153 c29091)))))

private theorem wheel_shift (q r : ℕ) : wheel (30030*q+r)=q*5760+wheel r := by
  simp [wheel,Nat.mul_add_div (by decide : 0<30030),Nat.add_mul,Nat.add_assoc]

private theorem cop_shift (q r : ℕ) : cop (30030*q+r)=cop r := by
  have m2 : (30030*q+r)%2 = r%2 := by rw [show 30030*q=2*(15015*q) by ring,Nat.mul_add_mod]
  have m3 : (30030*q+r)%3 = r%3 := by rw [show 30030*q=3*(10010*q) by ring,Nat.mul_add_mod]
  have m5 : (30030*q+r)%5 = r%5 := by rw [show 30030*q=5*(6006*q) by ring,Nat.mul_add_mod]
  have m7 : (30030*q+r)%7 = r%7 := by rw [show 30030*q=7*(4290*q) by ring,Nat.mul_add_mod]
  have m11 : (30030*q+r)%11 = r%11 := by rw [show 30030*q=11*(2730*q) by ring,Nat.mul_add_mod]
  have m13 : (30030*q+r)%13 = r%13 := by rw [show 30030*q=13*(2310*q) by ring,Nat.mul_add_mod]
  simp only [cop,m2,m3,m5,m7,m11,m13]

theorem wheel_succ (t : ℕ) :
    wheel (t+1)=wheel t+(if cop (t+1) then 1 else 0) := by
  let r := t%30030
  let q := t/30030
  have split : t=30030*q+r := (Nat.div_add_mod t 30030).symm
  have item := allrows r (Nat.zero_le _) (Nat.mod_lt t (by decide))
  have step : wheel (r+1)=wheel r+(if cop (r+1) then 1 else 0) := beq_iff_eq.mp item
  rw [split,Nat.add_assoc,wheel_shift,wheel_shift,cop_shift,step,Nat.add_assoc]

private theorem cop_iff (n : ℕ) : cop n=true ↔ ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n := by
  have ps : Nat.primesLE 13 = ({2,3,5,7,11,13} : Finset ℕ) := by decide +kernel
  rw [ps]
  simp [cop,Nat.dvd_iff_mod_eq_zero]

theorem count_rough (t : ℕ) :
    ((Icc 1 t).filter (fun n => ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n)).card = wheel t := by
  induction t with
  | zero => decide +kernel
  | succ n ih =>
    have interval : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have fresh : n+1 ∉ Icc 1 n := by simp
    rw [interval,Finset.filter_insert,wheel_succ,←ih]
    by_cases hp : ∀ p ∈ Nat.primesLE 13, ¬p ∣ n+1
    · rw [if_pos hp,(cop_iff _).mpr hp]
      exact Finset.card_insert_of_notMem (fun mem => fresh (Finset.mem_filter.mp mem).1)
    · have no : cop (n+1)=false := Bool.eq_false_iff.mpr (mt (cop_iff _).mp hp)
      rw [if_neg hp,no]
      simp

end ShortPeriod30030

end

section

/-! The Legendre and Meissel identities come from PR #125387 and the donors credited in W854ShortPeriod. The generic two-sum interface and W854 application are by @tharunekam. -/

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

def advance (p : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if x < p then (if x=0 then 0 else 1) else f x - f (x/p)

private def evalPhi (table : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], t => t
  | p :: ps, t => if p=13 then ShortPeriod30030.wheel t else if t < p then (if t=0 then 0 else 1) else
      if t < (p+1)^2 then 1 + table t - table p else
        evalPhi table ps t - evalPhi table ps (t/p)

private theorem square_cut {p t : ℕ} (hp : 0 < p) (pt : p ≤ t) (square : t < (p+1)^2) :
    (((List.range (p+1)).filter (fun n => decide n.Prime)).reverse.foldr advance id) t +
      Nat.primeCounting p = 1 + Nat.primeCounting t := by
  have cube : t < (p+1)^3 :=
    lt_of_lt_of_le square (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have empty : (Nat.primesLE p).filter (p < ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact (not_lt_of_ge (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hn).1))
      (Finset.mem_filter.mp hn).2
  have h := meissel (x:=t) (y:=p) (z:=p) (by omega) pt cube square
  simp only [empty,Finset.sum_empty,Nat.add_zero,Nat.primesLE_card_eq_primeCounting] at h
  rw [←legendre_range] at h
  exact h

private theorem refine_row {bound p : ℕ} (tab : ℕ → ℕ) (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t)
    (ps : List ℕ) (lst : ((List.range (p+1)).filter (fun n => decide n.Prime)).reverse = p::ps)
    (prev : ∀ t, ps.foldr advance id t = evalPhi tab ps t)
    (pos : 0 < p) (cap : (p+1)^2 ≤ bound+1) : ∀ t,
    (p::ps).foldr advance id t = evalPhi tab (p::ps) t := by
  intro t
  by_cases hbase : p=13
  · subst p
    have val : (13::ps).foldr advance id t = ShortPeriod30030.wheel t := by
      rw [←lst]
      exact (legendre_range 13 t).trans (ShortPeriod30030.count_rough t)
    simpa [evalPhi] using val
  by_cases sm : t < p
  · simp [List.foldr_cons,advance,evalPhi,hbase,sm]
  · by_cases short : t < (p+1)^2
    · have h := square_cut pos (by omega : p ≤ t) short
      rw [lst] at h
      rw [evalPhi,if_neg hbase,if_neg sm,if_pos short,ok t (by omega),ok p (by omega)]
      omega
    · simp only [List.foldr_cons,advance,evalPhi,if_neg hbase,if_neg sm,if_neg short,prev]

private theorem merge_filter (f : ℕ → Bool) (lo a b : ℕ) (l r : List ℕ)
    (hl : (List.range' lo a).filter f = l) (hr : (List.range' (lo+a) b).filter f = r) :
    (List.range' lo (a+b)).filter f = l++r := by
  rw [←List.range'_append_1,List.filter_append,hl,hr]

private theorem eval_delta (tab : ℕ → ℕ) (ps : List ℕ) (p n q old dec ans : ℕ)
    (notWheel : p≠13) (le : p ≤ n) (sq : (p+1)^2 ≤ n) (div : n/p = q)
    (base : evalPhi tab ps n = old) (cut : evalPhi tab ps q = dec) (sub : old-dec=ans) :
    evalPhi tab (p::ps) n = ans := by
  rw [evalPhi,if_neg notWheel,if_neg (not_lt.mpr le),if_neg (not_lt.mpr sq),div,base,cut,sub]

private theorem assemble {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = a)
    (rows : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (total : 1+r+b=a) : Nat.primeCounting x=r := by
  exact rank_of_parts hx hy cube sq zs sieved rows total

private theorem agree_range {bound : ℕ} (table : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → table t = Nat.primeCounting t)
    (y : ℕ) (cap : (y+1)^2 ≤ bound+1) :
    ∀ t, (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id) t =
      evalPhi table ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse t := by
  induction y with
  | zero =>
    have no_primes : (List.range (0+1)).filter (fun p : ℕ => decide p.Prime) = [] := by decide
    intro t
    rw [no_primes] <;> rfl
  | succ n ih =>
    have c : (n+1)^2 ≤ bound+1 :=
      le_trans (Nat.pow_le_pow_left (by omega : n+1 ≤ n+1+1) 2) cap
    by_cases hp : (n+1).Prime
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          (n+1) :: ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact refine_row table ok _ row (ih c) (by omega) cap
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact ih c

private def contribution (x y : ℕ) (tab : ℕ → ℕ) (prime : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if prime p then tab (x/p) - tab (p-1) else 0 else 0

private def blockSum (f : ℕ → ℕ) (lo len val : ℕ) : Prop :=
  ((List.range' lo len).map f).sum = val

private theorem join_sums (f : ℕ → ℕ) {lo a b u v : ℕ}
    (h : blockSum f lo a u) (k : blockSum f (lo+a) b v) :
    blockSum f lo (a+b) (u+v) := by
  unfold blockSum at *
  rw [← List.range'_append_1,List.map_append,List.sum_append,h,k]

private theorem right_from_blocks {x y z b value : ℕ} (tab : ℕ → ℕ) (prime : ℕ → Bool)
    (ok : ∀ n, n≤b → tab n = Nat.primeCounting n)
    (prime_ok : ∀ n, n≤b → (prime n=true ↔ n.Prime))
    (hz : z≤b) (hq : x/(y+1)≤b)
    (result : blockSum (contribution x y tab prime) 0 (z+1) value) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·),
      (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = value := by
  have same : (Nat.primesLE z).filter (y<·) =
      (Finset.range (z+1)).filter (fun p => y<p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    tauto
  rw [same,Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.range (z+1), contribution x y tab prime p := by
      apply Finset.sum_congr rfl
      intro p member
      have pb : p≤b := by have := Finset.mem_range.mp member; omega
      by_cases large : y<p
      · by_cases hp : p.Prime
        · have ub : x/p ≤ x/(y+1) := Nat.div_le_div_left (show y+1≤p by omega) (by omega)
          simp [contribution,large,hp,(prime_ok p pb).mpr hp,ok _ (le_trans ub hq),ok _ (by omega : p-1≤b)]
        · have no : prime p=false := Bool.eq_false_iff.mpr (mt (prime_ok p pb).mp hp)
          simp [contribution,large,hp,no]
      · simp [contribution,large]
    _ = ((List.range (z+1)).map (contribution x y tab prime)).sum := by
      have rng : Finset.range (z+1) = (List.range (z+1)).toFinset := by ext p; simp
      rw [rng]
      exact List.sum_toFinset (contribution x y tab prime) (List.nodup_range (n:=z+1))
    _ = value := by
      rw [List.range_eq_range']
      exact result


private theorem left_from_rows {bound x y val total : ℕ} (tab : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t) (ps : List ℕ)
    (cap : (y+1)^2 ≤ bound+1) (yb : y ≤ bound)
    (row : ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse = ps)
    (value : evalPhi tab ps x = val) (sum : val+tab y=total) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = total := by
  rw [agree_range tab ok y cap,row,value,Nat.primesLE_card_eq_primeCounting,←ok y yb,sum]


/-- Legendre's rough count evaluated at the chosen cube-root cutoff. -/
def roughFor (table : ℕ → ℕ) (x y : ℕ) : ℕ :=
  evalPhi table ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse x

/-- Count semiprimes by summing over their smaller prime factors in one interval. -/
def semiprimePart (table : ℕ → ℕ) (test : ℕ → Bool) (x y lo len : ℕ) : ℕ :=
  ((List.range' lo len).map (contribution x y table test)).sum

theorem joinSemiprimeParts (table : ℕ → ℕ) (test : ℕ → Bool) (x y lo a b m n : ℕ)
    (left : semiprimePart table test x y lo a = m)
    (right : semiprimePart table test x y (lo+a) b = n) :
    semiprimePart table test x y lo (a+b) = m+n :=
  join_sums (contribution x y table test) left right

/-- Verify an absolute prime rank from the rough count and the semiprime sum. -/
theorem rank_of_computed {bound x y z rough pairs rank : ℕ}
    (table : ℕ → ℕ) (test : ℕ → Bool)
    (table_ok : ∀ n, n ≤ bound → table n = Nat.primeCounting n)
    (test_ok : ∀ n, n ≤ bound → (test n = true ↔ n.Prime))
    (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3) (square : x < (z+1)^2)
    (floor_sqrt : z*z ≤ x) (coverage : (y+1)^2 ≤ bound+1)
    (cutoff : y ≤ bound) (root : z ≤ bound) (quotients : x/(y+1) ≤ bound)
    (count_rough : roughFor table x y = rough)
    (count_pairs : semiprimePart table test x y 0 (z+1) = pairs)
    (balance : 1+rank+pairs = rough+table y) : Nat.primeCounting x = rank := by
  apply assemble hx hy cube square floor_sqrt (a := rough+table y) (b := pairs)
  · exact left_from_rows table table_ok _ coverage cutoff rfl count_rough rfl
  · exact right_from_blocks table test table_ok test_ok root quotients count_pairs
  · exact balance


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

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace W854.IndexedTable
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

def b0 : List (ℕ × ℕ) := [(2,0),(3,1),(5,2),(7,3),(11,4),(13,5),(17,6),(19,7),(23,8),(29,9),(31,10),(37,11),(41,12),(43,13),(47,14),(53,15),(59,16),(61,17),(67,18),(71,19),(73,20),(79,21),(83,22),(89,23),(97,24),(101,25),(103,26),(107,27),(109,28),(113,29),(127,30),(131,31),(137,32),(139,33),(149,34),(151,35),(157,36),(163,37),(167,38),(173,39),(179,40),(181,41),(191,42),(193,43),(197,44),(199,45),(211,46),(223,47),(227,48),(229,49),(233,50),(239,51),(241,52),(251,53),(257,54),(263,55),(269,56),(271,57),(277,58),(281,59),(283,60),(293,61),(307,62),(311,63),(313,64),(317,65),(331,66),(337,67),(347,68),(349,69),(353,70),(359,71),(367,72),(373,73),(379,74),(383,75),(389,76),(397,77),(401,78),(409,79),(419,80),(421,81),(431,82),(433,83),(439,84),(443,85),(449,86),(457,87),(461,88),(463,89),(467,90),(479,91),(487,92),(491,93),(499,94),(503,95),(509,96),(521,97),(523,98),(541,99),(547,100),(557,101),(563,102),(569,103),(571,104),(577,105),(587,106),(593,107),(599,108),(601,109),(607,110),(613,111),(617,112),(619,113),(631,114),(641,115),(643,116),(647,117),(653,118),(659,119),(661,120),(673,121),(677,122),(683,123),(691,124),(701,125),(709,126),(719,127),(727,128),(733,129),(739,130),(743,131),(751,132),(757,133),(761,134),(769,135),(773,136),(787,137),(797,138),(809,139),(811,140),(821,141),(823,142),(827,143),(829,144),(839,145),(853,146),(857,147),(859,148),(863,149),(877,150),(881,151),(883,152),(887,153),(907,154),(911,155),(919,156),(929,157),(937,158),(941,159),(947,160),(953,161),(967,162),(971,163),(977,164),(983,165),(991,166),(997,167),(1009,168),(1013,169),(1019,170),(1021,171)]
private theorem e0 : encode table test (List.range' 0 1024) = b0 := by decide +kernel
def prefix1 := b0
theorem eprefix1 : encode table test (List.range' 0 1024) = prefix1 :=
  e0

def b1 : List (ℕ × ℕ) := [(1031,172),(1033,173),(1039,174),(1049,175),(1051,176),(1061,177),(1063,178),(1069,179),(1087,180),(1091,181),(1093,182),(1097,183),(1103,184),(1109,185),(1117,186),(1123,187),(1129,188),(1151,189),(1153,190),(1163,191),(1171,192),(1181,193),(1187,194),(1193,195),(1201,196),(1213,197),(1217,198),(1223,199),(1229,200),(1231,201),(1237,202),(1249,203),(1259,204),(1277,205),(1279,206),(1283,207),(1289,208),(1291,209),(1297,210),(1301,211),(1303,212),(1307,213),(1319,214),(1321,215),(1327,216),(1361,217),(1367,218),(1373,219),(1381,220),(1399,221),(1409,222),(1423,223),(1427,224),(1429,225),(1433,226),(1439,227),(1447,228),(1451,229),(1453,230),(1459,231),(1471,232),(1481,233),(1483,234),(1487,235),(1489,236),(1493,237),(1499,238),(1511,239),(1523,240),(1531,241),(1543,242),(1549,243),(1553,244),(1559,245),(1567,246),(1571,247),(1579,248),(1583,249),(1597,250),(1601,251),(1607,252),(1609,253),(1613,254),(1619,255),(1621,256),(1627,257),(1637,258),(1657,259),(1663,260),(1667,261),(1669,262),(1693,263),(1697,264),(1699,265),(1709,266),(1721,267),(1723,268),(1733,269),(1741,270),(1747,271),(1753,272),(1759,273),(1777,274),(1783,275),(1787,276),(1789,277),(1801,278),(1811,279),(1823,280),(1831,281),(1847,282),(1861,283),(1867,284),(1871,285),(1873,286),(1877,287),(1879,288),(1889,289),(1901,290),(1907,291),(1913,292),(1931,293),(1933,294),(1949,295),(1951,296),(1973,297),(1979,298),(1987,299),(1993,300),(1997,301),(1999,302),(2003,303),(2011,304),(2017,305),(2027,306),(2029,307),(2039,308)]
private theorem e1 : encode table test (List.range' 1024 1024) = b1 := by decide +kernel
def prefix2 := prefix1 ++ b1
theorem eprefix2 : encode table test (List.range' 0 2048) = prefix2 :=
  encode_interval_join table test 0 1024 1024 _ _ eprefix1 e1

def b2 : List (ℕ × ℕ) := [(2053,309),(2063,310),(2069,311),(2081,312),(2083,313),(2087,314),(2089,315),(2099,316),(2111,317),(2113,318),(2129,319),(2131,320),(2137,321),(2141,322),(2143,323),(2153,324),(2161,325),(2179,326),(2203,327),(2207,328),(2213,329),(2221,330),(2237,331),(2239,332),(2243,333),(2251,334),(2267,335),(2269,336),(2273,337),(2281,338),(2287,339),(2293,340),(2297,341),(2309,342),(2311,343),(2333,344),(2339,345),(2341,346),(2347,347),(2351,348),(2357,349),(2371,350),(2377,351),(2381,352),(2383,353),(2389,354),(2393,355),(2399,356),(2411,357),(2417,358),(2423,359),(2437,360),(2441,361),(2447,362),(2459,363),(2467,364),(2473,365),(2477,366),(2503,367),(2521,368),(2531,369),(2539,370),(2543,371),(2549,372),(2551,373),(2557,374),(2579,375),(2591,376),(2593,377),(2609,378),(2617,379),(2621,380),(2633,381),(2647,382),(2657,383),(2659,384),(2663,385),(2671,386),(2677,387),(2683,388),(2687,389),(2689,390),(2693,391),(2699,392),(2707,393),(2711,394),(2713,395),(2719,396),(2729,397),(2731,398),(2741,399),(2749,400),(2753,401),(2767,402),(2777,403),(2789,404),(2791,405),(2797,406),(2801,407),(2803,408),(2819,409),(2833,410),(2837,411),(2843,412),(2851,413),(2857,414),(2861,415),(2879,416),(2887,417),(2897,418),(2903,419),(2909,420),(2917,421),(2927,422),(2939,423),(2953,424),(2957,425),(2963,426),(2969,427),(2971,428),(2999,429),(3001,430),(3011,431),(3019,432),(3023,433),(3037,434),(3041,435),(3049,436),(3061,437),(3067,438)]
private theorem e2 : encode table test (List.range' 2048 1024) = b2 := by decide +kernel
def prefix3 := prefix2 ++ b2
theorem eprefix3 : encode table test (List.range' 0 3072) = prefix3 :=
  encode_interval_join table test 0 2048 1024 _ _ eprefix2 e2

def b3 : List (ℕ × ℕ) := [(3079,439),(3083,440),(3089,441),(3109,442),(3119,443),(3121,444),(3137,445),(3163,446),(3167,447),(3169,448),(3181,449),(3187,450),(3191,451),(3203,452),(3209,453),(3217,454),(3221,455),(3229,456),(3251,457),(3253,458),(3257,459),(3259,460),(3271,461),(3299,462),(3301,463),(3307,464),(3313,465),(3319,466),(3323,467),(3329,468),(3331,469),(3343,470),(3347,471),(3359,472),(3361,473),(3371,474),(3373,475),(3389,476),(3391,477),(3407,478),(3413,479),(3433,480),(3449,481),(3457,482),(3461,483),(3463,484),(3467,485),(3469,486),(3491,487),(3499,488),(3511,489),(3517,490),(3527,491),(3529,492),(3533,493),(3539,494),(3541,495),(3547,496),(3557,497),(3559,498),(3571,499),(3581,500),(3583,501),(3593,502),(3607,503),(3613,504),(3617,505),(3623,506),(3631,507),(3637,508),(3643,509),(3659,510),(3671,511),(3673,512),(3677,513),(3691,514),(3697,515),(3701,516),(3709,517),(3719,518),(3727,519),(3733,520),(3739,521),(3761,522),(3767,523),(3769,524),(3779,525),(3793,526),(3797,527),(3803,528),(3821,529),(3823,530),(3833,531),(3847,532),(3851,533),(3853,534),(3863,535),(3877,536),(3881,537),(3889,538),(3907,539),(3911,540),(3917,541),(3919,542),(3923,543),(3929,544),(3931,545),(3943,546),(3947,547),(3967,548),(3989,549),(4001,550),(4003,551),(4007,552),(4013,553),(4019,554),(4021,555),(4027,556),(4049,557),(4051,558),(4057,559),(4073,560),(4079,561),(4091,562),(4093,563)]
private theorem e3 : encode table test (List.range' 3072 1024) = b3 := by decide +kernel
def prefix4 := prefix3 ++ b3
theorem eprefix4 : encode table test (List.range' 0 4096) = prefix4 :=
  encode_interval_join table test 0 3072 1024 _ _ eprefix3 e3

def b4 : List (ℕ × ℕ) := [(4099,564),(4111,565),(4127,566),(4129,567),(4133,568),(4139,569),(4153,570),(4157,571),(4159,572),(4177,573),(4201,574),(4211,575),(4217,576),(4219,577),(4229,578),(4231,579),(4241,580),(4243,581),(4253,582),(4259,583),(4261,584),(4271,585),(4273,586),(4283,587),(4289,588),(4297,589),(4327,590),(4337,591),(4339,592),(4349,593),(4357,594),(4363,595),(4373,596),(4391,597),(4397,598),(4409,599),(4421,600),(4423,601),(4441,602),(4447,603),(4451,604),(4457,605),(4463,606),(4481,607),(4483,608),(4493,609),(4507,610),(4513,611),(4517,612),(4519,613),(4523,614),(4547,615),(4549,616),(4561,617),(4567,618),(4583,619),(4591,620),(4597,621),(4603,622),(4621,623),(4637,624),(4639,625),(4643,626),(4649,627),(4651,628),(4657,629),(4663,630),(4673,631),(4679,632),(4691,633),(4703,634),(4721,635),(4723,636),(4729,637),(4733,638),(4751,639),(4759,640),(4783,641),(4787,642),(4789,643),(4793,644),(4799,645),(4801,646),(4813,647),(4817,648),(4831,649),(4861,650),(4871,651),(4877,652),(4889,653),(4903,654),(4909,655),(4919,656),(4931,657),(4933,658),(4937,659),(4943,660),(4951,661),(4957,662),(4967,663),(4969,664),(4973,665),(4987,666),(4993,667),(4999,668),(5003,669),(5009,670),(5011,671),(5021,672),(5023,673),(5039,674),(5051,675),(5059,676),(5077,677),(5081,678),(5087,679),(5099,680),(5101,681),(5107,682),(5113,683),(5119,684)]
private theorem e4 : encode table test (List.range' 4096 1024) = b4 := by decide +kernel
def prefix5 := prefix4 ++ b4
theorem eprefix5 : encode table test (List.range' 0 5120) = prefix5 :=
  encode_interval_join table test 0 4096 1024 _ _ eprefix4 e4

def b5 : List (ℕ × ℕ) := [(5147,685),(5153,686),(5167,687),(5171,688),(5179,689),(5189,690),(5197,691),(5209,692),(5227,693),(5231,694),(5233,695),(5237,696),(5261,697),(5273,698),(5279,699),(5281,700),(5297,701),(5303,702),(5309,703),(5323,704),(5333,705),(5347,706),(5351,707),(5381,708),(5387,709),(5393,710),(5399,711),(5407,712),(5413,713),(5417,714),(5419,715),(5431,716),(5437,717),(5441,718),(5443,719),(5449,720),(5471,721),(5477,722),(5479,723),(5483,724),(5501,725),(5503,726),(5507,727),(5519,728),(5521,729),(5527,730),(5531,731),(5557,732),(5563,733),(5569,734),(5573,735),(5581,736),(5591,737),(5623,738),(5639,739),(5641,740),(5647,741),(5651,742),(5653,743),(5657,744),(5659,745),(5669,746),(5683,747),(5689,748),(5693,749),(5701,750),(5711,751),(5717,752),(5737,753),(5741,754),(5743,755),(5749,756),(5779,757),(5783,758),(5791,759),(5801,760),(5807,761),(5813,762),(5821,763),(5827,764),(5839,765),(5843,766),(5849,767),(5851,768),(5857,769),(5861,770),(5867,771),(5869,772),(5879,773),(5881,774),(5897,775),(5903,776),(5923,777),(5927,778),(5939,779),(5953,780),(5981,781),(5987,782),(6007,783),(6011,784),(6029,785),(6037,786),(6043,787),(6047,788),(6053,789),(6067,790),(6073,791),(6079,792),(6089,793),(6091,794),(6101,795),(6113,796),(6121,797),(6131,798),(6133,799),(6143,800)]
private theorem e5 : encode table test (List.range' 5120 1024) = b5 := by decide +kernel
def prefix6 := prefix5 ++ b5
theorem eprefix6 : encode table test (List.range' 0 6144) = prefix6 :=
  encode_interval_join table test 0 5120 1024 _ _ eprefix5 e5

def b6 : List (ℕ × ℕ) := [(6151,801),(6163,802),(6173,803),(6197,804),(6199,805),(6203,806),(6211,807),(6217,808),(6221,809),(6229,810),(6247,811),(6257,812),(6263,813),(6269,814),(6271,815),(6277,816),(6287,817),(6299,818),(6301,819),(6311,820),(6317,821),(6323,822),(6329,823),(6337,824),(6343,825),(6353,826),(6359,827),(6361,828),(6367,829),(6373,830),(6379,831),(6389,832),(6397,833),(6421,834),(6427,835),(6449,836),(6451,837),(6469,838),(6473,839),(6481,840),(6491,841),(6521,842),(6529,843),(6547,844),(6551,845),(6553,846),(6563,847),(6569,848),(6571,849),(6577,850),(6581,851),(6599,852),(6607,853),(6619,854),(6637,855),(6653,856),(6659,857),(6661,858),(6673,859),(6679,860),(6689,861),(6691,862),(6701,863),(6703,864),(6709,865),(6719,866),(6733,867),(6737,868),(6761,869),(6763,870),(6779,871),(6781,872),(6791,873),(6793,874),(6803,875),(6823,876),(6827,877),(6829,878),(6833,879),(6841,880),(6857,881),(6863,882),(6869,883),(6871,884),(6883,885),(6899,886),(6907,887),(6911,888),(6917,889),(6947,890),(6949,891),(6959,892),(6961,893),(6967,894),(6971,895),(6977,896),(6983,897),(6991,898),(6997,899),(7001,900),(7013,901),(7019,902),(7027,903),(7039,904),(7043,905),(7057,906),(7069,907),(7079,908),(7103,909),(7109,910),(7121,911),(7127,912),(7129,913),(7151,914),(7159,915)]
private theorem e6 : encode table test (List.range' 6144 1024) = b6 := by decide +kernel
def prefix7 := prefix6 ++ b6
theorem eprefix7 : encode table test (List.range' 0 7168) = prefix7 :=
  encode_interval_join table test 0 6144 1024 _ _ eprefix6 e6

def b7 : List (ℕ × ℕ) := [(7177,916),(7187,917),(7193,918),(7207,919),(7211,920),(7213,921),(7219,922),(7229,923),(7237,924),(7243,925),(7247,926),(7253,927),(7283,928),(7297,929),(7307,930),(7309,931),(7321,932),(7331,933),(7333,934),(7349,935),(7351,936),(7369,937),(7393,938),(7411,939),(7417,940),(7433,941),(7451,942),(7457,943),(7459,944),(7477,945),(7481,946),(7487,947),(7489,948),(7499,949),(7507,950),(7517,951),(7523,952),(7529,953),(7537,954),(7541,955),(7547,956),(7549,957),(7559,958),(7561,959),(7573,960),(7577,961),(7583,962),(7589,963),(7591,964),(7603,965),(7607,966),(7621,967),(7639,968),(7643,969),(7649,970),(7669,971),(7673,972),(7681,973),(7687,974),(7691,975),(7699,976),(7703,977),(7717,978),(7723,979),(7727,980),(7741,981),(7753,982),(7757,983),(7759,984),(7789,985),(7793,986),(7817,987),(7823,988),(7829,989),(7841,990),(7853,991),(7867,992),(7873,993),(7877,994),(7879,995),(7883,996),(7901,997),(7907,998),(7919,999),(7927,1000),(7933,1001),(7937,1002),(7949,1003),(7951,1004),(7963,1005),(7993,1006),(8009,1007),(8011,1008),(8017,1009),(8039,1010),(8053,1011),(8059,1012),(8069,1013),(8081,1014),(8087,1015),(8089,1016),(8093,1017),(8101,1018),(8111,1019),(8117,1020),(8123,1021),(8147,1022),(8161,1023),(8167,1024),(8171,1025),(8179,1026),(8191,1027)]
private theorem e7 : encode table test (List.range' 7168 1024) = b7 := by decide +kernel
def prefix8 := prefix7 ++ b7
theorem eprefix8 : encode table test (List.range' 0 8192) = prefix8 :=
  encode_interval_join table test 0 7168 1024 _ _ eprefix7 e7

def b8 : List (ℕ × ℕ) := [(8209,1028),(8219,1029),(8221,1030),(8231,1031),(8233,1032),(8237,1033),(8243,1034),(8263,1035),(8269,1036),(8273,1037),(8287,1038),(8291,1039),(8293,1040),(8297,1041),(8311,1042),(8317,1043),(8329,1044),(8353,1045),(8363,1046),(8369,1047),(8377,1048),(8387,1049),(8389,1050),(8419,1051),(8423,1052),(8429,1053),(8431,1054),(8443,1055),(8447,1056),(8461,1057),(8467,1058),(8501,1059),(8513,1060),(8521,1061),(8527,1062),(8537,1063),(8539,1064),(8543,1065),(8563,1066),(8573,1067),(8581,1068),(8597,1069),(8599,1070),(8609,1071),(8623,1072),(8627,1073),(8629,1074),(8641,1075),(8647,1076),(8663,1077),(8669,1078),(8677,1079),(8681,1080),(8689,1081),(8693,1082),(8699,1083),(8707,1084),(8713,1085),(8719,1086),(8731,1087),(8737,1088),(8741,1089),(8747,1090),(8753,1091),(8761,1092),(8779,1093),(8783,1094),(8803,1095),(8807,1096),(8819,1097),(8821,1098),(8831,1099),(8837,1100),(8839,1101),(8849,1102),(8861,1103),(8863,1104),(8867,1105),(8887,1106),(8893,1107),(8923,1108),(8929,1109),(8933,1110),(8941,1111),(8951,1112),(8963,1113),(8969,1114),(8971,1115),(8999,1116),(9001,1117),(9007,1118),(9011,1119),(9013,1120),(9029,1121),(9041,1122),(9043,1123),(9049,1124),(9059,1125),(9067,1126),(9091,1127),(9103,1128),(9109,1129),(9127,1130),(9133,1131),(9137,1132),(9151,1133),(9157,1134),(9161,1135),(9173,1136),(9181,1137),(9187,1138),(9199,1139),(9203,1140),(9209,1141)]
private theorem e8 : encode table test (List.range' 8192 1024) = b8 := by decide +kernel
def prefix9 := prefix8 ++ b8
theorem eprefix9 : encode table test (List.range' 0 9216) = prefix9 :=
  encode_interval_join table test 0 8192 1024 _ _ eprefix8 e8

def b9 : List (ℕ × ℕ) := [(9221,1142),(9227,1143),(9239,1144),(9241,1145),(9257,1146),(9277,1147),(9281,1148),(9283,1149),(9293,1150),(9311,1151),(9319,1152),(9323,1153),(9337,1154),(9341,1155),(9343,1156),(9349,1157),(9371,1158),(9377,1159),(9391,1160),(9397,1161),(9403,1162),(9413,1163),(9419,1164),(9421,1165),(9431,1166),(9433,1167),(9437,1168),(9439,1169),(9461,1170),(9463,1171),(9467,1172),(9473,1173),(9479,1174),(9491,1175),(9497,1176),(9511,1177),(9521,1178),(9533,1179),(9539,1180),(9547,1181),(9551,1182),(9587,1183),(9601,1184),(9613,1185),(9619,1186),(9623,1187),(9629,1188),(9631,1189),(9643,1190),(9649,1191),(9661,1192),(9677,1193),(9679,1194),(9689,1195),(9697,1196),(9719,1197),(9721,1198),(9733,1199),(9739,1200),(9743,1201),(9749,1202),(9767,1203),(9769,1204),(9781,1205),(9787,1206),(9791,1207),(9803,1208),(9811,1209),(9817,1210),(9829,1211),(9833,1212),(9839,1213),(9851,1214),(9857,1215),(9859,1216),(9871,1217),(9883,1218),(9887,1219),(9901,1220),(9907,1221),(9923,1222),(9929,1223),(9931,1224),(9941,1225),(9949,1226),(9967,1227),(9973,1228),(10007,1229),(10009,1230),(10037,1231),(10039,1232),(10061,1233),(10067,1234),(10069,1235),(10079,1236),(10091,1237),(10093,1238),(10099,1239),(10103,1240),(10111,1241),(10133,1242),(10139,1243),(10141,1244),(10151,1245),(10159,1246),(10163,1247),(10169,1248),(10177,1249),(10181,1250),(10193,1251),(10211,1252),(10223,1253)]
private theorem e9 : encode table test (List.range' 9216 1024) = b9 := by decide +kernel
def prefix10 := prefix9 ++ b9
theorem eprefix10 : encode table test (List.range' 0 10240) = prefix10 :=
  encode_interval_join table test 0 9216 1024 _ _ eprefix9 e9

def b10 : List (ℕ × ℕ) := [(10243,1254),(10247,1255),(10253,1256),(10259,1257),(10267,1258),(10271,1259),(10273,1260),(10289,1261),(10301,1262),(10303,1263),(10313,1264),(10321,1265),(10331,1266),(10333,1267),(10337,1268),(10343,1269),(10357,1270),(10369,1271),(10391,1272),(10399,1273),(10427,1274),(10429,1275),(10433,1276),(10453,1277),(10457,1278),(10459,1279),(10463,1280),(10477,1281),(10487,1282),(10499,1283),(10501,1284),(10513,1285),(10529,1286),(10531,1287),(10559,1288),(10567,1289),(10589,1290),(10597,1291),(10601,1292),(10607,1293),(10613,1294),(10627,1295),(10631,1296),(10639,1297),(10651,1298),(10657,1299),(10663,1300),(10667,1301),(10687,1302),(10691,1303),(10709,1304),(10711,1305),(10723,1306),(10729,1307),(10733,1308),(10739,1309),(10753,1310),(10771,1311),(10781,1312),(10789,1313),(10799,1314),(10831,1315),(10837,1316),(10847,1317),(10853,1318),(10859,1319),(10861,1320),(10867,1321),(10883,1322),(10889,1323),(10891,1324),(10903,1325),(10909,1326),(10937,1327),(10939,1328),(10949,1329),(10957,1330),(10973,1331),(10979,1332),(10987,1333),(10993,1334),(11003,1335),(11027,1336),(11047,1337),(11057,1338),(11059,1339),(11069,1340),(11071,1341),(11083,1342),(11087,1343),(11093,1344),(11113,1345),(11117,1346),(11119,1347),(11131,1348),(11149,1349),(11159,1350),(11161,1351),(11171,1352),(11173,1353),(11177,1354),(11197,1355),(11213,1356),(11239,1357),(11243,1358),(11251,1359),(11257,1360),(11261,1361)]
private theorem e10 : encode table test (List.range' 10240 1024) = b10 := by decide +kernel
def prefix11 := prefix10 ++ b10
theorem eprefix11 : encode table test (List.range' 0 11264) = prefix11 :=
  encode_interval_join table test 0 10240 1024 _ _ eprefix10 e10

def b11 : List (ℕ × ℕ) := [(11273,1362),(11279,1363),(11287,1364),(11299,1365),(11311,1366),(11317,1367),(11321,1368),(11329,1369),(11351,1370),(11353,1371),(11369,1372),(11383,1373),(11393,1374),(11399,1375),(11411,1376),(11423,1377),(11437,1378),(11443,1379),(11447,1380),(11467,1381),(11471,1382),(11483,1383),(11489,1384),(11491,1385),(11497,1386),(11503,1387),(11519,1388),(11527,1389),(11549,1390),(11551,1391),(11579,1392),(11587,1393),(11593,1394),(11597,1395),(11617,1396),(11621,1397),(11633,1398),(11657,1399),(11677,1400),(11681,1401),(11689,1402),(11699,1403),(11701,1404),(11717,1405),(11719,1406),(11731,1407),(11743,1408),(11777,1409),(11779,1410),(11783,1411),(11789,1412),(11801,1413),(11807,1414),(11813,1415),(11821,1416),(11827,1417),(11831,1418),(11833,1419),(11839,1420),(11863,1421),(11867,1422),(11887,1423),(11897,1424),(11903,1425),(11909,1426),(11923,1427),(11927,1428),(11933,1429),(11939,1430),(11941,1431),(11953,1432),(11959,1433),(11969,1434),(11971,1435),(11981,1436),(11987,1437),(12007,1438),(12011,1439),(12037,1440),(12041,1441),(12043,1442),(12049,1443),(12071,1444),(12073,1445),(12097,1446),(12101,1447),(12107,1448),(12109,1449),(12113,1450),(12119,1451),(12143,1452),(12149,1453),(12157,1454),(12161,1455),(12163,1456),(12197,1457),(12203,1458),(12211,1459),(12227,1460),(12239,1461),(12241,1462),(12251,1463),(12253,1464),(12263,1465),(12269,1466),(12277,1467),(12281,1468)]
private theorem e11 : encode table test (List.range' 11264 1024) = b11 := by decide +kernel
def prefix12 := prefix11 ++ b11
theorem eprefix12 : encode table test (List.range' 0 12288) = prefix12 :=
  encode_interval_join table test 0 11264 1024 _ _ eprefix11 e11

def b12 : List (ℕ × ℕ) := [(12289,1469),(12301,1470),(12323,1471),(12329,1472),(12343,1473),(12347,1474),(12373,1475),(12377,1476),(12379,1477),(12391,1478),(12401,1479),(12409,1480),(12413,1481),(12421,1482),(12433,1483),(12437,1484),(12451,1485),(12457,1486),(12473,1487),(12479,1488),(12487,1489),(12491,1490),(12497,1491),(12503,1492),(12511,1493),(12517,1494),(12527,1495),(12539,1496),(12541,1497),(12547,1498),(12553,1499),(12569,1500),(12577,1501),(12583,1502),(12589,1503),(12601,1504),(12611,1505),(12613,1506),(12619,1507),(12637,1508),(12641,1509),(12647,1510),(12653,1511),(12659,1512),(12671,1513),(12689,1514),(12697,1515),(12703,1516),(12713,1517),(12721,1518),(12739,1519),(12743,1520),(12757,1521),(12763,1522),(12781,1523),(12791,1524),(12799,1525),(12809,1526),(12821,1527),(12823,1528),(12829,1529),(12841,1530),(12853,1531),(12889,1532),(12893,1533),(12899,1534),(12907,1535),(12911,1536),(12917,1537),(12919,1538),(12923,1539),(12941,1540),(12953,1541),(12959,1542),(12967,1543),(12973,1544),(12979,1545),(12983,1546),(13001,1547),(13003,1548),(13007,1549),(13009,1550),(13033,1551),(13037,1552),(13043,1553),(13049,1554),(13063,1555),(13093,1556),(13099,1557),(13103,1558),(13109,1559),(13121,1560),(13127,1561),(13147,1562),(13151,1563),(13159,1564),(13163,1565),(13171,1566),(13177,1567),(13183,1568),(13187,1569),(13217,1570),(13219,1571),(13229,1572),(13241,1573),(13249,1574),(13259,1575),(13267,1576),(13291,1577),(13297,1578),(13309,1579)]
private theorem e12 : encode table test (List.range' 12288 1024) = b12 := by decide +kernel
def prefix13 := prefix12 ++ b12
theorem eprefix13 : encode table test (List.range' 0 13312) = prefix13 :=
  encode_interval_join table test 0 12288 1024 _ _ eprefix12 e12

def b13 : List (ℕ × ℕ) := [(13313,1580),(13327,1581),(13331,1582),(13337,1583),(13339,1584),(13367,1585),(13381,1586),(13397,1587),(13399,1588),(13411,1589),(13417,1590),(13421,1591),(13441,1592),(13451,1593),(13457,1594),(13463,1595),(13469,1596),(13477,1597),(13487,1598),(13499,1599),(13513,1600),(13523,1601),(13537,1602),(13553,1603),(13567,1604),(13577,1605),(13591,1606),(13597,1607),(13613,1608),(13619,1609),(13627,1610),(13633,1611),(13649,1612),(13669,1613),(13679,1614),(13681,1615),(13687,1616),(13691,1617),(13693,1618),(13697,1619),(13709,1620),(13711,1621),(13721,1622),(13723,1623),(13729,1624),(13751,1625),(13757,1626),(13759,1627),(13763,1628),(13781,1629),(13789,1630),(13799,1631),(13807,1632),(13829,1633),(13831,1634),(13841,1635),(13859,1636),(13873,1637),(13877,1638),(13879,1639),(13883,1640),(13901,1641),(13903,1642),(13907,1643),(13913,1644),(13921,1645),(13931,1646),(13933,1647),(13963,1648),(13967,1649),(13997,1650),(13999,1651),(14009,1652),(14011,1653),(14029,1654),(14033,1655),(14051,1656),(14057,1657),(14071,1658),(14081,1659),(14083,1660),(14087,1661),(14107,1662),(14143,1663),(14149,1664),(14153,1665),(14159,1666),(14173,1667),(14177,1668),(14197,1669),(14207,1670),(14221,1671),(14243,1672),(14249,1673),(14251,1674),(14281,1675),(14293,1676),(14303,1677),(14321,1678),(14323,1679),(14327,1680)]
private theorem e13 : encode table test (List.range' 13312 1024) = b13 := by decide +kernel
def prefix14 := prefix13 ++ b13
theorem eprefix14 : encode table test (List.range' 0 14336) = prefix14 :=
  encode_interval_join table test 0 13312 1024 _ _ eprefix13 e13

def b14 : List (ℕ × ℕ) := [(14341,1681),(14347,1682),(14369,1683),(14387,1684),(14389,1685),(14401,1686),(14407,1687),(14411,1688),(14419,1689),(14423,1690),(14431,1691),(14437,1692),(14447,1693),(14449,1694),(14461,1695),(14479,1696),(14489,1697),(14503,1698),(14519,1699),(14533,1700),(14537,1701),(14543,1702),(14549,1703),(14551,1704),(14557,1705),(14561,1706),(14563,1707),(14591,1708),(14593,1709),(14621,1710),(14627,1711),(14629,1712),(14633,1713),(14639,1714),(14653,1715),(14657,1716),(14669,1717),(14683,1718),(14699,1719),(14713,1720),(14717,1721),(14723,1722),(14731,1723),(14737,1724),(14741,1725),(14747,1726),(14753,1727),(14759,1728),(14767,1729),(14771,1730),(14779,1731),(14783,1732),(14797,1733),(14813,1734),(14821,1735),(14827,1736),(14831,1737),(14843,1738),(14851,1739),(14867,1740),(14869,1741),(14879,1742),(14887,1743),(14891,1744),(14897,1745),(14923,1746),(14929,1747),(14939,1748),(14947,1749),(14951,1750),(14957,1751),(14969,1752),(14983,1753),(15013,1754),(15017,1755),(15031,1756),(15053,1757),(15061,1758),(15073,1759),(15077,1760),(15083,1761),(15091,1762),(15101,1763),(15107,1764),(15121,1765),(15131,1766),(15137,1767),(15139,1768),(15149,1769),(15161,1770),(15173,1771),(15187,1772),(15193,1773),(15199,1774),(15217,1775),(15227,1776),(15233,1777),(15241,1778),(15259,1779),(15263,1780),(15269,1781),(15271,1782),(15277,1783),(15287,1784),(15289,1785),(15299,1786),(15307,1787),(15313,1788),(15319,1789),(15329,1790),(15331,1791),(15349,1792),(15359,1793)]
private theorem e14 : encode table test (List.range' 14336 1024) = b14 := by decide +kernel
def prefix15 := prefix14 ++ b14
theorem eprefix15 : encode table test (List.range' 0 15360) = prefix15 :=
  encode_interval_join table test 0 14336 1024 _ _ eprefix14 e14

def b15 : List (ℕ × ℕ) := [(15361,1794),(15373,1795),(15377,1796),(15383,1797),(15391,1798),(15401,1799),(15413,1800),(15427,1801),(15439,1802),(15443,1803),(15451,1804),(15461,1805),(15467,1806),(15473,1807),(15493,1808),(15497,1809),(15511,1810),(15527,1811),(15541,1812),(15551,1813),(15559,1814),(15569,1815),(15581,1816),(15583,1817),(15601,1818),(15607,1819),(15619,1820),(15629,1821),(15641,1822),(15643,1823),(15647,1824),(15649,1825),(15661,1826),(15667,1827),(15671,1828),(15679,1829),(15683,1830),(15727,1831),(15731,1832),(15733,1833),(15737,1834),(15739,1835),(15749,1836),(15761,1837),(15767,1838),(15773,1839),(15787,1840),(15791,1841),(15797,1842),(15803,1843),(15809,1844),(15817,1845),(15823,1846),(15859,1847),(15877,1848),(15881,1849),(15887,1850),(15889,1851),(15901,1852),(15907,1853),(15913,1854),(15919,1855),(15923,1856),(15937,1857),(15959,1858),(15971,1859),(15973,1860),(15991,1861),(16001,1862),(16007,1863),(16033,1864),(16057,1865),(16061,1866),(16063,1867),(16067,1868),(16069,1869),(16073,1870),(16087,1871),(16091,1872),(16097,1873),(16103,1874),(16111,1875),(16127,1876),(16139,1877),(16141,1878),(16183,1879),(16187,1880),(16189,1881),(16193,1882),(16217,1883),(16223,1884),(16229,1885),(16231,1886),(16249,1887),(16253,1888),(16267,1889),(16273,1890),(16301,1891),(16319,1892),(16333,1893),(16339,1894),(16349,1895),(16361,1896),(16363,1897),(16369,1898),(16381,1899)]
private theorem e15 : encode table test (List.range' 15360 1024) = b15 := by decide +kernel
def prefix16 := prefix15 ++ b15
theorem eprefix16 : encode table test (List.range' 0 16384) = prefix16 :=
  encode_interval_join table test 0 15360 1024 _ _ eprefix15 e15

def b16 : List (ℕ × ℕ) := [(16411,1900),(16417,1901),(16421,1902),(16427,1903),(16433,1904),(16447,1905),(16451,1906),(16453,1907),(16477,1908),(16481,1909),(16487,1910),(16493,1911),(16519,1912),(16529,1913),(16547,1914),(16553,1915),(16561,1916),(16567,1917),(16573,1918),(16603,1919),(16607,1920),(16619,1921),(16631,1922),(16633,1923),(16649,1924),(16651,1925),(16657,1926),(16661,1927),(16673,1928),(16691,1929),(16693,1930),(16699,1931),(16703,1932),(16729,1933),(16741,1934),(16747,1935),(16759,1936),(16763,1937),(16787,1938),(16811,1939),(16823,1940),(16829,1941),(16831,1942),(16843,1943),(16871,1944),(16879,1945),(16883,1946),(16889,1947),(16901,1948),(16903,1949),(16921,1950),(16927,1951),(16931,1952),(16937,1953),(16943,1954),(16963,1955),(16979,1956),(16981,1957),(16987,1958),(16993,1959),(17011,1960),(17021,1961),(17027,1962),(17029,1963),(17033,1964),(17041,1965),(17047,1966),(17053,1967),(17077,1968),(17093,1969),(17099,1970),(17107,1971),(17117,1972),(17123,1973),(17137,1974),(17159,1975),(17167,1976),(17183,1977),(17189,1978),(17191,1979),(17203,1980),(17207,1981),(17209,1982),(17231,1983),(17239,1984),(17257,1985),(17291,1986),(17293,1987),(17299,1988),(17317,1989),(17321,1990),(17327,1991),(17333,1992),(17341,1993),(17351,1994),(17359,1995),(17377,1996),(17383,1997),(17387,1998),(17389,1999),(17393,2000),(17401,2001)]
private theorem e16 : encode table test (List.range' 16384 1024) = b16 := by decide +kernel
def prefix17 := prefix16 ++ b16
theorem eprefix17 : encode table test (List.range' 0 17408) = prefix17 :=
  encode_interval_join table test 0 16384 1024 _ _ eprefix16 e16

def b17 : List (ℕ × ℕ) := [(17417,2002),(17419,2003),(17431,2004),(17443,2005),(17449,2006),(17467,2007),(17471,2008),(17477,2009),(17483,2010),(17489,2011),(17491,2012),(17497,2013),(17509,2014),(17519,2015),(17539,2016),(17551,2017),(17569,2018),(17573,2019),(17579,2020),(17581,2021),(17597,2022),(17599,2023),(17609,2024),(17623,2025),(17627,2026),(17657,2027),(17659,2028),(17669,2029),(17681,2030),(17683,2031),(17707,2032),(17713,2033),(17729,2034),(17737,2035),(17747,2036),(17749,2037),(17761,2038),(17783,2039),(17789,2040),(17791,2041),(17807,2042),(17827,2043),(17837,2044),(17839,2045),(17851,2046),(17863,2047),(17881,2048),(17891,2049),(17903,2050),(17909,2051),(17911,2052),(17921,2053),(17923,2054),(17929,2055),(17939,2056),(17957,2057),(17959,2058),(17971,2059),(17977,2060),(17981,2061),(17987,2062),(17989,2063),(18013,2064),(18041,2065),(18043,2066),(18047,2067),(18049,2068),(18059,2069),(18061,2070),(18077,2071),(18089,2072),(18097,2073),(18119,2074),(18121,2075),(18127,2076),(18131,2077),(18133,2078),(18143,2079),(18149,2080),(18169,2081),(18181,2082),(18191,2083),(18199,2084),(18211,2085),(18217,2086),(18223,2087),(18229,2088),(18233,2089),(18251,2090),(18253,2091),(18257,2092),(18269,2093),(18287,2094),(18289,2095),(18301,2096),(18307,2097),(18311,2098),(18313,2099),(18329,2100),(18341,2101),(18353,2102),(18367,2103),(18371,2104),(18379,2105),(18397,2106),(18401,2107),(18413,2108),(18427,2109)]
private theorem e17 : encode table test (List.range' 17408 1024) = b17 := by decide +kernel
def prefix18 := prefix17 ++ b17
theorem eprefix18 : encode table test (List.range' 0 18432) = prefix18 :=
  encode_interval_join table test 0 17408 1024 _ _ eprefix17 e17

def b18 : List (ℕ × ℕ) := [(18433,2110),(18439,2111),(18443,2112),(18451,2113),(18457,2114),(18461,2115),(18481,2116),(18493,2117),(18503,2118),(18517,2119),(18521,2120),(18523,2121),(18539,2122),(18541,2123),(18553,2124),(18583,2125),(18587,2126),(18593,2127),(18617,2128),(18637,2129),(18661,2130),(18671,2131),(18679,2132),(18691,2133),(18701,2134),(18713,2135),(18719,2136),(18731,2137),(18743,2138),(18749,2139),(18757,2140),(18773,2141),(18787,2142),(18793,2143),(18797,2144),(18803,2145),(18839,2146),(18859,2147),(18869,2148),(18899,2149),(18911,2150),(18913,2151),(18917,2152),(18919,2153),(18947,2154),(18959,2155),(18973,2156),(18979,2157),(19001,2158),(19009,2159),(19013,2160),(19031,2161),(19037,2162),(19051,2163),(19069,2164),(19073,2165),(19079,2166),(19081,2167),(19087,2168),(19121,2169),(19139,2170),(19141,2171),(19157,2172),(19163,2173),(19181,2174),(19183,2175),(19207,2176),(19211,2177),(19213,2178),(19219,2179),(19231,2180),(19237,2181),(19249,2182),(19259,2183),(19267,2184),(19273,2185),(19289,2186),(19301,2187),(19309,2188),(19319,2189),(19333,2190),(19373,2191),(19379,2192),(19381,2193),(19387,2194),(19391,2195),(19403,2196),(19417,2197),(19421,2198),(19423,2199),(19427,2200),(19429,2201),(19433,2202),(19441,2203),(19447,2204)]
private theorem e18 : encode table test (List.range' 18432 1024) = b18 := by decide +kernel
def prefix19 := prefix18 ++ b18
theorem eprefix19 : encode table test (List.range' 0 19456) = prefix19 :=
  encode_interval_join table test 0 18432 1024 _ _ eprefix18 e18

def b19 : List (ℕ × ℕ) := [(19457,2205),(19463,2206),(19469,2207),(19471,2208),(19477,2209),(19483,2210),(19489,2211),(19501,2212),(19507,2213),(19531,2214),(19541,2215),(19543,2216),(19553,2217),(19559,2218),(19571,2219),(19577,2220),(19583,2221),(19597,2222),(19603,2223),(19609,2224),(19661,2225),(19681,2226),(19687,2227),(19697,2228),(19699,2229),(19709,2230),(19717,2231),(19727,2232),(19739,2233),(19751,2234),(19753,2235),(19759,2236),(19763,2237),(19777,2238),(19793,2239),(19801,2240),(19813,2241),(19819,2242),(19841,2243),(19843,2244),(19853,2245),(19861,2246),(19867,2247),(19889,2248),(19891,2249),(19913,2250),(19919,2251),(19927,2252),(19937,2253),(19949,2254),(19961,2255),(19963,2256),(19973,2257),(19979,2258),(19991,2259),(19993,2260),(19997,2261),(20011,2262),(20021,2263),(20023,2264),(20029,2265),(20047,2266),(20051,2267),(20063,2268),(20071,2269),(20089,2270),(20101,2271),(20107,2272),(20113,2273),(20117,2274),(20123,2275),(20129,2276),(20143,2277),(20147,2278),(20149,2279),(20161,2280),(20173,2281),(20177,2282),(20183,2283),(20201,2284),(20219,2285),(20231,2286),(20233,2287),(20249,2288),(20261,2289),(20269,2290),(20287,2291),(20297,2292),(20323,2293),(20327,2294),(20333,2295),(20341,2296),(20347,2297),(20353,2298),(20357,2299),(20359,2300),(20369,2301),(20389,2302),(20393,2303),(20399,2304),(20407,2305),(20411,2306),(20431,2307),(20441,2308),(20443,2309),(20477,2310),(20479,2311)]
private theorem e19 : encode table test (List.range' 19456 1024) = b19 := by decide +kernel
def prefix20 := prefix19 ++ b19
theorem eprefix20 : encode table test (List.range' 0 20480) = prefix20 :=
  encode_interval_join table test 0 19456 1024 _ _ eprefix19 e19

def b20 : List (ℕ × ℕ) := [(20483,2312),(20507,2313),(20509,2314),(20521,2315),(20533,2316),(20543,2317),(20549,2318),(20551,2319),(20563,2320),(20593,2321),(20599,2322),(20611,2323),(20627,2324),(20639,2325),(20641,2326),(20663,2327),(20681,2328),(20693,2329),(20707,2330),(20717,2331),(20719,2332),(20731,2333),(20743,2334),(20747,2335),(20749,2336),(20753,2337),(20759,2338),(20771,2339),(20773,2340),(20789,2341),(20807,2342),(20809,2343),(20849,2344),(20857,2345),(20873,2346),(20879,2347),(20887,2348),(20897,2349),(20899,2350),(20903,2351),(20921,2352),(20929,2353),(20939,2354),(20947,2355),(20959,2356),(20963,2357),(20981,2358),(20983,2359),(21001,2360),(21011,2361),(21013,2362),(21017,2363),(21019,2364),(21023,2365),(21031,2366),(21059,2367),(21061,2368),(21067,2369),(21089,2370),(21101,2371),(21107,2372),(21121,2373),(21139,2374),(21143,2375),(21149,2376),(21157,2377),(21163,2378),(21169,2379),(21179,2380),(21187,2381),(21191,2382),(21193,2383),(21211,2384),(21221,2385),(21227,2386),(21247,2387),(21269,2388),(21277,2389),(21283,2390),(21313,2391),(21317,2392),(21319,2393),(21323,2394),(21341,2395),(21347,2396),(21377,2397),(21379,2398),(21383,2399),(21391,2400),(21397,2401),(21401,2402),(21407,2403),(21419,2404),(21433,2405),(21467,2406),(21481,2407),(21487,2408),(21491,2409),(21493,2410),(21499,2411),(21503,2412)]
private theorem e20 : encode table test (List.range' 20480 1024) = b20 := by decide +kernel
def prefix21 := prefix20 ++ b20
theorem eprefix21 : encode table test (List.range' 0 21504) = prefix21 :=
  encode_interval_join table test 0 20480 1024 _ _ eprefix20 e20

def b21 : List (ℕ × ℕ) := [(21517,2413),(21521,2414),(21523,2415),(21529,2416),(21557,2417),(21559,2418),(21563,2419),(21569,2420),(21577,2421),(21587,2422),(21589,2423),(21599,2424),(21601,2425),(21611,2426),(21613,2427),(21617,2428),(21647,2429),(21649,2430),(21661,2431),(21673,2432),(21683,2433),(21701,2434),(21713,2435),(21727,2436),(21737,2437),(21739,2438),(21751,2439),(21757,2440),(21767,2441),(21773,2442),(21787,2443),(21799,2444),(21803,2445),(21817,2446),(21821,2447),(21839,2448),(21841,2449),(21851,2450),(21859,2451),(21863,2452),(21871,2453),(21881,2454),(21893,2455),(21911,2456),(21929,2457),(21937,2458),(21943,2459),(21961,2460),(21977,2461),(21991,2462),(21997,2463),(22003,2464),(22013,2465),(22027,2466),(22031,2467),(22037,2468),(22039,2469),(22051,2470),(22063,2471),(22067,2472),(22073,2473),(22079,2474),(22091,2475),(22093,2476),(22109,2477),(22111,2478),(22123,2479),(22129,2480),(22133,2481),(22147,2482),(22153,2483),(22157,2484),(22159,2485),(22171,2486),(22189,2487),(22193,2488),(22229,2489),(22247,2490),(22259,2491),(22271,2492),(22273,2493),(22277,2494),(22279,2495),(22283,2496),(22291,2497),(22303,2498),(22307,2499),(22343,2500),(22349,2501),(22367,2502),(22369,2503),(22381,2504),(22391,2505),(22397,2506),(22409,2507),(22433,2508),(22441,2509),(22447,2510),(22453,2511),(22469,2512),(22481,2513),(22483,2514),(22501,2515),(22511,2516)]
private theorem e21 : encode table test (List.range' 21504 1024) = b21 := by decide +kernel
def prefix22 := prefix21 ++ b21
theorem eprefix22 : encode table test (List.range' 0 22528) = prefix22 :=
  encode_interval_join table test 0 21504 1024 _ _ eprefix21 e21

def b22 : List (ℕ × ℕ) := [(22531,2517),(22541,2518),(22543,2519),(22549,2520),(22567,2521),(22571,2522),(22573,2523),(22613,2524),(22619,2525),(22621,2526),(22637,2527),(22639,2528),(22643,2529),(22651,2530),(22669,2531),(22679,2532),(22691,2533),(22697,2534),(22699,2535),(22709,2536),(22717,2537),(22721,2538),(22727,2539),(22739,2540),(22741,2541),(22751,2542),(22769,2543),(22777,2544),(22783,2545),(22787,2546),(22807,2547),(22811,2548),(22817,2549),(22853,2550),(22859,2551),(22861,2552),(22871,2553),(22877,2554),(22901,2555),(22907,2556),(22921,2557),(22937,2558),(22943,2559),(22961,2560),(22963,2561),(22973,2562),(22993,2563),(23003,2564),(23011,2565),(23017,2566),(23021,2567),(23027,2568),(23029,2569),(23039,2570),(23041,2571),(23053,2572),(23057,2573),(23059,2574),(23063,2575),(23071,2576),(23081,2577),(23087,2578),(23099,2579),(23117,2580),(23131,2581),(23143,2582),(23159,2583),(23167,2584),(23173,2585),(23189,2586),(23197,2587),(23201,2588),(23203,2589),(23209,2590),(23227,2591),(23251,2592),(23269,2593),(23279,2594),(23291,2595),(23293,2596),(23297,2597),(23311,2598),(23321,2599),(23327,2600),(23333,2601),(23339,2602),(23357,2603),(23369,2604),(23371,2605),(23399,2606),(23417,2607),(23431,2608),(23447,2609),(23459,2610),(23473,2611),(23497,2612),(23509,2613),(23531,2614),(23537,2615),(23539,2616),(23549,2617)]
private theorem e22 : encode table test (List.range' 22528 1024) = b22 := by decide +kernel
def prefix23 := prefix22 ++ b22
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

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-! Shared survivor counts for the 125 upper-rank trajectory anchors.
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

private def r0 : List (ℕ × ℕ) := [(143083,24787),(342531,55294),(524286,82662),(1048572,164123),(1572858,247313),(2097144,331516)]
private theorem h0 : Good 0 r0 :=
  checkBlock 0 2097144 0 r0 zero (by decide +kernel)

private def r1 : List (ℕ × ℕ) := [(524286,416329),(1048572,501515),(1572858,587106),(2097144,672887)]
private theorem h1 : Good 2097144 r1 :=
  checkBlock 2097144 2097144 331516 r1 (h0 (2097144,331516) (by decide)) (by decide +kernel)

private def r2 : List (ℕ × ℕ) := [(524286,758975),(1048572,845105),(1572858,931489),(2097144,1017988)]
private theorem h2 : Good 4194288 r2 :=
  checkBlock 4194288 2097144 672887 r2 (h1 (2097144,672887) (by decide)) (by decide +kernel)

private def r3 : List (ℕ × ℕ) := [(524286,1104557),(1048572,1191238),(1572858,1278051),(2097144,1364866)]
private theorem h3 : Good 6291432 r3 :=
  checkBlock 6291432 2097144 1017988 r3 (h2 (2097144,1017988) (by decide)) (by decide +kernel)

private def r4 : List (ℕ × ℕ) := [(524286,1451843),(1048572,1538815),(1572858,1625843),(2097144,1712908)]
private theorem h4 : Good 8388576 r4 :=
  checkBlock 8388576 2097144 1364866 r4 (h3 (2097144,1364866) (by decide)) (by decide +kernel)

private def r5 : List (ℕ × ℕ) := [(524286,1800119),(1048572,1887285),(1572858,1974482),(2097144,2061763)]
private theorem h5 : Good 10485720 r5 :=
  checkBlock 10485720 2097144 1712908 r5 (h4 (2097144,1712908) (by decide)) (by decide +kernel)

private def r6 : List (ℕ × ℕ) := [(524286,2149012),(1048572,2236331),(1572858,2323716),(2097144,2411119)]
private theorem h6 : Good 12582864 r6 :=
  checkBlock 12582864 2097144 2061763 r6 (h5 (2097144,2061763) (by decide)) (by decide +kernel)

private def r7 : List (ℕ × ℕ) := [(524286,2498586),(1048572,2585999),(1572858,2673456),(2097144,2760928)]
private theorem h7 : Good 14680008 r7 :=
  checkBlock 14680008 2097144 2411119 r7 (h6 (2097144,2411119) (by decide)) (by decide +kernel)

private def r8 : List (ℕ × ℕ) := [(37529,2767187),(524286,2848330),(1048572,2935827),(1572858,3023370),(1604920,3028719),(2097144,3110961)]
private theorem h8 : Good 16777152 r8 :=
  checkBlock 16777152 2097144 2760928 r8 (h7 (2097144,2760928) (by decide)) (by decide +kernel)

private def r9 : List (ℕ × ℕ) := [(524286,3198575),(1039196,3284645),(1048572,3286216),(1572858,3373792),(2097144,3461362)]
private theorem h9 : Good 18874296 r9 :=
  checkBlock 18874296 2097144 3110961 r9 (h8 (2097144,3110961) (by decide)) (by decide +kernel)

private def r10 : List (ℕ × ℕ) := [(524286,3548945),(1048572,3636547),(1572858,3724234),(2097144,3811967)]
private theorem h10 : Good 20971440 r10 :=
  checkBlock 20971440 2097144 3461362 r10 (h9 (2097144,3461362) (by decide)) (by decide +kernel)

private def r11 : List (ℕ × ℕ) := [(524286,3899600),(1048572,3987193),(1572858,4074883),(2097144,4162679)]
private theorem h11 : Good 23068584 r11 :=
  checkBlock 23068584 2097144 3811967 r11 (h10 (2097144,3811967) (by decide)) (by decide +kernel)

private def r12 : List (ℕ × ℕ) := [(427974,4234298),(524286,4250421),(1048572,4338156),(1572858,4425864),(2097144,4513536)]
private theorem h12 : Good 25165728 r12 :=
  checkBlock 25165728 2097144 4162679 r12 (h11 (2097144,4162679) (by decide)) (by decide +kernel)

private def r13 : List (ℕ × ℕ) := [(524286,4601230),(1048572,4689048),(1572858,4776842),(2097144,4864583)]
private theorem h13 : Good 27262872 r13 :=
  checkBlock 27262872 2097144 4513536 r13 (h12 (2097144,4513536) (by decide)) (by decide +kernel)

private def r14 : List (ℕ × ℕ) := [(524286,4952256),(1048572,5040041),(1572858,5127811),(2097144,5215591)]
private theorem h14 : Good 29360016 r14 :=
  checkBlock 29360016 2097144 4864583 r14 (h13 (2097144,4864583) (by decide)) (by decide +kernel)

private def r15 : List (ℕ × ℕ) := [(524286,5303438),(1048572,5391143),(1572858,5478962),(2097144,5566819)]
private theorem h15 : Good 31457160 r15 :=
  checkBlock 31457160 2097144 5215591 r15 (h14 (2097144,5215591) (by decide)) (by decide +kernel)

private def r16 : List (ℕ × ℕ) := [(524286,5654615),(1048572,5742424),(1572858,5830273),(2097144,5918088)]
private theorem h16 : Good 33554304 r16 :=
  checkBlock 33554304 2097144 5566819 r16 (h15 (2097144,5566819) (by decide)) (by decide +kernel)

private def r17 : List (ℕ × ℕ) := [(524286,6005967),(1048572,6093802),(1572858,6181577),(2097144,6269431)]
private theorem h17 : Good 35651448 r17 :=
  checkBlock 35651448 2097144 5918088 r17 (h16 (2097144,5918088) (by decide)) (by decide +kernel)

private def r18 : List (ℕ × ℕ) := [(524286,6357220),(1048572,6445057),(1572858,6532841),(2097144,6620700)]
private theorem h18 : Good 37748592 r18 :=
  checkBlock 37748592 2097144 6269431 r18 (h17 (2097144,6269431) (by decide)) (by decide +kernel)

private def r19 : List (ℕ × ℕ) := [(524286,6708497),(1048572,6796459),(1572858,6884346),(2097144,6972192)]
private theorem h19 : Good 39845736 r19 :=
  checkBlock 39845736 2097144 6620700 r19 (h18 (2097144,6620700) (by decide)) (by decide +kernel)

private def r20 : List (ℕ × ℕ) := [(524286,7059998),(1048572,7147857),(1572858,7235751),(2097144,7323613)]
private theorem h20 : Good 41942880 r20 :=
  checkBlock 41942880 2097144 6972192 r20 (h19 (2097144,6972192) (by decide)) (by decide +kernel)

private def r21 : List (ℕ × ℕ) := [(524286,7411414),(1048572,7499254),(1572858,7587195),(2097144,7674992)]
private theorem h21 : Good 44040024 r21 :=
  checkBlock 44040024 2097144 7323613 r21 (h20 (2097144,7323613) (by decide)) (by decide +kernel)

private def r22 : List (ℕ × ℕ) := [(524286,7762859),(905340,7826718),(905698,7826776),(1048572,7850719),(1572858,7938631),(2097144,8026512)]
private theorem h22 : Good 46137168 r22 :=
  checkBlock 46137168 2097144 7674992 r22 (h21 (2097144,7674992) (by decide)) (by decide +kernel)

private def r23 : List (ℕ × ℕ) := [(524286,8114420),(1048572,8202293),(1572858,8290082),(2097144,8377945)]
private theorem h23 : Good 48234312 r23 :=
  checkBlock 48234312 2097144 8026512 r23 (h22 (2097144,8026512) (by decide)) (by decide +kernel)

private def r24 : List (ℕ × ℕ) := [(524286,8465803),(1048572,8553792),(1078374,8558756),(1572858,8641616),(2097144,8729523)]
private theorem h24 : Good 50331456 r24 :=
  checkBlock 50331456 2097144 8377945 r24 (h23 (2097144,8377945) (by decide)) (by decide +kernel)

private def r25 : List (ℕ × ℕ) := [(524286,8817412),(1048572,8905285),(1572858,8993199),(2097144,9081185)]
private theorem h25 : Good 52428600 r25 :=
  checkBlock 52428600 2097144 8729523 r25 (h24 (2097144,8729523) (by decide)) (by decide +kernel)

private def r26 : List (ℕ × ℕ) := [(170112,9109653),(524286,9169095),(1048572,9256917),(1572858,9344865),(2097144,9432636)]
private theorem h26 : Good 54525744 r26 :=
  checkBlock 54525744 2097144 9081185 r26 (h25 (2097144,9081185) (by decide)) (by decide +kernel)

private def r27 : List (ℕ × ℕ) := [(524286,9520525),(1048572,9608342),(1275330,9646344),(1572858,9696293),(2097144,9784138)]
private theorem h27 : Good 56622888 r27 :=
  checkBlock 56622888 2097144 9432636 r27 (h26 (2097144,9432636) (by decide)) (by decide +kernel)

private def r28 : List (ℕ × ℕ) := [(524286,9872053),(548485,9876112),(1048572,9959891),(1572858,10047797),(2097144,10135707)]
private theorem h28 : Good 58720032 r28 :=
  checkBlock 58720032 2097144 9784138 r28 (h27 (2097144,9784138) (by decide)) (by decide +kernel)

private def r29 : List (ℕ × ℕ) := [(187932,10167203),(524286,10223486),(1048572,10311429),(1572858,10399332),(2097144,10487252)]
private theorem h29 : Good 60817176 r29 :=
  checkBlock 60817176 2097144 10135707 r29 (h28 (2097144,10135707) (by decide)) (by decide +kernel)

private def r30 : List (ℕ × ℕ) := [(524286,10575114),(1048572,10663021),(1097256,10671197),(1572858,10751038),(2097144,10838890)]
private theorem h30 : Good 62914320 r30 :=
  checkBlock 62914320 2097144 10487252 r30 (h29 (2097144,10487252) (by decide)) (by decide +kernel)

private def r31 : List (ℕ × ℕ) := [(524286,10926837),(1048572,11014685),(1364602,11067674),(1572858,11102643),(2097144,11190476)]
private theorem h31 : Good 65011464 r31 :=
  checkBlock 65011464 2097144 10838890 r31 (h30 (2097144,10838890) (by decide)) (by decide +kernel)

private def r32 : List (ℕ × ℕ) := [(524286,11278402),(1048572,11366171),(1572858,11454146),(2097144,11541952)]
private theorem h32 : Good 67108608 r32 :=
  checkBlock 67108608 2097144 11190476 r32 (h31 (2097144,11190476) (by decide)) (by decide +kernel)

private def r33 : List (ℕ × ℕ) := [(506172,11626831),(524286,11629864),(1048572,11717721),(1572858,11805570),(2097144,11893578)]
private theorem h33 : Good 69205752 r33 :=
  checkBlock 69205752 2097144 11541952 r33 (h32 (2097144,11541952) (by decide)) (by decide +kernel)

private def r34 : List (ℕ × ℕ) := [(524286,11981470),(1048572,12069435),(1095132,12077246),(1572858,12157230),(2097144,12245162)]
private theorem h34 : Good 71302896 r34 :=
  checkBlock 71302896 2097144 11893578 r34 (h33 (2097144,11893578) (by decide)) (by decide +kernel)

private def r35 : List (ℕ × ℕ) := [(524286,12332972),(1048572,12420876),(1572858,12508692),(1575435,12509144),(2097144,12596574)]
private theorem h35 : Good 73400040 r35 :=
  checkBlock 73400040 2097144 12245162 r35 (h34 (2097144,12245162) (by decide)) (by decide +kernel)

private def r36 : List (ℕ × ℕ) := [(524286,12684420),(1048572,12772336),(1572858,12860182),(1944660,12922497),(2097144,12948113)]
private theorem h36 : Good 75497184 r36 :=
  checkBlock 75497184 2097144 12596574 r36 (h35 (2097144,12596574) (by decide)) (by decide +kernel)

private def r37 : List (ℕ × ℕ) := [(524286,13035971),(1048572,13123833),(1572858,13211771),(2097144,13299571)]
private theorem h37 : Good 77594328 r37 :=
  checkBlock 77594328 2097144 12948113 r37 (h36 (2097144,12948113) (by decide)) (by decide +kernel)

private def r38 : List (ℕ × ℕ) := [(104322,13317051),(524286,13387428),(1048572,13475344),(1572858,13563195),(2097144,13651141)]
private theorem h38 : Good 79691472 r38 :=
  checkBlock 79691472 2097144 13299571 r38 (h37 (2097144,13299571) (by decide)) (by decide +kernel)

private def r39 : List (ℕ × ℕ) := [(524286,13739025),(1048572,13826774),(1572858,13914773),(2097144,14002618)]
private theorem h39 : Good 81788616 r39 :=
  checkBlock 81788616 2097144 13651141 r39 (h38 (2097144,13651141) (by decide)) (by decide +kernel)

private def r40 : List (ℕ × ℕ) := [(293169,14051771),(524286,14090488),(1048572,14178447),(1572858,14266302),(2097144,14354227)]
private theorem h40 : Good 83885760 r40 :=
  checkBlock 83885760 2097144 14002618 r40 (h39 (2097144,14002618) (by decide)) (by decide +kernel)

private def r41 : List (ℕ × ℕ) := [(229260,14392646),(524286,14442069),(1048572,14530011),(1572858,14617794),(2097144,14705742)]
private theorem h41 : Good 85982904 r41 :=
  checkBlock 85982904 2097144 14354227 r41 (h40 (2097144,14354227) (by decide)) (by decide +kernel)

private def r42 : List (ℕ × ℕ) := [(64902,14716612),(524286,14793635),(1048572,14881608),(1572858,14969393),(1898562,15024085),(2097144,15057373)]
private theorem h42 : Good 88080048 r42 :=
  checkBlock 88080048 2097144 14705742 r42 (h41 (2097144,14705742) (by decide)) (by decide +kernel)

private def r43 : List (ℕ × ℕ) := [(524286,15145125),(1048572,15232957),(1540956,15315360),(1572858,15320707),(2097144,15408650)]
private theorem h43 : Good 90177192 r43 :=
  checkBlock 90177192 2097144 15057373 r43 (h42 (2097144,15057373) (by decide)) (by decide +kernel)

private def r44 : List (ℕ × ℕ) := [(524286,15496606),(1048572,15584423),(1085808,15590672),(1572858,15672287),(2097144,15760074)]
private theorem h44 : Good 92274336 r44 :=
  checkBlock 92274336 2097144 15408650 r44 (h43 (2097144,15408650) (by decide)) (by decide +kernel)

private def r45 : List (ℕ × ℕ) := [(524286,15847997),(544242,15851337),(1048572,15935860),(1572858,16023611),(2097144,16111504)]
private theorem h45 : Good 94371480 r45 :=
  checkBlock 94371480 2097144 15760074 r45 (h44 (2097144,15760074) (by decide)) (by decide +kernel)

private def r46 : List (ℕ × ℕ) := [(524286,16199481),(1048572,16287360),(1300287,16329566),(1572858,16375201),(2097144,16463069)]
private theorem h46 : Good 96468624 r46 :=
  checkBlock 96468624 2097144 16111504 r46 (h45 (2097144,16111504) (by decide)) (by decide +kernel)

private def r47 : List (ℕ × ℕ) := [(510249,16548441),(524286,16550792),(1048572,16638657),(1572858,16726530),(2097144,16814357)]
private theorem h47 : Good 98565768 r47 :=
  checkBlock 98565768 2097144 16463069 r47 (h46 (2097144,16463069) (by decide)) (by decide +kernel)

private def r48 : List (ℕ × ℕ) := [(524286,16902178),(1048572,16990120),(1572858,17077921),(2097144,17165734)]
private theorem h48 : Good 100662912 r48 :=
  checkBlock 100662912 2097144 16814357 r48 (h47 (2097144,16814357) (by decide)) (by decide +kernel)

private def r49 : List (ℕ × ℕ) := [(524286,17253515),(1048572,17341373),(1572858,17429236),(2097144,17517151)]
private theorem h49 : Good 102760056 r49 :=
  checkBlock 102760056 2097144 17165734 r49 (h48 (2097144,17165734) (by decide)) (by decide +kernel)

private def r50 : List (ℕ × ℕ) := [(524286,17604931),(1048572,17692811),(1572858,17780635),(2097144,17868424)]
private theorem h50 : Good 104857200 r50 :=
  checkBlock 104857200 2097144 17517151 r50 (h49 (2097144,17517151) (by decide)) (by decide +kernel)

private def r51 : List (ℕ × ℕ) := [(524286,17956374),(1048572,18044155),(1572858,18131943),(2097144,18219843)]
private theorem h51 : Good 106954344 r51 :=
  checkBlock 106954344 2097144 17868424 r51 (h50 (2097144,17868424) (by decide)) (by decide +kernel)

private def r52 : List (ℕ × ℕ) := [(524286,18307703),(1048572,18395462),(1456220,18463765),(1572858,18483316),(2097144,18571198)]
private theorem h52 : Good 109051488 r52 :=
  checkBlock 109051488 2097144 18219843 r52 (h51 (2097144,18219843) (by decide)) (by decide +kernel)

private def r53 : List (ℕ × ℕ) := [(524286,18659027),(1048572,18746880),(1572858,18834646),(2097144,18922539)]
private theorem h53 : Good 111148632 r53 :=
  checkBlock 111148632 2097144 18571198 r53 (h52 (2097144,18571198) (by decide)) (by decide +kernel)

private def r54 : List (ℕ × ℕ) := [(524286,19010388),(1048572,19098159),(1572858,19185975),(2057007,19267125),(2097144,19273885)]
private theorem h54 : Good 113245776 r54 :=
  checkBlock 113245776 2097144 18922539 r54 (h53 (2097144,18922539) (by decide)) (by decide +kernel)

private def r55 : List (ℕ × ℕ) := [(524286,19361696),(1048572,19449511),(1282719,19488734),(1572858,19537271),(2091351,19624170),(2097144,19625142)]
private theorem h55 : Good 115342920 r55 :=
  checkBlock 115342920 2097144 19273885 r55 (h54 (2097144,19273885) (by decide)) (by decide +kernel)

private def r56 : List (ℕ × ℕ) := [(524286,19712903),(740235,19749158),(962940,19786437),(1048572,19800818),(1103817,19810072),(1193232,19825061),(1248888,19834425),(1283322,19840187),(1303626,19843574),(1316190,19845684),(1324785,19847133),(1330842,19848161),(1335522,19848938),(1338618,19849461),(1339905,19849683),(1340157,19849722),(1340220,19849732),(1340364,19849760),(1340553,19849795),(1341426,19849947),(1342164,19850069),(1343172,19850250),(1344297,19850438),(1345098,19850576),(1345710,19850670),(1572858,19888735),(2097144,19976559)]
private theorem h56 : Good 117440064 r56 :=
  checkBlock 117440064 2097144 19625142 r56 (h55 (2097144,19625142) (by decide)) (by decide +kernel)

private def r57 : List (ℕ × ℕ) := [(524286,20064347),(1048572,20152243),(1572858,20240028),(2097144,20327814)]
private theorem h57 : Good 119537208 r57 :=
  checkBlock 119537208 2097144 19976559 r57 (h56 (2097144,19976559) (by decide)) (by decide +kernel)

private def r58 : List (ℕ × ℕ) := [(524286,20415645),(1048572,20503489),(1572858,20591214),(2097144,20679017)]
private theorem h58 : Good 121634352 r58 :=
  checkBlock 121634352 2097144 20327814 r58 (h57 (2097144,20327814) (by decide)) (by decide +kernel)

private def r59 : List (ℕ × ℕ) := [(524286,20766792),(1048572,20854695),(1252739,20888890),(1572858,20942506),(2097144,21030310)]
private theorem h59 : Good 123731496 r59 :=
  checkBlock 123731496 2097144 20679017 r59 (h58 (2097144,20679017) (by decide)) (by decide +kernel)

private def r60 : List (ℕ × ℕ) := [(524286,21118064),(1048572,21205826),(1572858,21293630),(2097144,21381459)]
private theorem h60 : Good 125828640 r60 :=
  checkBlock 125828640 2097144 21030310 r60 (h59 (2097144,21030310) (by decide)) (by decide +kernel)

private def r61 : List (ℕ × ℕ) := [(524286,21469239),(1048572,21557056),(1572858,21644840),(2097144,21732604)]
private theorem h61 : Good 127925784 r61 :=
  checkBlock 127925784 2097144 21381459 r61 (h60 (2097144,21381459) (by decide)) (by decide +kernel)

private def r62 : List (ℕ × ℕ) := [(524286,21820357),(1048572,21908230),(1572858,21996070),(2041686,22074426),(2097144,22083708)]
private theorem h62 : Good 130022928 r62 :=
  checkBlock 130022928 2097144 21732604 r62 (h61 (2097144,21732604) (by decide)) (by decide +kernel)

private def r63 : List (ℕ × ℕ) := [(524286,22171548),(1048572,22259393),(1572858,22347042),(2097144,22434871)]
private theorem h63 : Good 132120072 r63 :=
  checkBlock 132120072 2097144 22083708 r63 (h62 (2097144,22083708) (by decide)) (by decide +kernel)

private def r64 : List (ℕ × ℕ) := [(524286,22522693),(1048572,22610427),(1572858,22698162),(2097144,22786043)]
private theorem h64 : Good 134217216 r64 :=
  checkBlock 134217216 2097144 22434871 r64 (h63 (2097144,22434871) (by decide)) (by decide +kernel)

private def r65 : List (ℕ × ℕ) := [(524286,22873749),(1048572,22961699),(1572858,23049474),(2097144,23137313)]
private theorem h65 : Good 136314360 r65 :=
  checkBlock 136314360 2097144 22786043 r65 (h64 (2097144,22786043) (by decide)) (by decide +kernel)

private def r66 : List (ℕ × ℕ) := [(524286,23225147),(598712,23237548),(1048572,23312832),(1572858,23400683),(2097144,23488450)]
private theorem h66 : Good 138411504 r66 :=
  checkBlock 138411504 2097144 23137313 r66 (h65 (2097144,23137313) (by decide)) (by decide +kernel)

private def r67 : List (ℕ × ℕ) := [(524286,23576213),(1048572,23664007),(1572858,23751794),(2097144,23839463)]
private theorem h67 : Good 140508648 r67 :=
  checkBlock 140508648 2097144 23488450 r67 (h66 (2097144,23488450) (by decide)) (by decide +kernel)

private def r68 : List (ℕ × ℕ) := [(524286,23927224),(1048572,24015025),(1572858,24102784),(2097144,24190569)]
private theorem h68 : Good 142605792 r68 :=
  checkBlock 142605792 2097144 23839463 r68 (h67 (2097144,23839463) (by decide)) (by decide +kernel)

private def r69 : List (ℕ × ℕ) := [(524286,24278300),(1048572,24366050),(1104416,24375395),(1572858,24453853),(2097144,24541596)]
private theorem h69 : Good 144702936 r69 :=
  checkBlock 144702936 2097144 24190569 r69 (h68 (2097144,24190569) (by decide)) (by decide +kernel)

private def r70 : List (ℕ × ℕ) := [(524286,24629518),(1048572,24717278),(1572858,24805036),(2097144,24892755)]
private theorem h70 : Good 146800080 r70 :=
  checkBlock 146800080 2097144 24541596 r70 (h69 (2097144,24541596) (by decide)) (by decide +kernel)

private def r71 : List (ℕ × ℕ) := [(524286,24980568),(1048572,25068366),(1572858,25156188),(2097144,25243951)]
private theorem h71 : Good 148897224 r71 :=
  checkBlock 148897224 2097144 24892755 r71 (h70 (2097144,24892755) (by decide)) (by decide +kernel)

private def r72 : List (ℕ × ℕ) := [(524286,25331567),(1048572,25419387),(1444117,25485646),(1572858,25507171),(2097144,25594902)]
private theorem h72 : Good 150994368 r72 :=
  checkBlock 150994368 2097144 25243951 r72 (h71 (2097144,25243951) (by decide)) (by decide +kernel)

private def r73 : List (ℕ × ℕ) := [(524286,25682681),(1048572,25770405),(1572858,25858217),(2097144,25946014)]
private theorem h73 : Good 153091512 r73 :=
  checkBlock 153091512 2097144 25594902 r73 (h72 (2097144,25594902) (by decide)) (by decide +kernel)

private def r74 : List (ℕ × ℕ) := [(524286,26033796),(1048572,26121477),(1572858,26209264),(2097144,26297049)]
private theorem h74 : Good 155188656 r74 :=
  checkBlock 155188656 2097144 25946014 r74 (h73 (2097144,25946014) (by decide)) (by decide +kernel)

private def r75 : List (ℕ × ℕ) := [(524286,26384757),(1048572,26472463),(1572858,26560184),(1610310,26566463),(2097144,26647871)]
private theorem h75 : Good 157285800 r75 :=
  checkBlock 157285800 2097144 26297049 r75 (h74 (2097144,26297049) (by decide)) (by decide +kernel)

private def r76 : List (ℕ × ℕ) := [(524286,26735619),(1048572,26823373),(1572858,26911050),(2097144,26998826)]
private theorem h76 : Good 159382944 r76 :=
  checkBlock 159382944 2097144 26647871 r76 (h75 (2097144,26647871) (by decide)) (by decide +kernel)

private def r77 : List (ℕ × ℕ) := [(524286,27086529),(1048572,27174336),(1572858,27262059),(2097144,27349792)]
private theorem h77 : Good 161480088 r77 :=
  checkBlock 161480088 2097144 26998826 r77 (h76 (2097144,26998826) (by decide)) (by decide +kernel)

private def r78 : List (ℕ × ℕ) := [(524286,27437555),(1048572,27525253),(1572858,27612987),(1594112,27616541),(2097144,27700722)]
private theorem h78 : Good 163577232 r78 :=
  checkBlock 163577232 2097144 27349792 r78 (h77 (2097144,27349792) (by decide)) (by decide +kernel)

private def r79 : List (ℕ × ℕ) := [(524286,27788391),(1048572,27876188),(1572858,27963871),(2097144,28051712)]
private theorem h79 : Good 165674376 r79 :=
  checkBlock 165674376 2097144 27700722 r79 (h78 (2097144,27700722) (by decide)) (by decide +kernel)

private def r80 : List (ℕ × ℕ) := [(524286,28139390),(1048572,28227081),(1572858,28314741),(2097144,28402475)]
private theorem h80 : Good 167771520 r80 :=
  checkBlock 167771520 2097144 28051712 r80 (h79 (2097144,28051712) (by decide)) (by decide +kernel)

private def r81 : List (ℕ × ℕ) := [(524286,28490254),(1048572,28577999),(1383915,28634050),(1572858,28665688),(2097144,28753374)]
private theorem h81 : Good 169868664 r81 :=
  checkBlock 169868664 2097144 28402475 r81 (h80 (2097144,28402475) (by decide)) (by decide +kernel)

private def r82 : List (ℕ × ℕ) := [(524286,28841155),(1048572,28928820),(1572858,29016566),(2097144,29104225)]
private theorem h82 : Good 171965808 r82 :=
  checkBlock 171965808 2097144 28753374 r82 (h81 (2097144,28753374) (by decide)) (by decide +kernel)

private def r83 : List (ℕ × ℕ) := [(524286,29191892),(1048572,29279691),(1572858,29367423),(2097144,29454993)]
private theorem h83 : Good 174062952 r83 :=
  checkBlock 174062952 2097144 29104225 r83 (h82 (2097144,29104225) (by decide)) (by decide +kernel)

private def r84 : List (ℕ × ℕ) := [(524286,29542779),(978474,29618735),(1048572,29630414),(1572858,29718226),(2097144,29805911)]
private theorem h84 : Good 176160096 r84 :=
  checkBlock 176160096 2097144 29454993 r84 (h83 (2097144,29454993) (by decide)) (by decide +kernel)

private def r85 : List (ℕ × ℕ) := [(524286,29893528),(1048572,29981235),(1572858,30068975),(2097144,30156523)]
private theorem h85 : Good 178257240 r85 :=
  checkBlock 178257240 2097144 29805911 r85 (h84 (2097144,29805911) (by decide)) (by decide +kernel)

private def r86 : List (ℕ × ℕ) := [(524286,30244366),(1048572,30332024),(1572858,30419733),(2097144,30507327)]
private theorem h86 : Good 180354384 r86 :=
  checkBlock 180354384 2097144 30156523 r86 (h85 (2097144,30156523) (by decide)) (by decide +kernel)

private def r87 : List (ℕ × ℕ) := [(372612,30569831),(524286,30595174),(1048572,30682894),(1572858,30770570),(2097144,30858244)]
private theorem h87 : Good 182451528 r87 :=
  checkBlock 182451528 2097144 30507327 r87 (h86 (2097144,30507327) (by decide)) (by decide +kernel)

private def r88 : List (ℕ × ℕ) := [(524286,30945974),(1048572,31033585),(1572858,31121289),(2097144,31209014)]
private theorem h88 : Good 184548672 r88 :=
  checkBlock 184548672 2097144 30858244 r88 (h87 (2097144,30858244) (by decide)) (by decide +kernel)

private def r89 : List (ℕ × ℕ) := [(524286,31296718),(1048572,31384455),(1572858,31472146),(1660071,31486704),(2097144,31559879)]
private theorem h89 : Good 186645816 r89 :=
  checkBlock 186645816 2097144 31209014 r89 (h88 (2097144,31209014) (by decide)) (by decide +kernel)

private def r90 : List (ℕ × ℕ) := [(524286,31647629),(1048572,31735274),(1572858,31823121),(2097144,31910782)]
private theorem h90 : Good 188742960 r90 :=
  checkBlock 188742960 2097144 31559879 r90 (h89 (2097144,31559879) (by decide)) (by decide +kernel)

private def r91 : List (ℕ × ℕ) := [(524286,31998417),(1048572,32086129),(1572858,32173813),(2097144,32261346)]
private theorem h91 : Good 190840104 r91 :=
  checkBlock 190840104 2097144 31910782 r91 (h90 (2097144,31910782) (by decide)) (by decide +kernel)

private def r92 : List (ℕ × ℕ) := [(524286,32349028),(647570,32369664),(1048572,32436761),(1572858,32524410),(2097144,32612090)]
private theorem h92 : Good 192937248 r92 :=
  checkBlock 192937248 2097144 32261346 r92 (h91 (2097144,32261346) (by decide)) (by decide +kernel)

private def r93 : List (ℕ × ℕ) := [(524286,32699710),(1048572,32787409),(1572858,32875082),(2097144,32962761)]
private theorem h93 : Good 195034392 r93 :=
  checkBlock 195034392 2097144 32612090 r93 (h92 (2097144,32612090) (by decide)) (by decide +kernel)

private def r94 : List (ℕ × ℕ) := [(524286,33050366),(1048572,33138028),(1531640,33218780),(1572858,33225657),(2097144,33313401)]
private theorem h94 : Good 197131536 r94 :=
  checkBlock 197131536 2097144 32962761 r94 (h93 (2097144,32962761) (by decide)) (by decide +kernel)

private def r95 : List (ℕ × ℕ) := [(524286,33400996),(1048572,33488676),(1572858,33576390),(2097144,33664062)]
private theorem h95 : Good 199228680 r95 :=
  checkBlock 199228680 2097144 33313401 r95 (h94 (2097144,33313401) (by decide)) (by decide +kernel)

private def r96 : List (ℕ × ℕ) := [(524286,33751716),(1048572,33839376),(1572858,33927016),(2097144,34014580)]
private theorem h96 : Good 201325824 r96 :=
  checkBlock 201325824 2097144 33664062 r96 (h95 (2097144,33664062) (by decide)) (by decide +kernel)

private def r97 : List (ℕ × ℕ) := [(114259,34033691),(524286,34102255),(1048572,34189890),(1572858,34277594),(2097144,34365282)]
private theorem h97 : Good 203422968 r97 :=
  checkBlock 203422968 2097144 34014580 r97 (h96 (2097144,34014580) (by decide)) (by decide +kernel)

private def r98 : List (ℕ × ℕ) := [(524286,34452952),(1048572,34540684),(1572858,34628310),(2097144,34715997)]
private theorem h98 : Good 205520112 r98 :=
  checkBlock 205520112 2097144 34365282 r98 (h97 (2097144,34365282) (by decide)) (by decide +kernel)

private def r99 : List (ℕ × ℕ) := [(524286,34803633),(595900,34815609),(1048572,34891265),(1572858,34978904),(2097144,35066514)]
private theorem h99 : Good 207617256 r99 :=
  checkBlock 207617256 2097144 34715997 r99 (h98 (2097144,34715997) (by decide)) (by decide +kernel)

private def r100 : List (ℕ × ℕ) := [(524286,35154113),(1048572,35241832),(1572858,35329502),(2097144,35417147)]
private theorem h100 : Good 209714400 r100 :=
  checkBlock 209714400 2097144 35066514 r100 (h99 (2097144,35066514) (by decide)) (by decide +kernel)

private def r101 : List (ℕ × ℕ) := [(524286,35504868),(879522,35564220),(1048572,35592491),(1572858,35680094),(2097144,35767694)]
private theorem h101 : Good 211811544 r101 :=
  checkBlock 211811544 2097144 35417147 r101 (h100 (2097144,35417147) (by decide)) (by decide +kernel)

private def r102 : List (ℕ × ℕ) := [(524286,35855346),(1048572,35942931),(1572858,36030673),(2097144,36118262)]
private theorem h102 : Good 213908688 r102 :=
  checkBlock 213908688 2097144 35767694 r102 (h101 (2097144,35767694) (by decide)) (by decide +kernel)

private def r103 : List (ℕ × ℕ) := [(524286,36205935),(970114,36280373),(1048572,36293477),(1572858,36381072),(2097144,36468758)]
private theorem h103 : Good 216005832 r103 :=
  checkBlock 216005832 2097144 36118262 r103 (h102 (2097144,36118262) (by decide)) (by decide +kernel)

private def r104 : List (ℕ × ℕ) := [(524286,36556440),(1048572,36644044),(1572858,36731673),(2097144,36819249)]
private theorem h104 : Good 218102976 r104 :=
  checkBlock 218102976 2097144 36468758 r104 (h103 (2097144,36468758) (by decide)) (by decide +kernel)

private def r105 : List (ℕ × ℕ) := [(524286,36906955),(868322,36964452),(1048572,36994621),(1572858,37082297),(2097144,37169971)]
private theorem h105 : Good 220200120 r105 :=
  checkBlock 220200120 2097144 36819249 r105 (h104 (2097144,36819249) (by decide)) (by decide +kernel)

private def r106 : List (ℕ × ℕ) := [(524286,37257483),(1048572,37345111),(1572858,37432737),(2097144,37520358)]
private theorem h106 : Good 222297264 r106 :=
  checkBlock 222297264 2097144 37169971 r106 (h105 (2097144,37169971) (by decide)) (by decide +kernel)

private def r107 : List (ℕ × ℕ) := [(524286,37607996),(584129,37618001),(1048572,37695551),(1572858,37783199),(2097144,37870797)]
private theorem h107 : Good 224394408 r107 :=
  checkBlock 224394408 2097144 37520358 r107 (h106 (2097144,37520358) (by decide)) (by decide +kernel)

private def r108 : List (ℕ × ℕ) := [(524286,37958433),(1048572,38046056),(1572858,38133687),(2097144,38221395)]
private theorem h108 : Good 226491552 r108 :=
  checkBlock 226491552 2097144 37870797 r108 (h107 (2097144,37870797) (by decide)) (by decide +kernel)

private def r109 : List (ℕ × ℕ) := [(120890,38241535),(524286,38309036),(1048572,38396616),(1572858,38484255),(2097144,38571841)]
private theorem h109 : Good 228588696 r109 :=
  checkBlock 228588696 2097144 38221395 r109 (h108 (2097144,38221395) (by decide)) (by decide +kernel)

private def r110 : List (ℕ × ℕ) := [(524286,38659378),(1048572,38747042),(1572858,38834632),(1580166,38835850),(2097144,38922210)]
private theorem h110 : Good 230685840 r110 :=
  checkBlock 230685840 2097144 38571841 r110 (h109 (2097144,38571841) (by decide)) (by decide +kernel)

private def r111 : List (ℕ × ℕ) := [(524286,39009872),(1048572,39097502),(1572858,39185142),(2097144,39272680)]
private theorem h111 : Good 232782984 r111 :=
  checkBlock 232782984 2097144 38922210 r111 (h110 (2097144,38922210) (by decide)) (by decide +kernel)

private def r112 : List (ℕ × ℕ) := [(524286,39360236),(773151,39401841),(1048572,39447850),(1572858,39535435),(2097144,39623055)]
private theorem h112 : Good 234880128 r112 :=
  checkBlock 234880128 2097144 39272680 r112 (h111 (2097144,39272680) (by decide)) (by decide +kernel)

private def r113 : List (ℕ × ℕ) := [(524286,39710611),(1048572,39798109),(1572858,39885735),(1901000,39940629),(2097144,39973446)]
private theorem h113 : Good 236977272 r113 :=
  checkBlock 236977272 2097144 39623055 r113 (h112 (2097144,39623055) (by decide)) (by decide +kernel)

private def r114 : List (ℕ × ℕ) := [(524286,40061064),(1048572,40148701),(1572858,40236270),(2097144,40323781)]
private theorem h114 : Good 239074416 r114 :=
  checkBlock 239074416 2097144 39973446 r114 (h113 (2097144,39973446) (by decide)) (by decide +kernel)

private def r115 : List (ℕ × ℕ) := [(524286,40411475),(772106,40452852),(1048572,40499089),(1572858,40586653),(2097144,40674240)]
private theorem h115 : Good 241171560 r115 :=
  checkBlock 241171560 2097144 40323781 r115 (h114 (2097144,40323781) (by decide)) (by decide +kernel)

private def r116 : List (ℕ × ℕ) := [(524286,40761804),(1048572,40849292),(1572858,40936939),(1589771,40939800),(2097144,41024579)]
private theorem h116 : Good 243268704 r116 :=
  checkBlock 243268704 2097144 40674240 r116 (h115 (2097144,40674240) (by decide)) (by decide +kernel)

private def r117 : List (ℕ × ℕ) := [(524286,41112132),(1048572,41199700),(1572858,41287384),(2097144,41374936)]
private theorem h117 : Good 245365848 r117 :=
  checkBlock 245365848 2097144 41024579 r117 (h116 (2097144,41024579) (by decide)) (by decide +kernel)

private def r118 : List (ℕ × ℕ) := [(163640,41402293),(524286,41462595),(1048572,41550199),(1572858,41637689),(2097144,41725233)]
private theorem h118 : Good 247462992 r118 :=
  checkBlock 247462992 2097144 41374936 r118 (h117 (2097144,41374936) (by decide)) (by decide +kernel)

private def r119 : List (ℕ × ℕ) := [(524286,41812781),(695089,41841354),(1048572,41900335),(1572858,41987876),(2097144,42075500)]
private theorem h119 : Good 249560136 r119 :=
  checkBlock 249560136 2097144 41725233 r119 (h118 (2097144,41725233) (by decide)) (by decide +kernel)

private def r120 : List (ℕ × ℕ) := [(524286,42163006),(1048572,42250510),(1092028,42257830),(1572858,42338137),(2097144,42425672)]
private theorem h120 : Good 251657280 r120 :=
  checkBlock 251657280 2097144 42075500 r120 (h119 (2097144,42075500) (by decide)) (by decide +kernel)

private def r121 : List (ℕ × ℕ) := [(524286,42513186),(1048572,42600883),(1355045,42651942),(1572858,42688363),(2097144,42775876)]
private theorem h121 : Good 253754424 r121 :=
  checkBlock 253754424 2097144 42425672 r121 (h120 (2097144,42425672) (by decide)) (by decide +kernel)

private def r122 : List (ℕ × ℕ) := [(524286,42863482),(1048572,42950893),(1493631,43025278),(1572858,43038467),(2097144,43126084)]
private theorem h122 : Good 255851568 r122 :=
  checkBlock 255851568 2097144 42775876 r122 (h121 (2097144,42775876) (by decide)) (by decide +kernel)

private def r123 : List (ℕ × ℕ) := [(524286,43213679),(1048572,43301358),(1511244,43378602),(1572858,43388932),(2097144,43476559)]
private theorem h123 : Good 257948712 r123 :=
  checkBlock 257948712 2097144 43126084 r123 (h122 (2097144,43126084) (by decide)) (by decide +kernel)

private def r124 : List (ℕ × ℕ) := [(524286,43564048),(1048572,43651577),(1418866,43713360),(1572858,43739116),(2097144,43826709)]
private theorem h124 : Good 260045856 r124 :=
  checkBlock 260045856 2097144 43476559 r124 (h123 (2097144,43476559) (by decide)) (by decide +kernel)

private def r125 : List (ℕ × ℕ) := [(524286,43914273),(1048572,44001787),(1218805,44030287),(1572858,44089350),(2097144,44176975)]
private theorem h125 : Good 262143000 r125 :=
  checkBlock 262143000 2097144 43826709 r125 (h124 (2097144,43826709) (by decide)) (by decide +kernel)

private def r126 : List (ℕ × ℕ) := [(524286,44264524),(917085,44330152),(1048572,44352056),(1572858,44439632),(2097144,44527179)]
private theorem h126 : Good 264240144 r126 :=
  checkBlock 264240144 2097144 44176975 r126 (h125 (2097144,44176975) (by decide)) (by decide +kernel)

private def r127 : List (ℕ × ℕ) := [(520052,44614046),(524286,44614758),(1048572,44702290),(1572858,44789832),(2097144,44877374)]
private theorem h127 : Good 266337288 r127 :=
  checkBlock 266337288 2097144 44527179 r127 (h126 (2097144,44527179) (by decide)) (by decide +kernel)

private def r128 : List (ℕ × ℕ) := [(29158,44882223),(524286,44964940),(1048572,45052377),(1549833,45136117),(1572858,45139948),(2097144,45227546)]
private theorem h128 : Good 268434432 r128 :=
  checkBlock 268434432 2097144 44877374 r128 (h127 (2097144,44877374) (by decide)) (by decide +kernel)

private def r129 : List (ℕ × ℕ) := [(524286,45315069),(889725,45376067),(1048572,45402554),(1572858,45490115),(2097144,45577572)]
private theorem h129 : Good 270531576 r129 :=
  checkBlock 270531576 2097144 45227546 r129 (h128 (2097144,45227546) (by decide)) (by decide +kernel)

private def r130 : List (ℕ × ℕ) := [(148611,45602387),(524286,45665135),(1048572,45752700),(1572858,45840203),(2097144,45927710)]
private theorem h130 : Good 272628720 r130 :=
  checkBlock 272628720 2097144 45577572 r130 (h129 (2097144,45577572) (by decide)) (by decide +kernel)

private def r131 : List (ℕ × ℕ) := [(524286,46015362),(1048572,46102880),(1572858,46190497),(2097144,46278107)]
private theorem h131 : Good 274725864 r131 :=
  checkBlock 274725864 2097144 45927710 r131 (h130 (2097144,45927710) (by decide)) (by decide +kernel)

private def r132 : List (ℕ × ℕ) := [(524286,46365508),(1048572,46453040),(1572858,46540503),(2097144,46628065)]
private theorem h132 : Good 276823008 r132 :=
  checkBlock 276823008 2097144 46278107 r132 (h131 (2097144,46278107) (by decide)) (by decide +kernel)

private def r133 : List (ℕ × ℕ) := [(524286,46715659),(551069,46720129),(1048572,46803113),(1572858,46890629),(2097144,46978205)]
private theorem h133 : Good 278920152 r133 :=
  checkBlock 278920152 2097144 46628065 r133 (h132 (2097144,46628065) (by decide)) (by decide +kernel)

private def r134 : List (ℕ × ℕ) := [(524286,47065739),(1048572,47153254),(1572858,47240758),(2097144,47328263)]
private theorem h134 : Good 281017296 r134 :=
  checkBlock 281017296 2097144 46978205 r134 (h133 (2097144,46978205) (by decide)) (by decide +kernel)

private def r135 : List (ℕ × ℕ) := [(524286,47415800),(1048572,47503352),(1082271,47508996),(1572858,47590941),(2097144,47678305)]
private theorem h135 : Good 283114440 r135 :=
  checkBlock 283114440 2097144 47328263 r135 (h134 (2097144,47328263) (by decide)) (by decide +kernel)

private def r136 : List (ℕ × ℕ) := [(524286,47765836),(1048572,47853394),(1572858,47940972),(2097144,48028422)]
private theorem h136 : Good 285211584 r136 :=
  checkBlock 285211584 2097144 47678305 r136 (h135 (2097144,47678305) (by decide)) (by decide +kernel)

private def r137 : List (ℕ × ℕ) := [(197555,48061430),(524286,48115956),(1048572,48203562),(1572858,48291038),(2097144,48378457)]
private theorem h137 : Good 287308728 r137 :=
  checkBlock 287308728 2097144 48028422 r137 (h136 (2097144,48028422) (by decide)) (by decide +kernel)

private def r138 : List (ℕ × ℕ) := [(414174,48447575),(524286,48465995),(1048572,48553503),(1572858,48641005),(2028357,48717019),(2097144,48728500)]
private theorem h138 : Good 289405872 r138 :=
  checkBlock 289405872 2097144 48378457 r138 (h137 (2097144,48378457) (by decide)) (by decide +kernel)

private def r139 : List (ℕ × ℕ) := [(524286,48815965),(1048572,48903467),(1060545,48905462),(1572858,48990914),(1838595,49035293),(2097144,49078460)]
private theorem h139 : Good 291503016 r139 :=
  checkBlock 291503016 2097144 48728500 r139 (h138 (2097144,48728500) (by decide)) (by decide +kernel)

private def r140 : List (ℕ × ℕ) := [(281773,49125578),(524286,49165962),(652444,49187318),(904327,49229400),(1048572,49253432),(1085207,49259551),(1212355,49280788),(1300543,49295471),(1364659,49306203),(1411209,49314002),(1443870,49319441),(1469216,49323643),(1485404,49326319),(1494970,49327961),(1501383,49329026),(1506532,49329869),(1510132,49330498),(1513685,49331081),(1515661,49331412),(1516687,49331569),(1517419,49331693),(1518198,49331823),(1518559,49331879),(1518587,49331883),(1518721,49331910)]
private theorem h140 : Good 293600160 r140 :=
  checkBlock 293600160 1518721 49078460 r140 (h139 (2097144,49078460) (by decide)) (by decide +kernel)

theorem rough286166 : Fc 839 ((286166+1)/2) = 24787 :=
  h0 (143083,24787) (by decide)

theorem rough685062 : Fc 839 ((685062+1)/2) = 55294 :=
  h0 (342531,55294) (by decide)

theorem rough33629361 : Fc 839 ((33629361+1)/2) = 2767187 :=
  h8 (37529,2767187) (by decide)

theorem rough36764144 : Fc 839 ((36764144+1)/2) = 3028719 :=
  h8 (1604920,3028719) (by decide)

theorem rough39826983 : Fc 839 ((39826983+1)/2) = 3284645 :=
  h9 (1039196,3284645) (by decide)

theorem rough51187403 : Fc 839 ((51187403+1)/2) = 4234298 :=
  h12 (427974,4234298) (by decide)

theorem rough94085016 : Fc 839 ((94085016+1)/2) = 7826718 :=
  h22 (905340,7826718) (by decide)

theorem rough94085731 : Fc 839 ((94085731+1)/2) = 7826776 :=
  h22 (905698,7826776) (by decide)

theorem rough102819660 : Fc 839 ((102819660+1)/2) = 8558756 :=
  h24 (1078374,8558756) (by decide)

theorem rough109391712 : Fc 839 ((109391712+1)/2) = 9109653 :=
  h26 (170112,9109653) (by decide)

theorem rough115796436 : Fc 839 ((115796436+1)/2) = 9646344 :=
  h27 (1275330,9646344) (by decide)

theorem rough118537034 : Fc 839 ((118537034+1)/2) = 9876112 :=
  h28 (548485,9876112) (by decide)

theorem rough122010216 : Fc 839 ((122010216+1)/2) = 10167203 :=
  h29 (187932,10167203) (by decide)

theorem rough128023152 : Fc 839 ((128023152+1)/2) = 10671197 :=
  h30 (1097256,10671197) (by decide)

theorem rough132752131 : Fc 839 ((132752131+1)/2) = 11067674 :=
  h31 (1364602,11067674) (by decide)

theorem rough139423848 : Fc 839 ((139423848+1)/2) = 11626831 :=
  h33 (506172,11626831) (by decide)

theorem rough144796056 : Fc 839 ((144796056+1)/2) = 12077246 :=
  h34 (1095132,12077246) (by decide)

theorem rough149950950 : Fc 839 ((149950950+1)/2) = 12509144 :=
  h35 (1575435,12509144) (by decide)

theorem rough154883688 : Fc 839 ((154883688+1)/2) = 12922497 :=
  h36 (1944660,12922497) (by decide)

theorem rough159591588 : Fc 839 ((159591588+1)/2) = 13317051 :=
  h38 (104322,13317051) (by decide)

theorem rough168357858 : Fc 839 ((168357858+1)/2) = 14051771 :=
  h40 (293169,14051771) (by decide)

theorem rough172424328 : Fc 839 ((172424328+1)/2) = 14392646 :=
  h41 (229260,14392646) (by decide)

theorem rough176289900 : Fc 839 ((176289900+1)/2) = 14716612 :=
  h42 (64902,14716612) (by decide)

theorem rough179957220 : Fc 839 ((179957220+1)/2) = 15024085 :=
  h42 (1898562,15024085) (by decide)

theorem rough183436296 : Fc 839 ((183436296+1)/2) = 15315360 :=
  h43 (1540956,15315360) (by decide)

theorem rough186720288 : Fc 839 ((186720288+1)/2) = 15590672 :=
  h44 (1085808,15590672) (by decide)

theorem rough189831444 : Fc 839 ((189831444+1)/2) = 15851337 :=
  h45 (544242,15851337) (by decide)

theorem rough195537822 : Fc 839 ((195537822+1)/2) = 16329566 :=
  h46 (1300287,16329566) (by decide)

theorem rough198152034 : Fc 839 ((198152034+1)/2) = 16548441 :=
  h47 (510249,16548441) (by decide)

theorem rough221015415 : Fc 839 ((221015415+1)/2) = 18463765 :=
  h52 (1456220,18463765) (by decide)

theorem rough230605566 : Fc 839 ((230605566+1)/2) = 19267125 :=
  h54 (2057007,19267125) (by decide)

theorem rough233251278 : Fc 839 ((233251278+1)/2) = 19488734 :=
  h55 (1282719,19488734) (by decide)

theorem rough234868542 : Fc 839 ((234868542+1)/2) = 19624170 :=
  h55 (2091351,19624170) (by decide)

theorem rough236360598 : Fc 839 ((236360598+1)/2) = 19749158 :=
  h56 (740235,19749158) (by decide)

theorem rough236806008 : Fc 839 ((236806008+1)/2) = 19786437 :=
  h56 (962940,19786437) (by decide)

theorem rough237087762 : Fc 839 ((237087762+1)/2) = 19810072 :=
  h56 (1103817,19810072) (by decide)

theorem rough237266592 : Fc 839 ((237266592+1)/2) = 19825061 :=
  h56 (1193232,19825061) (by decide)

theorem rough237377904 : Fc 839 ((237377904+1)/2) = 19834425 :=
  h56 (1248888,19834425) (by decide)

theorem rough237446772 : Fc 839 ((237446772+1)/2) = 19840187 :=
  h56 (1283322,19840187) (by decide)

theorem rough237487380 : Fc 839 ((237487380+1)/2) = 19843574 :=
  h56 (1303626,19843574) (by decide)

theorem rough237512508 : Fc 839 ((237512508+1)/2) = 19845684 :=
  h56 (1316190,19845684) (by decide)

theorem rough237529698 : Fc 839 ((237529698+1)/2) = 19847133 :=
  h56 (1324785,19847133) (by decide)

theorem rough237541812 : Fc 839 ((237541812+1)/2) = 19848161 :=
  h56 (1330842,19848161) (by decide)

theorem rough237551172 : Fc 839 ((237551172+1)/2) = 19848938 :=
  h56 (1335522,19848938) (by decide)

theorem rough237557364 : Fc 839 ((237557364+1)/2) = 19849461 :=
  h56 (1338618,19849461) (by decide)

theorem rough237559938 : Fc 839 ((237559938+1)/2) = 19849683 :=
  h56 (1339905,19849683) (by decide)

theorem rough237560442 : Fc 839 ((237560442+1)/2) = 19849722 :=
  h56 (1340157,19849722) (by decide)

theorem rough237560568 : Fc 839 ((237560568+1)/2) = 19849732 :=
  h56 (1340220,19849732) (by decide)

theorem rough237560856 : Fc 839 ((237560856+1)/2) = 19849760 :=
  h56 (1340364,19849760) (by decide)

theorem rough237561234 : Fc 839 ((237561234+1)/2) = 19849795 :=
  h56 (1340553,19849795) (by decide)

theorem rough237562980 : Fc 839 ((237562980+1)/2) = 19849947 :=
  h56 (1341426,19849947) (by decide)

theorem rough237564456 : Fc 839 ((237564456+1)/2) = 19850069 :=
  h56 (1342164,19850069) (by decide)

theorem rough237566472 : Fc 839 ((237566472+1)/2) = 19850250 :=
  h56 (1343172,19850250) (by decide)

theorem rough237568722 : Fc 839 ((237568722+1)/2) = 19850438 :=
  h56 (1344297,19850438) (by decide)

theorem rough237570324 : Fc 839 ((237570324+1)/2) = 19850576 :=
  h56 (1345098,19850576) (by decide)

theorem rough237571548 : Fc 839 ((237571548+1)/2) = 19850670 :=
  h56 (1345710,19850670) (by decide)

theorem rough249968470 : Fc 839 ((249968470+1)/2) = 20888890 :=
  h59 (1252739,20888890) (by decide)

theorem rough264129227 : Fc 839 ((264129227+1)/2) = 22074426 :=
  h62 (2041686,22074426) (by decide)

theorem rough278020431 : Fc 839 ((278020431+1)/2) = 23237548 :=
  h66 (598712,23237548) (by decide)

theorem rough291614703 : Fc 839 ((291614703+1)/2) = 24375395 :=
  h69 (1104416,24375395) (by decide)

theorem rough304876969 : Fc 839 ((304876969+1)/2) = 25485646 :=
  h72 (1444117,25485646) (by decide)

theorem rough317792219 : Fc 839 ((317792219+1)/2) = 26566463 :=
  h75 (1610310,26566463) (by decide)

theorem rough330342688 : Fc 839 ((330342688+1)/2) = 27616541 :=
  h78 (1594112,27616541) (by decide)

theorem rough342505158 : Fc 839 ((342505158+1)/2) = 28634050 :=
  h81 (1383915,28634050) (by decide)

theorem rough354277140 : Fc 839 ((354277140+1)/2) = 29618735 :=
  h84 (978474,29618735) (by decide)

theorem rough365648279 : Fc 839 ((365648279+1)/2) = 30569831 :=
  h87 (372612,30569831) (by decide)

theorem rough376611773 : Fc 839 ((376611773+1)/2) = 31486704 :=
  h89 (1660071,31486704) (by decide)

theorem rough387169636 : Fc 839 ((387169636+1)/2) = 32369664 :=
  h92 (647570,32369664) (by decide)

theorem rough397326352 : Fc 839 ((397326352+1)/2) = 33218780 :=
  h94 (1531640,33218780) (by decide)

theorem rough407074454 : Fc 839 ((407074454+1)/2) = 34033691 :=
  h97 (114259,34033691) (by decide)

theorem rough416426311 : Fc 839 ((416426311+1)/2) = 34815609 :=
  h99 (595900,34815609) (by decide)

theorem rough425382132 : Fc 839 ((425382132+1)/2) = 35564220 :=
  h101 (879522,35564220) (by decide)

theorem rough433951892 : Fc 839 ((433951892+1)/2) = 36280373 :=
  h103 (970114,36280373) (by decide)

theorem rough442136883 : Fc 839 ((442136883+1)/2) = 36964452 :=
  h105 (868322,36964452) (by decide)

theorem rough449957074 : Fc 839 ((449957074+1)/2) = 37618001 :=
  h107 (584129,37618001) (by decide)

theorem rough457419172 : Fc 839 ((457419172+1)/2) = 38241535 :=
  h109 (120890,38241535) (by decide)

theorem rough464532012 : Fc 839 ((464532012+1)/2) = 38835850 :=
  h110 (1580166,38835850) (by decide)

theorem rough471306557 : Fc 839 ((471306557+1)/2) = 39401841 :=
  h112 (773151,39401841) (by decide)

theorem rough477756544 : Fc 839 ((477756544+1)/2) = 39940629 :=
  h113 (1901000,39940629) (by decide)

theorem rough483887331 : Fc 839 ((483887331+1)/2) = 40452852 :=
  h115 (772106,40452852) (by decide)

theorem rough489716949 : Fc 839 ((489716949+1)/2) = 40939800 :=
  h116 (1589771,40939800) (by decide)

theorem rough495253264 : Fc 839 ((495253264+1)/2) = 41402293 :=
  h118 (163640,41402293) (by decide)

theorem rough500510450 : Fc 839 ((500510450+1)/2) = 41841354 :=
  h119 (695089,41841354) (by decide)

theorem rough505498615 : Fc 839 ((505498615+1)/2) = 42257830 :=
  h120 (1092028,42257830) (by decide)

theorem rough510218937 : Fc 839 ((510218937+1)/2) = 42651942 :=
  h121 (1355045,42651942) (by decide)

theorem rough514690397 : Fc 839 ((514690397+1)/2) = 43025278 :=
  h122 (1493631,43025278) (by decide)

theorem rough518919911 : Fc 839 ((518919911+1)/2) = 43378602 :=
  h123 (1511244,43378602) (by decide)

theorem rough522929443 : Fc 839 ((522929443+1)/2) = 43713360 :=
  h124 (1418866,43713360) (by decide)

theorem rough526723610 : Fc 839 ((526723610+1)/2) = 44030287 :=
  h125 (1218805,44030287) (by decide)

theorem rough530314458 : Fc 839 ((530314458+1)/2) = 44330152 :=
  h126 (917085,44330152) (by decide)

theorem rough533714679 : Fc 839 ((533714679+1)/2) = 44614046 :=
  h127 (520052,44614046) (by decide)

theorem rough536927180 : Fc 839 ((536927180+1)/2) = 44882223 :=
  h128 (29158,44882223) (by decide)

theorem rough539968529 : Fc 839 ((539968529+1)/2) = 45136117 :=
  h128 (1549833,45136117) (by decide)

theorem rough542842602 : Fc 839 ((542842602+1)/2) = 45376067 :=
  h129 (889725,45376067) (by decide)

theorem rough545554662 : Fc 839 ((545554662+1)/2) = 45602387 :=
  h130 (148611,45602387) (by decide)

theorem rough558942442 : Fc 839 ((558942442+1)/2) = 46720129 :=
  h133 (551069,46720129) (by decide)

theorem rough568393422 : Fc 839 ((568393422+1)/2) = 47508996 :=
  h135 (1082271,47508996) (by decide)

theorem rough575012566 : Fc 839 ((575012566+1)/2) = 48061430 :=
  h137 (197555,48061430) (by decide)

theorem rough579640092 : Fc 839 ((579640092+1)/2) = 48447575 :=
  h138 (414174,48447575) (by decide)

theorem rough582868458 : Fc 839 ((582868458+1)/2) = 48717019 :=
  h138 (2028357,48717019) (by decide)

theorem rough585127121 : Fc 839 ((585127121+1)/2) = 48905462 :=
  h139 (1060545,48905462) (by decide)

theorem rough586683221 : Fc 839 ((586683221+1)/2) = 49035293 :=
  h139 (1838595,49035293) (by decide)

theorem rough587763865 : Fc 839 ((587763865+1)/2) = 49125578 :=
  h140 (281773,49125578) (by decide)

theorem rough588505207 : Fc 839 ((588505207+1)/2) = 49187318 :=
  h140 (652444,49187318) (by decide)

theorem rough589008973 : Fc 839 ((589008973+1)/2) = 49229400 :=
  h140 (904327,49229400) (by decide)

theorem rough589370733 : Fc 839 ((589370733+1)/2) = 49259551 :=
  h140 (1085207,49259551) (by decide)

theorem rough589625029 : Fc 839 ((589625029+1)/2) = 49280788 :=
  h140 (1212355,49280788) (by decide)

theorem rough589801406 : Fc 839 ((589801406+1)/2) = 49295471 :=
  h140 (1300543,49295471) (by decide)

theorem rough589929637 : Fc 839 ((589929637+1)/2) = 49306203 :=
  h140 (1364659,49306203) (by decide)

theorem rough590022737 : Fc 839 ((590022737+1)/2) = 49314002 :=
  h140 (1411209,49314002) (by decide)

theorem rough590088059 : Fc 839 ((590088059+1)/2) = 49319441 :=
  h140 (1443870,49319441) (by decide)

theorem rough590138751 : Fc 839 ((590138751+1)/2) = 49323643 :=
  h140 (1469216,49323643) (by decide)

theorem rough590171127 : Fc 839 ((590171127+1)/2) = 49326319 :=
  h140 (1485404,49326319) (by decide)

theorem rough590190260 : Fc 839 ((590190260+1)/2) = 49327961 :=
  h140 (1494970,49327961) (by decide)

theorem rough590203085 : Fc 839 ((590203085+1)/2) = 49329026 :=
  h140 (1501383,49329026) (by decide)

theorem rough590213383 : Fc 839 ((590213383+1)/2) = 49329869 :=
  h140 (1506532,49329869) (by decide)

theorem rough590220584 : Fc 839 ((590220584+1)/2) = 49330498 :=
  h140 (1510132,49330498) (by decide)

theorem rough590227690 : Fc 839 ((590227690+1)/2) = 49331081 :=
  h140 (1513685,49331081) (by decide)

theorem rough590231642 : Fc 839 ((590231642+1)/2) = 49331412 :=
  h140 (1515661,49331412) (by decide)

theorem rough590233694 : Fc 839 ((590233694+1)/2) = 49331569 :=
  h140 (1516687,49331569) (by decide)

theorem rough590235157 : Fc 839 ((590235157+1)/2) = 49331693 :=
  h140 (1517419,49331693) (by decide)

theorem rough590236715 : Fc 839 ((590236715+1)/2) = 49331823 :=
  h140 (1518198,49331823) (by decide)

theorem rough590237437 : Fc 839 ((590237437+1)/2) = 49331879 :=
  h140 (1518559,49331879) (by decide)

theorem rough590237494 : Fc 839 ((590237494+1)/2) = 49331883 :=
  h140 (1518587,49331883) (by decide)

theorem rough590237761 : Fc 839 ((590237761+1)/2) = 49331910 :=
  h140 (1518721,49331910) (by decide)

end W854.FixedRough

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

/-! Absolute prime ranks for every anchor in the W854 8191-cut lower trajectory.
The 838-cut physical sieve uses 144 odd primes. The semiprime correction uses
the certified wheel rank through 710000 and the reusable indexed prime lists
of W854. The Meissel count and the source contributors are cited in SharedRanks. -/

namespace W854.FixedAnchors
open H2SegT CompactRank10425Wheel W854.IndexedPairs W854.IndexedTable

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

private def b23 : List (ℕ × ℕ) := [(23557,2618),(23561,2619),(23563,2620),(23567,2621),(23581,2622),(23593,2623),(23599,2624),(23603,2625),(23609,2626),(23623,2627),(23627,2628),(23629,2629),(23633,2630),(23663,2631),(23669,2632),(23671,2633),(23677,2634),(23687,2635),(23689,2636),(23719,2637),(23741,2638),(23743,2639),(23747,2640),(23753,2641),(23761,2642),(23767,2643),(23773,2644),(23789,2645),(23801,2646),(23813,2647),(23819,2648),(23827,2649),(23831,2650),(23833,2651),(23857,2652),(23869,2653),(23873,2654),(23879,2655),(23887,2656),(23893,2657),(23899,2658),(23909,2659),(23911,2660),(23917,2661),(23929,2662),(23957,2663),(23971,2664),(23977,2665),(23981,2666),(23993,2667),(24001,2668),(24007,2669),(24019,2670),(24023,2671),(24029,2672),(24043,2673),(24049,2674),(24061,2675),(24071,2676),(24077,2677),(24083,2678),(24091,2679),(24097,2680),(24103,2681),(24107,2682),(24109,2683),(24113,2684),(24121,2685),(24133,2686),(24137,2687),(24151,2688),(24169,2689),(24179,2690),(24181,2691),(24197,2692),(24203,2693),(24223,2694),(24229,2695),(24239,2696),(24247,2697),(24251,2698),(24281,2699),(24317,2700),(24329,2701),(24337,2702),(24359,2703),(24371,2704),(24373,2705),(24379,2706),(24391,2707),(24407,2708),(24413,2709),(24419,2710),(24421,2711),(24439,2712),(24443,2713),(24469,2714),(24473,2715),(24481,2716),(24499,2717),(24509,2718),(24517,2719),(24527,2720),(24533,2721),(24547,2722),(24551,2723),(24571,2724)]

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

theorem rank286166 : Nat.primeCounting 286166 = 24931 :=
  derive 286166 534 24787 0 24931 1024
    eprefix1 (by decide) W854.FixedRough.rough286166 (by decide +kernel) (by decide)

theorem rank685062 : Nat.primeCounting 685062 = 55438 :=
  derive 685062 827 55294 0 55438 1024
    eprefix1 (by decide) W854.FixedRough.rough685062 (by decide +kernel) (by decide)

theorem rank33629361 : Nat.primeCounting 33629361 = 2067989 :=
  derive 33629361 5799 2767187 699342 2067989 6144
    eprefix6 (by decide) W854.FixedRough.rough33629361 (by decide +kernel) (by decide)

theorem rank36764144 : Nat.primeCounting 36764144 = 2248156 :=
  derive 36764144 6063 3028719 780707 2248156 6144
    eprefix6 (by decide) W854.FixedRough.rough36764144 (by decide +kernel) (by decide)

theorem rank39826983 : Nat.primeCounting 39826983 = 2423822 :=
  derive 39826983 6310 3284645 860967 2423822 7168
    eprefix7 (by decide) W854.FixedRough.rough39826983 (by decide +kernel) (by decide)

theorem rank51187403 : Nat.primeCounting 51187403 = 3068008 :=
  derive 51187403 7154 4234298 1166434 3068008 7168
    eprefix7 (by decide) W854.FixedRough.rough51187403 (by decide +kernel) (by decide)

theorem rank94085016 : Nat.primeCounting 94085016 = 5439807 :=
  derive 94085016 9699 7826718 2387055 5439807 10240
    eprefix10 (by decide) W854.FixedRough.rough94085016 (by decide +kernel) (by decide)

theorem rank94085731 : Nat.primeCounting 94085731 = 5439846 :=
  derive 94085731 9699 7826776 2387074 5439846 10240
    eprefix10 (by decide) W854.FixedRough.rough94085731 (by decide +kernel) (by decide)

theorem rank102819660 : Nat.primeCounting 102819660 = 5914512 :=
  derive 102819660 10140 8558756 2644388 5914512 10240
    eprefix10 (by decide) W854.FixedRough.rough102819660 (by decide +kernel) (by decide)

theorem rank109391712 : Nat.primeCounting 109391712 = 6270330 :=
  derive 109391712 10459 9109653 2839467 6270330 11264
    eprefix11 (by decide) W854.FixedRough.rough109391712 (by decide +kernel) (by decide)

theorem rank115796436 : Nat.primeCounting 115796436 = 6615540 :=
  derive 115796436 10760 9646344 3030948 6615540 11264
    eprefix11 (by decide) W854.FixedRough.rough115796436 (by decide +kernel) (by decide)

theorem rank118537034 : Nat.primeCounting 118537034 = 6763130 :=
  derive 118537034 10887 9876112 3113126 6763130 11264
    eprefix11 (by decide) W854.FixedRough.rough118537034 (by decide +kernel) (by decide)

theorem rank122010216 : Nat.primeCounting 122010216 = 6949592 :=
  derive 122010216 11045 10167203 3217755 6949592 11264
    eprefix11 (by decide) W854.FixedRough.rough122010216 (by decide +kernel) (by decide)

theorem rank128023152 : Nat.primeCounting 128023152 = 7272283 :=
  derive 128023152 11314 10671197 3399058 7272283 12288
    eprefix12 (by decide) W854.FixedRough.rough128023152 (by decide +kernel) (by decide)

theorem rank132752131 : Nat.primeCounting 132752131 = 7525340 :=
  derive 132752131 11521 11067674 3542478 7525340 12288
    eprefix12 (by decide) W854.FixedRough.rough132752131 (by decide +kernel) (by decide)

theorem rank139423848 : Nat.primeCounting 139423848 = 7881420 :=
  derive 139423848 11807 11626831 3745555 7881420 12288
    eprefix12 (by decide) W854.FixedRough.rough139423848 (by decide +kernel) (by decide)

theorem rank144796056 : Nat.primeCounting 144796056 = 8167803 :=
  derive 144796056 12033 12077246 3909587 8167803 12288
    eprefix12 (by decide) W854.FixedRough.rough144796056 (by decide +kernel) (by decide)

theorem rank149950950 : Nat.primeCounting 149950950 = 8441844 :=
  derive 149950950 12245 12509144 4067444 8441844 12288
    eprefix12 (by decide) W854.FixedRough.rough149950950 (by decide +kernel) (by decide)

theorem rank154883688 : Nat.primeCounting 154883688 = 8703394 :=
  derive 154883688 12445 12922497 4219247 8703394 13312
    eprefix13 (by decide) W854.FixedRough.rough154883688 (by decide +kernel) (by decide)

theorem rank159591588 : Nat.primeCounting 159591588 = 8952789 :=
  derive 159591588 12632 13317051 4364406 8952789 13312
    eprefix13 (by decide) W854.FixedRough.rough159591588 (by decide +kernel) (by decide)

theorem rank168357858 : Nat.primeCounting 168357858 = 9416324 :=
  derive 168357858 12975 14051771 4635591 9416324 13312
    eprefix13 (by decide) W854.FixedRough.rough168357858 (by decide +kernel) (by decide)

theorem rank172424328 : Nat.primeCounting 172424328 = 9631078 :=
  derive 172424328 13131 14392646 4761712 9631078 13312
    eprefix13 (by decide) W854.FixedRough.rough172424328 (by decide +kernel) (by decide)

theorem rank176289900 : Nat.primeCounting 176289900 = 9834818 :=
  derive 176289900 13277 14716612 4881938 9834818 13312
    eprefix13 (by decide) W854.FixedRough.rough176289900 (by decide +kernel) (by decide)

theorem rank179957220 : Nat.primeCounting 179957220 = 10028100 :=
  derive 179957220 13414 15024085 4996129 10028100 14336
    eprefix14 (by decide) W854.FixedRough.rough179957220 (by decide +kernel) (by decide)

theorem rank183436296 : Nat.primeCounting 183436296 = 10210544 :=
  derive 183436296 13543 15315360 5104960 10210544 14336
    eprefix14 (by decide) W854.FixedRough.rough183436296 (by decide +kernel) (by decide)

theorem rank186720288 : Nat.primeCounting 186720288 = 10383386 :=
  derive 186720288 13664 15590672 5207430 10383386 14336
    eprefix14 (by decide) W854.FixedRough.rough186720288 (by decide +kernel) (by decide)

theorem rank189831444 : Nat.primeCounting 189831444 = 10546566 :=
  derive 189831444 13777 15851337 5304915 10546566 14336
    eprefix14 (by decide) W854.FixedRough.rough189831444 (by decide +kernel) (by decide)

theorem rank195537822 : Nat.primeCounting 195537822 = 10845641 :=
  derive 195537822 13983 16329566 5484069 10845641 14336
    eprefix14 (by decide) W854.FixedRough.rough195537822 (by decide +kernel) (by decide)

theorem rank198152034 : Nat.primeCounting 198152034 = 10982164 :=
  derive 198152034 14076 16548441 5566421 10982164 14336
    eprefix14 (by decide) W854.FixedRough.rough198152034 (by decide +kernel) (by decide)

theorem rank221015415 : Nat.primeCounting 221015415 = 12175327 :=
  derive 221015415 14866 18463765 6288582 12175327 15360
    eprefix15 (by decide) W854.FixedRough.rough221015415 (by decide +kernel) (by decide)

theorem rank230605566 : Nat.primeCounting 230605566 = 12674045 :=
  derive 230605566 15185 19267125 6593224 12674045 15360
    eprefix15 (by decide) W854.FixedRough.rough230605566 (by decide +kernel) (by decide)

theorem rank233251278 : Nat.primeCounting 233251278 = 12811351 :=
  derive 233251278 15272 19488734 6677527 12811351 15360
    eprefix15 (by decide) W854.FixedRough.rough233251278 (by decide +kernel) (by decide)

theorem rank234868542 : Nat.primeCounting 234868542 = 12895230 :=
  derive 234868542 15325 19624170 6729084 12895230 15360
    eprefix15 (by decide) W854.FixedRough.rough234868542 (by decide +kernel) (by decide)

theorem rank236360598 : Nat.primeCounting 236360598 = 12972685 :=
  derive 236360598 15374 19749158 6776617 12972685 16384
    eprefix16 (by decide) W854.FixedRough.rough236360598 (by decide +kernel) (by decide)

theorem rank236806008 : Nat.primeCounting 236806008 = 12995744 :=
  derive 236806008 15388 19786437 6790837 12995744 16384
    eprefix16 (by decide) W854.FixedRough.rough236806008 (by decide +kernel) (by decide)

theorem rank237087762 : Nat.primeCounting 237087762 = 13010442 :=
  derive 237087762 15397 19810072 6799774 13010442 16384
    eprefix16 (by decide) W854.FixedRough.rough237087762 (by decide +kernel) (by decide)

theorem rank237266592 : Nat.primeCounting 237266592 = 13019751 :=
  derive 237266592 15403 19825061 6805454 13019751 16384
    eprefix16 (by decide) W854.FixedRough.rough237266592 (by decide +kernel) (by decide)

theorem rank237377904 : Nat.primeCounting 237377904 = 13025497 :=
  derive 237377904 15407 19834425 6809072 13025497 16384
    eprefix16 (by decide) W854.FixedRough.rough237377904 (by decide +kernel) (by decide)

theorem rank237446772 : Nat.primeCounting 237446772 = 13029086 :=
  derive 237446772 15409 19840187 6811245 13029086 16384
    eprefix16 (by decide) W854.FixedRough.rough237446772 (by decide +kernel) (by decide)

theorem rank237487380 : Nat.primeCounting 237487380 = 13031174 :=
  derive 237487380 15410 19843574 6812544 13031174 16384
    eprefix16 (by decide) W854.FixedRough.rough237487380 (by decide +kernel) (by decide)

theorem rank237512508 : Nat.primeCounting 237512508 = 13032484 :=
  derive 237512508 15411 19845684 6813344 13032484 16384
    eprefix16 (by decide) W854.FixedRough.rough237512508 (by decide +kernel) (by decide)

theorem rank237529698 : Nat.primeCounting 237529698 = 13033393 :=
  derive 237529698 15411 19847133 6813884 13033393 16384
    eprefix16 (by decide) W854.FixedRough.rough237529698 (by decide +kernel) (by decide)

theorem rank237541812 : Nat.primeCounting 237541812 = 13034050 :=
  derive 237541812 15412 19848161 6814255 13034050 16384
    eprefix16 (by decide) W854.FixedRough.rough237541812 (by decide +kernel) (by decide)

theorem rank237551172 : Nat.primeCounting 237551172 = 13034543 :=
  derive 237551172 15412 19848938 6814539 13034543 16384
    eprefix16 (by decide) W854.FixedRough.rough237551172 (by decide +kernel) (by decide)

theorem rank237557364 : Nat.primeCounting 237557364 = 13034851 :=
  derive 237557364 15412 19849461 6814754 13034851 16384
    eprefix16 (by decide) W854.FixedRough.rough237557364 (by decide +kernel) (by decide)

theorem rank237559938 : Nat.primeCounting 237559938 = 13034975 :=
  derive 237559938 15412 19849683 6814852 13034975 16384
    eprefix16 (by decide) W854.FixedRough.rough237559938 (by decide +kernel) (by decide)

theorem rank237560442 : Nat.primeCounting 237560442 = 13035000 :=
  derive 237560442 15412 19849722 6814866 13035000 16384
    eprefix16 (by decide) W854.FixedRough.rough237560442 (by decide +kernel) (by decide)

theorem rank237560568 : Nat.primeCounting 237560568 = 13035006 :=
  derive 237560568 15412 19849732 6814870 13035006 16384
    eprefix16 (by decide) W854.FixedRough.rough237560568 (by decide +kernel) (by decide)

theorem rank237560856 : Nat.primeCounting 237560856 = 13035023 :=
  derive 237560856 15413 19849760 6814881 13035023 16384
    eprefix16 (by decide) W854.FixedRough.rough237560856 (by decide +kernel) (by decide)

theorem rank237561234 : Nat.primeCounting 237561234 = 13035050 :=
  derive 237561234 15413 19849795 6814889 13035050 16384
    eprefix16 (by decide) W854.FixedRough.rough237561234 (by decide +kernel) (by decide)

theorem rank237562980 : Nat.primeCounting 237562980 = 13035152 :=
  derive 237562980 15413 19849947 6814939 13035152 16384
    eprefix16 (by decide) W854.FixedRough.rough237562980 (by decide +kernel) (by decide)

theorem rank237564456 : Nat.primeCounting 237564456 = 13035235 :=
  derive 237564456 15413 19850069 6814978 13035235 16384
    eprefix16 (by decide) W854.FixedRough.rough237564456 (by decide +kernel) (by decide)

theorem rank237566472 : Nat.primeCounting 237566472 = 13035363 :=
  derive 237566472 15413 19850250 6815031 13035363 16384
    eprefix16 (by decide) W854.FixedRough.rough237566472 (by decide +kernel) (by decide)

theorem rank237568722 : Nat.primeCounting 237568722 = 13035473 :=
  derive 237568722 15413 19850438 6815109 13035473 16384
    eprefix16 (by decide) W854.FixedRough.rough237568722 (by decide +kernel) (by decide)

theorem rank237570324 : Nat.primeCounting 237570324 = 13035566 :=
  derive 237570324 15413 19850576 6815154 13035566 16384
    eprefix16 (by decide) W854.FixedRough.rough237570324 (by decide +kernel) (by decide)

theorem rank237571548 : Nat.primeCounting 237571548 = 13035616 :=
  derive 237571548 15413 19850670 6815198 13035616 16384
    eprefix16 (by decide) W854.FixedRough.rough237571548 (by decide +kernel) (by decide)

theorem rank249968470 : Nat.primeCounting 249968470 = 13677714 :=
  derive 249968470 15810 20888890 7211320 13677714 16384
    eprefix16 (by decide) W854.FixedRough.rough249968470 (by decide +kernel) (by decide)

theorem rank264129227 : Nat.primeCounting 264129227 = 14408830 :=
  derive 264129227 16252 22074426 7665740 14408830 16384
    eprefix16 (by decide) W854.FixedRough.rough264129227 (by decide +kernel) (by decide)

theorem rank278020431 : Nat.primeCounting 278020431 = 15124318 :=
  derive 278020431 16673 23237548 8113374 15124318 17408
    eprefix17 (by decide) W854.FixedRough.rough278020431 (by decide +kernel) (by decide)

theorem rank291614703 : Nat.primeCounting 291614703 = 15822332 :=
  derive 291614703 17076 24375395 8553207 15822332 17408
    eprefix17 (by decide) W854.FixedRough.rough291614703 (by decide +kernel) (by decide)

theorem rank304876969 : Nat.primeCounting 304876969 = 16502082 :=
  derive 304876969 17460 25485646 8983708 16502082 18432
    eprefix18 (by decide) W854.FixedRough.rough304876969 (by decide +kernel) (by decide)

theorem rank317792219 : Nat.primeCounting 317792219 = 17162633 :=
  derive 317792219 17826 26566463 9403974 17162633 18432
    eprefix18 (by decide) W854.FixedRough.rough317792219 (by decide +kernel) (by decide)

theorem rank330342688 : Nat.primeCounting 330342688 = 17802763 :=
  derive 330342688 18175 27616541 9813922 17802763 18432
    eprefix18 (by decide) W854.FixedRough.rough330342688 (by decide +kernel) (by decide)

theorem rank342505158 : Nat.primeCounting 342505158 = 18422341 :=
  derive 342505158 18506 28634050 10211853 18422341 19456
    eprefix19 (by decide) W854.FixedRough.rough342505158 (by decide +kernel) (by decide)

theorem rank354277140 : Nat.primeCounting 354277140 = 19020822 :=
  derive 354277140 18822 29618735 10598057 19020822 19456
    eprefix19 (by decide) W854.FixedRough.rough354277140 (by decide +kernel) (by decide)

theorem rank365648279 : Nat.primeCounting 365648279 = 19597848 :=
  derive 365648279 19121 30569831 10972127 19597848 19456
    eprefix19 (by decide) W854.FixedRough.rough365648279 (by decide +kernel) (by decide)

theorem rank376611773 : Nat.primeCounting 376611773 = 20153525 :=
  derive 376611773 19406 31486704 11333323 20153525 19456
    eprefix19 (by decide) W854.FixedRough.rough376611773 (by decide +kernel) (by decide)

theorem rank387169636 : Nat.primeCounting 387169636 = 20688089 :=
  derive 387169636 19676 32369664 11681719 20688089 20480
    eprefix20 (by decide) W854.FixedRough.rough387169636 (by decide +kernel) (by decide)

theorem rank397326352 : Nat.primeCounting 397326352 = 21201147 :=
  derive 397326352 19933 33218780 12017777 21201147 20480
    eprefix20 (by decide) W854.FixedRough.rough397326352 (by decide +kernel) (by decide)

theorem rank407074454 : Nat.primeCounting 407074454 = 21693350 :=
  derive 407074454 20176 34033691 12340485 21693350 20480
    eprefix20 (by decide) W854.FixedRough.rough407074454 (by decide +kernel) (by decide)

theorem rank416426311 : Nat.primeCounting 416426311 = 22164709 :=
  derive 416426311 20406 34815609 12651044 22164709 20480
    eprefix20 (by decide) W854.FixedRough.rough416426311 (by decide +kernel) (by decide)

theorem rank425382132 : Nat.primeCounting 425382132 = 22615749 :=
  derive 425382132 20624 35564220 12948615 22615749 21504
    eprefix21 (by decide) W854.FixedRough.rough425382132 (by decide +kernel) (by decide)

theorem rank433951892 : Nat.primeCounting 433951892 = 23046538 :=
  derive 433951892 20831 36280373 13233979 23046538 21504
    eprefix21 (by decide) W854.FixedRough.rough433951892 (by decide +kernel) (by decide)

theorem rank442136883 : Nat.primeCounting 442136883 = 23458127 :=
  derive 442136883 21027 36964452 13506469 23458127 21504
    eprefix21 (by decide) W854.FixedRough.rough442136883 (by decide +kernel) (by decide)

theorem rank449957074 : Nat.primeCounting 449957074 = 23850869 :=
  derive 449957074 21212 37618001 13767276 23850869 21504
    eprefix21 (by decide) W854.FixedRough.rough449957074 (by decide +kernel) (by decide)

theorem rank457419172 : Nat.primeCounting 457419172 = 24225229 :=
  derive 457419172 21387 38241535 14016450 24225229 21504
    eprefix21 (by decide) W854.FixedRough.rough457419172 (by decide +kernel) (by decide)

theorem rank464532012 : Nat.primeCounting 464532012 = 24581784 :=
  derive 464532012 21553 38835850 14254210 24581784 22528
    eprefix22 (by decide) W854.FixedRough.rough464532012 (by decide +kernel) (by decide)

theorem rank471306557 : Nat.primeCounting 471306557 = 24921257 :=
  derive 471306557 21709 39401841 14480728 24921257 22528
    eprefix22 (by decide) W854.FixedRough.rough471306557 (by decide +kernel) (by decide)

theorem rank477756544 : Nat.primeCounting 477756544 = 25243930 :=
  derive 477756544 21857 39940629 14696843 25243930 22528
    eprefix22 (by decide) W854.FixedRough.rough477756544 (by decide +kernel) (by decide)

theorem rank483887331 : Nat.primeCounting 483887331 = 25550752 :=
  derive 483887331 21997 40452852 14902244 25550752 22528
    eprefix22 (by decide) W854.FixedRough.rough483887331 (by decide +kernel) (by decide)

theorem rank489716949 : Nat.primeCounting 489716949 = 25842137 :=
  derive 489716949 22129 40939800 15097807 25842137 22528
    eprefix22 (by decide) W854.FixedRough.rough489716949 (by decide +kernel) (by decide)

theorem rank495253264 : Nat.primeCounting 495253264 = 26118831 :=
  derive 495253264 22254 41402293 15283606 26118831 22528
    eprefix22 (by decide) W854.FixedRough.rough495253264 (by decide +kernel) (by decide)

theorem rank500510450 : Nat.primeCounting 500510450 = 26381366 :=
  derive 500510450 22372 41841354 15460132 26381366 22528
    eprefix22 (by decide) W854.FixedRough.rough500510450 (by decide +kernel) (by decide)

theorem rank505498615 : Nat.primeCounting 505498615 = 26629804 :=
  derive 505498615 22483 42257830 15628170 26629804 22528
    eprefix22 (by decide) W854.FixedRough.rough505498615 (by decide +kernel) (by decide)

theorem rank510218937 : Nat.primeCounting 510218937 = 26865144 :=
  derive 510218937 22588 42651942 15786942 26865144 23552
    eprefix23 (by decide) W854.FixedRough.rough510218937 (by decide +kernel) (by decide)

theorem rank514690397 : Nat.primeCounting 514690397 = 27087750 :=
  derive 514690397 22686 43025278 15937672 27087750 23552
    eprefix23 (by decide) W854.FixedRough.rough514690397 (by decide +kernel) (by decide)

theorem rank518919911 : Nat.primeCounting 518919911 = 27298778 :=
  derive 518919911 22779 43378602 16079968 27298778 23552
    eprefix23 (by decide) W854.FixedRough.rough518919911 (by decide +kernel) (by decide)

theorem rank522929443 : Nat.primeCounting 522929443 = 27498471 :=
  derive 522929443 22867 43713360 16215033 27498471 23552
    eprefix23 (by decide) W854.FixedRough.rough522929443 (by decide +kernel) (by decide)

theorem rank526723610 : Nat.primeCounting 526723610 = 27687463 :=
  derive 526723610 22950 44030287 16342968 27687463 23552
    eprefix23 (by decide) W854.FixedRough.rough526723610 (by decide +kernel) (by decide)

theorem rank530314458 : Nat.primeCounting 530314458 = 27866422 :=
  derive 530314458 23028 44330152 16463874 27866422 23552
    eprefix23 (by decide) W854.FixedRough.rough530314458 (by decide +kernel) (by decide)

theorem rank533714679 : Nat.primeCounting 533714679 = 28035501 :=
  derive 533714679 23102 44614046 16578689 28035501 23552
    eprefix23 (by decide) W854.FixedRough.rough533714679 (by decide +kernel) (by decide)

theorem rank536927180 : Nat.primeCounting 536927180 = 28195572 :=
  derive 536927180 23171 44882223 16686795 28195572 23552
    eprefix23 (by decide) W854.FixedRough.rough536927180 (by decide +kernel) (by decide)

theorem rank539968529 : Nat.primeCounting 539968529 = 28346839 :=
  derive 539968529 23237 45136117 16789422 28346839 23552
    eprefix23 (by decide) W854.FixedRough.rough539968529 (by decide +kernel) (by decide)

theorem rank542842602 : Nat.primeCounting 542842602 = 28489579 :=
  derive 542842602 23298 45376067 16886632 28489579 23552
    eprefix23 (by decide) W854.FixedRough.rough542842602 (by decide +kernel) (by decide)

theorem rank545554662 : Nat.primeCounting 545554662 = 28624202 :=
  derive 545554662 23357 45602387 16978329 28624202 23552
    eprefix23 (by decide) W854.FixedRough.rough545554662 (by decide +kernel) (by decide)

theorem rank558942442 : Nat.primeCounting 558942442 = 29289789 :=
  derive 558942442 23641 46720129 17430484 29289789 24576
    eprefix24 (by decide) W854.FixedRough.rough558942442 (by decide +kernel) (by decide)

theorem rank568393422 : Nat.primeCounting 568393422 = 29758692 :=
  derive 568393422 23841 47508996 17750448 29758692 24576
    eprefix24 (by decide) W854.FixedRough.rough568393422 (by decide +kernel) (by decide)

theorem rank575012566 : Nat.primeCounting 575012566 = 30086937 :=
  derive 575012566 23979 48061430 17974637 30086937 24576
    eprefix24 (by decide) W854.FixedRough.rough575012566 (by decide +kernel) (by decide)

theorem rank579640092 : Nat.primeCounting 579640092 = 30316350 :=
  derive 579640092 24075 48447575 18131369 30316350 24576
    eprefix24 (by decide) W854.FixedRough.rough579640092 (by decide +kernel) (by decide)

theorem rank582868458 : Nat.primeCounting 582868458 = 30476350 :=
  derive 582868458 24142 48717019 18240813 30476350 24576
    eprefix24 (by decide) W854.FixedRough.rough582868458 (by decide +kernel) (by decide)

theorem rank585127121 : Nat.primeCounting 585127121 = 30588171 :=
  derive 585127121 24189 48905462 18317435 30588171 24576
    eprefix24 (by decide) W854.FixedRough.rough585127121 (by decide +kernel) (by decide)

theorem rank586683221 : Nat.primeCounting 586683221 = 30665262 :=
  derive 586683221 24221 49035293 18370175 30665262 24576
    eprefix24 (by decide) W854.FixedRough.rough586683221 (by decide +kernel) (by decide)

theorem rank587763865 : Nat.primeCounting 587763865 = 30718699 :=
  derive 587763865 24243 49125578 18407023 30718699 24576
    eprefix24 (by decide) W854.FixedRough.rough587763865 (by decide +kernel) (by decide)

theorem rank588505207 : Nat.primeCounting 588505207 = 30755347 :=
  derive 588505207 24259 49187318 18432115 30755347 24576
    eprefix24 (by decide) W854.FixedRough.rough588505207 (by decide +kernel) (by decide)

theorem rank589008973 : Nat.primeCounting 589008973 = 30780275 :=
  derive 589008973 24269 49229400 18449269 30780275 24576
    eprefix24 (by decide) W854.FixedRough.rough589008973 (by decide +kernel) (by decide)

theorem rank589370733 : Nat.primeCounting 589370733 = 30798242 :=
  derive 589370733 24276 49259551 18461453 30798242 24576
    eprefix24 (by decide) W854.FixedRough.rough589370733 (by decide +kernel) (by decide)

theorem rank589625029 : Nat.primeCounting 589625029 = 30810849 :=
  derive 589625029 24282 49280788 18470083 30810849 24576
    eprefix24 (by decide) W854.FixedRough.rough589625029 (by decide +kernel) (by decide)

theorem rank589801406 : Nat.primeCounting 589801406 = 30819603 :=
  derive 589801406 24285 49295471 18476012 30819603 24576
    eprefix24 (by decide) W854.FixedRough.rough589801406 (by decide +kernel) (by decide)

theorem rank589929637 : Nat.primeCounting 589929637 = 30826029 :=
  derive 589929637 24288 49306203 18480318 30826029 24576
    eprefix24 (by decide) W854.FixedRough.rough589929637 (by decide +kernel) (by decide)

theorem rank590022737 : Nat.primeCounting 590022737 = 30830676 :=
  derive 590022737 24290 49314002 18483470 30830676 24576
    eprefix24 (by decide) W854.FixedRough.rough590022737 (by decide +kernel) (by decide)

theorem rank590088059 : Nat.primeCounting 590088059 = 30833913 :=
  derive 590088059 24291 49319441 18485672 30833913 24576
    eprefix24 (by decide) W854.FixedRough.rough590088059 (by decide +kernel) (by decide)

theorem rank590138751 : Nat.primeCounting 590138751 = 30836402 :=
  derive 590138751 24292 49323643 18487385 30836402 24576
    eprefix24 (by decide) W854.FixedRough.rough590138751 (by decide +kernel) (by decide)

theorem rank590171127 : Nat.primeCounting 590171127 = 30838010 :=
  derive 590171127 24293 49326319 18488453 30838010 24576
    eprefix24 (by decide) W854.FixedRough.rough590171127 (by decide +kernel) (by decide)

theorem rank590190260 : Nat.primeCounting 590190260 = 30838962 :=
  derive 590190260 24293 49327961 18489143 30838962 24576
    eprefix24 (by decide) W854.FixedRough.rough590190260 (by decide +kernel) (by decide)

theorem rank590203085 : Nat.primeCounting 590203085 = 30839590 :=
  derive 590203085 24294 49329026 18489580 30839590 24576
    eprefix24 (by decide) W854.FixedRough.rough590203085 (by decide +kernel) (by decide)

theorem rank590213383 : Nat.primeCounting 590213383 = 30840115 :=
  derive 590213383 24294 49329869 18489898 30840115 24576
    eprefix24 (by decide) W854.FixedRough.rough590213383 (by decide +kernel) (by decide)

theorem rank590220584 : Nat.primeCounting 590220584 = 30840488 :=
  derive 590220584 24294 49330498 18490154 30840488 24576
    eprefix24 (by decide) W854.FixedRough.rough590220584 (by decide +kernel) (by decide)

theorem rank590227690 : Nat.primeCounting 590227690 = 30840829 :=
  derive 590227690 24294 49331081 18490396 30840829 24576
    eprefix24 (by decide) W854.FixedRough.rough590227690 (by decide +kernel) (by decide)

theorem rank590231642 : Nat.primeCounting 590231642 = 30841018 :=
  derive 590231642 24294 49331412 18490538 30841018 24576
    eprefix24 (by decide) W854.FixedRough.rough590231642 (by decide +kernel) (by decide)

theorem rank590233694 : Nat.primeCounting 590233694 = 30841121 :=
  derive 590233694 24294 49331569 18490592 30841121 24576
    eprefix24 (by decide) W854.FixedRough.rough590233694 (by decide +kernel) (by decide)

theorem rank590235157 : Nat.primeCounting 590235157 = 30841202 :=
  derive 590235157 24294 49331693 18490635 30841202 24576
    eprefix24 (by decide) W854.FixedRough.rough590235157 (by decide +kernel) (by decide)

theorem rank590236715 : Nat.primeCounting 590236715 = 30841279 :=
  derive 590236715 24294 49331823 18490688 30841279 24576
    eprefix24 (by decide) W854.FixedRough.rough590236715 (by decide +kernel) (by decide)

theorem rank590237437 : Nat.primeCounting 590237437 = 30841307 :=
  derive 590237437 24294 49331879 18490716 30841307 24576
    eprefix24 (by decide) W854.FixedRough.rough590237437 (by decide +kernel) (by decide)

theorem rank590237494 : Nat.primeCounting 590237494 = 30841309 :=
  derive 590237494 24294 49331883 18490718 30841309 24576
    eprefix24 (by decide) W854.FixedRough.rough590237494 (by decide +kernel) (by decide)

theorem rank590237761 : Nat.primeCounting 590237761 = 30841326 :=
  derive 590237761 24294 49331910 18490728 30841326 24576
    eprefix24 (by decide) W854.FixedRough.rough590237761 (by decide +kernel) (by decide)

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

/-! Apply a later rank to relative survivor counts. A common, unknown prefix
count cancels from both endpoints. -/
namespace W854.SparseRanks

theorem lower_from_difference {k a b r d : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (anchor : r ≤ Nat.primeCounting' b)
    (window : H2SegT.Fc k (b / 2) ≤ H2SegT.Fc k (a / 2) + d) :
    r - d ≤ Nat.primeCounting' a := by
  have count := interval_le_sieve hk hka hab
  omega

/-- One table can store counts relative to any common starting value. -/
theorem lower_from_relative {k a b r start left right : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (anchor : r ≤ Nat.primeCounting' b)
    (ha : H2SegT.Fc k (a / 2) = start + left)
    (hb : H2SegT.Fc k (b / 2) = start + right) :
    r - (right - left) ≤ Nat.primeCounting' a := by
  apply lower_from_difference hk hka hab anchor
  omega

/-- Verify increasing positions and exact differences, retaining the absolute
offset as a parameter throughout a list of concrete certified rows. -/
def verifyDeltas (delta : ℕ → ℕ → ℕ) (stop pos value : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (next, nextValue) :: tail =>
      decide (pos ≤ next ∧ next ≤ stop ∧ value + delta pos next = nextValue) &&
        verifyDeltas delta stop next nextValue tail

theorem relative_rows {F : ℕ → ℕ} {delta : ℕ → ℕ → ℕ} {stop base pos value : ℕ}
    (step : ∀ i j, i ≤ j → j ≤ stop → F j = F i + delta i j)
    (initial : F pos = base + value) (rows : List (ℕ × ℕ))
    (ok : verifyDeltas delta stop pos value rows = true) :
    ∀ r ∈ rows, F r.1 = base + r.2 := by
  induction rows generalizing pos value with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨n, v⟩
    simp only [verifyDeltas, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hn, hs, hv⟩, tail⟩ := ok
    have next : F n = base + v := by
      rw [step pos n hn hs, initial, ← hv, Nat.add_assoc]
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · subst r
      exact next
    · exact ih next tail r h

end W854.SparseRanks

end

section

/-! A segmented odd sieve can certify survivor differences without counting the
earlier prefix. The mask and bit-count correctness are the canonical H2SegT
and H1P2E results used in the underlying exact rank proof. -/
namespace W854.SparseWindows
open H2Masks H2SegT H2TargetOrd H1P2E

set_option maxRecDepth 250000 in
def smallPrimes : List ℕ := [8191,8179,8171,8167,8161,8147,8123,8117,8111,8101,8093,8089,8087,8081,8069,8059,8053,8039,8017,8011,8009,7993,7963,7951,7949,7937,7933,7927,7919,7907,7901,7883,7879,7877,7873,7867,7853,7841,7829,7823,7817,7793,7789,7759,7757,7753,7741,7727,7723,7717,7703,7699,7691,7687,7681,7673,7669,7649,7643,7639,7621,7607,7603,7591,7589,7583,7577,7573,7561,7559,7549,7547,7541,7537,7529,7523,7517,7507,7499,7489,7487,7481,7477,7459,7457,7451,7433,7417,7411,7393,7369,7351,7349,7333,7331,7321,7309,7307,7297,7283,7253,7247,7243,7237,7229,7219,7213,7211,7207,7193,7187,7177,7159,7151,7129,7127,7121,7109,7103,7079,7069,7057,7043,7039,7027,7019,7013,7001,6997,6991,6983,6977,6971,6967,6961,6959,6949,6947,6917,6911,6907,6899,6883,6871,6869,6863,6857,6841,6833,6829,6827,6823,6803,6793,6791,6781,6779,6763,6761,6737,6733,6719,6709,6703,6701,6691,6689,6679,6673,6661,6659,6653,6637,6619,6607,6599,6581,6577,6571,6569,6563,6553,6551,6547,6529,6521,6491,6481,6473,6469,6451,6449,6427,6421,6397,6389,6379,6373,6367,6361,6359,6353,6343,6337,6329,6323,6317,6311,6301,6299,6287,6277,6271,6269,6263,6257,6247,6229,6221,6217,6211,6203,6199,6197,6173,6163,6151,6143,6133,6131,6121,6113,6101,6091,6089,6079,6073,6067,6053,6047,6043,6037,6029,6011,6007,5987,5981,5953,5939,5927,5923,5903,5897,5881,5879,5869,5867,5861,5857,5851,5849,5843,5839,5827,5821,5813,5807,5801,5791,5783,5779,5749,5743,5741,5737,5717,5711,5701,5693,5689,5683,5669,5659,5657,5653,5651,5647,5641,5639,5623,5591,5581,5573,5569,5563,5557,5531,5527,5521,5519,5507,5503,5501,5483,5479,5477,5471,5449,5443,5441,5437,5431,5419,5417,5413,5407,5399,5393,5387,5381,5351,5347,5333,5323,5309,5303,5297,5281,5279,5273,5261,5237,5233,5231,5227,5209,5197,5189,5179,5171,5167,5153,5147,5119,5113,5107,5101,5099,5087,5081,5077,5059,5051,5039,5023,5021,5011,5009,5003,4999,4993,4987,4973,4969,4967,4957,4951,4943,4937,4933,4931,4919,4909,4903,4889,4877,4871,4861,4831,4817,4813,4801,4799,4793,4789,4787,4783,4759,4751,4733,4729,4723,4721,4703,4691,4679,4673,4663,4657,4651,4649,4643,4639,4637,4621,4603,4597,4591,4583,4567,4561,4549,4547,4523,4519,4517,4513,4507,4493,4483,4481,4463,4457,4451,4447,4441,4423,4421,4409,4397,4391,4373,4363,4357,4349,4339,4337,4327,4297,4289,4283,4273,4271,4261,4259,4253,4243,4241,4231,4229,4219,4217,4211,4201,4177,4159,4157,4153,4139,4133,4129,4127,4111,4099,4093,4091,4079,4073,4057,4051,4049,4027,4021,4019,4013,4007,4003,4001,3989,3967,3947,3943,3931,3929,3923,3919,3917,3911,3907,3889,3881,3877,3863,3853,3851,3847,3833,3823,3821,3803,3797,3793,3779,3769,3767,3761,3739,3733,3727,3719,3709,3701,3697,3691,3677,3673,3671,3659,3643,3637,3631,3623,3617,3613,3607,3593,3583,3581,3571,3559,3557,3547,3541,3539,3533,3529,3527,3517,3511,3499,3491,3469,3467,3463,3461,3457,3449,3433,3413,3407,3391,3389,3373,3371,3361,3359,3347,3343,3331,3329,3323,3319,3313,3307,3301,3299,3271,3259,3257,3253,3251,3229,3221,3217,3209,3203,3191,3187,3181,3169,3167,3163,3137,3121,3119,3109,3089,3083,3079,3067,3061,3049,3041,3037,3023,3019,3011,3001,2999,2971,2969,2963,2957,2953,2939,2927,2917,2909,2903,2897,2887,2879,2861,2857,2851,2843,2837,2833,2819,2803,2801,2797,2791,2789,2777,2767,2753,2749,2741,2731,2729,2719,2713,2711,2707,2699,2693,2689,2687,2683,2677,2671,2663,2659,2657,2647,2633,2621,2617,2609,2593,2591,2579,2557,2551,2549,2543,2539,2531,2521,2503,2477,2473,2467,2459,2447,2441,2437,2423,2417,2411,2399,2393,2389,2383,2381,2377,2371,2357,2351,2347,2341,2339,2333,2311,2309,2297,2293,2287,2281,2273,2269,2267,2251,2243,2239,2237,2221,2213,2207,2203,2179,2161,2153,2143,2141,2137,2131,2129,2113,2111,2099,2089,2087,2083,2081,2069,2063,2053,2039,2029,2027,2017,2011,2003,1999,1997,1993,1987,1979,1973,1951,1949,1933,1931,1913,1907,1901,1889,1879,1877,1873,1871,1867,1861,1847,1831,1823,1811,1801,1789,1787,1783,1777,1759,1753,1747,1741,1733,1723,1721,1709,1699,1697,1693,1669,1667,1663,1657,1637,1627,1621,1619,1613,1609,1607,1601,1597,1583,1579,1571,1567,1559,1553,1549,1543,1531,1523,1511,1499,1493,1489,1487,1483,1481,1471,1459,1453,1451,1447,1439,1433,1429,1427,1423,1409,1399,1381,1373,1367,1361,1327,1321,1319,1307,1303,1301,1297,1291,1289,1283,1279,1277,1259,1249,1237,1231,1229,1223,1217,1213,1201,1193,1187,1181,1171,1163,1153,1151,1129,1123,1117,1109,1103,1097,1093,1091,1087,1069,1063,1061,1051,1049,1039,1033,1031,1021,1019,1013,1009,997,991,983,977,971,967,953,947,941,937,929,919,911,907,887,883,881,877,863,859,857,853,839,829,827,823,821,811,809,797,787,773,769,761,757,751,743,739,733,727,719,709,701,691,683,677,673,661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]

set_option maxRecDepth 250000 in
theorem smallPrimes_spec : PrimeList 8191 smallPrimes := by
  rw [show smallPrimes = (primes 8191).reverse from by decide +kernel]
  have h : PrimeList 8191 (primes 8191) := primes_ok (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · simpa using h.nodup
  · intro p
    simpa using h.mem p

set_option maxRecDepth 250000 in
theorem primeCut : Nat.primeCounting 8191 = 1028 := by
  rw [H2TargetRank.primeCount_list smallPrimes_spec]
  decide

noncomputable def prefixBits (mask t : ℕ) : ℕ :=
  ecnt (mask % 2^t) t

theorem prefix_correct {A S t : ℕ} (cap : S ≤ 524286) (ht : t ≤ S) :
    Fc 8192 (A+t) = Fc 8192 A + prefixBits (segTab A S smallPrimes) t := by
  have h := Fc_exact (A := A) (S := S) (t := t) (k := 8192) (Y := 8192)
    smallPrimes_spec (by decide) (Or.inl rfl) ht
  rw [h]
  unfold prefixBits
  rw [ecnt_spec (N := S) (Nat.mod_lt _ (Nat.two_pow_pos _)) (ht.trans cap) ht]

noncomputable def checkRows (mask S initial : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun row => decide (row.1 ≤ S ∧ initial + prefixBits mask row.1 = row.2)

abbrev Valid (origin start : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  ∀ row ∈ rows, Fc 8192 (start+row.1) = Fc 8192 origin + row.2

theorem segment {origin start S initial : ℕ} (rows : List (ℕ × ℕ))
    (cap : S ≤ 524286) (initial_ok : Fc 8192 start = Fc 8192 origin + initial)
    (ok : checkRows (segTab start S smallPrimes) S initial rows = true) :
    Valid origin start rows := by
  intro row member
  have passed := List.all_eq_true.mp ok row member
  change decide (row.1 ≤ S ∧ initial + prefixBits (segTab start S smallPrimes) row.1 = row.2)
      = true at passed
  obtain ⟨fits, value⟩ := of_decide_eq_true passed
  rw [prefix_correct cap fits, initial_ok, Nat.add_assoc, value]

theorem bootstrap {x c : ℕ} (started : 8192 ≤ x+1) (small : x < 8192^2)
    (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c) :
    Nat.primeCounting x = c + 1028 - 1 := by
  have zero : Fc 8192 0 = 0 := by simp [Fc]
  rw [zero, Nat.zero_add] at h
  exact H2TargetRank.pi_from_fc (k := 8192) (a := (x+1)/2) (b := 8191)
    (by decide) small started rfl rfl h primeCut

end W854.SparseWindows

end

section

/-! Relative counts for all odd-index windows in the four certified trajectories. -/
namespace W854.SparseAllWindows
open H2SegT W854.SparseWindows

set_option maxRecDepth 250000
set_option maxHeartbeats 0

theorem readRow {origin start : ℕ} {rows : List (ℕ × ℕ)}
    (checked : Valid origin start rows) (i : ℕ) (hi : i < rows.length := by decide) :
    Fc 8192 (start + rows[i].1) = Fc 8192 origin + rows[i].2 :=
  checked _ (List.getElem_mem ..)

def r0 : List (ℕ × ℕ) := [(524286,80997)]
theorem c0 : Valid 0 0 r0 :=
  segment (S := 524286) (initial := 0) r0 (by decide) (by simp) (by decide +kernel)

def r1 : List (ℕ × ℕ) := [(62301,89964),(279880,120706),(346725,130012),(524286,154584)]
theorem c1 : Valid 0 524286 r1 :=
  segment (S := 524286) (initial := 80997) r1 (by decide) (readRow c0 0) (by decide +kernel)

def r2 : List (ℕ × ℕ) := [(142823,174094),(416676,211131),(495479,221677),(524286,225521)]
theorem c2 : Valid 0 1048572 r2 :=
  segment (S := 524286) (initial := 154584) r2 (by decide) (readRow c1 3) (by decide +kernel)

def r3 : List (ℕ × ℕ) := [(266038,260886),(351857,272259),(524286,294919)]
theorem c3 : Valid 0 1572858 r3 :=
  segment (S := 524286) (initial := 225521) r3 (by decide) (readRow c2 3) (by decide +kernel)

def r4 : List (ℕ × ℕ) := [(29187,298735),(232227,325219),(524286,363167)]
theorem c4 : Valid 0 2097144 r4 :=
  segment (S := 524286) (initial := 294919) r4 (by decide) (readRow c3 2) (by decide +kernel)

def r5 : List (ℕ × ℕ) := [(131621,380169),(408996,415723),(524286,430473)]
theorem c5 : Valid 0 2621430 r5 :=
  segment (S := 524286) (initial := 363167) r5 (by decide) (readRow c4 2) (by decide +kernel)

def r6 : List (ℕ × ℕ) := [(46935,436451),(228954,459643),(497191,493732),(524286,497149)]
theorem c6 : Valid 0 3145716 r6 :=
  segment (S := 524286) (initial := 430473) r6 (by decide) (readRow c5 2) (by decide +kernel)

def r7 : List (ℕ × ℕ) := [(431153,551433),(524286,563133)]
theorem c7 : Valid 0 3670002 r7 :=
  segment (S := 524286) (initial := 497149) r7 (by decide) (readRow c6 3) (by decide +kernel)

def r8 : List (ℕ × ℕ) := [(152253,582255),(368475,609214),(524286,628656)]
theorem c8 : Valid 0 4194288 r8 :=
  segment (S := 524286) (initial := 563133) r8 (by decide) (readRow c7 1) (by decide +kernel)

def r9 : List (ℕ × ℕ) := [(255496,660382),(306437,666684),(524286,693686)]
theorem c9 : Valid 0 4718574 r9 :=
  segment (S := 524286) (initial := 628656) r9 (by decide) (readRow c8 2) (by decide +kernel)

def r10 : List (ℕ × ℕ) := [(241911,723629),(368418,739230),(519203,757728),(524286,758372)]
theorem c10 : Valid 0 5242860 r10 :=
  segment (S := 524286) (initial := 693686) r10 (by decide) (readRow c9 2) (by decide +kernel)

def r11 : List (ℕ × ℕ) := [(173185,779704),(524286,822721)]
theorem c11 : Valid 0 5767146 r11 :=
  segment (S := 524286) (initial := 758372) r11 (by decide) (readRow c10 3) (by decide +kernel)

def r12 : List (ℕ × ℕ) := [(97499,834713),(524286,886613)]
theorem c12 : Valid 0 6291432 r12 :=
  segment (S := 524286) (initial := 822721) r12 (by decide) (readRow c11 1) (by decide +kernel)

def r13 : List (ℕ × ℕ) := [(13285,888239),(437865,939869),(441493,940306),(524286,950322)]
theorem c13 : Valid 0 6815718 r13 :=
  segment (S := 524286) (initial := 886613) r13 (by decide) (readRow c12 1) (by decide +kernel)

def r14 : List (ℕ × ℕ) := [(333743,990694),(524286,1013704)]
theorem c14 : Valid 0 7340004 r14 :=
  segment (S := 524286) (initial := 950322) r14 (by decide) (readRow c13 3) (by decide +kernel)

def r15 : List (ℕ × ℕ) := [(212561,1039327),(263271,1045435),(524286,1076840)]
theorem c15 : Valid 0 7864290 r15 :=
  segment (S := 524286) (initial := 1013704) r15 (by decide) (readRow c14 1) (by decide +kernel)

def r16 : List (ℕ × ℕ) := [(21140,1079422),(77339,1086127),(413206,1126575),(451739,1131164),(524286,1139847)]
theorem c16 : Valid 0 8388576 r16 :=
  segment (S := 524286) (initial := 1076840) r16 (by decide) (readRow c15 2) (by decide +kernel)

def r17 : List (ℕ × ℕ) := [(287749,1174263),(524286,1202535)]
theorem c17 : Valid 0 8912862 r17 :=
  segment (S := 524286) (initial := 1139847) r17 (by decide) (readRow c16 4) (by decide +kernel)

def r18 : List (ℕ × ℕ) := [(108255,1215424),(437543,1254613),(524286,1264981)]
theorem c18 : Valid 0 9437148 r18 :=
  segment (S := 524286) (initial := 1202535) r18 (by decide) (readRow c17 1) (by decide +kernel)

def r19 : List (ℕ × ℕ) := [(226769,1291936),(427349,1315780),(524286,1327200)]
theorem c19 : Valid 0 9961434 r19 :=
  segment (S := 524286) (initial := 1264981) r19 (by decide) (readRow c18 2) (by decide +kernel)

def r20 : List (ℕ × ℕ) := [(1067,1327331),(284227,1360912),(397686,1374386),(524286,1389407)]
theorem c20 : Valid 0 10485720 r20 :=
  segment (S := 524286) (initial := 1327200) r20 (by decide) (readRow c19 2) (by decide +kernel)

def r21 : List (ℕ × ℕ) := [(28589,1392820),(283853,1422861),(524181,1451270),(524286,1451283)]
theorem c21 : Valid 0 11010006 r21 :=
  segment (S := 524286) (initial := 1389407) r21 (by decide) (readRow c20 3) (by decide +kernel)

def r22 : List (ℕ × ℕ) := [(227167,1478030),(441247,1503221),(462733,1505741),(524286,1512991)]
theorem c22 : Valid 0 11534292 r22 :=
  segment (S := 524286) (initial := 1451283) r22 (by decide) (readRow c21 3) (by decide +kernel)

def r23 : List (ℕ × ℕ) := [(118489,1526986),(308609,1549380),(332018,1552140),(487761,1570354),(524286,1574629)]
theorem c23 : Valid 0 12058578 r23 :=
  segment (S := 524286) (initial := 1512991) r23 (by decide) (readRow c22 3) (by decide +kernel)

def r24 : List (ℕ × ℕ) := [(131267,1589913),(287739,1608282),(434691,1625541),(524286,1636021)]
theorem c24 : Valid 0 12582864 r24 :=
  segment (S := 524286) (initial := 1574629) r24 (by decide) (readRow c23 4) (by decide +kernel)

def r25 : List (ℕ × ℕ) := [(48477,1641672),(177525,1656863),(299053,1671019),(412301,1684294),(504544,1695097),(518501,1696720),(524286,1697387)]
theorem c25 : Valid 0 13107150 r25 :=
  segment (S := 524286) (initial := 1636021) r25 (by decide) (readRow c24 3) (by decide +kernel)

def r26 : List (ℕ × ℕ) := [(93623,1708320),(186423,1719181),(212529,1722187),(273311,1729309),(354335,1738772),(430039,1747569),(500415,1755788),(524286,1758617)]
theorem c26 : Valid 0 13631436 r26 :=
  segment (S := 524286) (initial := 1697387) r26 (by decide) (readRow c25 6) (by decide +kernel)

def r27 : List (ℕ × ℕ) := [(41881,1763466),(103305,1770647),(160753,1777346),(214345,1783574),(264169,1789313),(310081,1794693),(353121,1799677),(392993,1804296),(429945,1808562),(464073,1812495),(495537,1816213),(524286,1819612)]
theorem c27 : Valid 0 14155722 r27 :=
  segment (S := 524286) (initial := 1758617) r27 (by decide) (readRow c26 7) (by decide +kernel)

def r28 : List (ℕ × ℕ) := [(995,1819730),(29131,1822959),(54963,1825912),(78587,1828666),(100619,1831230),(121131,1833629),(140323,1835850),(158091,1837932),(174747,1839880),(190331,1841732),(205147,1843381),(218339,1844902),(230507,1846303),(241715,1847609),(252163,1848868),(262235,1850056),(271739,1851174),(280683,1852207),(288947,1853181),(296739,1854124),(304283,1854985),(311171,1855783),(317555,1856546),(323659,1857266),(329419,1857955),(334931,1858593),(340035,1859184),(344763,1859737),(349187,1860244),(353243,1860723),(357075,1861167),(360627,1861595),(364051,1862018),(367435,1862406),(370539,1862756),(373339,1863069),(375843,1863357),(378147,1863610),(380171,1863864),(382203,1864085),(383971,1864301),(385699,1864513),(387395,1864716),(389019,1864905),(390531,1865072),(391867,1865247),(393267,1865417),(394627,1865582),(395947,1865726),(397099,1865855),(398131,1865971),(399059,1866090),(400011,1866193),(400835,1866279),(401523,1866355),(402131,1866422),(402667,1866478),(403115,1866526),(403499,1866573),(403875,1866618),(404235,1866657),(404547,1866684),(404763,1866716),(405019,1866749),(405283,1866780),(405531,1866807),(405747,1866834),(405963,1866859),(406163,1866887),(406387,1866917),(406627,1866934),(406763,1866949),(406883,1866967),(407027,1866987),(407187,1867006),(407339,1867025),(407491,1867039),(407603,1867052),(407707,1867064),(407803,1867072),(407867,1867080),(407931,1867088),(407995,1867097),(408067,1867108),(408155,1867115),(408211,1867125),(408291,1867137),(408387,1867149),(408483,1867156),(408539,1867163),(408595,1867168),(408635,1867174),(408683,1867178),(408715,1867182),(408747,1867190),(408811,1867200),(408891,1867209),(408963,1867217),(409027,1867225),(409091,1867228),(409115,1867230),(409131,1867232),(409147,1867234),(409163,1867236),(409179,1867238),(409195,1867240),(409211,1867243),(409235,1867248),(409275,1867253),(409315,1867258),(409355,1867264),(409403,1867271),(409459,1867277),(409507,1867281),(409539,1867283),(409555,1867285),(409571,1867288),(409595,1867291),(409619,1867292),(409627,1867293),(409635,1867294),(524286,1880684)]
theorem c28 : Valid 0 14680008 r28 :=
  segment (S := 524286) (initial := 1819612) r28 (by decide) (readRow c27 11) (by decide +kernel)

def r29 : List (ℕ × ℕ) := [(16926,1882563),(524286,1941351)]
theorem c29 : Valid 0 15204294 r29 :=
  segment (S := 524286) (initial := 1880684) r29 (by decide) (readRow c28 121) (by decide +kernel)

def r30 : List (ℕ × ℕ) := [(524286,2002057)]
theorem c30 : Valid 0 15728580 r30 :=
  segment (S := 524286) (initial := 1941351) r30 (by decide) (readRow c29 1) (by decide +kernel)

def r31 : List (ℕ × ℕ) := [(524286,2062656)]
theorem c31 : Valid 0 16252866 r31 :=
  segment (S := 524286) (initial := 2002057) r31 (by decide) (readRow c30 0) (by decide +kernel)

def r32 : List (ℕ × ℕ) := [(104265,2074698),(197022,2085404),(524286,2122934)]
theorem c32 : Valid 0 16777152 r32 :=
  segment (S := 524286) (initial := 2062656) r32 (by decide) (readRow c31 0) (by decide +kernel)

def r33 : List (ℕ × ℕ) := [(524286,2183217)]
theorem c33 : Valid 0 17301438 r33 :=
  segment (S := 524286) (initial := 2122934) r33 (by decide) (readRow c32 2) (by decide +kernel)

def r34 : List (ℕ × ℕ) := [(524286,2243446)]
theorem c34 : Valid 0 17825724 r34 :=
  segment (S := 524286) (initial := 2183217) r34 (by decide) (readRow c33 0) (by decide +kernel)

def r35 : List (ℕ × ℕ) := [(524286,2303619)]
theorem c35 : Valid 0 18350010 r35 :=
  segment (S := 524286) (initial := 2243446) r35 (by decide) (readRow c34 0) (by decide +kernel)

def r36 : List (ℕ × ℕ) := [(524286,2363754)]
theorem c36 : Valid 0 18874296 r36 :=
  segment (S := 524286) (initial := 2303619) r36 (by decide) (readRow c35 0) (by decide +kernel)

def r37 : List (ℕ × ℕ) := [(524286,2423867)]
theorem c37 : Valid 0 19398582 r37 :=
  segment (S := 524286) (initial := 2363754) r37 (by decide) (readRow c36 0) (by decide +kernel)

def r38 : List (ℕ × ℕ) := [(320259,2460435),(524286,2483734)]
theorem c38 : Valid 0 19922868 r38 :=
  segment (S := 524286) (initial := 2423867) r38 (by decide) (readRow c37 0) (by decide +kernel)

def r39 : List (ℕ × ℕ) := [(524286,2543366)]
theorem c39 : Valid 0 20447154 r39 :=
  segment (S := 524286) (initial := 2483734) r39 (by decide) (readRow c38 1) (by decide +kernel)

def r40 : List (ℕ × ℕ) := [(435213,2592982),(524286,2603015)]
theorem c40 : Valid 0 20971440 r40 :=
  segment (S := 524286) (initial := 2543366) r40 (by decide) (readRow c39 0) (by decide +kernel)

def r41 : List (ℕ × ℕ) := [(349992,2642797),(524286,2662619)]
theorem c41 : Valid 0 21495726 r41 :=
  segment (S := 524286) (initial := 2603015) r41 (by decide) (readRow c40 1) (by decide +kernel)

def r42 : List (ℕ × ℕ) := [(524286,2722229)]
theorem c42 : Valid 0 22020012 r42 :=
  segment (S := 524286) (initial := 2662619) r42 (by decide) (readRow c41 1) (by decide +kernel)

def r43 : List (ℕ × ℕ) := [(308944,2757382),(524286,2781767)]
theorem c43 : Valid 0 22544298 r43 :=
  segment (S := 524286) (initial := 2722229) r43 (by decide) (readRow c42 0) (by decide +kernel)

def r44 : List (ℕ × ℕ) := [(524286,2841156)]
theorem c44 : Valid 0 23068584 r44 :=
  segment (S := 524286) (initial := 2781767) r44 (by decide) (readRow c43 1) (by decide +kernel)

def r45 : List (ℕ × ℕ) := [(25536,2844033),(524286,2900274)]
theorem c45 : Valid 0 23592870 r45 :=
  segment (S := 524286) (initial := 2841156) r45 (by decide) (readRow c44 0) (by decide +kernel)

def r46 : List (ℕ × ℕ) := [(133486,2915389),(524286,2959501)]
theorem c46 : Valid 0 24117156 r46 :=
  segment (S := 524286) (initial := 2900274) r46 (by decide) (readRow c45 1) (by decide +kernel)

def r47 : List (ℕ × ℕ) := [(524286,3018781)]
theorem c47 : Valid 0 24641442 r47 :=
  segment (S := 524286) (initial := 2959501) r47 (by decide) (readRow c46 1) (by decide +kernel)

def r48 : List (ℕ × ℕ) := [(524286,3077863)]
theorem c48 : Valid 0 25165728 r48 :=
  segment (S := 524286) (initial := 3018781) r48 (by decide) (readRow c47 0) (by decide +kernel)

def r49 : List (ℕ × ℕ) := [(524286,3136874)]
theorem c49 : Valid 0 25690014 r49 :=
  segment (S := 524286) (initial := 3077863) r49 (by decide) (readRow c48 0) (by decide +kernel)

def r50 : List (ℕ × ℕ) := [(524286,3195838)]
theorem c50 : Valid 0 26214300 r50 :=
  segment (S := 524286) (initial := 3136874) r50 (by decide) (readRow c49 0) (by decide +kernel)

def r51 : List (ℕ × ℕ) := [(143648,3211934),(332202,3233120),(504073,3252302),(524286,3254568)]
theorem c51 : Valid 0 26738586 r51 :=
  segment (S := 524286) (initial := 3195838) r51 (by decide) (readRow c50 0) (by decide +kernel)

def r52 : List (ℕ × ℕ) := [(524286,3313371)]
theorem c52 : Valid 0 27262872 r52 :=
  segment (S := 524286) (initial := 3254568) r52 (by decide) (readRow c51 3) (by decide +kernel)

def r53 : List (ℕ × ℕ) := [(327176,3350217),(524286,3372205)]
theorem c53 : Valid 0 27787158 r53 :=
  segment (S := 524286) (initial := 3313371) r53 (by decide) (readRow c52 0) (by decide +kernel)

def r54 : List (ℕ × ℕ) := [(524286,3431040)]
theorem c54 : Valid 0 28311444 r54 :=
  segment (S := 524286) (initial := 3372205) r54 (by decide) (readRow c53 1) (by decide +kernel)

def r55 : List (ℕ × ℕ) := [(454010,3481760),(524286,3489613)]
theorem c55 : Valid 0 28835730 r55 :=
  segment (S := 524286) (initial := 3431040) r55 (by decide) (readRow c54 0) (by decide +kernel)

def r56 : List (ℕ × ℕ) := [(524286,3548145)]
theorem c56 : Valid 0 29360016 r56 :=
  segment (S := 524286) (initial := 3489613) r56 (by decide) (readRow c55 1) (by decide +kernel)

def r57 : List (ℕ × ℕ) := [(523553,3606670),(524286,3606748)]
theorem c57 : Valid 0 29884302 r57 :=
  segment (S := 524286) (initial := 3548145) r57 (by decide) (readRow c56 0) (by decide +kernel)

def r58 : List (ℕ × ℕ) := [(163983,3625061),(524286,3665099)]
theorem c58 : Valid 0 30408588 r58 :=
  segment (S := 524286) (initial := 3606748) r58 (by decide) (readRow c57 1) (by decide +kernel)

def r59 : List (ℕ × ℕ) := [(524286,3723541)]
theorem c59 : Valid 0 30932874 r59 :=
  segment (S := 524286) (initial := 3665099) r59 (by decide) (readRow c58 1) (by decide +kernel)

def r60 : List (ℕ × ℕ) := [(12430,3724906),(524286,3782001)]
theorem c60 : Valid 0 31457160 r60 :=
  segment (S := 524286) (initial := 3723541) r60 (by decide) (readRow c59 0) (by decide +kernel)

def r61 : List (ℕ × ℕ) := [(493150,3836705),(524286,3840156)]
theorem c61 : Valid 0 31981446 r61 :=
  segment (S := 524286) (initial := 3782001) r61 (by decide) (readRow c60 1) (by decide +kernel)

def r62 : List (ℕ × ℕ) := [(524286,3898468)]
theorem c62 : Valid 0 32505732 r62 :=
  segment (S := 524286) (initial := 3840156) r62 (by decide) (readRow c61 1) (by decide +kernel)

def r63 : List (ℕ × ℕ) := [(2938,3898814),(394870,3942385)]
theorem c63 : Valid 0 33030018 r63 :=
  segment (S := 394870) (initial := 3898468) r63 (by decide) (readRow c62 0) (by decide +kernel)

def r64 : List (ℕ × ℕ) := [(223128,24746),(524286,58110)]
theorem c64 : Valid 34100040 34100040 r64 :=
  segment (S := 524286) (initial := 0) r64 (by decide) (by simp) (by decide +kernel)

def r65 : List (ℕ × ℕ) := [(297106,91312),(524286,116515)]
theorem c65 : Valid 34100040 34624326 r65 :=
  segment (S := 524286) (initial := 58110) r65 (by decide) (readRow c64 1) (by decide +kernel)

def r66 : List (ℕ × ℕ) := [(338631,154157),(524286,174782)]
theorem c66 : Valid 34100040 35148612 r66 :=
  segment (S := 524286) (initial := 116515) r66 (by decide) (readRow c65 1) (by decide +kernel)

def r67 : List (ℕ × ℕ) := [(348527,213635),(524286,233369)]
theorem c67 : Valid 34100040 35672898 r67 :=
  segment (S := 524286) (initial := 174782) r67 (by decide) (readRow c66 1) (by decide +kernel)

def r68 : List (ℕ × ℕ) := [(329804,270178),(524286,291753)]
theorem c68 : Valid 34100040 36197184 r68 :=
  segment (S := 524286) (initial := 233369) r68 (by decide) (readRow c67 1) (by decide +kernel)

def r69 : List (ℕ × ℕ) := [(286134,323711),(524286,350176)]
theorem c69 : Valid 34100040 36721470 r69 :=
  segment (S := 524286) (initial := 291753) r69 (by decide) (readRow c68 1) (by decide +kernel)

def r70 : List (ℕ × ℕ) := [(120942,363689),(216878,374433),(524286,408811)]
theorem c70 : Valid 34100040 37245756 r70 :=
  segment (S := 524286) (initial := 350176) r70 (by decide) (readRow c69 1) (by decide +kernel)

def r71 : List (ℕ × ℕ) := [(123729,422653),(524286,467382)]
theorem c71 : Valid 34100040 37770042 r71 :=
  segment (S := 524286) (initial := 408811) r71 (by decide) (readRow c70 2) (by decide +kernel)

def r72 : List (ℕ × ℕ) := [(9313,468412),(398265,511895),(524286,525966)]
theorem c72 : Valid 34100040 38294328 r72 :=
  segment (S := 524286) (initial := 467382) r72 (by decide) (readRow c71 1) (by decide +kernel)

def r73 : List (ℕ × ℕ) := [(243584,553282),(356206,565791),(524286,584594)]
theorem c73 : Valid 34100040 38818614 r73 :=
  segment (S := 524286) (initial := 525966) r73 (by decide) (readRow c72 2) (by decide +kernel)

def r74 : List (ℕ × ℕ) := [(71088,592591),(405214,629973),(524286,643336)]
theorem c74 : Valid 34100040 39342900 r74 :=
  segment (S := 524286) (initial := 584594) r74 (by decide) (readRow c73 2) (by decide +kernel)

def r75 : List (ℕ × ℕ) := [(198675,665540),(500995,699437),(524286,702104)]
theorem c75 : Valid 34100040 39867186 r75 :=
  segment (S := 524286) (initial := 643336) r75 (by decide) (readRow c74 2) (by decide +kernel)

def r76 : List (ℕ × ℕ) := [(248427,730173),(264833,731961),(524286,761078)]
theorem c76 : Valid 34100040 40391472 r76 :=
  segment (S := 524286) (initial := 702104) r76 (by decide) (readRow c75 2) (by decide +kernel)

def r77 : List (ℕ × ℕ) := [(17001,762996),(280799,792581),(524286,820029)]
theorem c77 : Valid 34100040 40915758 r77 :=
  segment (S := 524286) (initial := 761078) r77 (by decide) (readRow c76 2) (by decide +kernel)

def r78 : List (ℕ × ℕ) := [(7985,820899),(248688,847799),(477338,873525),(524286,878835)]
theorem c78 : Valid 34100040 41440044 r78 :=
  segment (S := 524286) (initial := 820029) r78 (by decide) (readRow c77 2) (by decide +kernel)

def r79 : List (ℕ × ℕ) := [(171723,898058),(380254,921477),(524286,937652)]
theorem c79 : Valid 34100040 41964330 r79 :=
  segment (S := 524286) (initial := 878835) r79 (by decide) (readRow c78 3) (by decide +kernel)

def r80 : List (ℕ × ℕ) := [(55029,943824),(244979,965240),(427015,985688),(524286,996640)]
theorem c80 : Valid 34100040 42488616 r80 :=
  segment (S := 524286) (initial := 937652) r80 (by decide) (readRow c79 2) (by decide +kernel)

def r81 : List (ℕ × ℕ) := [(76537,1005250),(242814,1023971),(401942,1041887),(524286,1055681)]
theorem c81 : Valid 34100040 43012902 r81 :=
  segment (S := 524286) (initial := 996640) r81 (by decide) (readRow c80 3) (by decide +kernel)

def r82 : List (ℕ × ℕ) := [(29942,1058974),(175182,1075273),(313723,1090895),(401067,1100713),(446510,1105835),(524286,1114684)]
theorem c82 : Valid 34100040 43537188 r82 :=
  segment (S := 524286) (initial := 1055681) r82 (by decide) (readRow c81 3) (by decide +kernel)

def r83 : List (ℕ × ℕ) := [(49214,1120234),(171606,1134074),(289246,1147196),(400783,1159829),(508163,1171923),(524286,1173790)]
theorem c83 : Valid 34100040 44061474 r83 :=
  segment (S := 524286) (initial := 1114684) r83 (by decide) (readRow c82 5) (by decide +kernel)

def r84 : List (ℕ × ℕ) := [(86676,1183577),(185735,1194668),(280009,1205175),(369318,1215226),(454752,1224865),(524286,1232732)]
theorem c84 : Valid 34100040 44585760 r84 :=
  segment (S := 524286) (initial := 1173790) r84 (by decide) (readRow c83 5) (by decide +kernel)

def r85 : List (ℕ × ℕ) := [(12397,1234143),(91260,1243066),(167106,1251617),(239789,1259769),(287274,1265139),(309081,1267618),(375798,1275178),(440058,1282375),(501232,1289305),(524286,1291927)]
theorem c85 : Valid 34100040 45110046 r85 :=
  segment (S := 524286) (initial := 1232732) r85 (by decide) (readRow c84 5) (by decide +kernel)

def r86 : List (ℕ × ℕ) := [(35851,1295996),(92725,1302374),(146938,1308497),(198983,1314349),(248725,1320023),(296954,1325378),(342472,1330536),(386315,1335486),(428390,1340237),(468773,1344784),(507423,1349101),(524286,1350989)]
theorem c86 : Valid 34100040 45634332 r86 :=
  segment (S := 524286) (initial := 1291927) r86 (by decide) (readRow c85 9) (by decide +kernel)

def r87 : List (ℕ × ℕ) := [(19831,1353204),(54707,1357135),(88120,1360934),(120412,1364582),(151420,1368079),(181144,1371445),(209755,1374719),(237584,1377865),(264325,1380918),(290276,1383838),(315096,1386625),(338785,1389235),(360970,1391688),(381821,1394026),(401694,1396309),(421099,1398475),(439510,1400587),(457462,1402589),(474479,1404501),(490731,1406312),(506125,1408079),(521144,1409790),(524286,1410157)]
theorem c87 : Valid 34100040 46158618 r87 :=
  segment (S := 524286) (initial := 1350989) r87 (by decide) (readRow c86 11) (by decide +kernel)

def r88 : List (ℕ × ℕ) := [(11402,1411448),(25495,1413023),(38882,1414503),(51462,1415962),(63864,1417357),(75721,1418712),(87239,1419995),(98144,1421230),(108642,1422392),(118519,1423495),(127894,1424576),(137083,1425593),(145727,1426573),(154057,1427516),(162073,1428416),(169723,1429241),(176735,1430033),(183467,1430797),(189961,1431545),(196319,1432269),(202473,1432961),(208355,1433605),(213829,1434200),(218887,1434773),(223757,1435343),(228602,1435891),(233260,1436421),(237765,1436926),(242058,1437410),(246172,1437869),(250073,1438311),(253830,1438748),(257545,1439169),(261123,1439573),(264557,1439970),(267932,1440359),(271238,1440739),(274468,1441124),(277741,1441484),(280801,1441832),(283759,1442165),(286589,1442483),(289292,1442782),(291834,1443048),(294095,1443291),(296160,1443542),(298294,1443787),(300376,1444022),(302374,1444249),(304303,1444451),(306020,1444640),(307627,1444822),(309174,1444991),(310610,1445158),(312030,1445311),(313330,1445464),(314631,1445600),(315787,1445729),(316883,1445858),(317980,1445989),(319093,1446119),(320198,1446242),(321244,1446350),(322162,1446457),(323071,1446557),(323921,1446640),(324627,1446731),(325400,1446810),(326072,1446897),(326811,1446976),(327483,1447057),(328171,1447133),(328817,1447212),(329489,1447307),(330296,1447408),(331155,1447504),(331971,1447605),(332829,1447701),(333645,1447798),(334470,1447893),(335277,1447988),(336085,1448078),(336850,1448160),(337547,1448233),(338167,1448305),(338779,1448374),(339366,1448439),(339918,1448501),(340445,1448562),(340964,1448622),(341474,1448679),(341958,1448724),(342341,1448765),(342689,1448800),(342987,1448842),(343344,1448879),(343658,1448916),(343973,1448959),(344338,1448998),(344670,1449031),(344950,1449072),(345299,1449109),(345613,1449150),(345962,1449180),(346217,1449219),(346548,1449261),(346905,1449316),(347373,1449366),(347798,1449423),(348282,1449479),(348758,1449531),(349200,1449583),(349642,1449628),(350025,1449672),(350399,1449712),(350739,1449751),(351070,1449791),(351410,1449833),(351767,1449873),(352107,1449916),(352473,1449960),(352847,1449997),(353161,1450029),(353433,1450058),(353680,1450087),(353926,1450121),(354215,1450154),(354496,1450191),(354810,1450221),(355065,1450243),(355252,1450267),(355456,1450291),(355660,1450318),(355890,1450345),(356119,1450372),(356349,1450399),(356578,1450425),(356799,1450450),(357012,1450475),(357224,1450498),(357420,1450524),(357641,1450550),(357862,1450579),(358108,1450602),(358304,1450626),(358508,1450645),(358669,1450665),(358839,1450677),(358941,1450688),(359035,1450698),(359120,1450707),(359196,1450714),(359256,1450722),(359324,1450731),(359400,1450735),(359434,1450738),(359460,1450741),(359485,1450743),(359502,1450745),(359519,1450746),(359528,1450748),(359545,1450751),(359570,1450755),(359604,1450757)]
theorem c88 : Valid 34100040 46682904 r88 :=
  segment (S := 359604) (initial := 1410157) r88 (by decide) (readRow c87 22) (by decide +kernel)

def r89 : List (ℕ × ℕ) := [(9,2),(26,5),(51,9),(85,12),(111,13),(119,14),(128,16),(145,19),(170,20),(179,21),(187,22),(341,38)]
theorem c89 : Valid 47042525 47042525 r89 :=
  segment (S := 341) (initial := 0) r89 (by decide) (by simp) (by decide +kernel)

def r90 : List (ℕ × ℕ) := [(524286,59356)]
theorem c90 : Valid 47273115 47273115 r90 :=
  segment (S := 524286) (initial := 0) r90 (by decide) (by simp) (by decide +kernel)

def r91 : List (ℕ × ℕ) := [(524286,118522)]
theorem c91 : Valid 47273115 47797401 r91 :=
  segment (S := 524286) (initial := 59356) r91 (by decide) (readRow c90 0) (by decide +kernel)

def r92 : List (ℕ × ℕ) := [(524286,177861)]
theorem c92 : Valid 47273115 48321687 r92 :=
  segment (S := 524286) (initial := 118522) r92 (by decide) (readRow c91 0) (by decide +kernel)

def r93 : List (ℕ × ℕ) := [(524286,237147)]
theorem c93 : Valid 47273115 48845973 r93 :=
  segment (S := 524286) (initial := 177861) r93 (by decide) (readRow c92 0) (by decide +kernel)

def r94 : List (ℕ × ℕ) := [(524286,296340)]
theorem c94 : Valid 47273115 49370259 r94 :=
  segment (S := 524286) (initial := 237147) r94 (by decide) (readRow c93 0) (by decide +kernel)

def r95 : List (ℕ × ℕ) := [(524286,355612)]
theorem c95 : Valid 47273115 49894545 r95 :=
  segment (S := 524286) (initial := 296340) r95 (by decide) (readRow c94 0) (by decide +kernel)

def r96 : List (ℕ × ℕ) := [(63990,362906),(524286,415040)]
theorem c96 : Valid 47273115 50418831 r96 :=
  segment (S := 524286) (initial := 355612) r96 (by decide) (readRow c95 0) (by decide +kernel)

def r97 : List (ℕ × ℕ) := [(466713,468115)]
theorem c97 : Valid 47273115 50943117 r97 :=
  segment (S := 466713) (initial := 415040) r97 (by decide) (readRow c96 1) (by decide +kernel)

def r98 : List (ℕ × ℕ) := [(524286,59549)]
theorem c98 : Valid 52041126 52041126 r98 :=
  segment (S := 524286) (initial := 0) r98 (by decide) (by simp) (by decide +kernel)

def r99 : List (ℕ × ℕ) := [(524286,119022)]
theorem c99 : Valid 52041126 52565412 r99 :=
  segment (S := 524286) (initial := 59549) r99 (by decide) (readRow c98 0) (by decide +kernel)

def r100 : List (ℕ × ℕ) := [(524286,178626)]
theorem c100 : Valid 52041126 53089698 r100 :=
  segment (S := 524286) (initial := 119022) r100 (by decide) (readRow c99 0) (by decide +kernel)

def r101 : List (ℕ × ℕ) := [(134991,194011),(524286,238279)]
theorem c101 : Valid 52041126 53613984 r101 :=
  segment (S := 524286) (initial := 178626) r101 (by decide) (readRow c100 0) (by decide +kernel)

def r102 : List (ℕ × ℕ) := [(524286,298019)]
theorem c102 : Valid 52041126 54138270 r102 :=
  segment (S := 524286) (initial := 238279) r102 (by decide) (readRow c101 1) (by decide +kernel)

def r103 : List (ℕ × ℕ) := [(33300,301791)]
theorem c103 : Valid 52041126 54662556 r103 :=
  segment (S := 33300) (initial := 298019) r103 (by decide) (readRow c102 0) (by decide +kernel)

def r104 : List (ℕ × ℕ) := [(524286,59622)]
theorem c104 : Valid 56928198 56928198 r104 :=
  segment (S := 524286) (initial := 0) r104 (by decide) (by simp) (by decide +kernel)

def r105 : List (ℕ × ℕ) := [(445734,110418)]
theorem c105 : Valid 56928198 57452484 r105 :=
  segment (S := 445734) (initial := 59622) r105 (by decide) (readRow c104 0) (by decide +kernel)

def r106 : List (ℕ × ℕ) := [(441066,50330)]
theorem c106 : Valid 58827451 58827451 r106 :=
  segment (S := 441066) (initial := 0) r106 (by decide) (by simp) (by decide +kernel)

def r107 : List (ℕ × ℕ) := [(524286,59788)]
theorem c107 : Valid 60011346 60011346 r107 :=
  segment (S := 524286) (initial := 0) r107 (by decide) (by simp) (by decide +kernel)

def r108 : List (ℕ × ℕ) := [(469476,113420)]
theorem c108 : Valid 60011346 60535632 r108 :=
  segment (S := 469476) (initial := 59788) r108 (by decide) (readRow c107 0) (by decide +kernel)

def r109 : List (ℕ × ℕ) := [(524286,60088)]
theorem c109 : Valid 62990796 62990796 r109 :=
  segment (S := 524286) (initial := 0) r109 (by decide) (by simp) (by decide +kernel)

def r110 : List (ℕ × ℕ) := [(496494,116943)]
theorem c110 : Valid 62990796 63515082 r110 :=
  segment (S := 496494) (initial := 60088) r110 (by decide) (readRow c109 0) (by decide +kernel)

def r111 : List (ℕ × ℕ) := [(34623,3913),(512758,58664)]
theorem c111 : Valid 65863308 65863308 r111 :=
  segment (S := 512758) (initial := 0) r111 (by decide) (by simp) (by decide +kernel)

def r112 : List (ℕ × ℕ) := [(524286,60169)]
theorem c112 : Valid 68665332 68665332 r112 :=
  segment (S := 524286) (initial := 0) r112 (by decide) (by simp) (by decide +kernel)

def r113 : List (ℕ × ℕ) := [(522306,120193)]
theorem c113 : Valid 68665332 69189618 r113 :=
  segment (S := 522306) (initial := 60169) r113 (by decide) (readRow c112 0) (by decide +kernel)

def r114 : List (ℕ × ℕ) := [(524286,60447)]
theorem c114 : Valid 71316291 71316291 r114 :=
  segment (S := 524286) (initial := 0) r114 (by decide) (by simp) (by decide +kernel)

def r115 : List (ℕ × ℕ) := [(524286,120920)]
theorem c115 : Valid 71316291 71840577 r115 :=
  segment (S := 524286) (initial := 60447) r115 (by decide) (readRow c114 0) (by decide +kernel)

def r116 : List (ℕ × ℕ) := [(33165,124688)]
theorem c116 : Valid 71316291 72364863 r116 :=
  segment (S := 33165) (initial := 120920) r116 (by decide) (readRow c115 0) (by decide +kernel)

def r117 : List (ℕ × ℕ) := [(524286,60412)]
theorem c117 : Valid 73096926 73096926 r117 :=
  segment (S := 524286) (initial := 0) r117 (by decide) (by simp) (by decide +kernel)

def r118 : List (ℕ × ℕ) := [(232071,87106),(524286,120775)]
theorem c118 : Valid 73096926 73621212 r118 :=
  segment (S := 524286) (initial := 60412) r118 (by decide) (readRow c117 0) (by decide +kernel)

def r119 : List (ℕ × ℕ) := [(524286,181219)]
theorem c119 : Valid 73096926 74145498 r119 :=
  segment (S := 524286) (initial := 120775) r119 (by decide) (readRow c118 1) (by decide +kernel)

def r120 : List (ℕ × ℕ) := [(305691,216445)]
theorem c120 : Valid 73096926 74669784 r120 :=
  segment (S := 305691) (initial := 181219) r120 (by decide) (readRow c119 0) (by decide +kernel)

def r121 : List (ℕ × ℕ) := [(524286,60539)]
theorem c121 : Valid 76277793 76277793 r121 :=
  segment (S := 524286) (initial := 0) r121 (by decide) (by simp) (by decide +kernel)

def r122 : List (ℕ × ℕ) := [(524286,121098)]
theorem c122 : Valid 76277793 76802079 r122 :=
  segment (S := 524286) (initial := 60539) r122 (by decide) (readRow c121 0) (by decide +kernel)

def r123 : List (ℕ × ℕ) := [(115479,134400)]
theorem c123 : Valid 76277793 77326365 r123 :=
  segment (S := 115479) (initial := 121098) r123 (by decide) (readRow c122 0) (by decide +kernel)

def r124 : List (ℕ × ℕ) := [(524286,60543)]
theorem c124 : Valid 78586194 78586194 r124 :=
  segment (S := 524286) (initial := 0) r124 (by decide) (by simp) (by decide +kernel)

def r125 : List (ℕ × ℕ) := [(524286,120966)]
theorem c125 : Valid 78586194 79110480 r125 :=
  segment (S := 524286) (initial := 60543) r125 (by decide) (readRow c124 0) (by decide +kernel)

def r126 : List (ℕ × ℕ) := [(161028,139525)]
theorem c126 : Valid 78586194 79634766 r126 :=
  segment (S := 161028) (initial := 120966) r126 (by decide) (readRow c125 0) (by decide +kernel)

def r127 : List (ℕ × ℕ) := [(517003,59738),(524286,60571)]
theorem c127 : Valid 80267621 80267621 r127 :=
  segment (S := 524286) (initial := 0) r127 (by decide) (by simp) (by decide +kernel)

def r128 : List (ℕ × ℕ) := [(524286,121100)]
theorem c128 : Valid 80267621 80791907 r128 :=
  segment (S := 524286) (initial := 60571) r128 (by decide) (readRow c127 1) (by decide +kernel)

def r129 : List (ℕ × ℕ) := [(524286,181869)]
theorem c129 : Valid 80267621 81316193 r129 :=
  segment (S := 524286) (initial := 121100) r129 (by decide) (readRow c128 0) (by decide +kernel)

def r130 : List (ℕ × ℕ) := [(524286,242487)]
theorem c130 : Valid 80267621 81840479 r130 :=
  segment (S := 524286) (initial := 181869) r130 (by decide) (readRow c129 0) (by decide +kernel)

def r131 : List (ℕ × ℕ) := [(313810,278656),(524286,302955)]
theorem c131 : Valid 80267621 82364765 r131 :=
  segment (S := 524286) (initial := 242487) r131 (by decide) (readRow c130 0) (by decide +kernel)

def r132 : List (ℕ × ℕ) := [(524286,363706)]
theorem c132 : Valid 80267621 82889051 r132 :=
  segment (S := 524286) (initial := 302955) r132 (by decide) (readRow c131 1) (by decide +kernel)

def r133 : List (ℕ × ℕ) := [(524286,424428)]
theorem c133 : Valid 80267621 83413337 r133 :=
  segment (S := 524286) (initial := 363706) r133 (by decide) (readRow c132 0) (by decide +kernel)

def r134 : List (ℕ × ℕ) := [(241306,452359)]
theorem c134 : Valid 80267621 83937623 r134 :=
  segment (S := 241306) (initial := 424428) r134 (by decide) (readRow c133 0) (by decide +kernel)

def r135 : List (ℕ × ℕ) := [(524286,60792)]
theorem c135 : Valid 84648837 84648837 r135 :=
  segment (S := 524286) (initial := 0) r135 (by decide) (by simp) (by decide +kernel)

def r136 : List (ℕ × ℕ) := [(524286,121554)]
theorem c136 : Valid 84648837 85173123 r136 :=
  segment (S := 524286) (initial := 60792) r136 (by decide) (readRow c135 0) (by decide +kernel)

def r137 : List (ℕ × ℕ) := [(514755,181215)]
theorem c137 : Valid 84648837 85697409 r137 :=
  segment (S := 514755) (initial := 121554) r137 (by decide) (readRow c136 0) (by decide +kernel)

def r138 : List (ℕ × ℕ) := [(524286,60859)]
theorem c138 : Valid 86514015 86514015 r138 :=
  segment (S := 524286) (initial := 0) r138 (by decide) (by simp) (by decide +kernel)

def r139 : List (ℕ × ℕ) := [(245697,89256),(524286,121541)]
theorem c139 : Valid 86514015 87038301 r139 :=
  segment (S := 524286) (initial := 60859) r139 (by decide) (readRow c138 0) (by decide +kernel)

def r140 : List (ℕ × ℕ) := [(524286,182386)]
theorem c140 : Valid 86514015 87562587 r140 :=
  segment (S := 524286) (initial := 121541) r140 (by decide) (readRow c139 1) (by decide +kernel)

def r141 : List (ℕ × ℕ) := [(58077,189120)]
theorem c141 : Valid 86514015 88086873 r141 :=
  segment (S := 58077) (initial := 182386) r141 (by decide) (readRow c140 0) (by decide +kernel)

def r142 : List (ℕ × ℕ) := [(307328,35670)]
theorem c142 : Valid 94608394 94608394 r142 :=
  segment (S := 307328) (initial := 0) r142 (by decide) (by simp) (by decide +kernel)

def r143 : List (ℕ × ℕ) := [(524286,61149)]
theorem c143 : Valid 96384342 96384342 r143 :=
  segment (S := 524286) (initial := 0) r143 (by decide) (by simp) (by decide +kernel)

def r144 : List (ℕ × ℕ) := [(524286,122184)]
theorem c144 : Valid 96384342 96908628 r144 :=
  segment (S := 524286) (initial := 61149) r144 (by decide) (readRow c143 0) (by decide +kernel)

def r145 : List (ℕ × ℕ) := [(191367,144526),(335997,161304)]
theorem c145 : Valid 96384342 97432914 r145 :=
  segment (S := 335997) (initial := 122184) r145 (by decide) (readRow c144 0) (by decide +kernel)

def r146 : List (ℕ × ℕ) := [(151002,17517)]
theorem c146 : Valid 98925015 98925015 r146 :=
  segment (S := 151002) (initial := 0) r146 (by decide) (by simp) (by decide +kernel)

def r147 : List (ℕ × ℕ) := [(19629,2298),(40311,4713),(62046,7270),(85059,9963),(109296,12784),(134685,15718),(161091,18829),(189090,22059),(218160,25455),(248724,28995),(280584,32741),(314298,36637),(349362,40754),(386415,45065),(425214,49594),(465975,54292),(508257,59251),(524286,61099)]
theorem c147 : Valid 100304724 100304724 r147 :=
  segment (S := 524286) (initial := 0) r147 (by decide) (by simp) (by decide +kernel)

def r148 : List (ℕ × ℕ) := [(28602,64435),(75258,69877),(124236,75594),(175689,81643),(230130,87967),(287046,94591),(346662,101535),(409158,108778),(474345,116387),(524286,122185)]
theorem c148 : Valid 100304724 100829010 r148 :=
  segment (S := 524286) (initial := 61099) r148 (by decide) (readRow c147 17) (by decide +kernel)

def r149 : List (ℕ × ℕ) := [(18540,124321),(89946,132679),(165168,141404),(243693,150648),(326889,160338),(414099,170544),(505953,181184),(524286,183335)]
theorem c149 : Valid 100304724 101353296 r149 :=
  segment (S := 524286) (initial := 122185) r149 (by decide) (readRow c148 9) (by decide +kernel)

def r150 : List (ℕ × ℕ) := [(77427,192425),(102261,195332),(178596,204257),(285084,216590),(396081,229563),(512838,243161),(524286,244537)]
theorem c150 : Valid 100304724 101877582 r150 :=
  segment (S := 524286) (initial := 183335) r150 (by decide) (readRow c149 7) (by decide +kernel)

def r151 : List (ℕ × ℕ) := [(110934,257502),(240003,272544),(375381,288305),(517230,304812),(524286,305647)]
theorem c151 : Valid 100304724 102401868 r151 :=
  segment (S := 524286) (initial := 244537) r151 (by decide) (readRow c150 6) (by decide +kernel)

def r152 : List (ℕ × ℕ) := [(141507,322159),(297630,340401),(461808,359546),(524286,366854)]
theorem c152 : Valid 100304724 102926154 r152 :=
  segment (S := 524286) (initial := 305647) r152 (by decide) (readRow c151 4) (by decide +kernel)

def r153 : List (ℕ × ℕ) := [(109827,379676),(290997,400864),(481689,423158),(524286,428112)]
theorem c153 : Valid 100304724 103450440 r153 :=
  segment (S := 524286) (initial := 366854) r153 (by decide) (readRow c152 3) (by decide +kernel)

def r154 : List (ℕ × ℕ) := [(158049,446563),(368694,471035),(524286,489234)]
theorem c154 : Valid 100304724 103974726 r154 :=
  segment (S := 524286) (initial := 428112) r154 (by decide) (readRow c153 3) (by decide +kernel)

def r155 : List (ℕ × ℕ) := [(64656,496714),(295767,523780),(524286,550525)]
theorem c155 : Valid 100304724 104499012 r155 :=
  segment (S := 524286) (initial := 489234) r155 (by decide) (readRow c154 2) (by decide +kernel)

def r156 : List (ℕ × ℕ) := [(15075,552260),(271395,582080),(524286,611556)]
theorem c156 : Valid 100304724 105023298 r156 :=
  segment (S := 524286) (initial := 550525) r156 (by decide) (readRow c155 2) (by decide +kernel)

def r157 : List (ℕ × ℕ) := [(15489,613384),(297225,646342),(524286,672781)]
theorem c157 : Valid 100304724 105547584 r157 :=
  segment (S := 524286) (initial := 611556) r157 (by decide) (readRow c156 2) (by decide +kernel)

def r158 : List (ℕ × ℕ) := [(69561,680892),(380511,717206),(524286,734086)]
theorem c158 : Valid 100304724 106071870 r158 :=
  segment (S := 524286) (initial := 672781) r158 (by decide) (readRow c157 2) (by decide +kernel)

def r159 : List (ℕ × ℕ) := [(183051,755407),(524286,795150)]
theorem c159 : Valid 100304724 106596156 r159 :=
  segment (S := 524286) (initial := 734086) r159 (by decide) (readRow c158 2) (by decide +kernel)

def r160 : List (ℕ × ℕ) := [(2574,795453),(362988,837670),(524286,856576)]
theorem c160 : Valid 100304724 107120442 r160 :=
  segment (S := 524286) (initial := 795150) r160 (by decide) (readRow c159 1) (by decide +kernel)

def r161 : List (ℕ × ℕ) := [(218655,882105),(524286,917808)]
theorem c161 : Valid 100304724 107644728 r161 :=
  segment (S := 524286) (initial := 856576) r161 (by decide) (readRow c160 2) (by decide +kernel)

def r162 : List (ℕ × ℕ) := [(94284,928865),(164248,936979),(515124,978046),(524286,979121)]
theorem c162 : Valid 100304724 108169014 r162 :=
  segment (S := 524286) (initial := 917808) r162 (by decide) (readRow c161 1) (by decide +kernel)

def r163 : List (ℕ × ℕ) := [(433467,1029718),(524286,1040234)]
theorem c163 : Valid 100304724 108693300 r163 :=
  segment (S := 524286) (initial := 979121) r163 (by decide) (readRow c162 3) (by decide +kernel)

def r164 : List (ℕ × ℕ) := [(374229,1083993),(524286,1101551)]
theorem c164 : Valid 100304724 109217586 r164 :=
  segment (S := 524286) (initial := 1040234) r164 (by decide) (readRow c163 1) (by decide +kernel)

def r165 : List (ℕ × ℕ) := [(338418,1141034),(524286,1162694)]
theorem c165 : Valid 100304724 109741872 r165 :=
  segment (S := 524286) (initial := 1101551) r165 (by decide) (readRow c164 1) (by decide +kernel)

def r166 : List (ℕ × ℕ) := [(241550,1190982)]
theorem c166 : Valid 100304724 110266158 r166 :=
  segment (S := 241550) (initial := 1162694) r166 (by decide) (readRow c165 1) (by decide +kernel)

def r167 : List (ℕ × ℕ) := [(837,102),(1755,196),(2601,299),(3528,420),(4617,555),(5832,692),(7065,843),(8424,996),(9801,1150),(11187,1307),(12600,1479),(14148,1652),(15705,1845),(17442,2049),(19278,2263),(21204,2488),(23229,2725),(25362,2967),(27540,3238),(29979,3531),(32616,3841),(35406,4166),(38331,4507),(41400,4881),(44766,5290),(48447,5708),(52209,6162),(56295,6642),(60615,7164),(65313,7723),(70344,8308),(75609,8930),(81207,9592),(87165,10273),(93294,11011),(99936,11753),(106614,12515),(113472,13291),(120456,14105),(127782,14957),(135450,15832),(143325,16751),(151596,17707),(160200,18695),(169092,19755),(178632,20857),(188550,22028),(199089,23281),(210366,24571),(221976,25935),(234252,27422),(247635,29007),(261900,30681),(276966,32440),(292797,34312),(309645,36283),(327384,38336),(345861,40504),(365373,42769),(385758,45142),(407115,47628),(429489,50270),(453267,53048),(478269,56002),(504855,59101),(524286,61378)]
theorem c167 : Valid 111043191 111043191 r167 :=
  segment (S := 524286) (initial := 0) r167 (by decide) (by simp) (by decide +kernel)

def r168 : List (ℕ × ℕ) := [(8460,62398),(38133,65905),(69696,69634),(103257,73572),(138699,77737),(176184,82163),(216018,86881),(258480,91886),(303525,97143),(350838,102621),(400140,108358),(451773,114372),(505899,120719),(524286,122865)]
theorem c168 : Valid 111043191 111567477 r168 :=
  segment (S := 524286) (initial := 61378) r168 (by decide) (readRow c167 65) (by decide +kernel)

def r169 : List (ℕ × ℕ) := [(38736,127435),(99180,134546),(163179,141997),(230238,149864),(301041,158067),(374868,166691),(452484,175831),(524286,184175)]
theorem c169 : Valid 111043191 112091763 r169 :=
  segment (S := 524286) (initial := 122865) r169 (by decide) (readRow c168 13) (by decide +kernel)

def r170 : List (ℕ × ℕ) := [(10458,185389),(96480,195442),(186957,205983),(281826,217057),(381492,228768),(486891,241094),(524286,245453)]
theorem c170 : Valid 111043191 112616049 r170 :=
  segment (S := 524286) (initial := 184175) r170 (by decide) (readRow c169 7) (by decide +kernel)

def r171 : List (ℕ × ℕ) := [(73539,254070),(190323,267740),(313353,282169),(443214,297380),(524286,306884)]
theorem c171 : Valid 111043191 113140335 r171 :=
  segment (S := 524286) (initial := 245453) r171 (by decide) (readRow c170 6) (by decide +kernel)

def r172 : List (ℕ × ℕ) := [(55827,313425),(200232,330155),(350802,347720),(508887,366323),(524286,368109)]
theorem c172 : Valid 111043191 113664621 r172 :=
  segment (S := 524286) (initial := 306884) r172 (by decide) (readRow c171 4) (by decide +kernel)

def r173 : List (ℕ × ℕ) := [(152028,385942),(328599,406632),(514809,428396),(524286,429485)]
theorem c173 : Valid 111043191 114188907 r173 :=
  segment (S := 524286) (initial := 368109) r173 (by decide) (readRow c172 4) (by decide +kernel)

def r174 : List (ℕ × ℕ) := [(186399,451318),(392697,475510),(524286,490919)]
theorem c174 : Valid 111043191 114713193 r174 :=
  segment (S := 524286) (initial := 429485) r174 (by decide) (readRow c173 3) (by decide +kernel)

def r175 : List (ℕ × ℕ) := [(65304,498625)]
theorem c175 : Valid 111043191 115237479 r175 :=
  segment (S := 65304) (initial := 490919) r175 (by decide) (readRow c174 2) (by decide +kernel)

def r176 : List (ℕ × ℕ) := [(82998,9742),(170676,20060),(263538,30917),(361251,42361),(464247,54462),(524286,61468)]
theorem c176 : Valid 115531653 115531653 r176 :=
  segment (S := 524286) (initial := 0) r176 (by decide) (by simp) (by decide +kernel)

def r177 : List (ℕ × ℕ) := [(48870,67171),(163251,80515),(283347,94534),(409518,109400),(524286,122802)]
theorem c177 : Valid 115531653 116055939 r177 :=
  segment (S := 524286) (initial := 61468) r177 (by decide) (readRow c176 5) (by decide +kernel)

def r178 : List (ℕ × ℕ) := [(19026,125025),(45414,128084)]
theorem c178 : Valid 115531653 116580225 r178 :=
  segment (S := 45414) (initial := 122802) r178 (by decide) (readRow c177 4) (by decide +kernel)

def r179 : List (ℕ × ℕ) := [(49662,5849),(102303,12000),(157662,18426),(215496,25107),(275625,32194),(339408,39699),(406953,47606),(478116,55942),(524286,61331)]
theorem c179 : Valid 116739876 116739876 r179 :=
  segment (S := 524286) (initial := 0) r179 (by decide) (by simp) (by decide +kernel)

def r180 : List (ℕ × ℕ) := [(28854,64714),(107802,74023),(170109,81420)]
theorem c180 : Valid 116739876 117264162 r180 :=
  segment (S := 170109) (initial := 61331) r180 (by decide) (readRow c179 8) (by decide +kernel)

def r181 : List (ℕ × ℕ) := [(2493,282),(5031,600),(7893,940),(10953,1281),(14022,1642),(17271,2036),(20817,2452),(24561,2903),(28620,3384),(32949,3872),(37341,4377),(41886,4909),(46674,5475),(51768,6051),(56952,6656),(62397,7274),(67959,7921),(73782,8602),(79911,9341),(86562,10105),(93438,10944),(100989,11839),(109044,12782),(117531,13809),(126774,14893),(136530,16071),(147132,17310),(158283,18618),(170055,20035),(182808,21477),(195786,22967),(209196,24560),(223533,26248),(238725,28050),(254943,29967),(272196,32007),(290556,34145),(309798,36374),(329859,38673),(350550,41065),(372078,43608),(394965,46264),(418869,49094),(444339,52078),(471195,55209),(499374,58533),(524286,61449)]
theorem c181 : Valid 117522318 117522318 r181 :=
  segment (S := 524286) (initial := 0) r181 (by decide) (by simp) (by decide +kernel)

def r182 : List (ℕ × ℕ) := [(5004,62030),(36477,65748),(69939,69741),(105876,73934),(133695,77178)]
theorem c182 : Valid 117522318 118046604 r182 :=
  segment (S := 133695) (initial := 61449) r182 (by decide) (readRow c181 46) (by decide +kernel)

def r183 : List (ℕ × ℕ) := [(13707,1593),(28044,3293),(43344,5033),(59004,6904),(75843,8928),(94059,11061),(113256,13304),(133443,15642),(154485,18080),(176427,20700),(183591,21536)]
theorem c183 : Valid 118219413 118219413 r183 :=
  segment (S := 183591) (initial := 0) r183 (by decide) (by simp) (by decide +kernel)

def r184 : List (ℕ × ℕ) := [(7983,935),(16398,1927),(25326,2986),(34857,4105),(44928,5295),(55638,6595),(67338,7987),(79866,9434),(92889,10963),(106650,12574),(121149,14265),(124461,14647)]
theorem c184 : Valid 118419420 118419420 r184 :=
  segment (S := 124461) (initial := 0) r184 (by decide) (by simp) (by decide +kernel)

def r185 : List (ℕ × ℕ) := [(4995,570),(10125,1192),(15723,1872),(21843,2600),(28395,3363),(35262,4178),(42597,5055),(50490,5958),(58617,6946),(67509,7987),(76878,9068),(77508,9136)]
theorem c185 : Valid 118555788 118555788 r185 :=
  segment (S := 77508) (initial := 0) r185 (by decide) (by simp) (by decide +kernel)

def r186 : List (ℕ × ℕ) := [(3564,399),(7155,817),(10917,1265),(14949,1742),(19242,2248),(23796,2774),(28530,3333),(33561,3944),(39060,4600),(44964,5255),(46557,5418)]
theorem c186 : Valid 118642395 118642395 r186 :=
  segment (S := 46557) (initial := 0) r186 (by decide) (by simp) (by decide +kernel)

def r187 : List (ℕ × ℕ) := [(1953,227),(3996,489),(6354,770),(8883,1054),(11439,1362),(14211,1695),(17208,2038),(20295,2390),(23463,2752),(26721,3149),(30132,3535)]
theorem c187 : Valid 118693254 118693254 r187 :=
  segment (S := 30132) (initial := 0) r187 (by decide) (by simp) (by decide +kernel)

def r188 : List (ℕ × ℕ) := [(1197,138),(2439,287),(3780,434),(5103,581),(6426,744),(7893,913),(9414,1105),(11142,1320),(13077,1535),(15012,1752),(16668,1955)]
theorem c188 : Valid 118727022 118727022 r188 :=
  segment (S := 16668) (initial := 0) r188 (by decide) (by simp) (by decide +kernel)

def r189 : List (ℕ × ℕ) := [(864,103),(1791,212),(2772,328),(3816,439),(4815,564),(5940,697),(7137,835),(8379,976),(9648,1130),(10440,1214)]
theorem c189 : Valid 118745814 118745814 r189 :=
  segment (S := 10440) (initial := 0) r189 (by decide) (by simp) (by decide +kernel)

def r190 : List (ℕ × ℕ) := [(387,54),(873,111),(1386,168),(1899,235),(2502,310),(3177,395),(3942,482),(4725,579),(5598,672),(6435,775),(7245,866)]
theorem c190 : Valid 118757604 118757604 r190 :=
  segment (S := 7245) (initial := 0) r190 (by decide) (by simp) (by decide +kernel)

def r191 : List (ℕ × ℕ) := [(378,44),(774,92),(1206,144),(1674,197),(2151,257),(2691,316),(3222,381),(3807,451),(4437,532),(5121,615)]
theorem c191 : Valid 118765785 118765785 r191 :=
  segment (S := 5121) (initial := 0) r191 (by decide) (by simp) (by decide +kernel)

def r192 : List (ℕ × ℕ) := [(342,39),(693,84),(1098,127),(1485,167),(1845,213),(2259,264),(2718,320),(3222,376),(3726,435),(3888,455)]
theorem c192 : Valid 118771698 118771698 r192 :=
  segment (S := 3888) (initial := 0) r192 (by decide) (by simp) (by decide +kernel)

def r193 : List (ℕ × ℕ) := [(144,17),(297,45),(549,73),(801,102),(1062,133),(1341,164),(1620,191),(1863,221),(2133,248),(2376,270),(2547,292)]
theorem c193 : Valid 118776135 118776135 r193 :=
  segment (S := 2547) (initial := 0) r193 (by decide) (by simp) (by decide +kernel)

def r194 : List (ℕ × ℕ) := [(81,8),(153,15),(216,20),(261,23),(288,28),(333,33),(378,36),(405,40),(441,47),(504,54),(567,62),(639,67),(684,76),(765,86),(855,95),(936,103),(1008,109),(1062,115)]
theorem c194 : Valid 118778907 118778907 r194 :=
  segment (S := 1062) (initial := 0) r194 (by decide) (by simp) (by decide +kernel)

def r195 : List (ℕ × ℕ) := [(9,1),(18,2),(27,3),(36,5),(54,10),(99,14),(135,17),(162,21),(198,24)]
theorem c195 : Valid 118780023 118780023 r195 :=
  segment (S := 198) (initial := 0) r195 (by decide) (by simp) (by decide +kernel)

def r196 : List (ℕ × ℕ) := [(9,2),(27,3),(36,5)]
theorem c196 : Valid 118780248 118780248 r196 :=
  segment (S := 36) (initial := 0) r196 (by decide) (by simp) (by decide +kernel)

def r197 : List (ℕ × ℕ) := [(9,1),(18,3),(36,5),(54,7),(72,8),(81,10),(99,13),(126,16)]
theorem c197 : Valid 118780302 118780302 r197 :=
  segment (S := 126) (initial := 0) r197 (by decide) (by simp) (by decide +kernel)

def r198 : List (ℕ × ℕ) := [(36,4),(72,6),(90,9),(117,14),(162,23)]
theorem c198 : Valid 118780455 118780455 r198 :=
  segment (S := 162) (initial := 0) r198 (by decide) (by simp) (by decide +kernel)

def r199 : List (ℕ × ℕ) := [(36,4),(72,11),(135,19),(207,24),(252,29),(297,32),(324,35),(351,38),(378,40),(396,43),(423,46),(450,52),(504,60),(576,69),(657,80),(756,94),(792,98)]
theorem c199 : Valid 118780698 118780698 r199 :=
  segment (S := 792) (initial := 0) r199 (by decide) (by simp) (by decide +kernel)

def r200 : List (ℕ × ℕ) := [(81,12),(189,30),(351,51),(540,68),(648,78)]
theorem c200 : Valid 118781580 118781580 r200 :=
  segment (S := 648) (initial := 0) r200 (by decide) (by simp) (by decide +kernel)

def r201 : List (ℕ × ℕ) := [(63,7),(126,15),(198,25),(288,35),(378,50),(513,72),(711,97),(873,121)]
theorem c201 : Valid 118782363 118782363 r201 :=
  segment (S := 873) (initial := 0) r201 (by decide) (by simp) (by decide +kernel)

def r202 : List (ℕ × ℕ) := [(153,15),(288,30),(423,45),(558,58),(675,71),(792,85),(846,93)]
theorem c202 : Valid 118783515 118783515 r202 :=
  segment (S := 846) (initial := 0) r202 (by decide) (by simp) (by decide +kernel)

def r203 : List (ℕ × ℕ) := [(9,2),(27,4),(45,7),(72,12),(117,21),(198,33),(306,43),(396,54),(495,67),(612,83),(657,92)]
theorem c203 : Valid 118784505 118784505 r203 :=
  segment (S := 657) (initial := 0) r203 (by decide) (by simp) (by decide +kernel)

def r204 : List (ℕ × ℕ) := [(99,10),(189,20),(279,30),(369,36),(423,39),(432,39)]
theorem c204 : Valid 118785342 118785342 r204 :=
  segment (S := 432) (initial := 0) r204 (by decide) (by simp) (by decide +kernel)

def r205 : List (ℕ × ℕ) := [(524286,61431)]
theorem c205 : Valid 122529758 122529758 r205 :=
  segment (S := 524286) (initial := 0) r205 (by decide) (by simp) (by decide +kernel)

def r206 : List (ℕ × ℕ) := [(524286,122934)]
theorem c206 : Valid 122529758 123054044 r206 :=
  segment (S := 524286) (initial := 61431) r206 (by decide) (readRow c205 0) (by decide +kernel)

def r207 : List (ℕ × ℕ) := [(524286,184450)]
theorem c207 : Valid 122529758 123578330 r207 :=
  segment (S := 524286) (initial := 122934) r207 (by decide) (readRow c206 0) (by decide +kernel)

def r208 : List (ℕ × ℕ) := [(524286,246100)]
theorem c208 : Valid 122529758 124102616 r208 :=
  segment (S := 524286) (initial := 184450) r208 (by decide) (readRow c207 0) (by decide +kernel)

def r209 : List (ℕ × ℕ) := [(357333,288047)]
theorem c209 : Valid 122529758 124626902 r209 :=
  segment (S := 357333) (initial := 246100) r209 (by decide) (readRow c208 0) (by decide +kernel)

def r210 : List (ℕ × ℕ) := [(524286,61637)]
theorem c210 : Valid 129328167 129328167 r210 :=
  segment (S := 524286) (initial := 0) r210 (by decide) (by simp) (by decide +kernel)

def r211 : List (ℕ × ℕ) := [(524286,123159)]
theorem c211 : Valid 129328167 129852453 r211 :=
  segment (S := 524286) (initial := 61637) r211 (by decide) (readRow c210 0) (by decide +kernel)

def r212 : List (ℕ × ℕ) := [(524286,184927)]
theorem c212 : Valid 129328167 130376739 r212 :=
  segment (S := 524286) (initial := 123159) r212 (by decide) (readRow c211 0) (by decide +kernel)

def r213 : List (ℕ × ℕ) := [(524286,246696)]
theorem c213 : Valid 129328167 130901025 r213 :=
  segment (S := 524286) (initial := 184927) r213 (by decide) (readRow c212 0) (by decide +kernel)

def r214 : List (ℕ × ℕ) := [(524286,308130)]
theorem c214 : Valid 129328167 131425311 r214 :=
  segment (S := 524286) (initial := 246696) r214 (by decide) (readRow c213 0) (by decide +kernel)

def r215 : List (ℕ × ℕ) := [(115017,321565)]
theorem c215 : Valid 129328167 131949597 r215 :=
  segment (S := 115017) (initial := 308130) r215 (by decide) (readRow c214 0) (by decide +kernel)

def r216 : List (ℕ × ℕ) := [(524286,61737)]
theorem c216 : Valid 135955348 135955348 r216 :=
  segment (S := 524286) (initial := 0) r216 (by decide) (by simp) (by decide +kernel)

def r217 : List (ℕ × ℕ) := [(524286,123617)]
theorem c217 : Valid 135955348 136479634 r217 :=
  segment (S := 524286) (initial := 61737) r217 (by decide) (readRow c216 0) (by decide +kernel)

def r218 : List (ℕ × ℕ) := [(524286,185357)]
theorem c218 : Valid 135955348 137003920 r218 :=
  segment (S := 524286) (initial := 123617) r218 (by decide) (readRow c217 0) (by decide +kernel)

def r219 : List (ℕ × ℕ) := [(524286,247215)]
theorem c219 : Valid 135955348 137528206 r219 :=
  segment (S := 524286) (initial := 185357) r219 (by decide) (readRow c218 0) (by decide +kernel)

def r220 : List (ℕ × ℕ) := [(524286,309021)]
theorem c220 : Valid 135955348 138052492 r220 :=
  segment (S := 524286) (initial := 247215) r220 (by decide) (readRow c219 0) (by decide +kernel)

def r221 : List (ℕ × ℕ) := [(433438,360082)]
theorem c221 : Valid 135955348 138576778 r221 :=
  segment (S := 433438) (initial := 309021) r221 (by decide) (readRow c220 0) (by decide +kernel)

def r222 : List (ℕ × ℕ) := [(524286,61701)]
theorem c222 : Valid 142386573 142386573 r222 :=
  segment (S := 524286) (initial := 0) r222 (by decide) (by simp) (by decide +kernel)

def r223 : List (ℕ × ℕ) := [(524286,123521)]
theorem c223 : Valid 142386573 142910859 r223 :=
  segment (S := 524286) (initial := 61701) r223 (by decide) (readRow c222 0) (by decide +kernel)

def r224 : List (ℕ × ℕ) := [(524286,185446)]
theorem c224 : Valid 142386573 143435145 r224 :=
  segment (S := 524286) (initial := 123521) r224 (by decide) (readRow c223 0) (by decide +kernel)

def r225 : List (ℕ × ℕ) := [(524286,247359)]
theorem c225 : Valid 142386573 143959431 r225 :=
  segment (S := 524286) (initial := 185446) r225 (by decide) (readRow c224 0) (by decide +kernel)

def r226 : List (ℕ × ℕ) := [(524286,309320)]
theorem c226 : Valid 142386573 144483717 r226 :=
  segment (S := 524286) (initial := 247359) r226 (by decide) (readRow c225 0) (by decide +kernel)

def r227 : List (ℕ × ℕ) := [(524286,371085)]
theorem c227 : Valid 142386573 145008003 r227 :=
  segment (S := 524286) (initial := 309320) r227 (by decide) (readRow c226 0) (by decide +kernel)

def r228 : List (ℕ × ℕ) := [(275063,403489)]
theorem c228 : Valid 142386573 145532289 r228 :=
  segment (S := 275063) (initial := 371085) r228 (by decide) (readRow c227 0) (by decide +kernel)

def r229 : List (ℕ × ℕ) := [(524286,61847)]
theorem c229 : Valid 148605339 148605339 r229 :=
  segment (S := 524286) (initial := 0) r229 (by decide) (by simp) (by decide +kernel)

def r230 : List (ℕ × ℕ) := [(524286,123723)]
theorem c230 : Valid 148605339 149129625 r230 :=
  segment (S := 524286) (initial := 61847) r230 (by decide) (readRow c229 0) (by decide +kernel)

def r231 : List (ℕ × ℕ) := [(524286,185713)]
theorem c231 : Valid 148605339 149653911 r231 :=
  segment (S := 524286) (initial := 123723) r231 (by decide) (readRow c230 0) (by decide +kernel)

def r232 : List (ℕ × ℕ) := [(524286,247732)]
theorem c232 : Valid 148605339 150178197 r232 :=
  segment (S := 524286) (initial := 185713) r232 (by decide) (readRow c231 0) (by decide +kernel)

def r233 : List (ℕ × ℕ) := [(524286,309627)]
theorem c233 : Valid 148605339 150702483 r233 :=
  segment (S := 524286) (initial := 247732) r233 (by decide) (readRow c232 0) (by decide +kernel)

def r234 : List (ℕ × ℕ) := [(524286,371518)]
theorem c234 : Valid 148605339 151226769 r234 :=
  segment (S := 524286) (initial := 309627) r234 (by decide) (readRow c233 0) (by decide +kernel)

def r235 : List (ℕ × ℕ) := [(524286,433450)]
theorem c235 : Valid 148605339 151751055 r235 :=
  segment (S := 524286) (initial := 371518) r235 (by decide) (readRow c234 0) (by decide +kernel)

def r236 : List (ℕ × ℕ) := [(163144,452811)]
theorem c236 : Valid 148605339 152275341 r236 :=
  segment (S := 163144) (initial := 433450) r236 (by decide) (readRow c235 0) (by decide +kernel)

def r237 : List (ℕ × ℕ) := [(524286,61996)]
theorem c237 : Valid 154594405 154594405 r237 :=
  segment (S := 524286) (initial := 0) r237 (by decide) (by simp) (by decide +kernel)

def r238 : List (ℕ × ℕ) := [(524286,123901)]
theorem c238 : Valid 154594405 155118691 r238 :=
  segment (S := 524286) (initial := 61996) r238 (by decide) (readRow c237 0) (by decide +kernel)

def r239 : List (ℕ × ℕ) := [(524286,185886)]
theorem c239 : Valid 154594405 155642977 r239 :=
  segment (S := 524286) (initial := 123901) r239 (by decide) (readRow c238 0) (by decide +kernel)

def r240 : List (ℕ × ℕ) := [(524286,248018)]
theorem c240 : Valid 154594405 156167263 r240 :=
  segment (S := 524286) (initial := 185886) r240 (by decide) (readRow c239 0) (by decide +kernel)

def r241 : List (ℕ × ℕ) := [(524286,309986)]
theorem c241 : Valid 154594405 156691549 r241 :=
  segment (S := 524286) (initial := 248018) r241 (by decide) (readRow c240 0) (by decide +kernel)

def r242 : List (ℕ × ℕ) := [(524286,371914)]
theorem c242 : Valid 154594405 157215835 r242 :=
  segment (S := 524286) (initial := 309986) r242 (by decide) (readRow c241 0) (by decide +kernel)

def r243 : List (ℕ × ℕ) := [(524286,433912)]
theorem c243 : Valid 154594405 157740121 r243 :=
  segment (S := 524286) (initial := 371914) r243 (by decide) (readRow c242 0) (by decide +kernel)

def r244 : List (ℕ × ℕ) := [(524286,495937)]
theorem c244 : Valid 154594405 158264407 r244 :=
  segment (S := 524286) (initial := 433912) r244 (by decide) (readRow c243 0) (by decide +kernel)

def r245 : List (ℕ × ℕ) := [(107417,508694)]
theorem c245 : Valid 154594405 158788693 r245 :=
  segment (S := 107417) (initial := 495937) r245 (by decide) (readRow c244 0) (by decide +kernel)

def r246 : List (ℕ × ℕ) := [(524286,61990)]
theorem c246 : Valid 160338751 160338751 r246 :=
  segment (S := 524286) (initial := 0) r246 (by decide) (by simp) (by decide +kernel)

def r247 : List (ℕ × ℕ) := [(524286,124083)]
theorem c247 : Valid 160338751 160863037 r247 :=
  segment (S := 524286) (initial := 61990) r247 (by decide) (readRow c246 0) (by decide +kernel)

def r248 : List (ℕ × ℕ) := [(524286,186182)]
theorem c248 : Valid 160338751 161387323 r248 :=
  segment (S := 524286) (initial := 124083) r248 (by decide) (readRow c247 0) (by decide +kernel)

def r249 : List (ℕ × ℕ) := [(524286,248158)]
theorem c249 : Valid 160338751 161911609 r249 :=
  segment (S := 524286) (initial := 186182) r249 (by decide) (readRow c248 0) (by decide +kernel)

def r250 : List (ℕ × ℕ) := [(524286,310283)]
theorem c250 : Valid 160338751 162435895 r250 :=
  segment (S := 524286) (initial := 248158) r250 (by decide) (readRow c249 0) (by decide +kernel)

def r251 : List (ℕ × ℕ) := [(524286,372399)]
theorem c251 : Valid 160338751 162960181 r251 :=
  segment (S := 524286) (initial := 310283) r251 (by decide) (readRow c250 0) (by decide +kernel)

def r252 : List (ℕ × ℕ) := [(524286,434572)]
theorem c252 : Valid 160338751 163484467 r252 :=
  segment (S := 524286) (initial := 372399) r252 (by decide) (readRow c251 0) (by decide +kernel)

def r253 : List (ℕ × ℕ) := [(524286,496548)]
theorem c253 : Valid 160338751 164008753 r253 :=
  segment (S := 524286) (initial := 434572) r253 (by decide) (readRow c252 0) (by decide +kernel)

def r254 : List (ℕ × ℕ) := [(524286,558635)]
theorem c254 : Valid 160338751 164533039 r254 :=
  segment (S := 524286) (initial := 496548) r254 (by decide) (readRow c253 0) (by decide +kernel)

def r255 : List (ℕ × ℕ) := [(114019,572071)]
theorem c255 : Valid 160338751 165057325 r255 :=
  segment (S := 114019) (initial := 558635) r255 (by decide) (readRow c254 0) (by decide +kernel)

def r256 : List (ℕ × ℕ) := [(140400,16823),(300219,36077),(483132,58011),(524286,62943)]
theorem c256 : Valid 274056250 274056250 r256 :=
  segment (S := 524286) (initial := 0) r256 (by decide) (by simp) (by decide +kernel)

def r257 : List (ℕ × ℕ) := [(167219,83073),(405308,111727),(524286,126055)]
theorem c257 : Valid 274056250 274580536 r257 :=
  segment (S := 524286) (initial := 62943) r257 (by decide) (readRow c256 3) (by decide +kernel)

def r258 : List (ℕ × ℕ) := [(153235,144462),(464217,181957),(524286,189135)]
theorem c258 : Valid 274056250 275104822 r258 :=
  segment (S := 524286) (initial := 126055) r258 (by decide) (readRow c257 2) (by decide +kernel)

def r259 : List (ℕ × ℕ) := [(296134,224683),(524286,252189)]
theorem c259 : Valid 274056250 275629108 r259 :=
  segment (S := 524286) (initial := 189135) r259 (by decide) (readRow c258 2) (by decide +kernel)

def r260 : List (ℕ × ℕ) := [(177745,273478),(524286,315242)]
theorem c260 : Valid 274056250 276153394 r260 :=
  segment (S := 524286) (initial := 252189) r260 (by decide) (readRow c259 1) (by decide +kernel)

def r261 : List (ℕ × ℕ) := [(117011,329331),(524286,378160)]
theorem c261 : Valid 274056250 276677680 r261 :=
  segment (S := 524286) (initial := 315242) r261 (by decide) (readRow c260 1) (by decide +kernel)

def r262 : List (ℕ × ℕ) := [(123329,392925),(524286,441179)]
theorem c262 : Valid 274056250 277201966 r262 :=
  segment (S := 524286) (initial := 378160) r262 (by decide) (readRow c261 1) (by decide +kernel)

def r263 : List (ℕ × ℕ) := [(203186,465495),(524286,504132)]
theorem c263 : Valid 274056250 277726252 r263 :=
  segment (S := 524286) (initial := 441179) r263 (by decide) (readRow c262 1) (by decide +kernel)

def r264 : List (ℕ × ℕ) := [(368315,548355),(524286,567036)]
theorem c264 : Valid 274056250 278250538 r264 :=
  segment (S := 524286) (initial := 504132) r264 (by decide) (readRow c263 1) (by decide +kernel)

def r265 : List (ℕ × ℕ) := [(524286,630059)]
theorem c265 : Valid 274056250 278774824 r265 :=
  segment (S := 524286) (initial := 567036) r265 (by decide) (readRow c264 1) (by decide +kernel)

def r266 : List (ℕ × ℕ) := [(106913,642963),(172111,650808)]
theorem c266 : Valid 274056250 279299110 r266 :=
  segment (S := 172111) (initial := 630059) r266 (by decide) (readRow c265 0) (by decide +kernel)

def r267 : List (ℕ × ℕ) := [(86953,10524),(186931,22471),(300428,36070),(429618,51484),(524286,62911)]
theorem c267 : Valid 280304799 280304799 r267 :=
  segment (S := 524286) (initial := 0) r267 (by decide) (by simp) (by decide +kernel)

def r268 : List (ℕ × ℕ) := [(51765,69123),(219336,89377),(411749,112491),(524286,126009)]
theorem c268 : Valid 280304799 280829085 r268 :=
  segment (S := 524286) (initial := 62911) r268 (by decide) (readRow c267 4) (by decide +kernel)

def r269 : List (ℕ × ℕ) := [(107046,138812),(357095,168860),(524286,188983)]
theorem c269 : Valid 280304799 281353371 r269 :=
  segment (S := 524286) (initial := 126009) r269 (by decide) (readRow c268 3) (by decide +kernel)

def r270 : List (ℕ × ℕ) := [(118265,203229),(444771,242309),(524286,251891)]
theorem c270 : Valid 280304799 281877657 r270 :=
  segment (S := 524286) (initial := 188983) r270 (by decide) (readRow c269 2) (by decide +kernel)

def r271 : List (ℕ × ℕ) := [(291745,287050),(524286,315020)]
theorem c271 : Valid 280304799 282401943 r271 :=
  segment (S := 524286) (initial := 251891) r271 (by decide) (readRow c270 2) (by decide +kernel)

def r272 : List (ℕ × ℕ) := [(192498,338157),(524286,377863)]
theorem c272 : Valid 280304799 282926229 r272 :=
  segment (S := 524286) (initial := 315020) r272 (by decide) (readRow c271 1) (by decide +kernel)

def r273 : List (ℕ × ℕ) := [(153729,396383),(524286,440884)]
theorem c273 : Valid 280304799 283450515 r273 :=
  segment (S := 524286) (initial := 377863) r273 (by decide) (readRow c272 1) (by decide +kernel)

def r274 : List (ℕ × ℕ) := [(182590,462897),(221910,467595)]
theorem c274 : Valid 280304799 283974801 r274 :=
  segment (S := 221910) (initial := 440884) r274 (by decide) (readRow c273 1) (by decide +kernel)

def r275 : List (ℕ × ℕ) := [(60277,7238),(129038,15455),(207100,24767),(295564,35415),(396720,47504),(511565,61323),(524286,62886)]
theorem c275 : Valid 284789274 284789274 r275 :=
  segment (S := 524286) (initial := 0) r275 (by decide) (by simp) (by decide +kernel)

def r276 : List (ℕ × ℕ) := [(118560,77099),(268432,95158),(439992,115764),(524286,125900)]
theorem c276 : Valid 284789274 285313560 r276 :=
  segment (S := 524286) (initial := 62886) r276 (by decide) (readRow c275 6) (by decide +kernel)

def r277 : List (ℕ × ℕ) := [(111463,139267),(334742,166118),(524286,188974)]
theorem c277 : Valid 284789274 285837846 r277 :=
  segment (S := 524286) (initial := 125900) r277 (by decide) (readRow c276 3) (by decide +kernel)

def r278 : List (ℕ × ℕ) := [(65540,196849),(357485,232010),(524286,252074)]
theorem c278 : Valid 284789274 286362132 r278 :=
  segment (S := 524286) (initial := 188974) r278 (by decide) (readRow c277 2) (by decide +kernel)

def r279 : List (ℕ × ℕ) := [(167228,272117),(524286,315057)]
theorem c279 : Valid 284789274 286886418 r279 :=
  segment (S := 524286) (initial := 252074) r279 (by decide) (readRow c278 2) (by decide +kernel)

def r280 : List (ℕ × ℕ) := [(23959,317946),(95579,326598)]
theorem c280 : Valid 284789274 287410704 r280 :=
  segment (S := 95579) (initial := 315057) r280 (by decide) (readRow c279 1) (by decide +kernel)

def r281 : List (ℕ × ℕ) := [(45667,5481),(97736,11720),(157007,18811),(224371,26941),(301606,36225),(389804,46900),(491217,59120),(524286,63058)]
theorem c281 : Valid 287952232 287952232 r281 :=
  segment (S := 524286) (initial := 0) r281 (by decide) (by simp) (by decide +kernel)

def r282 : List (ℕ × ℕ) := [(83021,73043),(215289,89029),(367156,107219),(524286,126077)]
theorem c282 : Valid 287952232 288476518 r282 :=
  segment (S := 524286) (initial := 63058) r282 (by decide) (readRow c281 7) (by decide +kernel)

def r283 : List (ℕ × ℕ) := [(15675,127918),(212316,151636),(437637,178630),(524286,189081)]
theorem c283 : Valid 287952232 289000804 r283 :=
  segment (S := 524286) (initial := 126077) r283 (by decide) (readRow c282 3) (by decide +kernel)

def r284 : List (ℕ × ℕ) := [(169794,209607),(294956,224606)]
theorem c284 : Valid 287952232 289525090 r284 :=
  segment (S := 294956) (initial := 189081) r284 (by decide) (readRow c283 3) (by decide +kernel)

def r285 : List (ℕ × ℕ) := [(31255,3824),(67583,8152),(108699,13099),(155695,18700),(208905,25164),(270313,32519),(340185,40930),(420090,50475),(510767,61368),(524286,62960)]
theorem c285 : Valid 290131656 290131656 r285 :=
  segment (S := 524286) (initial := 0) r285 (by decide) (by simp) (by decide +kernel)

def r286 : List (ℕ × ℕ) := [(89965,73832),(208373,88137),(344270,104433),(499082,123059),(524286,126103)]
theorem c286 : Valid 290131656 290655942 r286 :=
  segment (S := 524286) (initial := 62960) r286 (by decide) (readRow c285 9) (by decide +kernel)

def r287 : List (ℕ × ℕ) := [(151743,144383),(254001,156710)]
theorem c287 : Valid 290131656 291180228 r287 :=
  segment (S := 254001) (initial := 126103) r287 (by decide) (readRow c286 4) (by decide +kernel)

def r288 : List (ℕ × ℕ) := [(20197,2468),(43643,5316),(70699,8568),(101593,12364),(137655,16712),(178961,21693),(226280,27369),(280202,33865),(341914,41293),(412480,49731),(492641,59328),(524286,63145)]
theorem c288 : Valid 291651656 291651656 r288 :=
  segment (S := 524286) (initial := 0) r288 (by decide) (by simp) (by decide +kernel)

def r289 : List (ℕ × ℕ) := [(59527,70270),(163476,82802),(282530,97095),(387619,109695)]
theorem c289 : Valid 291651656 292175942 r289 :=
  segment (S := 387619) (initial := 63145) r289 (by decide) (readRow c288 11) (by decide +kernel)

def r290 : List (ℕ × ℕ) := [(15048,1823),(32367,3932),(52402,6352),(75392,9142),(101897,12322),(132107,15989),(166944,20183),(206787,24923),(251817,30317),(303060,36427),(361105,43357),(426940,51285),(502256,60332),(524286,62976)]
theorem c290 : Valid 292713955 292713955 r290 :=
  segment (S := 524286) (initial := 0) r290 (by decide) (by simp) (by decide +kernel)

def r291 : List (ℕ × ℕ) := [(63916,70738),(103370,75507)]
theorem c291 : Valid 292713955 293238241 r291 :=
  segment (S := 103370) (initial := 62976) r291 (by decide) (readRow c290 13) (by decide +kernel)

def r292 : List (ℕ × ℕ) := [(9576,1157),(20567,2491),(33240,3993),(47509,5663),(63374,7588),(81662,9810),(102771,12352),(126920,15255),(154498,18565),(185943,22343),(221834,26667),(262912,31658),(310327,37361),(364505,43870),(426341,51308),(435613,52429)]
theorem c292 : Valid 293446320 293446320 r292 :=
  segment (S := 435613) (initial := 0) r292 (by decide) (by simp) (by decide +kernel)

def r293 : List (ℕ × ℕ) := [(7809,947),(16806,1992),(26733,3212),(38323,4608),(51585,6204),(66747,7954),(83372,9984),(102657,12263),(124308,14905),(149407,17900),(177859,21314),(210292,25224),(247437,29659),(289570,34744),(298633,35826)]
theorem c293 : Valid 293953971 293953971 r293 :=
  segment (S := 298633) (initial := 0) r293 (by decide) (by simp) (by decide +kernel)

def r294 : List (ℕ × ℕ) := [(4684,541),(9823,1145),(15561,1833),(22097,2625),(29621,3492),(37858,4492),(47358,5637),(58235,6954),(70747,8436),(84826,10162),(101223,12172),(120318,14461),(142063,17096),(167096,20123),(195852,23616),(202360,24435)]
theorem c294 : Valid 294302127 294302127 r294 :=
  segment (S := 202360) (initial := 0) r294 (by decide) (by simp) (by decide +kernel)

def r295 : List (ℕ × ℕ) := [(3610,425),(7648,905),(12208,1458),(17461,2082),(23389,2794),(30153,3603),(37839,4525),(46598,5587),(56687,6822),(68419,8248),(81966,9847),(97157,11681),(114580,13776),(134482,16136),(146424,17587)]
theorem c295 : Valid 294538943 294538943 r295 :=
  segment (S := 146424) (initial := 0) r295 (by decide) (by simp) (by decide +kernel)

def r296 : List (ℕ × ℕ) := [(2574,301),(5434,637),(8626,1013),(12198,1457),(16416,1975),(21337,2574),(27027,3267),(33611,4055),(41097,4925),(49362,5931),(58919,7043),(69483,8340),(81804,9806),(95731,11482),(102885,12336)]
theorem c296 : Valid 294709630 294709630 r296 :=
  segment (S := 102885) (initial := 0) r296 (by decide) (by simp) (by decide +kernel)

def r297 : List (ℕ × ℕ) := [(1625,198),(3506,412),(5539,682),(8104,998),(11106,1354),(14488,1749),(18240,2181),(22344,2702),(27294,3285),(32832,3967),(39311,4717),(46436,5584),(54673,6601),(64334,7733),(71307,8583)]
theorem c297 : Valid 294829396 294829396 r297 :=
  segment (S := 71307) (initial := 0) r297 (by decide) (by simp) (by decide +kernel)

def r298 : List (ℕ × ℕ) := [(656,79),(1406,167),(2242,276),(3278,391),(4370,532),(5710,700),(7306,909),(9291,1157),(11647,1429),(14231,1749),(17271,2134),(20929,2576),(25128,3115),(30248,3709),(35891,4374),(42209,5153),(49609,6042),(52260,6357)]
theorem c298 : Valid 294912559 294912559 r298 :=
  segment (S := 52260) (initial := 0) r298 (by decide) (by simp) (by decide +kernel)

def r299 : List (ℕ × ℕ) := [(1064,124),(2242,270),(3629,442),(5263,638),(7125,848),(9120,1080),(11324,1348),(13870,1664),(16872,2025),(20302,2443),(24273,2914),(28747,3468),(34010,4109),(37763,4535)]
theorem c299 : Valid 294973606 294973606 r299 :=
  segment (S := 37763) (initial := 0) r299 (by decide) (by simp) (by decide +kernel)

def r300 : List (ℕ × ℕ) := [(541,67),(1178,133),(1805,199),(2432,288),(3277,386),(4208,493),(5225,621),(6441,753),(7695,913),(9215,1091),(10906,1304),(12929,1550),(15266,1840),(18021,2166),(21118,2549),(24757,2998),(26277,3180)]
theorem c300 : Valid 295017753 295017753 r300 :=
  segment (S := 26277) (initial := 0) r300 (by decide) (by simp) (by decide +kernel)

def r301 : List (ℕ × ℕ) := [(124,15),(266,30),(409,47),(570,67),(760,83),(912,101),(1083,123),(1292,157),(1615,189),(1919,221),(2223,265),(2641,308),(3050,345),(3401,390),(3829,434),(4247,479),(4674,526),(5121,573),(5567,630),(6109,692),(6698,769),(7429,854),(8237,948),(9130,1059),(10184,1184),(11372,1342),(12873,1508),(14450,1697),(16245,1912),(18288,2166),(20701,2461),(20872,2476)]
theorem c301 : Valid 295048504 295048504 r301 :=
  segment (S := 20872) (initial := 0) r301 (by decide) (by simp) (by decide +kernel)

def r302 : List (ℕ × ℕ) := [(66,9),(152,21),(266,33),(380,50),(541,68),(712,88),(902,110),(1111,127),(1273,142),(1415,163),(1615,184),(1814,211),(2071,238),(2327,271),(2641,306),(2973,347),(3363,394),(3809,455),(4389,521),(5016,595),(5719,684),(6564,776),(7438,889),(8512,1031),(9861,1191),(11381,1367),(13053,1563),(13414,1601)]
theorem c302 : Valid 295072150 295072150 r302 :=
  segment (S := 13414) (initial := 0) r302 (by decide) (by simp) (by decide +kernel)

def r303 : List (ℕ × ℕ) := [(114,16),(266,38),(475,65),(731,95),(1016,128),(1330,159),(1624,193),(1947,235),(2346,279),(2764,334),(3287,388),(3800,449),(4379,526),(5111,614),(5947,713),(6887,827),(7704,940)]
theorem c303 : Valid 295087426 295087426 r303 :=
  segment (S := 7704) (initial := 0) r303 (by decide) (by simp) (by decide +kernel)

def r304 : List (ℕ × ℕ) := [(180,25),(418,54),(693,87),(1007,130),(1415,173),(1824,213),(2204,260),(2650,317),(3192,377),(3762,445),(4408,526),(5073,609)]
theorem c304 : Valid 295096470 295096470 r304 :=
  segment (S := 5073) (initial := 0) r304 (by decide) (by simp) (by decide +kernel)

def r305 : List (ℕ × ℕ) := [(152,21),(351,44),(570,71),(826,101),(1111,136),(1444,177),(1833,222),(2261,278),(2793,346),(3439,419),(4132,497),(4256,509)]
theorem c305 : Valid 295102436 295102436 r305 :=
  segment (S := 4256) (initial := 0) r305 (by decide) (by simp) (by decide +kernel)

def r306 : List (ℕ × ℕ) := [(57,11),(162,31),(352,56),(589,87),(884,125),(1245,161),(1587,209),(2043,272),(2641,339),(2869,367)]
theorem c306 : Valid 295107423 295107423 r306 :=
  segment (S := 2869) (initial := 0) r306 (by decide) (by simp) (by decide +kernel)

def r307 : List (ℕ × ℕ) := [(28,4),(66,9),(114,16),(180,22),(237,32),(332,46),(465,60),(598,75),(741,91),(893,104),(1016,115),(1121,128),(1244,139),(1349,150),(1453,159),(1539,172),(1662,189),(1824,207),(1995,230),(2213,257),(2470,292),(2802,328),(2878,338)]
theorem c307 : Valid 295110967 295110967 r307 :=
  segment (S := 2878) (initial := 0) r307 (by decide) (by simp) (by decide +kernel)

def r308 : List (ℕ × ℕ) := [(86,9),(171,17),(247,27),(342,41),(475,56),(618,73),(779,90),(941,103),(1064,119),(1216,136),(1378,155),(1558,175),(1615,180)]
theorem c308 : Valid 295114206 295114206 r308 :=
  segment (S := 1615) (initial := 0) r308 (by decide) (by simp) (by decide +kernel)

def r309 : List (ℕ × ℕ) := [(38,6),(95,14),(171,23),(256,29),(313,36),(380,44),(456,52),(532,62),(627,74),(741,87),(845,99)]
theorem c309 : Valid 295116002 295116002 r309 :=
  segment (S := 845) (initial := 0) r309 (by decide) (by simp) (by decide +kernel)

def r310 : List (ℕ × ℕ) := [(38,2),(57,3),(67,5),(86,6),(95,7),(105,9),(124,13),(162,16),(190,20),(228,23),(257,29),(314,37),(390,45),(466,56),(570,73),(599,77)]
theorem c310 : Valid 295116980 295116980 r310 :=
  segment (S := 599) (initial := 0) r310 (by decide) (by simp) (by decide +kernel)

def r311 : List (ℕ × ℕ) := [(47,8),(123,16),(199,24),(275,33),(361,39),(418,45),(475,51),(532,58),(598,67),(646,76)]
theorem c311 : Valid 295117712 295117712 r311 :=
  segment (S := 646) (initial := 0) r311 (by decide) (by simp) (by decide +kernel)

def r312 : List (ℕ × ℕ) := [(19,2),(38,4),(57,7),(86,11),(124,15),(162,18),(190,21),(219,23),(238,26)]
theorem c312 : Valid 295118481 295118481 r312 :=
  segment (S := 238) (initial := 0) r312 (by decide) (by simp) (by decide +kernel)

def r313 : List (ℕ × ℕ) := [(115,16)]
theorem c313 : Valid 295118766 295118766 r313 :=
  segment (S := 115) (initial := 0) r313 (by decide) (by simp) (by decide +kernel)

end W854.SparseAllWindows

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

/-! The four registered bounds follow from 125 exact ranks and certified survivor differences. -/
namespace W854.SparseTrajectory
open H2SegT W854.SparseAllWindows W854.SparseWindows W854.SparseRanks W854.FixedAnchors W854.Forward

set_option maxRecDepth 250000
set_option maxHeartbeats 0

private theorem later (q : ℕ) {x r : ℕ} (h : Nat.primeCounting x = r) (order : x + 1 ≤ q := by decide) :
    r ≤ Nat.primeCounting' q := by
  change Nat.primeCounting' (x + 1) = r at h
  exact h.ge.trans (Nat.monotone_primeCounting' order)

private theorem early (x c : ℕ) (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c)
    (started : 8192 ≤ x+1 := by decide) (small : x < 8192^2 := by decide) :
    c + 1028 - 1 ≤ Nat.primeCounting' (x+1) :=
  (bootstrap started small h).ge

private theorem w1 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 34100040 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 94085017 := by decide) :
    5439807 - (1450757 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 94085017) (start := Fc 8192 34100040)
    (left := l) (right := 1450757) (by decide) hq leq rank94085016.ge h (readRow c88 163)

private theorem w2 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 47042525 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 94085732 := by decide) :
    5439846 - (38 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 94085732) (start := Fc 8192 47042525)
    (left := l) (right := 38) (by decide) hq leq rank94085731.ge h (readRow c89 11)

private theorem w3 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 47273115 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 102819661 := by decide) :
    5914512 - (468115 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 102819661) (start := Fc 8192 47273115)
    (left := l) (right := 468115) (by decide) hq leq rank102819660.ge h (readRow c97 0)

private theorem w4 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 52041126 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 109391713 := by decide) :
    6270330 - (301791 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 109391713) (start := Fc 8192 52041126)
    (left := l) (right := 301791) (by decide) hq leq rank109391712.ge h (readRow c103 0)

private theorem w5 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 56928198 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 115796437 := by decide) :
    6615540 - (110418 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 115796437) (start := Fc 8192 56928198)
    (left := l) (right := 110418) (by decide) hq leq rank115796436.ge h (readRow c105 0)

private theorem w6 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 58827451 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 118537035 := by decide) :
    6763130 - (50330 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 118537035) (start := Fc 8192 58827451)
    (left := l) (right := 50330) (by decide) hq leq rank118537034.ge h (readRow c106 0)

private theorem w7 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 60011346 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 122010217 := by decide) :
    6949592 - (113420 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 122010217) (start := Fc 8192 60011346)
    (left := l) (right := 113420) (by decide) hq leq rank122010216.ge h (readRow c108 0)

private theorem w8 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 62990796 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 128023153 := by decide) :
    7272283 - (116943 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 128023153) (start := Fc 8192 62990796)
    (left := l) (right := 116943) (by decide) hq leq rank128023152.ge h (readRow c110 0)

private theorem w9 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 65863308 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 132752132 := by decide) :
    7525340 - (58664 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 132752132) (start := Fc 8192 65863308)
    (left := l) (right := 58664) (by decide) hq leq rank132752131.ge h (readRow c111 1)

private theorem w10 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 68665332 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 139423849 := by decide) :
    7881420 - (120193 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 139423849) (start := Fc 8192 68665332)
    (left := l) (right := 120193) (by decide) hq leq rank139423848.ge h (readRow c113 0)

private theorem w11 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 71316291 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 144796057 := by decide) :
    8167803 - (124688 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 144796057) (start := Fc 8192 71316291)
    (left := l) (right := 124688) (by decide) hq leq rank144796056.ge h (readRow c116 0)

private theorem w12 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 73096926 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 149950951 := by decide) :
    8441844 - (216445 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 149950951) (start := Fc 8192 73096926)
    (left := l) (right := 216445) (by decide) hq leq rank149950950.ge h (readRow c120 0)

private theorem w13 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 76277793 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 154883689 := by decide) :
    8703394 - (134400 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 154883689) (start := Fc 8192 76277793)
    (left := l) (right := 134400) (by decide) hq leq rank154883688.ge h (readRow c123 0)

private theorem w14 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 78586194 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 159591589 := by decide) :
    8952789 - (139525 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 159591589) (start := Fc 8192 78586194)
    (left := l) (right := 139525) (by decide) hq leq rank159591588.ge h (readRow c126 0)

private theorem w15 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 80267621 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 168357859 := by decide) :
    9416324 - (452359 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 168357859) (start := Fc 8192 80267621)
    (left := l) (right := 452359) (by decide) hq leq rank168357858.ge h (readRow c134 0)

private theorem w16 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 84648837 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 172424329 := by decide) :
    9631078 - (181215 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 172424329) (start := Fc 8192 84648837)
    (left := l) (right := 181215) (by decide) hq leq rank172424328.ge h (readRow c137 0)

private theorem w17 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 86514015 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 176289901 := by decide) :
    9834818 - (189120 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 176289901) (start := Fc 8192 86514015)
    (left := l) (right := 189120) (by decide) hq leq rank176289900.ge h (readRow c141 0)

private theorem w18 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 94608394 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 189831445 := by decide) :
    10546566 - (35670 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 189831445) (start := Fc 8192 94608394)
    (left := l) (right := 35670) (by decide) hq leq rank189831444.ge h (readRow c142 0)

private theorem w19 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 96384342 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 195537823 := by decide) :
    10845641 - (161304 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 195537823) (start := Fc 8192 96384342)
    (left := l) (right := 161304) (by decide) hq leq rank195537822.ge h (readRow c145 1)

private theorem w20 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 98925015 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 198152035 := by decide) :
    10982164 - (17517 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 198152035) (start := Fc 8192 98925015)
    (left := l) (right := 17517) (by decide) hq leq rank198152034.ge h (readRow c146 0)

private theorem w21 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 100304724 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 221015416 := by decide) :
    12175327 - (1190982 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 221015416) (start := Fc 8192 100304724)
    (left := l) (right := 1190982) (by decide) hq leq rank221015415.ge h (readRow c166 0)

private theorem w22 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 111043191 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 230605567 := by decide) :
    12674045 - (498625 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 230605567) (start := Fc 8192 111043191)
    (left := l) (right := 498625) (by decide) hq leq rank230605566.ge h (readRow c175 0)

private theorem w23 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 115531653 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 233251279 := by decide) :
    12811351 - (128084 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 233251279) (start := Fc 8192 115531653)
    (left := l) (right := 128084) (by decide) hq leq rank233251278.ge h (readRow c178 1)

private theorem w24 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 116739876 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 234868543 := by decide) :
    12895230 - (81420 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 234868543) (start := Fc 8192 116739876)
    (left := l) (right := 81420) (by decide) hq leq rank234868542.ge h (readRow c180 2)

private theorem w25 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 117522318 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 236360599 := by decide) :
    12972685 - (77178 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 236360599) (start := Fc 8192 117522318)
    (left := l) (right := 77178) (by decide) hq leq rank236360598.ge h (readRow c182 4)

private theorem w26 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118219413 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 236806009 := by decide) :
    12995744 - (21536 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 236806009) (start := Fc 8192 118219413)
    (left := l) (right := 21536) (by decide) hq leq rank236806008.ge h (readRow c183 10)

private theorem w27 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118419420 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237087763 := by decide) :
    13010442 - (14647 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237087763) (start := Fc 8192 118419420)
    (left := l) (right := 14647) (by decide) hq leq rank237087762.ge h (readRow c184 11)

private theorem w28 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118555788 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237266593 := by decide) :
    13019751 - (9136 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237266593) (start := Fc 8192 118555788)
    (left := l) (right := 9136) (by decide) hq leq rank237266592.ge h (readRow c185 11)

private theorem w29 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118642395 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237377905 := by decide) :
    13025497 - (5418 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237377905) (start := Fc 8192 118642395)
    (left := l) (right := 5418) (by decide) hq leq rank237377904.ge h (readRow c186 10)

private theorem w30 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118693254 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237446773 := by decide) :
    13029086 - (3535 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237446773) (start := Fc 8192 118693254)
    (left := l) (right := 3535) (by decide) hq leq rank237446772.ge h (readRow c187 10)

private theorem w31 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118727022 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237487381 := by decide) :
    13031174 - (1955 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237487381) (start := Fc 8192 118727022)
    (left := l) (right := 1955) (by decide) hq leq rank237487380.ge h (readRow c188 10)

private theorem w32 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118745814 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237512509 := by decide) :
    13032484 - (1214 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237512509) (start := Fc 8192 118745814)
    (left := l) (right := 1214) (by decide) hq leq rank237512508.ge h (readRow c189 9)

private theorem w33 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118757604 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237529699 := by decide) :
    13033393 - (866 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237529699) (start := Fc 8192 118757604)
    (left := l) (right := 866) (by decide) hq leq rank237529698.ge h (readRow c190 10)

private theorem w34 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118765785 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237541813 := by decide) :
    13034050 - (615 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237541813) (start := Fc 8192 118765785)
    (left := l) (right := 615) (by decide) hq leq rank237541812.ge h (readRow c191 9)

private theorem w35 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118771698 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237551173 := by decide) :
    13034543 - (455 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237551173) (start := Fc 8192 118771698)
    (left := l) (right := 455) (by decide) hq leq rank237551172.ge h (readRow c192 9)

private theorem w36 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118776135 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237557365 := by decide) :
    13034851 - (292 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237557365) (start := Fc 8192 118776135)
    (left := l) (right := 292) (by decide) hq leq rank237557364.ge h (readRow c193 10)

private theorem w37 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118778907 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237559939 := by decide) :
    13034975 - (115 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237559939) (start := Fc 8192 118778907)
    (left := l) (right := 115) (by decide) hq leq rank237559938.ge h (readRow c194 17)

private theorem w38 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118780023 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237560443 := by decide) :
    13035000 - (24 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560443) (start := Fc 8192 118780023)
    (left := l) (right := 24) (by decide) hq leq rank237560442.ge h (readRow c195 8)

private theorem w39 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118780248 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237560569 := by decide) :
    13035006 - (5 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560569) (start := Fc 8192 118780248)
    (left := l) (right := 5) (by decide) hq leq rank237560568.ge h (readRow c196 2)

private theorem w40 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118780302 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237560857 := by decide) :
    13035023 - (16 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237560857) (start := Fc 8192 118780302)
    (left := l) (right := 16) (by decide) hq leq rank237560856.ge h (readRow c197 7)

private theorem w41 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118780455 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237561235 := by decide) :
    13035050 - (23 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237561235) (start := Fc 8192 118780455)
    (left := l) (right := 23) (by decide) hq leq rank237561234.ge h (readRow c198 4)

private theorem w42 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118780698 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237562981 := by decide) :
    13035152 - (98 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237562981) (start := Fc 8192 118780698)
    (left := l) (right := 98) (by decide) hq leq rank237562980.ge h (readRow c199 16)

private theorem w43 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118781580 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237564457 := by decide) :
    13035235 - (78 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237564457) (start := Fc 8192 118781580)
    (left := l) (right := 78) (by decide) hq leq rank237564456.ge h (readRow c200 4)

private theorem w44 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118782363 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237566473 := by decide) :
    13035363 - (121 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237566473) (start := Fc 8192 118782363)
    (left := l) (right := 121) (by decide) hq leq rank237566472.ge h (readRow c201 7)

private theorem w45 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118783515 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237568723 := by decide) :
    13035473 - (93 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237568723) (start := Fc 8192 118783515)
    (left := l) (right := 93) (by decide) hq leq rank237568722.ge h (readRow c202 6)

private theorem w46 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118784505 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237570325 := by decide) :
    13035566 - (92 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237570325) (start := Fc 8192 118784505)
    (left := l) (right := 92) (by decide) hq leq rank237570324.ge h (readRow c203 10)

private theorem w47 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 118785342 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 237571549 := by decide) :
    13035616 - (39 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 237571549) (start := Fc 8192 118785342)
    (left := l) (right := 39) (by decide) hq leq rank237571548.ge h (readRow c204 5)

private theorem w48 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 122529758 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 249968471 := by decide) :
    13677714 - (288047 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 249968471) (start := Fc 8192 122529758)
    (left := l) (right := 288047) (by decide) hq leq rank249968470.ge h (readRow c209 0)

private theorem w49 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 129328167 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 264129228 := by decide) :
    14408830 - (321565 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 264129228) (start := Fc 8192 129328167)
    (left := l) (right := 321565) (by decide) hq leq rank264129227.ge h (readRow c215 0)

private theorem w50 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 135955348 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 278020432 := by decide) :
    15124318 - (360082 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 278020432) (start := Fc 8192 135955348)
    (left := l) (right := 360082) (by decide) hq leq rank278020431.ge h (readRow c221 0)

private theorem w51 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 142386573 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 291614704 := by decide) :
    15822332 - (403489 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 291614704) (start := Fc 8192 142386573)
    (left := l) (right := 403489) (by decide) hq leq rank291614703.ge h (readRow c228 0)

private theorem w52 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 148605339 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 304876970 := by decide) :
    16502082 - (452811 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 304876970) (start := Fc 8192 148605339)
    (left := l) (right := 452811) (by decide) hq leq rank304876969.ge h (readRow c236 0)

private theorem w53 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 154594405 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 317792220 := by decide) :
    17162633 - (508694 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 317792220) (start := Fc 8192 154594405)
    (left := l) (right := 508694) (by decide) hq leq rank317792219.ge h (readRow c245 0)

private theorem w54 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 160338751 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 330342689 := by decide) :
    17802763 - (572071 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 330342689) (start := Fc 8192 160338751)
    (left := l) (right := 572071) (by decide) hq leq rank330342688.ge h (readRow c255 0)

private theorem w55 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 274056250 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 558942443 := by decide) :
    29289789 - (650808 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 558942443) (start := Fc 8192 274056250)
    (left := l) (right := 650808) (by decide) hq leq rank558942442.ge h (readRow c266 1)

private theorem w56 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 280304799 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 568393423 := by decide) :
    29758692 - (467595 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 568393423) (start := Fc 8192 280304799)
    (left := l) (right := 467595) (by decide) hq leq rank568393422.ge h (readRow c274 1)

private theorem w57 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 284789274 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 575012567 := by decide) :
    30086937 - (326598 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 575012567) (start := Fc 8192 284789274)
    (left := l) (right := 326598) (by decide) hq leq rank575012566.ge h (readRow c280 1)

private theorem w58 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 287952232 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 579640093 := by decide) :
    30316350 - (224606 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 579640093) (start := Fc 8192 287952232)
    (left := l) (right := 224606) (by decide) hq leq rank579640092.ge h (readRow c284 1)

private theorem w59 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 290131656 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 582868459 := by decide) :
    30476350 - (156710 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 582868459) (start := Fc 8192 290131656)
    (left := l) (right := 156710) (by decide) hq leq rank582868458.ge h (readRow c287 1)

private theorem w60 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 291651656 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 585127122 := by decide) :
    30588171 - (109695 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 585127122) (start := Fc 8192 291651656)
    (left := l) (right := 109695) (by decide) hq leq rank585127121.ge h (readRow c289 3)

private theorem w61 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 292713955 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 586683222 := by decide) :
    30665262 - (75507 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 586683222) (start := Fc 8192 292713955)
    (left := l) (right := 75507) (by decide) hq leq rank586683221.ge h (readRow c291 1)

private theorem w62 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 293446320 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 587763866 := by decide) :
    30718699 - (52429 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 587763866) (start := Fc 8192 293446320)
    (left := l) (right := 52429) (by decide) hq leq rank587763865.ge h (readRow c292 15)

private theorem w63 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 293953971 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 588505208 := by decide) :
    30755347 - (35826 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 588505208) (start := Fc 8192 293953971)
    (left := l) (right := 35826) (by decide) hq leq rank588505207.ge h (readRow c293 14)

private theorem w64 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294302127 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 589008974 := by decide) :
    30780275 - (24435 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589008974) (start := Fc 8192 294302127)
    (left := l) (right := 24435) (by decide) hq leq rank589008973.ge h (readRow c294 15)

private theorem w65 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294538943 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 589370734 := by decide) :
    30798242 - (17587 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589370734) (start := Fc 8192 294538943)
    (left := l) (right := 17587) (by decide) hq leq rank589370733.ge h (readRow c295 14)

private theorem w66 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294709630 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 589625030 := by decide) :
    30810849 - (12336 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589625030) (start := Fc 8192 294709630)
    (left := l) (right := 12336) (by decide) hq leq rank589625029.ge h (readRow c296 14)

private theorem w67 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294829396 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 589801407 := by decide) :
    30819603 - (8583 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589801407) (start := Fc 8192 294829396)
    (left := l) (right := 8583) (by decide) hq leq rank589801406.ge h (readRow c297 14)

private theorem w68 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294912559 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 589929638 := by decide) :
    30826029 - (6357 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 589929638) (start := Fc 8192 294912559)
    (left := l) (right := 6357) (by decide) hq leq rank589929637.ge h (readRow c298 17)

private theorem w69 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 294973606 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590022738 := by decide) :
    30830676 - (4535 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590022738) (start := Fc 8192 294973606)
    (left := l) (right := 4535) (by decide) hq leq rank590022737.ge h (readRow c299 13)

private theorem w70 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295017753 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590088060 := by decide) :
    30833913 - (3180 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590088060) (start := Fc 8192 295017753)
    (left := l) (right := 3180) (by decide) hq leq rank590088059.ge h (readRow c300 16)

private theorem w71 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295048504 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590138752 := by decide) :
    30836402 - (2476 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590138752) (start := Fc 8192 295048504)
    (left := l) (right := 2476) (by decide) hq leq rank590138751.ge h (readRow c301 31)

private theorem w72 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295072150 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590171128 := by decide) :
    30838010 - (1601 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590171128) (start := Fc 8192 295072150)
    (left := l) (right := 1601) (by decide) hq leq rank590171127.ge h (readRow c302 27)

private theorem w73 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295087426 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590190261 := by decide) :
    30838962 - (940 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590190261) (start := Fc 8192 295087426)
    (left := l) (right := 940) (by decide) hq leq rank590190260.ge h (readRow c303 16)

private theorem w74 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295096470 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590203086 := by decide) :
    30839590 - (609 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590203086) (start := Fc 8192 295096470)
    (left := l) (right := 609) (by decide) hq leq rank590203085.ge h (readRow c304 11)

private theorem w75 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295102436 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590213384 := by decide) :
    30840115 - (509 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590213384) (start := Fc 8192 295102436)
    (left := l) (right := 509) (by decide) hq leq rank590213383.ge h (readRow c305 11)

private theorem w76 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295107423 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590220585 := by decide) :
    30840488 - (367 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590220585) (start := Fc 8192 295107423)
    (left := l) (right := 367) (by decide) hq leq rank590220584.ge h (readRow c306 9)

private theorem w77 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295110967 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590227691 := by decide) :
    30840829 - (338 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590227691) (start := Fc 8192 295110967)
    (left := l) (right := 338) (by decide) hq leq rank590227690.ge h (readRow c307 22)

private theorem w78 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295114206 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590231643 := by decide) :
    30841018 - (180 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590231643) (start := Fc 8192 295114206)
    (left := l) (right := 180) (by decide) hq leq rank590231642.ge h (readRow c308 12)

private theorem w79 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295116002 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590233695 := by decide) :
    30841121 - (99 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590233695) (start := Fc 8192 295116002)
    (left := l) (right := 99) (by decide) hq leq rank590233694.ge h (readRow c309 10)

private theorem w80 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295116980 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590235158 := by decide) :
    30841202 - (77 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590235158) (start := Fc 8192 295116980)
    (left := l) (right := 77) (by decide) hq leq rank590235157.ge h (readRow c310 15)

private theorem w81 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295117712 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590236716 := by decide) :
    30841279 - (76 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590236716) (start := Fc 8192 295117712)
    (left := l) (right := 76) (by decide) hq leq rank590236715.ge h (readRow c311 9)

private theorem w82 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295118481 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590237438 := by decide) :
    30841307 - (26 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590237438) (start := Fc 8192 295118481)
    (left := l) (right := 26) (by decide) hq leq rank590237437.ge h (readRow c312 8)

private theorem w83 (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 295118766 + l)
    (hq : 8192 ≤ q := by decide) (leq : q ≤ 590237762 := by decide) :
    30841326 - (16 - l) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (b := 590237762) (start := Fc 8192 295118766)
    (left := l) (right := 16) (by decide) hq leq rank590237761.ge h (readRow c313 0)

private def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]

private theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨later 286167 rank286166,
   later 685063 rank685062,
   early 1173174 89964 (readRow c1 0),
   early 1742022 130012 (readRow c1 2),
   early 2382790 174094 (readRow c2 0),
   early 3088102 221677 (readRow c2 2),
   early 3849430 272259 (readRow c3 1),
   early 4658742 325219 (readRow c4 1),
   early 5506102 380169 (readRow c5 0),
   early 6385302 436451 (readRow c6 0),
   early 7285814 493732 (readRow c6 2),
   early 8202310 551433 (readRow c7 0),
   early 9125526 609214 (readRow c8 1),
   early 10050022 666684 (readRow c9 1),
   early 10969542 723629 (readRow c10 0),
   early 11880662 779704 (readRow c11 0),
   early 12777862 834713 (readRow c12 0),
   early 13658006 888239 (readRow c13 0),
   early 14514422 940306 (readRow c13 2),
   early 15347494 990694 (readRow c14 0),
   early 16153702 1039327 (readRow c15 0),
   early 16931830 1086127 (readRow c16 1),
   early 17680630 1131164 (readRow c16 3),
   early 18401222 1174263 (readRow c17 0),
   early 19090806 1215424 (readRow c18 0),
   early 19749382 1254613 (readRow c18 1),
   early 20376406 1291936 (readRow c19 0),
   early 20973574 1327331 (readRow c20 0),
   early 21539894 1360912 (readRow c20 1),
   early 22077190 1392820 (readRow c21 0),
   early 22587718 1422861 (readRow c21 1),
   early 23068374 1451270 (readRow c21 2),
   early 23522918 1478030 (readRow c22 0),
   early 23951078 1503221 (readRow c22 1),
   early 24354134 1526986 (readRow c23 0),
   early 24734374 1549380 (readRow c23 1),
   early 25092678 1570354 (readRow c23 3),
   early 25428262 1589913 (readRow c24 0),
   early 25741206 1608282 (readRow c24 1),
   early 26035110 1625541 (readRow c24 2),
   early 26311254 1641672 (readRow c25 0),
   early 26569350 1656863 (readRow c25 1),
   early 26812406 1671019 (readRow c25 2),
   early 27038902 1684294 (readRow c25 3),
   early 27251302 1696720 (readRow c25 5),
   early 27450118 1708320 (readRow c26 0),
   early 27635718 1719181 (readRow c26 1),
   early 27809494 1729309 (readRow c26 3),
   early 27971542 1738772 (readRow c26 4),
   early 28122950 1747569 (readRow c26 5),
   early 28263702 1755788 (readRow c26 6),
   early 28395206 1763466 (readRow c27 0),
   early 28518054 1770647 (readRow c27 1),
   early 28632950 1777346 (readRow c27 2),
   early 28740134 1783574 (readRow c27 3),
   early 28839782 1789313 (readRow c27 4),
   early 28931606 1794693 (readRow c27 5),
   early 29017686 1799677 (readRow c27 6),
   early 29097430 1804296 (readRow c27 7),
   early 29171334 1808562 (readRow c27 8),
   early 29239590 1812495 (readRow c27 9),
   early 29302518 1816213 (readRow c27 10),
   early 29362006 1819730 (readRow c28 0),
   early 29418278 1822959 (readRow c28 1),
   early 29469942 1825912 (readRow c28 2),
   early 29517190 1828666 (readRow c28 3),
   early 29561254 1831230 (readRow c28 4),
   early 29602278 1833629 (readRow c28 5),
   early 29640662 1835850 (readRow c28 6),
   early 29676198 1837932 (readRow c28 7),
   early 29709510 1839880 (readRow c28 8),
   early 29740678 1841732 (readRow c28 9),
   early 29770310 1843381 (readRow c28 10),
   early 29796694 1844902 (readRow c28 11),
   early 29821030 1846303 (readRow c28 12),
   early 29843446 1847609 (readRow c28 13),
   early 29864342 1848868 (readRow c28 14),
   early 29884486 1850056 (readRow c28 15),
   early 29903494 1851174 (readRow c28 16),
   early 29921382 1852207 (readRow c28 17),
   early 29937910 1853181 (readRow c28 18),
   early 29953494 1854124 (readRow c28 19),
   early 29968582 1854985 (readRow c28 20),
   early 29982358 1855783 (readRow c28 21),
   early 29995126 1856546 (readRow c28 22),
   early 30007334 1857266 (readRow c28 23),
   early 30018854 1857955 (readRow c28 24),
   early 30029878 1858593 (readRow c28 25),
   early 30040086 1859184 (readRow c28 26),
   early 30049542 1859737 (readRow c28 27),
   early 30058390 1860244 (readRow c28 28),
   early 30066502 1860723 (readRow c28 29),
   early 30074166 1861167 (readRow c28 30),
   early 30081270 1861595 (readRow c28 31),
   early 30088118 1862018 (readRow c28 32),
   early 30094886 1862406 (readRow c28 33),
   early 30101094 1862756 (readRow c28 34),
   early 30106694 1863069 (readRow c28 35),
   early 30111702 1863357 (readRow c28 36),
   early 30116310 1863610 (readRow c28 37),
   early 30120358 1863864 (readRow c28 38),
   early 30124422 1864085 (readRow c28 39),
   early 30127958 1864301 (readRow c28 40),
   early 30131414 1864513 (readRow c28 41),
   early 30134806 1864716 (readRow c28 42),
   early 30138054 1864905 (readRow c28 43),
   early 30141078 1865072 (readRow c28 44),
   early 30143750 1865247 (readRow c28 45),
   early 30146550 1865417 (readRow c28 46),
   early 30149270 1865582 (readRow c28 47),
   early 30151910 1865726 (readRow c28 48),
   early 30154214 1865855 (readRow c28 49),
   early 30156278 1865971 (readRow c28 50),
   early 30158134 1866090 (readRow c28 51),
   early 30160038 1866193 (readRow c28 52),
   early 30161686 1866279 (readRow c28 53),
   early 30163062 1866355 (readRow c28 54),
   early 30164278 1866422 (readRow c28 55),
   early 30165350 1866478 (readRow c28 56),
   early 30166246 1866526 (readRow c28 57),
   early 30167014 1866573 (readRow c28 58),
   early 30167766 1866618 (readRow c28 59),
   early 30168486 1866657 (readRow c28 60),
   early 30169110 1866684 (readRow c28 61),
   early 30169542 1866716 (readRow c28 62),
   early 30170054 1866749 (readRow c28 63),
   early 30170582 1866780 (readRow c28 64),
   early 30171078 1866807 (readRow c28 65),
   early 30171510 1866834 (readRow c28 66),
   early 30171942 1866859 (readRow c28 67),
   early 30172342 1866887 (readRow c28 68),
   early 30172790 1866917 (readRow c28 69),
   early 30173270 1866934 (readRow c28 70),
   early 30173542 1866949 (readRow c28 71),
   early 30173782 1866967 (readRow c28 72),
   early 30174070 1866987 (readRow c28 73),
   early 30174390 1867006 (readRow c28 74),
   early 30174694 1867025 (readRow c28 75),
   early 30174998 1867039 (readRow c28 76),
   early 30175222 1867052 (readRow c28 77),
   early 30175430 1867064 (readRow c28 78),
   early 30175622 1867072 (readRow c28 79),
   early 30175750 1867080 (readRow c28 80),
   early 30175878 1867088 (readRow c28 81),
   early 30176006 1867097 (readRow c28 82),
   early 30176150 1867108 (readRow c28 83),
   early 30176326 1867115 (readRow c28 84),
   early 30176438 1867125 (readRow c28 85),
   early 30176598 1867137 (readRow c28 86),
   early 30176790 1867149 (readRow c28 87),
   early 30176982 1867156 (readRow c28 88),
   early 30177094 1867163 (readRow c28 89),
   early 30177206 1867168 (readRow c28 90),
   early 30177286 1867174 (readRow c28 91),
   early 30177382 1867178 (readRow c28 92),
   early 30177446 1867182 (readRow c28 93),
   early 30177510 1867190 (readRow c28 94),
   early 30177638 1867200 (readRow c28 95),
   early 30177798 1867209 (readRow c28 96),
   early 30177942 1867217 (readRow c28 97),
   early 30178070 1867225 (readRow c28 98),
   early 30178198 1867228 (readRow c28 99),
   early 30178246 1867230 (readRow c28 100),
   early 30178278 1867232 (readRow c28 101),
   early 30178310 1867234 (readRow c28 102),
   early 30178342 1867236 (readRow c28 103),
   early 30178374 1867238 (readRow c28 104),
   early 30178406 1867240 (readRow c28 105),
   early 30178438 1867243 (readRow c28 106),
   early 30178486 1867248 (readRow c28 107),
   early 30178566 1867253 (readRow c28 108),
   early 30178646 1867258 (readRow c28 109),
   early 30178726 1867264 (readRow c28 110),
   early 30178822 1867271 (readRow c28 111),
   early 30178934 1867277 (readRow c28 112),
   early 30179030 1867281 (readRow c28 113),
   early 30179094 1867283 (readRow c28 114),
   early 30179126 1867285 (readRow c28 115),
   early 30179158 1867288 (readRow c28 116),
   early 30179206 1867291 (readRow c28 117),
   early 30179254 1867292 (readRow c28 118),
   early 30179270 1867293 (readRow c28 119),
   early 30179286 1867294 (readRow c28 120), trivial⟩

theorem slope16 : 1868322 ≤ (step 16)^[850] 1 :=
  certified values16 (fromRanks 16 values16 (by decide +kernel) (allRanks_sound counts16))
    (by decide +kernel) (by decide +kernel)

private def values17 : List ℕ := [121734,261914,416751,583283,758756,940897,1127603,1316808,1506769,1696125,1883591,2067990,2248157,2423823,2594010,2758410,2916417,3068009,3212962,3351245,3482788,3607698,3725934,3837733,3943413,4013797,4080363,4143208,4202686,4259229,4312762,4363484,4411704,4457463,4500946,4542333,4581642,4619024,4654591,4688488,4721012,4752047,4781632,4809950,4836850,4862576,4887109,4910528,4932875,4954291,4974739,4994301,5013022,5030938,5048025,5064324,5079946,5094886,5109285,5123125,5136247,5148880,5160974,5172628,5183719,5194226,5204277,5213916,5223194,5232117,5240668,5248820,5256669,5264229,5271426,5278356,5285047,5291425,5297548,5303400,5309074,5314429,5319587,5324537,5329288,5333835,5338152,5342255,5346186,5349985,5353633,5357130,5360496,5363770,5366916,5369969,5372889,5375676,5378286,5380739,5383077,5385360,5387526,5389638,5391640,5393552,5395363,5397130,5398841,5400499,5402074,5403554,5405013,5406408,5407763,5409046,5410281,5411443,5412546,5413627,5414644,5415624,5416567,5417467,5418292,5419084,5419848,5420596,5421320,5422012,5422656,5423251,5423824,5424394,5424942,5425472,5425977,5426461,5426920,5427362,5427799,5428220,5428624,5429021,5429410,5429790,5430175,5430535,5430883,5431216,5431534,5431833,5432099,5432342,5432593,5432838,5433073,5433300,5433502,5433691,5433873,5434042,5434209,5434362,5434515,5434651,5434780,5434909,5435040,5435170,5435293,5435401,5435508,5435608,5435691,5435782,5435861,5435948,5436027,5436108,5436184,5436263,5436358,5436459,5436555,5436656,5436752,5436849,5436944,5437039,5437129,5437211,5437284,5437356,5437425,5437490,5437552,5437613,5437673,5437730,5437775,5437816,5437851,5437893,5437930,5437967,5438010,5438049,5438082,5438123,5438160,5438201,5438231,5438270,5438312,5438367,5438417,5438474,5438530,5438582,5438634,5438679,5438723,5438763,5438802,5438842,5438884,5438924,5438967,5439011,5439048,5439080,5439109,5439138,5439172,5439205,5439242,5439272,5439294,5439318,5439342,5439369,5439396,5439423,5439450,5439476,5439501,5439526,5439549,5439575,5439601,5439630,5439653,5439677,5439696,5439716,5439728,5439739,5439749,5439758,5439765,5439773,5439782,5439786,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439809,5439811,5439814,5439818,5439821,5439822,5439823,5439825,5439828,5439829,5439830,5439831]

private theorem counts17 : AllRanks (requirements 17 1 values17) :=
  ⟨early 1608331 120706 (readRow c1 1),
   early 3677792 260886 (readRow c3 0),
   early 6060852 415723 (readRow c5 1),
   early 8693081 582255 (readRow c8 0),
   early 11524125 757728 (readRow c10 2),
   early 14507166 939869 (readRow c13 1),
   early 17603563 1126575 (readRow c16 2),
   early 20777565 1315780 (readRow c19 1),
   early 23994050 1505741 (readRow c22 2),
   early 27223387 1695097 (readRow c25 4),
   early 30442439 1882563 (readRow c29 0),
   later 33629362 rank33629361,
   later 36764145 rank36764144,
   later 39826984 rank39826983,
   early 42813305 2592982 (readRow c40 0),
   early 45706484 2757382 (readRow c43 0),
   early 48501284 2915389 (readRow c46 0),
   later 51187404 rank51187403,
   early 53764467 3211934 (readRow c51 0),
   early 56228668 3350217 (readRow c53 0),
   early 58579479 3481760 (readRow c55 0),
   early 60815710 3606670 (readRow c57 0),
   early 62939180 3724906 (readRow c60 0),
   early 64949192 3836705 (readRow c61 0),
   early 66849775 3942385 (readRow c63 1),
   w1 68646336 24746 (readRow c64 0),
   w1 69842864 91312 (readRow c65 0),
   w1 70974486 154157 (readRow c66 0),
   w1 72042851 213635 (readRow c67 0),
   w1 73053977 270178 (readRow c68 0),
   w1 74015208 323711 (readRow c69 0),
   w1 74925269 374433 (readRow c70 1),
   w1 75787543 422653 (readRow c71 0),
   w1 76607283 468412 (readRow c72 0),
   w1 77385186 511895 (readRow c72 1),
   w1 78124397 553282 (readRow c73 0),
   w1 78827976 592591 (readRow c74 0),
   w1 79496229 629973 (readRow c74 1),
   w1 80131723 665540 (readRow c75 0),
   w1 80736362 699437 (readRow c75 1),
   w1 81312611 731961 (readRow c76 1),
   w1 81865519 762996 (readRow c77 0),
   w1 82393114 792581 (readRow c77 1),
   w1 82896059 820899 (readRow c78 0),
   w1 83377465 847799 (readRow c78 1),
   w1 83834765 873525 (readRow c78 2),
   w1 84272107 898058 (readRow c79 0),
   w1 84689168 921477 (readRow c79 1),
   w1 85087291 943824 (readRow c80 0),
   w1 85467190 965240 (readRow c80 1),
   w1 85831262 985688 (readRow c80 2),
   w1 86178878 1005250 (readRow c81 0),
   w1 86511432 1023971 (readRow c81 1),
   w1 86829689 1041887 (readRow c81 2),
   w1 87134261 1058974 (readRow c82 0),
   w1 87424740 1075273 (readRow c82 1),
   w1 87701823 1090895 (readRow c82 2),
   w1 87967397 1105835 (readRow c82 4),
   w1 88221377 1120234 (readRow c83 0),
   w1 88466160 1134074 (readRow c83 1),
   w1 88701440 1147196 (readRow c83 2),
   w1 88924514 1159829 (readRow c83 3),
   w1 89139275 1171923 (readRow c83 4),
   w1 89344873 1183577 (readRow c84 0),
   w1 89542991 1194668 (readRow c84 1),
   w1 89731538 1205175 (readRow c84 2),
   w1 89910157 1215226 (readRow c84 3),
   w1 90081024 1224865 (readRow c84 4),
   w1 90244887 1234143 (readRow c85 0),
   w1 90402613 1243066 (readRow c85 1),
   w1 90554304 1251617 (readRow c85 2),
   w1 90699671 1259769 (readRow c85 3),
   w1 90838255 1267618 (readRow c85 5),
   w1 90971688 1275178 (readRow c85 6),
   w1 91100208 1282375 (readRow c85 7),
   w1 91222557 1289305 (readRow c85 8),
   w1 91340367 1295996 (readRow c86 0),
   w1 91454114 1302374 (readRow c86 1),
   w1 91562540 1308497 (readRow c86 2),
   w1 91666631 1314349 (readRow c86 3),
   w1 91766115 1320023 (readRow c86 4),
   w1 91862573 1325378 (readRow c86 5),
   w1 91953608 1330536 (readRow c86 6),
   w1 92041294 1335486 (readRow c86 7),
   w1 92125444 1340237 (readRow c86 8),
   w1 92206211 1344784 (readRow c86 9),
   w1 92283510 1349101 (readRow c86 10),
   w1 92356899 1353204 (readRow c87 0),
   w1 92426650 1357135 (readRow c87 1),
   w1 92493477 1360934 (readRow c87 2),
   w1 92558060 1364582 (readRow c87 3),
   w1 92620076 1368079 (readRow c87 4),
   w1 92679525 1371445 (readRow c87 5),
   w1 92736747 1374719 (readRow c87 6),
   w1 92792405 1377865 (readRow c87 7),
   w1 92845887 1380918 (readRow c87 8),
   w1 92897788 1383838 (readRow c87 9),
   w1 92947428 1386625 (readRow c87 10),
   w1 92994807 1389235 (readRow c87 11),
   w1 93039177 1391688 (readRow c87 12),
   w1 93080878 1394026 (readRow c87 13),
   w1 93120624 1396309 (readRow c87 14),
   w1 93159435 1398475 (readRow c87 15),
   w1 93196257 1400587 (readRow c87 16),
   w1 93232161 1402589 (readRow c87 17),
   w1 93266195 1404501 (readRow c87 18),
   w1 93298699 1406312 (readRow c87 19),
   w1 93329486 1408079 (readRow c87 20),
   w1 93359525 1409790 (readRow c87 21),
   w1 93388612 1411448 (readRow c88 0),
   w1 93416798 1413023 (readRow c88 1),
   w1 93443573 1414503 (readRow c88 2),
   w1 93468733 1415962 (readRow c88 3),
   w1 93493536 1417357 (readRow c88 4),
   w1 93517251 1418712 (readRow c88 5),
   w1 93540286 1419995 (readRow c88 6),
   w1 93562097 1421230 (readRow c88 7),
   w1 93583092 1422392 (readRow c88 8),
   w1 93602846 1423495 (readRow c88 9),
   w1 93621597 1424576 (readRow c88 10),
   w1 93639974 1425593 (readRow c88 11),
   w1 93657263 1426573 (readRow c88 12),
   w1 93673923 1427516 (readRow c88 13),
   w1 93689954 1428416 (readRow c88 14),
   w1 93705254 1429241 (readRow c88 15),
   w1 93719279 1430033 (readRow c88 16),
   w1 93732743 1430797 (readRow c88 17),
   w1 93745731 1431545 (readRow c88 18),
   w1 93758447 1432269 (readRow c88 19),
   w1 93770755 1432961 (readRow c88 20),
   w1 93782519 1433605 (readRow c88 21),
   w1 93793467 1434200 (readRow c88 22),
   w1 93803582 1434773 (readRow c88 23),
   w1 93813323 1435343 (readRow c88 24),
   w1 93823013 1435891 (readRow c88 25),
   w1 93832329 1436421 (readRow c88 26),
   w1 93841339 1436926 (readRow c88 27),
   w1 93849924 1437410 (readRow c88 28),
   w1 93858152 1437869 (readRow c88 29),
   w1 93865955 1438311 (readRow c88 30),
   w1 93873469 1438748 (readRow c88 31),
   w1 93880898 1439169 (readRow c88 32),
   w1 93888055 1439573 (readRow c88 33),
   w1 93894923 1439970 (readRow c88 34),
   w1 93901672 1440359 (readRow c88 35),
   w1 93908285 1440739 (readRow c88 36),
   w1 93914745 1441124 (readRow c88 37),
   w1 93921290 1441484 (readRow c88 38),
   w1 93927410 1441832 (readRow c88 39),
   w1 93933326 1442165 (readRow c88 40),
   w1 93938987 1442483 (readRow c88 41),
   w1 93944393 1442782 (readRow c88 42),
   w1 93949476 1443048 (readRow c88 43),
   w1 93953998 1443291 (readRow c88 44),
   w1 93958129 1443542 (readRow c88 45),
   w1 93962396 1443787 (readRow c88 46),
   w1 93966561 1444022 (readRow c88 47),
   w1 93970556 1444249 (readRow c88 48),
   w1 93974415 1444451 (readRow c88 49),
   w1 93977849 1444640 (readRow c88 50),
   w1 93981062 1444822 (readRow c88 51),
   w1 93984156 1444991 (readRow c88 52),
   w1 93987029 1445158 (readRow c88 53),
   w1 93989868 1445311 (readRow c88 54),
   w1 93992469 1445464 (readRow c88 55),
   w1 93995070 1445600 (readRow c88 56),
   w1 93997382 1445729 (readRow c88 57),
   w1 93999575 1445858 (readRow c88 58),
   w1 94001768 1445989 (readRow c88 59),
   w1 94003995 1446119 (readRow c88 60),
   w1 94006205 1446242 (readRow c88 61),
   w1 94008296 1446350 (readRow c88 62),
   w1 94010132 1446457 (readRow c88 63),
   w1 94011951 1446557 (readRow c88 64),
   w1 94013651 1446640 (readRow c88 65),
   w1 94015062 1446731 (readRow c88 66),
   w1 94016609 1446810 (readRow c88 67),
   w1 94017952 1446897 (readRow c88 68),
   w1 94019431 1446976 (readRow c88 69),
   w1 94020774 1447057 (readRow c88 70),
   w1 94022151 1447133 (readRow c88 71),
   w1 94023443 1447212 (readRow c88 72),
   w1 94024786 1447307 (readRow c88 73),
   w1 94026401 1447408 (readRow c88 74),
   w1 94028118 1447504 (readRow c88 75),
   w1 94029750 1447605 (readRow c88 76),
   w1 94031467 1447701 (readRow c88 77),
   w1 94033099 1447798 (readRow c88 78),
   w1 94034748 1447893 (readRow c88 79),
   w1 94036363 1447988 (readRow c88 80),
   w1 94037978 1448078 (readRow c88 81),
   w1 94039508 1448160 (readRow c88 82),
   w1 94040902 1448233 (readRow c88 83),
   w1 94042143 1448305 (readRow c88 84),
   w1 94043367 1448374 (readRow c88 85),
   w1 94044540 1448439 (readRow c88 86),
   w1 94045645 1448501 (readRow c88 87),
   w1 94046699 1448562 (readRow c88 88),
   w1 94047736 1448622 (readRow c88 89),
   w1 94048756 1448679 (readRow c88 90),
   w1 94049725 1448724 (readRow c88 91),
   w1 94050490 1448765 (readRow c88 92),
   w1 94051187 1448800 (readRow c88 93),
   w1 94051782 1448842 (readRow c88 94),
   w1 94052496 1448879 (readRow c88 95),
   w1 94053125 1448916 (readRow c88 96),
   w1 94053754 1448959 (readRow c88 97),
   w1 94054485 1448998 (readRow c88 98),
   w1 94055148 1449031 (readRow c88 99),
   w1 94055709 1449072 (readRow c88 100),
   w1 94056406 1449109 (readRow c88 101),
   w1 94057035 1449150 (readRow c88 102),
   w1 94057732 1449180 (readRow c88 103),
   w1 94058242 1449219 (readRow c88 104),
   w1 94058905 1449261 (readRow c88 105),
   w1 94059619 1449316 (readRow c88 106),
   w1 94060554 1449366 (readRow c88 107),
   w1 94061404 1449423 (readRow c88 108),
   w1 94062373 1449479 (readRow c88 109),
   w1 94063325 1449531 (readRow c88 110),
   w1 94064209 1449583 (readRow c88 111),
   w1 94065093 1449628 (readRow c88 112),
   w1 94065858 1449672 (readRow c88 113),
   w1 94066606 1449712 (readRow c88 114),
   w1 94067286 1449751 (readRow c88 115),
   w1 94067949 1449791 (readRow c88 116),
   w1 94068629 1449833 (readRow c88 117),
   w1 94069343 1449873 (readRow c88 118),
   w1 94070023 1449916 (readRow c88 119),
   w1 94070754 1449960 (readRow c88 120),
   w1 94071502 1449997 (readRow c88 121),
   w1 94072131 1450029 (readRow c88 122),
   w1 94072675 1450058 (readRow c88 123),
   w1 94073168 1450087 (readRow c88 124),
   w1 94073661 1450121 (readRow c88 125),
   w1 94074239 1450154 (readRow c88 126),
   w1 94074800 1450191 (readRow c88 127),
   w1 94075429 1450221 (readRow c88 128),
   w1 94075939 1450243 (readRow c88 129),
   w1 94076313 1450267 (readRow c88 130),
   w1 94076721 1450291 (readRow c88 131),
   w1 94077129 1450318 (readRow c88 132),
   w1 94077588 1450345 (readRow c88 133),
   w1 94078047 1450372 (readRow c88 134),
   w1 94078506 1450399 (readRow c88 135),
   w1 94078965 1450425 (readRow c88 136),
   w1 94079407 1450450 (readRow c88 137),
   w1 94079832 1450475 (readRow c88 138),
   w1 94080257 1450498 (readRow c88 139),
   w1 94080648 1450524 (readRow c88 140),
   w1 94081090 1450550 (readRow c88 141),
   w1 94081532 1450579 (readRow c88 142),
   w1 94082025 1450602 (readRow c88 143),
   w1 94082416 1450626 (readRow c88 144),
   w1 94082824 1450645 (readRow c88 145),
   w1 94083147 1450665 (readRow c88 146),
   w1 94083487 1450677 (readRow c88 147),
   w1 94083691 1450688 (readRow c88 148),
   w1 94083878 1450698 (readRow c88 149),
   w1 94084048 1450707 (readRow c88 150),
   w1 94084201 1450714 (readRow c88 151),
   w1 94084320 1450722 (readRow c88 152),
   w1 94084456 1450731 (readRow c88 153),
   w1 94084609 1450735 (readRow c88 154),
   w1 94084677 1450738 (readRow c88 155),
   w1 94084728 1450741 (readRow c88 156),
   w1 94084779 1450743 (readRow c88 157),
   w1 94084813 1450745 (readRow c88 158),
   w1 94084847 1450746 (readRow c88 159),
   w1 94084864 1450748 (readRow c88 160),
   w1 94084898 1450751 (readRow c88 161),
   w1 94084949 1450755 (readRow c88 162),
   later 94085017 rank94085016,
   w2 94085051 0 (by simp),
   w2 94085068 2 (readRow c89 0),
   w2 94085102 5 (readRow c89 1),
   w2 94085153 9 (readRow c89 2),
   w2 94085221 12 (readRow c89 3),
   w2 94085272 13 (readRow c89 4),
   w2 94085289 14 (readRow c89 5),
   w2 94085306 16 (readRow c89 6),
   w2 94085340 19 (readRow c89 7),
   w2 94085391 20 (readRow c89 8),
   w2 94085408 21 (readRow c89 9),
   w2 94085425 22 (readRow c89 10), trivial⟩

theorem slope17 : 5439831 ≤ (step 17)^[850] 1 :=
  certified values17 (fromRanks 17 values17 (by decide +kernel) (allRanks_sound counts17))
    (by decide +kernel) (by decide +kernel)

private def values18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,3989051,4352740,4719224,5089764,5446398,5809304,6162551,6505123,6836173,7155341,7466677,7761228,8043116,8312506,8568995,8813265,9023704,9242622,9449864,9645699,9834819,10028101,10210545,10383387,10546567,10684338,10828864,10964648,10982165,10984346,10986644,10989059,10991616,10994309,10997130,11000064,11003175,11006405,11009801,11013341,11017087,11020983,11025100,11029411,11033940,11038638,11043597,11048781,11054223,11059940,11065989,11072313,11078937,11085881,11093124,11100733,11108667,11117025,11125750,11134994,11144684,11154890,11165530,11176771,11188603,11200936,11213909,11227507,11241848,11256890,11272651,11289158,11306505,11324747,11343892,11364022,11385210,11407504,11430909,11455381,11481060,11508126,11536606,11566426,11597730,11630688,11665238,11701552,11739753,11779799,11822016,11866451,11913211,11962392,12014064,12068339,12125380,12175328,12175421,12175523,12175617,12175720,12175841,12175976,12176113,12176264,12176417,12176571,12176728,12176900,12177073,12177266,12177470,12177684,12177909,12178146,12178388,12178659,12178952,12179262,12179587,12179928,12180302,12180711,12181129,12181583,12182063,12182585,12183144,12183729,12184351,12185013,12185694,12186432,12187174,12187936,12188712,12189526,12190378,12191253,12192172,12193128,12194116,12195176,12196278,12197449,12198702,12199992,12201356,12202843,12204428,12206102,12207861,12209733,12211704,12213757,12215925,12218190,12220563,12223049,12225691,12228469,12231423,12234522,12237819,12241326,12245055,12248993,12253158,12257584,12262302,12267307,12272564,12278042,12283779,12289793,12296140,12302856,12309967,12317418,12325285,12333488,12342112,12351252,12360810,12370863,12381404,12392478,12404189,12416515,12429491,12443161,12457590,12472801,12488846,12505576,12523141,12541744,12561363,12582053,12603817,12626739,12650931,12674046,12683268,12693010,12703328,12714185,12725629,12737730,12750439,12763783,12777802,12792668,12808293,12813811,12819660,12825811,12832237,12838918,12846005,12853510,12861417,12869753,12878525,12887834,12895231,12895508,12895790,12896108,12896448,12896789,12897150,12897544,12897960,12898411,12898892,12899380,12899885,12900417,12900983,12901559,12902164,12902782,12903429,12904110,12904849,12905613,12906452,12907347,12908290,12909317,12910401,12911579,12912818,12914126,12915543,12916985,12918475,12920068,12921756,12923558,12925475,12927515,12929653,12931882,12934181,12936573,12939116,12941772,12944602,12947586,12950717,12954041,12957538,12961256,12965249,12969442,12972686,12974209,12975802,12977502,12979242,12981113,12983137,12985270,12987513,12989851,12992289,12994909,12995796,12996731,12997723,12998782,12999901,13001091,13002391,13003783,13005230,13006759,13008370,13010061,13010616,13011186,13011808,13012488,13013216,13013979,13014794,13015671,13016574,13017562,13018603,13019684,13020080,13020479,13020897,13021345,13021822,13022328,13022854,13023413,13024024,13024680,13025335,13025552,13025779,13026041,13026322,13026606,13026914,13027247,13027590,13027942,13028304,13028701,13029087,13029220,13029358,13029507,13029654,13029801,13029964,13030133,13030325,13030540,13030755,13030972,13031175,13031271,13031374,13031483,13031599,13031710,13031835,13031968,13032106,13032247,13032401,13032485,13032528,13032582,13032639,13032696,13032763,13032838,13032923,13033010,13033107,13033200,13033303,13033394,13033436,13033480,13033528,13033580,13033633,13033693,13033752,13033817,13033887,13033968,13034051,13034089,13034128,13034173,13034216,13034256,13034302,13034353,13034409,13034465,13034524,13034544,13034560,13034577,13034605,13034633,13034662,13034693,13034724,13034751,13034781,13034808,13034830,13034852,13034861,13034869,13034876,13034881,13034884,13034889,13034894,13034897,13034901,13034908,13034915,13034923,13034928,13034937,13034947,13034956,13034964,13034970,13034976,13034977,13034978,13034979,13034980,13034982,13034987,13034991,13034994,13034998,13035001,13035002,13035004,13035005,13035007,13035008,13035009,13035011,13035013,13035015,13035016,13035018,13035021,13035024,13035028,13035032,13035034,13035037,13035042,13035051,13035055,13035059,13035066,13035074,13035079,13035084,13035087,13035090,13035093,13035095,13035098,13035101,13035107,13035115,13035124,13035135,13035149,13035158,13035170,13035188,13035209,13035226,13035236,13035243,13035250,13035258,13035268,13035278,13035293,13035315,13035340,13035364,13035381,13035396,13035411,13035426,13035439,13035452,13035466,13035474,13035475,13035477,13035479,13035482,13035487,13035496,13035508,13035518,13035529,13035542,13035558,13035567,13035578,13035588,13035598,13035608,13035614,13035617]

private theorem counts18 : AllRanks (requirements 18 1 values18) :=
  ⟨early 2930496 211131 (readRow c2 1),
   early 6749340 459643 (readRow c6 1),
   early 11222556 739230 (readRow c10 1),
   early 16255122 1045435 (readRow c15 1),
   early 21766812 1374386 (readRow c20 2),
   early 27687930 1722187 (readRow c26 2),
   early 33948348 2085404 (readRow c32 1),
   early 40486254 2460435 (readRow c38 0),
   early 47236812 2844033 (readRow c45 0),
   early 54141576 3233120 (readRow c51 1),
   early 61145142 3625061 (readRow c58 0),
   w1 68200081 0 (by simp),
   w1 74733397 363689 (readRow c70 0),
   w1 81279799 730173 (readRow c76 0),
   w1 87876511 1100713 (readRow c82 3),
   w3 94546231 0 (by simp),
   w3 100965643 362906 (readRow c96 0),
   w4 107497951 194011 (readRow c101 0),
   w5 113856397 0 (by simp),
   w7 120022693 0 (by simp),
   w8 125981593 0 (by simp),
   w9 131726617 0 (by simp),
   w10 137330665 0 (by simp),
   w11 142632583 0 (by simp),
   w12 147706567 87106 (readRow c118 0),
   w13 152555587 0 (by simp),
   w14 157172389 0 (by simp),
   w15 161569249 59738 (readRow c127 0),
   w15 165357151 278656 (readRow c131 0),
   w16 169297675 0 (by simp),
   w17 173028031 0 (by simp),
   later 176553061 rank176289900,
   later 179957221 rank179957220,
   later 183436297 rank183436296,
   later 186720289 rank186720288,
   later 189831445 rank189831444,
   w19 192768685 0 (by simp),
   w19 195248563 144526 (readRow c145 0),
   w20 197850031 0 (by simp),
   later 200294143 rank198152034,
   w21 200609449 0 (by simp),
   w21 200648707 2298 (readRow c147 0),
   w21 200690071 4713 (readRow c147 1),
   w21 200733541 7270 (readRow c147 2),
   w21 200779567 9963 (readRow c147 3),
   w21 200828041 12784 (readRow c147 4),
   w21 200878819 15718 (readRow c147 5),
   w21 200931631 18829 (readRow c147 6),
   w21 200987629 22059 (readRow c147 7),
   w21 201045769 25455 (readRow c147 8),
   w21 201106897 28995 (readRow c147 9),
   w21 201170617 32741 (readRow c147 10),
   w21 201238045 36637 (readRow c147 11),
   w21 201308173 40754 (readRow c147 12),
   w21 201382279 45065 (readRow c147 13),
   w21 201459877 49594 (readRow c147 14),
   w21 201541399 54292 (readRow c147 15),
   w21 201625963 59251 (readRow c147 16),
   w21 201715225 64435 (readRow c148 0),
   w21 201808537 69877 (readRow c148 1),
   w21 201906493 75594 (readRow c148 2),
   w21 202009399 81643 (readRow c148 3),
   w21 202118281 87967 (readRow c148 4),
   w21 202232113 94591 (readRow c148 5),
   w21 202351345 101535 (readRow c148 6),
   w21 202476337 108778 (readRow c148 7),
   w21 202606711 116387 (readRow c148 8),
   w21 202743673 124321 (readRow c149 0),
   w21 202886485 132679 (readRow c149 1),
   w21 203036929 141404 (readRow c149 2),
   w21 203193979 150648 (readRow c149 3),
   w21 203360371 160338 (readRow c149 4),
   w21 203534791 170544 (readRow c149 5),
   w21 203718499 181184 (readRow c149 6),
   w21 203910019 192425 (readRow c150 0),
   w21 204112357 204257 (readRow c150 2),
   w21 204325333 216590 (readRow c150 3),
   w21 204547327 229563 (readRow c150 4),
   w21 204780841 243161 (readRow c150 5),
   w21 205025605 257502 (readRow c151 0),
   w21 205283743 272544 (readRow c151 1),
   w21 205554499 288305 (readRow c151 2),
   w21 205838197 304812 (readRow c151 3),
   w21 206135323 322159 (readRow c152 0),
   w21 206447569 340401 (readRow c152 1),
   w21 206775925 359546 (readRow c152 2),
   w21 207120535 379676 (readRow c153 0),
   w21 207482875 400864 (readRow c153 1),
   w21 207864259 423158 (readRow c153 2),
   w21 208265551 446563 (readRow c154 0),
   w21 208686841 471035 (readRow c154 1),
   w21 209127337 496714 (readRow c155 0),
   w21 209589559 523780 (readRow c155 1),
   w21 210076747 552260 (readRow c156 0),
   w21 210589387 582080 (readRow c156 1),
   w21 211126147 613384 (readRow c157 0),
   w21 211689619 646342 (readRow c157 1),
   w21 212282863 680892 (readRow c158 0),
   w21 212904763 717206 (readRow c158 1),
   w21 213558415 755407 (readRow c159 0),
   w21 214246033 795453 (readRow c160 0),
   w21 214966861 837670 (readRow c160 1),
   w21 215726767 882105 (readRow c161 0),
   w21 216526597 928865 (readRow c162 0),
   w21 217368277 978046 (readRow c162 2),
   w21 218253535 1029718 (readRow c163 0),
   w21 219183631 1083993 (readRow c164 0),
   w21 220160581 1141034 (readRow c165 0),
   later 221187319 rank221015415,
   w22 222086383 0 (by simp),
   w22 222088057 102 (readRow c167 0),
   w22 222089893 196 (readRow c167 1),
   w22 222091585 299 (readRow c167 2),
   w22 222093439 420 (readRow c167 3),
   w22 222095617 555 (readRow c167 4),
   w22 222098047 692 (readRow c167 5),
   w22 222100513 843 (readRow c167 6),
   w22 222103231 996 (readRow c167 7),
   w22 222105985 1150 (readRow c167 8),
   w22 222108757 1307 (readRow c167 9),
   w22 222111583 1479 (readRow c167 10),
   w22 222114679 1652 (readRow c167 11),
   w22 222117793 1845 (readRow c167 12),
   w22 222121267 2049 (readRow c167 13),
   w22 222124939 2263 (readRow c167 14),
   w22 222128791 2488 (readRow c167 15),
   w22 222132841 2725 (readRow c167 16),
   w22 222137107 2967 (readRow c167 17),
   w22 222141463 3238 (readRow c167 18),
   w22 222146341 3531 (readRow c167 19),
   w22 222151615 3841 (readRow c167 20),
   w22 222157195 4166 (readRow c167 21),
   w22 222163045 4507 (readRow c167 22),
   w22 222169183 4881 (readRow c167 23),
   w22 222175915 5290 (readRow c167 24),
   w22 222183277 5708 (readRow c167 25),
   w22 222190801 6162 (readRow c167 26),
   w22 222198973 6642 (readRow c167 27),
   w22 222207613 7164 (readRow c167 28),
   w22 222217009 7723 (readRow c167 29),
   w22 222227071 8308 (readRow c167 30),
   w22 222237601 8930 (readRow c167 31),
   w22 222248797 9592 (readRow c167 32),
   w22 222260713 10273 (readRow c167 33),
   w22 222272971 11011 (readRow c167 34),
   w22 222286255 11753 (readRow c167 35),
   w22 222299611 12515 (readRow c167 36),
   w22 222313327 13291 (readRow c167 37),
   w22 222327295 14105 (readRow c167 38),
   w22 222341947 14957 (readRow c167 39),
   w22 222357283 15832 (readRow c167 40),
   w22 222373033 16751 (readRow c167 41),
   w22 222389575 17707 (readRow c167 42),
   w22 222406783 18695 (readRow c167 43),
   w22 222424567 19755 (readRow c167 44),
   w22 222443647 20857 (readRow c167 45),
   w22 222463483 22028 (readRow c167 46),
   w22 222484561 23281 (readRow c167 47),
   w22 222507115 24571 (readRow c167 48),
   w22 222530335 25935 (readRow c167 49),
   w22 222554887 27422 (readRow c167 50),
   w22 222581653 29007 (readRow c167 51),
   w22 222610183 30681 (readRow c167 52),
   w22 222640315 32440 (readRow c167 53),
   w22 222671977 34312 (readRow c167 54),
   w22 222705673 36283 (readRow c167 55),
   w22 222741151 38336 (readRow c167 56),
   w22 222778105 40504 (readRow c167 57),
   w22 222817129 42769 (readRow c167 58),
   w22 222857899 45142 (readRow c167 59),
   w22 222900613 47628 (readRow c167 60),
   w22 222945361 50270 (readRow c167 61),
   w22 222992917 53048 (readRow c167 62),
   w22 223042921 56002 (readRow c167 63),
   w22 223096093 59101 (readRow c167 64),
   w22 223151875 62398 (readRow c168 0),
   w22 223211221 65905 (readRow c168 1),
   w22 223274347 69634 (readRow c168 2),
   w22 223341469 73572 (readRow c168 3),
   w22 223412353 77737 (readRow c168 4),
   w22 223487323 82163 (readRow c168 5),
   w22 223566991 86881 (readRow c168 6),
   w22 223651915 91886 (readRow c168 7),
   w22 223742005 97143 (readRow c168 8),
   w22 223836631 102621 (readRow c168 9),
   w22 223935235 108358 (readRow c168 10),
   w22 224038501 114372 (readRow c168 11),
   w22 224146753 120719 (readRow c168 12),
   w22 224260999 127435 (readRow c169 0),
   w22 224381887 134546 (readRow c169 1),
   w22 224509885 141997 (readRow c169 2),
   w22 224644003 149864 (readRow c169 3),
   w22 224785609 158067 (readRow c169 4),
   w22 224933263 166691 (readRow c169 5),
   w22 225088495 175831 (readRow c169 6),
   w22 225253015 185389 (readRow c170 0),
   w22 225425059 195442 (readRow c170 1),
   w22 225606013 205983 (readRow c170 2),
   w22 225795751 217057 (readRow c170 3),
   w22 225995083 228768 (readRow c170 4),
   w22 226205881 241094 (readRow c170 5),
   w22 226427749 254070 (readRow c171 0),
   w22 226661317 267740 (readRow c171 1),
   w22 226907377 282169 (readRow c171 2),
   w22 227167099 297380 (readRow c171 3),
   w22 227440897 313425 (readRow c172 0),
   w22 227729707 330155 (readRow c172 1),
   w22 228030847 347720 (readRow c172 2),
   w22 228347017 366323 (readRow c172 3),
   w22 228681871 385942 (readRow c173 0),
   w22 229035013 406632 (readRow c173 1),
   w22 229407433 428396 (readRow c173 2),
   w22 229799185 451318 (readRow c174 0),
   w22 230211781 475510 (readRow c174 1),
   later 230647237 rank230605566,
   w23 231063307 0 (by simp),
   w23 231229303 9742 (readRow c176 0),
   w23 231404659 20060 (readRow c176 1),
   w23 231590383 30917 (readRow c176 2),
   w23 231785809 42361 (readRow c176 3),
   w23 231991801 54462 (readRow c176 4),
   w23 232209619 67171 (readRow c177 0),
   w23 232438381 80515 (readRow c177 1),
   w23 232678573 94534 (readRow c177 2),
   w23 232930915 109400 (readRow c177 3),
   w23 233198503 125025 (readRow c178 0),
   w24 233479753 0 (by simp),
   w24 233579077 5849 (readRow c179 0),
   w24 233684359 12000 (readRow c179 1),
   w24 233795077 18426 (readRow c179 2),
   w24 233910745 25107 (readRow c179 3),
   w24 234031003 32194 (readRow c179 4),
   w24 234158569 39699 (readRow c179 5),
   w24 234293659 47606 (readRow c179 6),
   w24 234435985 55942 (readRow c179 7),
   w24 234586033 64714 (readRow c180 0),
   w24 234743929 74023 (readRow c180 1),
   later 234911491 rank234868542,
   w25 235044637 0 (by simp),
   w25 235049623 282 (readRow c181 0),
   w25 235054699 600 (readRow c181 1),
   w25 235060423 940 (readRow c181 2),
   w25 235066543 1281 (readRow c181 3),
   w25 235072681 1642 (readRow c181 4),
   w25 235079179 2036 (readRow c181 5),
   w25 235086271 2452 (readRow c181 6),
   w25 235093759 2903 (readRow c181 7),
   w25 235101877 3384 (readRow c181 8),
   w25 235110535 3872 (readRow c181 9),
   w25 235119319 4377 (readRow c181 10),
   w25 235128409 4909 (readRow c181 11),
   w25 235137985 5475 (readRow c181 12),
   w25 235148173 6051 (readRow c181 13),
   w25 235158541 6656 (readRow c181 14),
   w25 235169431 7274 (readRow c181 15),
   w25 235180555 7921 (readRow c181 16),
   w25 235192201 8602 (readRow c181 17),
   w25 235204459 9341 (readRow c181 18),
   w25 235217761 10105 (readRow c181 19),
   w25 235231513 10944 (readRow c181 20),
   w25 235246615 11839 (readRow c181 21),
   w25 235262725 12782 (readRow c181 22),
   w25 235279699 13809 (readRow c181 23),
   w25 235298185 14893 (readRow c181 24),
   w25 235317697 16071 (readRow c181 25),
   w25 235338901 17310 (readRow c181 26),
   w25 235361203 18618 (readRow c181 27),
   w25 235384747 20035 (readRow c181 28),
   w25 235410253 21477 (readRow c181 29),
   w25 235436209 22967 (readRow c181 30),
   w25 235463029 24560 (readRow c181 31),
   w25 235491703 26248 (readRow c181 32),
   w25 235522087 28050 (readRow c181 33),
   w25 235554523 29967 (readRow c181 34),
   w25 235589029 32007 (readRow c181 35),
   w25 235625749 34145 (readRow c181 36),
   w25 235664233 36374 (readRow c181 37),
   w25 235704355 38673 (readRow c181 38),
   w25 235745737 41065 (readRow c181 39),
   w25 235788793 43608 (readRow c181 40),
   w25 235834567 46264 (readRow c181 41),
   w25 235882375 49094 (readRow c181 42),
   w25 235933315 52078 (readRow c181 43),
   w25 235987027 55209 (readRow c181 44),
   w25 236043385 58533 (readRow c181 45),
   w25 236103217 62030 (readRow c182 0),
   w25 236166163 65748 (readRow c182 1),
   w25 236233087 69741 (readRow c182 2),
   w25 236304961 73934 (readRow c182 3),
   later 236380435 rank236360598,
   w26 236438827 0 (by simp),
   w26 236466241 1593 (readRow c183 0),
   w26 236494915 3293 (readRow c183 1),
   w26 236525515 5033 (readRow c183 2),
   w26 236556835 6904 (readRow c183 3),
   w26 236590513 8928 (readRow c183 4),
   w26 236626945 11061 (readRow c183 5),
   w26 236665339 13304 (readRow c183 6),
   w26 236705713 15642 (readRow c183 7),
   w26 236747797 18080 (readRow c183 8),
   w26 236791681 20700 (readRow c183 9),
   w27 236838841 0 (by simp),
   w27 236854807 935 (readRow c184 0),
   w27 236871637 1927 (readRow c184 1),
   w27 236889493 2986 (readRow c184 2),
   w27 236908555 4105 (readRow c184 3),
   w27 236928697 5295 (readRow c184 4),
   w27 236950117 6595 (readRow c184 5),
   w27 236973517 7987 (readRow c184 6),
   w27 236998573 9434 (readRow c184 7),
   w27 237024619 10963 (readRow c184 8),
   w27 237052141 12574 (readRow c184 9),
   w27 237081139 14265 (readRow c184 10),
   w28 237111577 0 (by simp),
   w28 237121567 570 (readRow c185 0),
   w28 237131827 1192 (readRow c185 1),
   w28 237143023 1872 (readRow c185 2),
   w28 237155263 2600 (readRow c185 3),
   w28 237168367 3363 (readRow c185 4),
   w28 237182101 4178 (readRow c185 5),
   w28 237196771 5055 (readRow c185 6),
   w28 237212557 5958 (readRow c185 7),
   w28 237228811 6946 (readRow c185 8),
   w28 237246595 7987 (readRow c185 9),
   w28 237265333 9068 (readRow c185 10),
   w29 237284791 0 (by simp),
   w29 237291919 399 (readRow c186 0),
   w29 237299101 817 (readRow c186 1),
   w29 237306625 1265 (readRow c186 2),
   w29 237314689 1742 (readRow c186 3),
   w29 237323275 2248 (readRow c186 4),
   w29 237332383 2774 (readRow c186 5),
   w29 237341851 3333 (readRow c186 6),
   w29 237351913 3944 (readRow c186 7),
   w29 237362911 4600 (readRow c186 8),
   w29 237374719 5255 (readRow c186 9),
   w30 237386509 0 (by simp),
   w30 237390415 227 (readRow c187 0),
   w30 237394501 489 (readRow c187 1),
   w30 237399217 770 (readRow c187 2),
   w30 237404275 1054 (readRow c187 3),
   w30 237409387 1362 (readRow c187 4),
   w30 237414931 1695 (readRow c187 5),
   w30 237420925 2038 (readRow c187 6),
   w30 237427099 2390 (readRow c187 7),
   w30 237433435 2752 (readRow c187 8),
   w30 237439951 3149 (readRow c187 9),
   later 237447097 rank237446772,
   w31 237454045 0 (by simp),
   w31 237456439 138 (readRow c188 0),
   w31 237458923 287 (readRow c188 1),
   w31 237461605 434 (readRow c188 2),
   w31 237464251 581 (readRow c188 3),
   w31 237466897 744 (readRow c188 4),
   w31 237469831 913 (readRow c188 5),
   w31 237472873 1105 (readRow c188 6),
   w31 237476329 1320 (readRow c188 7),
   w31 237480199 1535 (readRow c188 8),
   w31 237484069 1752 (readRow c188 9),
   later 237487975 rank237487380,
   w32 237491629 0 (by simp),
   w32 237493357 103 (readRow c189 0),
   w32 237495211 212 (readRow c189 1),
   w32 237497173 328 (readRow c189 2),
   w32 237499261 439 (readRow c189 3),
   w32 237501259 564 (readRow c189 4),
   w32 237503509 697 (readRow c189 5),
   w32 237505903 835 (readRow c189 6),
   w32 237508387 976 (readRow c189 7),
   w32 237510925 1130 (readRow c189 8),
   later 237513697 rank237512508,
   w33 237515209 0 (by simp),
   w33 237515983 54 (readRow c190 0),
   w33 237516955 111 (readRow c190 1),
   w33 237517981 168 (readRow c190 2),
   w33 237519007 235 (readRow c190 3),
   w33 237520213 310 (readRow c190 4),
   w33 237521563 395 (readRow c190 5),
   w33 237523093 482 (readRow c190 6),
   w33 237524659 579 (readRow c190 7),
   w33 237526405 672 (readRow c190 8),
   w33 237528079 775 (readRow c190 9),
   later 237529933 rank237529698,
   w34 237531571 0 (by simp),
   w34 237532327 44 (readRow c191 0),
   w34 237533119 92 (readRow c191 1),
   w34 237533983 144 (readRow c191 2),
   w34 237534919 197 (readRow c191 3),
   w34 237535873 257 (readRow c191 4),
   w34 237536953 316 (readRow c191 5),
   w34 237538015 381 (readRow c191 6),
   w34 237539185 451 (readRow c191 7),
   w34 237540445 532 (readRow c191 8),
   later 237541903 rank237541812,
   w35 237543397 0 (by simp),
   w35 237544081 39 (readRow c192 0),
   w35 237544783 84 (readRow c192 1),
   w35 237545593 127 (readRow c192 2),
   w35 237546367 167 (readRow c192 3),
   w35 237547087 213 (readRow c192 4),
   w35 237547915 264 (readRow c192 5),
   w35 237548833 320 (readRow c192 6),
   w35 237549841 376 (readRow c192 7),
   w35 237550849 435 (readRow c192 8),
   later 237551911 rank237551172,
   w36 237552271 0 (by simp),
   w36 237552559 17 (readRow c193 0),
   w36 237552865 45 (readRow c193 1),
   w36 237553369 73 (readRow c193 2),
   w36 237553873 102 (readRow c193 3),
   w36 237554395 133 (readRow c193 4),
   w36 237554953 164 (readRow c193 5),
   w36 237555511 191 (readRow c193 6),
   w36 237555997 221 (readRow c193 7),
   w36 237556537 248 (readRow c193 8),
   w36 237557023 270 (readRow c193 9),
   later 237557419 rank237557364,
   w37 237557815 0 (by simp),
   w37 237557977 8 (readRow c194 0),
   w37 237558121 15 (readRow c194 1),
   w37 237558247 20 (readRow c194 2),
   w37 237558337 23 (readRow c194 3),
   w37 237558391 28 (readRow c194 4),
   w37 237558481 33 (readRow c194 5),
   w37 237558571 36 (readRow c194 6),
   w37 237558625 40 (readRow c194 7),
   w37 237558697 47 (readRow c194 8),
   w37 237558823 54 (readRow c194 9),
   w37 237558949 62 (readRow c194 10),
   w37 237559093 67 (readRow c194 11),
   w37 237559183 76 (readRow c194 12),
   w37 237559345 86 (readRow c194 13),
   w37 237559525 95 (readRow c194 14),
   w37 237559687 103 (readRow c194 15),
   w37 237559831 109 (readRow c194 16),
   later 237559939 rank237559938,
   w38 237560047 0 (by simp),
   w38 237560065 1 (readRow c195 0),
   w38 237560083 2 (readRow c195 1),
   w38 237560101 3 (readRow c195 2),
   w38 237560119 5 (readRow c195 3),
   w38 237560155 10 (readRow c195 4),
   w38 237560245 14 (readRow c195 5),
   w38 237560317 17 (readRow c195 6),
   w38 237560371 21 (readRow c195 7),
   later 237560443 rank237560442,
   w39 237560497 0 (by simp),
   w39 237560515 2 (readRow c196 0),
   w39 237560551 3 (readRow c196 1),
   later 237560569 rank237560568,
   w40 237560605 0 (by simp),
   w40 237560623 1 (readRow c197 0),
   w40 237560641 3 (readRow c197 1),
   w40 237560677 5 (readRow c197 2),
   w40 237560713 7 (readRow c197 3),
   w40 237560749 8 (readRow c197 4),
   w40 237560767 10 (readRow c197 5),
   w40 237560803 13 (readRow c197 6),
   later 237560857 rank237560856,
   w41 237560911 0 (by simp),
   w41 237560983 4 (readRow c198 0),
   w41 237561055 6 (readRow c198 1),
   w41 237561091 9 (readRow c198 2),
   w41 237561145 14 (readRow c198 3),
   later 237561235 rank237561234,
   w42 237561397 0 (by simp),
   w42 237561469 4 (readRow c199 0),
   w42 237561541 11 (readRow c199 1),
   w42 237561667 19 (readRow c199 2),
   w42 237561811 24 (readRow c199 3),
   w42 237561901 29 (readRow c199 4),
   w42 237561991 32 (readRow c199 5),
   w42 237562045 35 (readRow c199 6),
   w42 237562099 38 (readRow c199 7),
   w42 237562153 40 (readRow c199 8),
   w42 237562189 43 (readRow c199 9),
   w42 237562243 46 (readRow c199 10),
   w42 237562297 52 (readRow c199 11),
   w42 237562405 60 (readRow c199 12),
   w42 237562549 69 (readRow c199 13),
   w42 237562711 80 (readRow c199 14),
   w42 237562909 94 (readRow c199 15),
   w43 237563161 0 (by simp),
   w43 237563323 12 (readRow c200 0),
   w43 237563539 30 (readRow c200 1),
   w43 237563863 51 (readRow c200 2),
   w43 237564241 68 (readRow c200 3),
   later 237564547 rank237564456,
   w44 237564727 0 (by simp),
   w44 237564853 7 (readRow c201 0),
   w44 237564979 15 (readRow c201 1),
   w44 237565123 25 (readRow c201 2),
   w44 237565303 35 (readRow c201 3),
   w44 237565483 50 (readRow c201 4),
   w44 237565753 72 (readRow c201 5),
   w44 237566149 97 (readRow c201 6),
   later 237566599 rank237566472,
   w45 237567031 0 (by simp),
   w45 237567337 15 (readRow c202 0),
   w45 237567607 30 (readRow c202 1),
   w45 237567877 45 (readRow c202 2),
   w45 237568147 58 (readRow c202 3),
   w45 237568381 71 (readRow c202 4),
   w45 237568615 85 (readRow c202 5),
   later 237568867 rank237568722,
   w46 237569011 0 (by simp),
   w46 237569029 2 (readRow c203 0),
   w46 237569065 4 (readRow c203 1),
   w46 237569101 7 (readRow c203 2),
   w46 237569155 12 (readRow c203 3),
   w46 237569245 21 (readRow c203 4),
   w46 237569407 33 (readRow c203 5),
   w46 237569623 43 (readRow c203 6),
   w46 237569803 54 (readRow c203 7),
   w46 237570001 67 (readRow c203 8),
   w46 237570235 83 (readRow c203 9),
   later 237570523 rank237570324,
   w47 237570685 0 (by simp),
   w47 237570883 10 (readRow c204 0),
   w47 237571063 20 (readRow c204 1),
   w47 237571243 30 (readRow c204 2),
   w47 237571423 36 (readRow c204 3),
   w47 237571531 39 (readRow c204 4), trivial⟩

theorem slope18 : 13035617 ≤ (step 18)^[850] 1 :=
  certified values18 (fromRanks 18 values18 (by decide +kernel) (allRanks_sound counts18))
    (by decide +kernel) (by decide +kernel)

private def values19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4554842,5254190,5968540,6712801,7470590,8225400,8963966,9734955,10510897,11179678,11921325,12674046,13389668,14087266,14764237,15418844,16049272,16653940,17230693,17802764,18422342,19020823,19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931,25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28638982,28655805,28675059,28696993,28722055,28750709,28783444,28820939,28863665,28912460,28968313,29031907,29104477,29187337,29281945,29291098,29301622,29313569,29327168,29342582,29360221,29380475,29403589,29429910,29459958,29494327,29533407,29578148,29629255,29687481,29753995,29760340,29767578,29775795,29785107,29795755,29807844,29821663,29837439,29855498,29876104,29899607,29926458,29957189,29992350,30032457,30078286,30086938,30091745,30097226,30103465,30110556,30118686,30127970,30138645,30150865,30164788,30180774,30198964,30219663,30243381,30270375,30301352,30316351,30319641,30323465,30327793,30332740,30338341,30344805,30352160,30360571,30370116,30381009,30393473,30407778,30424074,30442700,30464024,30476351,30478477,30480945,30483793,30487045,30490841,30495189,30500170,30505846,30512342,30519770,30528208,30537805,30548747,30561279,30575572,30588172,30589756,30591579,30593688,30596108,30598898,30602078,30605745,30609939,30614679,30620073,30626183,30633113,30641041,30650088,30660494,30665263,30666271,30667428,30668762,30670264,30671934,30673859,30676081,30678623,30681526,30684836,30688614,30692938,30697929,30703632,30710141,30717579,30718700,30719522,30720469,30721514,30722734,30724130,30725726,30727476,30729506,30731785,30734427,30737422,30740836,30744746,30749181,30754266,30755348,30755841,30756382,30756986,30757674,30758466,30759333,30760333,30761478,30762795,30764277,30766003,30768013,30770302,30772937,30775964,30779457,30780276,30780656,30781081,30781561,30782114,30782738,30783450,30784259,30785181,30786243,30787478,30788904,30790503,30792337,30794432,30796792,30798243,30798514,30798815,30799151,30799527,30799971,30800489,30801088,30801781,30802569,30803439,30804445,30805557,30806854,30808320,30809996,30810850,30811021,30811219,30811433,30811703,30812019,30812375,30812770,30813202,30813723,30814306,30814988,30815738,30816605,30817622,30818754,30819604,30819673,30819752,30819840,30819949,30820064,30820205,30820373,30820582,30820830,30821102,30821422,30821807,30822249,30822788,30823382,30824047,30824826,30825715,30826030,30826142,30826266,30826412,30826584,30826780,30826990,30827222,30827490,30827806,30828167,30828585,30829056,30829610,30830251,30830677,30830734,30830801,30830867,30830933,30831022,30831120,30831227,30831355,30831487,30831647,30831825,30832038,30832284,30832574,30832900,30833283,30833732,30833914,30833927,30833942,30833957,30833974,30833994,30834010,30834028,30834050,30834084,30834116,30834148,30834192,30834235,30834272,30834317,30834361,30834406,30834453,30834500,30834557,30834619,30834696,30834781,30834875,30834986,30835111,30835269,30835435,30835624,30835839,30836093,30836388,30836403,30836410,30836419,30836431,30836443,30836460,30836478,30836498,30836520,30836537,30836552,30836573,30836594,30836621,30836648,30836681,30836716,30836757,30836804,30836865,30836931,30837005,30837094,30837186,30837299,30837441,30837601,30837777,30837973,30838011,30838023,30838039,30838061,30838088,30838118,30838151,30838182,30838216,30838258,30838302,30838357,30838411,30838472,30838549,30838637,30838736,30838850,30838963,30838982,30839007,30839036,30839069,30839112,30839155,30839195,30839242,30839299,30839359,30839427,30839508,30839591,30839607,30839628,30839651,30839678,30839708,30839743,30839784,30839829,30839885,30839953,30840026,30840104,30840116,30840122,30840133,30840153,30840178,30840209,30840247,30840283,30840331,30840394,30840461,30840489,30840492,30840496,30840501,30840508,30840514,30840524,30840538,30840552,30840567,30840583,30840596,30840607,30840620,30840631,30840642,30840651,30840664,30840681,30840699,30840722,30840749,30840784,30840820,30840830,30840839,30840848,30840856,30840866,30840880,30840895,30840912,30840929,30840942,30840958,30840975,30840994,30841014,30841019,30841023,30841029,30841037,30841046,30841052,30841059,30841067,30841075,30841085,30841097,30841110,30841122,30841126,30841128,30841129,30841131,30841132,30841133,30841135,30841139,30841142,30841146,30841149,30841155,30841163,30841171,30841182,30841199,30841204,30841212,30841220,30841228,30841237,30841243,30841249,30841255,30841262,30841271,30841280,30841282,30841284,30841286,30841289,30841293,30841297,30841300,30841303,30841305,30841308,30841310,30841311]

private theorem counts19 : AllRanks (requirements 19 1 values19) :=
  ⟨early 4252661 298735 (readRow c4 0),
   early 9948139 660382 (readRow c9 0),
   early 16819432 1079422 (readRow c16 0),
   early 24781192 1552140 (readRow c23 2),
   early 33762834 2074698 (readRow c32 0),
   early 43691436 2642797 (readRow c41 0),
   early 54485317 3252302 (readRow c51 2),
   early 66065912 3898814 (readRow c63 0),
   w1 78349641 565791 (readRow c73 1),
   w1 90794641 1265139 (readRow c85 4),
   w4 104082253 0 (by simp),
   w6 117654903 0 (by simp),
   w9 131795862 3913 (readRow c111 0),
   w12 146193853 0 (by simp),
   w15 160535243 0 (by simp),
   w17 174567997 89256 (readRow c139 0),
   w18 189216788 0 (by simp),
   w21 203959686 195332 (readRow c150 1),
   w21 216666525 936979 (readRow c162 1),
   later 230757818 rank230605566,
   w48 245059517 0 (by simp),
   w49 258656335 0 (by simp),
   w50 271910697 0 (by simp),
   w51 284773146 0 (by simp),
   w52 297210679 0 (by simp),
   w53 309188811 0 (by simp),
   w54 320677503 0 (by simp),
   later 331635810 rank330342688,
   later 342505159 rank342505158,
   later 354277141 rank354277140,
   later 365648280 rank365648279,
   later 376611774 rank376611773,
   later 387169637 rank387169636,
   later 397326353 rank397326352,
   later 407074455 rank407074454,
   later 416426312 rank416426311,
   later 425382133 rank425382132,
   later 433951893 rank433951892,
   later 442136884 rank442136883,
   later 449957075 rank449957074,
   later 457419173 rank457419172,
   later 464532013 rank464532012,
   later 471306558 rank471306557,
   later 477756545 rank477756544,
   later 483887332 rank483887331,
   later 489716950 rank489716949,
   later 495253265 rank495253264,
   later 500510451 rank500510450,
   later 505498616 rank505498615,
   later 510218938 rank510218937,
   later 514690398 rank514690397,
   later 518919912 rank518919911,
   later 522929444 rank522929443,
   later 526723611 rank526723610,
   later 530314459 rank530314458,
   later 533714680 rank533714679,
   later 536927181 rank536927180,
   later 539968530 rank539968529,
   later 542842603 rank542842602,
   later 545554663 rank545554662,
   w55 548112500 0 (by simp),
   w55 548393301 16823 (readRow c256 0),
   w55 548712938 36077 (readRow c256 1),
   w55 549078764 58011 (readRow c256 2),
   w55 549495510 83073 (readRow c257 0),
   w55 549971688 111727 (readRow c257 1),
   w55 550516114 144462 (readRow c258 0),
   w55 551138079 181957 (readRow c258 1),
   w55 551850484 224683 (readRow c259 0),
   w55 552662278 273478 (readRow c260 0),
   w55 553589383 329331 (readRow c261 0),
   w55 554650590 392925 (readRow c262 0),
   w55 555858876 465495 (readRow c263 0),
   w55 557237706 548355 (readRow c264 0),
   w55 558812046 642963 (readRow c266 0),
   w56 560609598 0 (by simp),
   w56 560783505 10524 (readRow c267 0),
   w56 560983461 22471 (readRow c267 1),
   w56 561210454 36070 (readRow c267 2),
   w56 561468835 51484 (readRow c267 3),
   w56 561761701 69123 (readRow c268 0),
   w56 562096842 89377 (readRow c268 1),
   w56 562481668 112491 (readRow c268 2),
   w56 562920834 138812 (readRow c269 0),
   w56 563420933 168860 (readRow c269 1),
   w56 563991845 203229 (readRow c270 0),
   w56 564644856 242309 (readRow c270 1),
   w56 565387376 287050 (readRow c271 0),
   w56 566237455 338157 (readRow c272 0),
   w56 567208488 396383 (readRow c273 0),
   w56 568314782 462897 (readRow c274 0),
   w57 569578548 0 (by simp),
   w57 569699103 7238 (readRow c275 0),
   w57 569836625 15455 (readRow c275 1),
   w57 569992748 24767 (readRow c275 2),
   w57 570169676 35415 (readRow c275 3),
   w57 570371988 47504 (readRow c275 4),
   w57 570601679 61323 (readRow c275 5),
   w57 570864240 77099 (readRow c276 0),
   w57 571163984 95158 (readRow c276 1),
   w57 571507105 115764 (readRow c276 2),
   w57 571898619 139267 (readRow c277 0),
   w57 572345176 166118 (readRow c277 1),
   w57 572855345 196849 (readRow c278 0),
   w57 573439234 232010 (readRow c278 1),
   w57 574107293 272117 (readRow c279 0),
   w57 574869326 317946 (readRow c280 0),
   later 575740077 rank575012566,
   w58 575904465 0 (by simp),
   w58 575995798 5481 (readRow c281 0),
   w58 576099937 11720 (readRow c281 1),
   w58 576218478 18811 (readRow c281 2),
   w58 576353207 26941 (readRow c281 3),
   w58 576507677 36225 (readRow c281 4),
   w58 576684073 46900 (readRow c281 5),
   w58 576886898 59120 (readRow c281 6),
   w58 577119078 73043 (readRow c282 0),
   w58 577383615 89029 (readRow c282 1),
   w58 577687349 107219 (readRow c282 2),
   w58 578032959 127918 (readRow c283 0),
   w58 578426240 151636 (readRow c283 1),
   w58 578876882 178630 (readRow c283 2),
   w58 579389768 209607 (readRow c284 0),
   later 579978331 rank579640092,
   w59 580263312 0 (by simp),
   w59 580325822 3824 (readRow c285 0),
   w59 580398478 8152 (readRow c285 1),
   w59 580480710 13099 (readRow c285 2),
   w59 580574703 18700 (readRow c285 3),
   w59 580681122 25164 (readRow c285 4),
   w59 580803938 32519 (readRow c285 5),
   w59 580943683 40930 (readRow c285 6),
   w59 581103492 50475 (readRow c285 7),
   w59 581284847 61368 (readRow c285 8),
   w59 581491814 73832 (readRow c286 0),
   w59 581728630 88137 (readRow c286 1),
   w59 582000425 104433 (readRow c286 2),
   w59 582310049 123059 (readRow c286 3),
   w59 582663943 144383 (readRow c287 0),
   later 583069099 rank582868458,
   w60 583303312 0 (by simp),
   w60 583343706 2468 (readRow c288 0),
   w60 583390598 5316 (readRow c288 1),
   w60 583444710 8568 (readRow c288 2),
   w60 583506498 12364 (readRow c288 3),
   w60 583578622 16712 (readRow c288 4),
   w60 583661234 21693 (readRow c288 5),
   w60 583755873 27369 (readRow c288 6),
   w60 583863717 33865 (readRow c288 7),
   w60 583987141 41293 (readRow c288 8),
   w60 584128273 49731 (readRow c288 9),
   w60 584288595 59328 (readRow c288 10),
   w60 584470938 70270 (readRow c289 0),
   w60 584678836 82802 (readRow c289 1),
   w60 584916944 97095 (readRow c289 2),
   later 585188511 rank585127121,
   w61 585427911 0 (by simp),
   w61 585458007 1823 (readRow c290 0),
   w61 585492644 3932 (readRow c290 1),
   w61 585532715 6352 (readRow c290 2),
   w61 585578695 9142 (readRow c290 3),
   w61 585631705 12322 (readRow c290 4),
   w61 585692125 15989 (readRow c290 5),
   w61 585761798 20183 (readRow c290 6),
   w61 585841484 24923 (readRow c290 7),
   w61 585931544 30317 (readRow c290 8),
   w61 586034030 36427 (readRow c290 9),
   w61 586150120 43357 (readRow c290 10),
   w61 586281790 51285 (readRow c290 11),
   w61 586432422 60332 (readRow c290 12),
   w61 586604315 70738 (readRow c291 0),
   later 586802029 rank586683221,
   w62 586892640 0 (by simp),
   w62 586911792 1157 (readRow c292 0),
   w62 586933775 2491 (readRow c292 1),
   w62 586959121 3993 (readRow c292 2),
   w62 586987659 5663 (readRow c292 3),
   w62 587019389 7588 (readRow c292 4),
   w62 587055964 9810 (readRow c292 5),
   w62 587098182 12352 (readRow c292 6),
   w62 587146480 15255 (readRow c292 7),
   w62 587201637 18565 (readRow c292 8),
   w62 587264527 22343 (readRow c292 9),
   w62 587336309 26667 (readRow c292 10),
   w62 587418465 31658 (readRow c292 11),
   w62 587513294 37361 (readRow c292 12),
   w62 587621651 43870 (readRow c292 13),
   w62 587745322 51308 (readRow c292 14),
   later 587886644 rank587763865,
   w63 587907943 0 (by simp),
   w63 587923561 947 (readRow c293 0),
   w63 587941554 1992 (readRow c293 1),
   w63 587961409 3212 (readRow c293 2),
   w63 587984589 4608 (readRow c293 3),
   w63 588011113 6204 (readRow c293 4),
   w63 588041437 7954 (readRow c293 5),
   w63 588074687 9984 (readRow c293 6),
   w63 588113257 12263 (readRow c293 7),
   w63 588156558 14905 (readRow c293 8),
   w63 588206756 17900 (readRow c293 9),
   w63 588263661 21314 (readRow c293 10),
   w63 588328527 25224 (readRow c293 11),
   w63 588402817 29659 (readRow c293 12),
   w63 588487082 34744 (readRow c293 13),
   later 588583697 rank588505207,
   w64 588604255 0 (by simp),
   w64 588613622 541 (readRow c294 0),
   w64 588623901 1145 (readRow c294 1),
   w64 588635377 1833 (readRow c294 2),
   w64 588648449 2625 (readRow c294 3),
   w64 588663497 3492 (readRow c294 4),
   w64 588679970 4492 (readRow c294 5),
   w64 588698970 5637 (readRow c294 6),
   w64 588720725 6954 (readRow c294 7),
   w64 588745748 8436 (readRow c294 8),
   w64 588773906 10162 (readRow c294 9),
   w64 588806700 12172 (readRow c294 10),
   w64 588844890 14461 (readRow c294 11),
   w64 588888381 17096 (readRow c294 12),
   w64 588938446 20123 (readRow c294 13),
   w64 588995959 23616 (readRow c294 14),
   later 589062326 rank589008973,
   w65 589077887 0 (by simp),
   w65 589085107 425 (readRow c295 0),
   w65 589093182 905 (readRow c295 1),
   w65 589102302 1458 (readRow c295 2),
   w65 589112809 2082 (readRow c295 3),
   w65 589124665 2794 (readRow c295 4),
   w65 589138193 3603 (readRow c295 5),
   w65 589153564 4525 (readRow c295 6),
   w65 589171082 5587 (readRow c295 7),
   w65 589191260 6822 (readRow c295 8),
   w65 589214725 8248 (readRow c295 9),
   w65 589241819 9847 (readRow c295 10),
   w65 589272200 11681 (readRow c295 11),
   w65 589307046 13776 (readRow c295 12),
   w65 589346851 16136 (readRow c295 13),
   later 589391691 rank589370733,
   w66 589419260 0 (by simp),
   w66 589424409 301 (readRow c296 0),
   w66 589430128 637 (readRow c296 1),
   w66 589436512 1013 (readRow c296 2),
   w66 589443656 1457 (readRow c296 3),
   w66 589452092 1975 (readRow c296 4),
   w66 589461934 2574 (readRow c296 5),
   w66 589473315 3267 (readRow c296 6),
   w66 589486482 4055 (readRow c296 7),
   w66 589501454 4925 (readRow c296 8),
   w66 589517984 5931 (readRow c296 9),
   w66 589537098 7043 (readRow c296 10),
   w66 589558226 8340 (readRow c296 11),
   w66 589582869 9806 (readRow c296 12),
   w66 589610723 11482 (readRow c296 13),
   later 589642567 rank589625029,
   w67 589658793 0 (by simp),
   w67 589662042 198 (readRow c297 0),
   w67 589665804 412 (readRow c297 1),
   w67 589669870 682 (readRow c297 2),
   w67 589675000 998 (readRow c297 3),
   w67 589681004 1354 (readRow c297 4),
   w67 589687768 1749 (readRow c297 5),
   w67 589695273 2181 (readRow c297 6),
   w67 589703481 2702 (readRow c297 7),
   w67 589713380 3285 (readRow c297 8),
   w67 589724457 3967 (readRow c297 9),
   w67 589737415 4717 (readRow c297 10),
   w67 589751665 5584 (readRow c297 11),
   w67 589768138 6601 (readRow c297 12),
   w67 589787461 7733 (readRow c297 13),
   later 589808969 rank589801406,
   w68 589825119 0 (by simp),
   w68 589826430 79 (readRow c298 0),
   w68 589827931 167 (readRow c298 1),
   w68 589829603 276 (readRow c298 2),
   w68 589831674 391 (readRow c298 3),
   w68 589833859 532 (readRow c298 4),
   w68 589836538 700 (readRow c298 5),
   w68 589839730 909 (readRow c298 6),
   w68 589843701 1157 (readRow c298 7),
   w68 589848413 1429 (readRow c298 8),
   w68 589853581 1749 (readRow c298 9),
   w68 589859661 2134 (readRow c298 10),
   w68 589866976 2576 (readRow c298 11),
   w68 589875374 3115 (readRow c298 12),
   w68 589885615 3709 (readRow c298 13),
   w68 589896901 4374 (readRow c298 14),
   w68 589909536 5153 (readRow c298 15),
   w68 589924337 6042 (readRow c298 16),
   later 589941228 rank589929637,
   w69 589947213 0 (by simp),
   w69 589949341 124 (readRow c299 0),
   w69 589951697 270 (readRow c299 1),
   w69 589954471 442 (readRow c299 2),
   w69 589957739 638 (readRow c299 3),
   w69 589961463 848 (readRow c299 4),
   w69 589965453 1080 (readRow c299 5),
   w69 589969861 1348 (readRow c299 6),
   w69 589974953 1664 (readRow c299 7),
   w69 589980957 2025 (readRow c299 8),
   w69 589987816 2443 (readRow c299 9),
   w69 589995758 2914 (readRow c299 10),
   w69 590004707 3468 (readRow c299 11),
   w69 590015233 4109 (readRow c299 12),
   later 590027412 rank590022737,
   w70 590035506 0 (by simp),
   w70 590036589 67 (readRow c300 0),
   w70 590037862 133 (readRow c300 1),
   w70 590039116 199 (readRow c300 2),
   w70 590040370 288 (readRow c300 3),
   w70 590042061 386 (readRow c300 4),
   w70 590043923 493 (readRow c300 5),
   w70 590045956 621 (readRow c300 6),
   w70 590048388 753 (readRow c300 7),
   w70 590050896 913 (readRow c300 8),
   w70 590053936 1091 (readRow c300 9),
   w70 590057318 1304 (readRow c300 10),
   w70 590061365 1550 (readRow c300 11),
   w70 590066039 1840 (readRow c300 12),
   w70 590071549 2166 (readRow c300 13),
   w70 590077743 2549 (readRow c300 14),
   w70 590085020 2998 (readRow c300 15),
   later 590093551 rank590088059,
   w71 590097009 0 (by simp),
   w71 590097256 15 (readRow c301 0),
   w71 590097541 30 (readRow c301 1),
   w71 590097826 47 (readRow c301 2),
   w71 590098149 67 (readRow c301 3),
   w71 590098529 83 (readRow c301 4),
   w71 590098833 101 (readRow c301 5),
   w71 590099175 123 (readRow c301 6),
   w71 590099593 157 (readRow c301 7),
   w71 590100239 189 (readRow c301 8),
   w71 590100847 221 (readRow c301 9),
   w71 590101455 265 (readRow c301 10),
   w71 590102291 308 (readRow c301 11),
   w71 590103108 345 (readRow c301 12),
   w71 590103811 390 (readRow c301 13),
   w71 590104666 434 (readRow c301 14),
   w71 590105502 479 (readRow c301 15),
   w71 590106357 526 (readRow c301 16),
   w71 590107250 573 (readRow c301 17),
   w71 590108143 630 (readRow c301 18),
   w71 590109226 692 (readRow c301 19),
   w71 590110404 769 (readRow c301 20),
   w71 590111867 854 (readRow c301 21),
   w71 590113482 948 (readRow c301 22),
   w71 590115268 1059 (readRow c301 23),
   w71 590117377 1184 (readRow c301 24),
   w71 590119752 1342 (readRow c301 25),
   w71 590122754 1508 (readRow c301 26),
   w71 590125908 1697 (readRow c301 27),
   w71 590129499 1912 (readRow c301 28),
   w71 590133584 2166 (readRow c301 29),
   w71 590138410 2461 (readRow c301 30),
   later 590144015 rank590138751,
   w72 590144300 0 (by simp),
   w72 590144433 9 (readRow c302 0),
   w72 590144604 21 (readRow c302 1),
   w72 590144832 33 (readRow c302 2),
   w72 590145060 50 (readRow c302 3),
   w72 590145383 68 (readRow c302 4),
   w72 590145725 88 (readRow c302 5),
   w72 590146105 110 (readRow c302 6),
   w72 590146523 127 (readRow c302 7),
   w72 590146846 142 (readRow c302 8),
   w72 590147131 163 (readRow c302 9),
   w72 590147530 184 (readRow c302 10),
   w72 590147929 211 (readRow c302 11),
   w72 590148442 238 (readRow c302 12),
   w72 590148955 271 (readRow c302 13),
   w72 590149582 306 (readRow c302 14),
   w72 590150247 347 (readRow c302 15),
   w72 590151026 394 (readRow c302 16),
   w72 590151919 455 (readRow c302 17),
   w72 590153078 521 (readRow c302 18),
   w72 590154332 595 (readRow c302 19),
   w72 590155738 684 (readRow c302 20),
   w72 590157429 776 (readRow c302 21),
   w72 590159177 889 (readRow c302 22),
   w72 590161324 1031 (readRow c302 23),
   w72 590164022 1191 (readRow c302 24),
   w72 590167062 1367 (readRow c302 25),
   w72 590170406 1563 (readRow c302 26),
   later 590174130 rank590171127,
   w73 590174852 0 (by simp),
   w73 590175080 16 (readRow c303 0),
   w73 590175384 38 (readRow c303 1),
   w73 590175802 65 (readRow c303 2),
   w73 590176315 95 (readRow c303 3),
   w73 590176885 128 (readRow c303 4),
   w73 590177512 159 (readRow c303 5),
   w73 590178101 193 (readRow c303 6),
   w73 590178747 235 (readRow c303 7),
   w73 590179545 279 (readRow c303 8),
   w73 590180381 334 (readRow c303 9),
   w73 590181426 388 (readRow c303 10),
   w73 590182452 449 (readRow c303 11),
   w73 590183611 526 (readRow c303 12),
   w73 590185074 614 (readRow c303 13),
   w73 590186746 713 (readRow c303 14),
   w73 590188627 827 (readRow c303 15),
   later 590190793 rank590190260,
   w74 590192940 0 (by simp),
   w74 590193301 25 (readRow c304 0),
   w74 590193776 54 (readRow c304 1),
   w74 590194327 87 (readRow c304 2),
   w74 590194954 130 (readRow c304 3),
   w74 590195771 173 (readRow c304 4),
   w74 590196588 213 (readRow c304 5),
   w74 590197348 260 (readRow c304 6),
   w74 590198241 317 (readRow c304 7),
   w74 590199324 377 (readRow c304 8),
   w74 590200464 445 (readRow c304 9),
   w74 590201756 526 (readRow c304 10),
   later 590203295 rank590203085,
   w75 590204872 0 (by simp),
   w75 590205176 21 (readRow c305 0),
   w75 590205575 44 (readRow c305 1),
   w75 590206012 71 (readRow c305 2),
   w75 590206525 101 (readRow c305 3),
   w75 590207095 136 (readRow c305 4),
   w75 590207760 177 (readRow c305 5),
   w75 590208539 222 (readRow c305 6),
   w75 590209394 278 (readRow c305 7),
   w75 590210458 346 (readRow c305 8),
   w75 590211750 419 (readRow c305 9),
   w75 590213137 497 (readRow c305 10),
   later 590214619 rank590213383,
   w76 590214847 0 (by simp),
   w76 590214961 11 (readRow c306 0),
   w76 590215170 31 (readRow c306 1),
   w76 590215550 56 (readRow c306 2),
   w76 590216025 87 (readRow c306 3),
   w76 590216614 125 (readRow c306 4),
   w76 590217336 161 (readRow c306 5),
   w76 590218020 209 (readRow c306 6),
   w76 590218932 272 (readRow c306 7),
   w76 590220129 339 (readRow c306 8),
   later 590221402 rank590220584,
   w77 590221934 0 (by simp),
   w77 590221991 4 (readRow c307 0),
   w77 590222067 9 (readRow c307 1),
   w77 590222162 16 (readRow c307 2),
   w77 590222295 22 (readRow c307 3),
   w77 590222409 32 (readRow c307 4),
   w77 590222599 46 (readRow c307 5),
   w77 590222865 60 (readRow c307 6),
   w77 590223131 75 (readRow c307 7),
   w77 590223416 91 (readRow c307 8),
   w77 590223720 104 (readRow c307 9),
   w77 590223967 115 (readRow c307 10),
   w77 590224176 128 (readRow c307 11),
   w77 590224423 139 (readRow c307 12),
   w77 590224632 150 (readRow c307 13),
   w77 590224841 159 (readRow c307 14),
   w77 590225012 172 (readRow c307 15),
   w77 590225259 189 (readRow c307 16),
   w77 590225582 207 (readRow c307 17),
   w77 590225924 230 (readRow c307 18),
   w77 590226361 257 (readRow c307 19),
   w77 590226874 292 (readRow c307 20),
   w77 590227539 328 (readRow c307 21),
   later 590228223 rank590227690,
   w78 590228413 0 (by simp),
   w78 590228584 9 (readRow c308 0),
   w78 590228755 17 (readRow c308 1),
   w78 590228907 27 (readRow c308 2),
   w78 590229097 41 (readRow c308 3),
   w78 590229363 56 (readRow c308 4),
   w78 590229648 73 (readRow c308 5),
   w78 590229971 90 (readRow c308 6),
   w78 590230294 103 (readRow c308 7),
   w78 590230541 119 (readRow c308 8),
   w78 590230845 136 (readRow c308 9),
   w78 590231168 155 (readRow c308 10),
   w78 590231529 175 (readRow c308 11),
   later 590231909 rank590231642,
   w79 590232004 0 (by simp),
   w79 590232080 6 (readRow c309 0),
   w79 590232194 14 (readRow c309 1),
   w79 590232346 23 (readRow c309 2),
   w79 590232517 29 (readRow c309 3),
   w79 590232631 36 (readRow c309 4),
   w79 590232764 44 (readRow c309 5),
   w79 590232916 52 (readRow c309 6),
   w79 590233068 62 (readRow c309 7),
   w79 590233258 74 (readRow c309 8),
   w79 590233486 87 (readRow c309 9),
   later 590233733 rank590233694,
   w80 590233961 0 (by simp),
   w80 590234037 2 (readRow c310 0),
   w80 590234075 3 (readRow c310 1),
   w80 590234094 5 (readRow c310 2),
   w80 590234132 6 (readRow c310 3),
   w80 590234151 7 (readRow c310 4),
   w80 590234170 9 (readRow c310 5),
   w80 590234208 13 (readRow c310 6),
   w80 590234284 16 (readRow c310 7),
   w80 590234341 20 (readRow c310 8),
   w80 590234417 23 (readRow c310 9),
   w80 590234474 29 (readRow c310 10),
   w80 590234588 37 (readRow c310 11),
   w80 590234740 45 (readRow c310 12),
   w80 590234892 56 (readRow c310 13),
   w80 590235101 73 (readRow c310 14),
   w81 590235424 0 (by simp),
   w81 590235519 8 (readRow c311 0),
   w81 590235671 16 (readRow c311 1),
   w81 590235823 24 (readRow c311 2),
   w81 590235975 33 (readRow c311 3),
   w81 590236146 39 (readRow c311 4),
   w81 590236260 45 (readRow c311 5),
   w81 590236374 51 (readRow c311 6),
   w81 590236488 58 (readRow c311 7),
   w81 590236621 67 (readRow c311 8),
   later 590236792 rank590236715,
   w82 590236963 0 (by simp),
   w82 590237001 2 (readRow c312 0),
   w82 590237039 4 (readRow c312 1),
   w82 590237077 7 (readRow c312 2),
   w82 590237134 11 (readRow c312 3),
   w82 590237210 15 (readRow c312 4),
   w82 590237286 18 (readRow c312 5),
   w82 590237343 21 (readRow c312 6),
   w82 590237400 23 (readRow c312 7),
   later 590237438 rank590237437,
   later 590237495 rank590237494,
   w83 590237533 0 (by simp), trivial⟩

theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certified values19 (fromRanks 19 values19 (by decide +kernel) (allRanks_sound counts19))
    (by decide +kernel) (by decide +kernel)

end W854.SparseTrajectory

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact W854.SparseTrajectory.slope16
  · exact W854.SparseTrajectory.slope17
  · exact W854.SparseTrajectory.slope18
  · exact W854.SparseTrajectory.slope19

end
