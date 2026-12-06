import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Mathlib

/-! Four forward prime-counting traps for slopes 16 to 19. The 64 Meissel counts use the rank identity and wheel algorithms from upstream #125387 and #30900. Segmented relative counts turn the anchors into 817 trajectory ranks using the algorithms in #167887, #168753 and #188865. Each imported argument retains its original attribution. -/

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

namespace ForwardRanks854.Table
open H2Masks H2SegT

theorem wideSeal (A S k c : ℕ) (rows : List (ℕ × ℕ)) {PL : List ℕ}
    (primes : PrimeList (k-1) PL)
    (bounds : 3 ≤ k ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : Wide.verify (segTab A S PL) S 0 c rows = true) : Good A rows :=
  Wide.verify_correct (A := A) (S := S) (k := k) (Y := 24301) (o := 0) (c := c)
    primes bounds.1 bounds.2 rows (by simpa only [Nat.add_zero] using start) ok

end ForwardRanks854.Table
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
      simp_all [encode, currentSum, rowValue, dense] <;> split_ifs <;> omega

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
  simp only [encode, List.filter_append, List.map_append]

theorem sum_join (table : ℕ → ℕ) (x y z : ℕ) {left right : List (ℕ × ℕ)}
    {a b : ℕ} (u : currentSum table x y z left = a)
    (v : currentSum table x y z right = b) :
    currentSum table x y z (left ++ right) = a+b := by
  simp only [currentSum, List.map_append, List.sum_append] at u v ⊢
  rw [u, v]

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
namespace W854.IndexedGroup0
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_0 : currentSum table 33629361 322 5799 b0 = 586816 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_1 : currentSum table 33629361 322 5799 b1 = 316664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_2 : currentSum table 33629361 322 5799 b2 = 157001 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_3 : currentSum table 33629361 322 5799 b3 = 82976 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_4 : currentSum table 33629361 322 5799 b4 = 37224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v33629361_5 : currentSum table 33629361 322 5799 b5 = 6024 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v33629361 : semiprimePart table test 33629361 322 0 (5799+1) = 1186705 :=
  to_semiprime table test 33629361 322 5799 6144 1186705 (by decide) eprefix6
    (sum_join table 33629361 322 5799 (sum_join table 33629361 322 5799 (sum_join table 33629361 322 5799 (sum_join table 33629361 322 5799 (sum_join table 33629361 322 5799 v33629361_0 v33629361_1) v33629361_2) v33629361_3) v33629361_4) v33629361_5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_0 : currentSum table 36764144 332 6063 b0 = 626394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_1 : currentSum table 36764144 332 6063 b1 = 345645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_2 : currentSum table 36764144 332 6063 b2 = 173936 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_3 : currentSum table 36764144 332 6063 b3 = 94882 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_4 : currentSum table 36764144 332 6063 b4 = 46233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v36764144_5 : currentSum table 36764144 332 6063 b5 = 11936 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v36764144 : semiprimePart table test 36764144 332 0 (6063+1) = 1299026 :=
  to_semiprime table test 36764144 332 6063 6144 1299026 (by decide) eprefix6
    (sum_join table 36764144 332 6063 (sum_join table 36764144 332 6063 (sum_join table 36764144 332 6063 (sum_join table 36764144 332 6063 (sum_join table 36764144 332 6063 v36764144_0 v36764144_1) v36764144_2) v36764144_3) v36764144_4) v36764144_5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_0 : currentSum table 39826983 341 6310 b0 = 662914 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_1 : currentSum table 39826983 341 6310 b1 = 373576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_2 : currentSum table 39826983 341 6310 b2 = 190260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_3 : currentSum table 39826983 341 6310 b3 = 106281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_4 : currentSum table 39826983 341 6310 b4 = 55175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_5 : currentSum table 39826983 341 6310 b5 = 18892 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v39826983_6 : currentSum table 39826983 341 6310 b6 = 400 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v39826983 : semiprimePart table test 39826983 341 0 (6310+1) = 1407498 :=
  to_semiprime table test 39826983 341 6310 7168 1407498 (by decide) eprefix7
    (sum_join table 39826983 341 6310 (sum_join table 39826983 341 6310 (sum_join table 39826983 341 6310 (sum_join table 39826983 341 6310 (sum_join table 39826983 341 6310 (sum_join table 39826983 341 6310 v39826983_0 v39826983_1) v39826983_2) v39826983_3) v39826983_4) v39826983_5) v39826983_6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_0 : currentSum table 51187403 371 7154 b0 = 768071 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_1 : currentSum table 51187403 371 7154 b1 = 475712 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_2 : currentSum table 51187403 371 7154 b2 = 249796 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_3 : currentSum table 51187403 371 7154 b3 = 148228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_4 : currentSum table 51187403 371 7154 b4 = 87516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_5 : currentSum table 51187403 371 7154 b5 = 44717 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v51187403_6 : currentSum table 51187403 371 7154 b6 = 13541 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v51187403 : semiprimePart table test 51187403 371 0 (7154+1) = 1787581 :=
  to_semiprime table test 51187403 371 7154 7168 1787581 (by decide) eprefix7
    (sum_join table 51187403 371 7154 (sum_join table 51187403 371 7154 (sum_join table 51187403 371 7154 (sum_join table 51187403 371 7154 (sum_join table 51187403 371 7154 (sum_join table 51187403 371 7154 v51187403_0 v51187403_1) v51187403_2) v51187403_3) v51187403_4) v51187403_5) v51187403_6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_0 : currentSum table 102819660 468 10140 b0 = 1068412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_1 : currentSum table 102819660 468 10140 b1 = 918715 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_2 : currentSum table 102819660 468 10140 b2 = 507422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_3 : currentSum table 102819660 468 10140 b3 = 328883 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_4 : currentSum table 102819660 468 10140 b4 = 226978 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_5 : currentSum table 102819660 468 10140 b5 = 156009 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_6 : currentSum table 102819660 468 10140 b6 = 109074 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_7 : currentSum table 102819660 468 10140 b7 = 69238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_8 : currentSum table 102819660 468 10140 b8 = 38094 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v102819660_9 : currentSum table 102819660 468 10140 b9 = 10757 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v102819660 : semiprimePart table test 102819660 468 0 (10140+1) = 3433582 :=
  to_semiprime table test 102819660 468 10140 10240 3433582 (by decide) eprefix10
    (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 (sum_join table 102819660 468 10140 v102819660_0 v102819660_1) v102819660_2) v102819660_3) v102819660_4) v102819660_5) v102819660_6) v102819660_7) v102819660_8) v102819660_9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_0 : currentSum table 109391712 478 10459 b0 = 1130790 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_1 : currentSum table 109391712 478 10459 b1 = 973419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_2 : currentSum table 109391712 478 10459 b2 = 538995 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_3 : currentSum table 109391712 478 10459 b3 = 351251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_4 : currentSum table 109391712 478 10459 b4 = 244203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_5 : currentSum table 109391712 478 10459 b5 = 169575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_6 : currentSum table 109391712 478 10459 b6 = 120897 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_7 : currentSum table 109391712 478 10459 b7 = 79059 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_8 : currentSum table 109391712 478 10459 b8 = 47431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_9 : currentSum table 109391712 478 10459 b9 = 18433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v109391712_10 : currentSum table 109391712 478 10459 b10 = 643 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v109391712 : semiprimePart table test 109391712 478 0 (10459+1) = 3674696 :=
  to_semiprime table test 109391712 478 10459 11264 3674696 (by decide) eprefix11
    (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 (sum_join table 109391712 478 10459 v109391712_0 v109391712_1) v109391712_2) v109391712_3) v109391712_4) v109391712_5) v109391712_6) v109391712_7) v109391712_8) v109391712_9) v109391712_10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_0 : currentSum table 115796436 487 10760 b0 = 1149200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_1 : currentSum table 115796436 487 10760 b1 = 1026470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_2 : currentSum table 115796436 487 10760 b2 = 569768 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_3 : currentSum table 115796436 487 10760 b3 = 372837 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_4 : currentSum table 115796436 487 10760 b4 = 260823 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_5 : currentSum table 115796436 487 10760 b5 = 182771 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_6 : currentSum table 115796436 487 10760 b6 = 132174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_7 : currentSum table 115796436 487 10760 b7 = 88902 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_8 : currentSum table 115796436 487 10760 b8 = 56462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_9 : currentSum table 115796436 487 10760 b9 = 26072 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v115796436_10 : currentSum table 115796436 487 10760 b10 = 3229 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v115796436 : semiprimePart table test 115796436 487 0 (10760+1) = 3868708 :=
  to_semiprime table test 115796436 487 10760 11264 3868708 (by decide) eprefix11
    (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 (sum_join table 115796436 487 10760 v115796436_0 v115796436_1) v115796436_2) v115796436_3) v115796436_4) v115796436_5) v115796436_6) v115796436_7) v115796436_8) v115796436_9) v115796436_10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_0 : currentSum table 118537034 491 10887 b0 = 1152807 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_1 : currentSum table 118537034 491 10887 b1 = 1048976 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_2 : currentSum table 118537034 491 10887 b2 = 582923 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_3 : currentSum table 118537034 491 10887 b3 = 382050 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_4 : currentSum table 118537034 491 10887 b4 = 267841 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_5 : currentSum table 118537034 491 10887 b5 = 188535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_6 : currentSum table 118537034 491 10887 b6 = 136861 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_7 : currentSum table 118537034 491 10887 b7 = 93183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_8 : currentSum table 118537034 491 10887 b8 = 60093 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_9 : currentSum table 118537034 491 10887 b9 = 29503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v118537034_10 : currentSum table 118537034 491 10887 b10 = 4909 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v118537034 : semiprimePart table test 118537034 491 0 (10887+1) = 3947681 :=
  to_semiprime table test 118537034 491 10887 11264 3947681 (by decide) eprefix11
    (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 (sum_join table 118537034 491 10887 v118537034_0 v118537034_1) v118537034_2) v118537034_3) v118537034_4) v118537034_5) v118537034_6) v118537034_7) v118537034_8) v118537034_9) v118537034_10)

end W854.IndexedGroup0
end

section
namespace W854.IndexedGroup1
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_0 : currentSum table 122010216 495 11045 b0 = 1183770 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_1 : currentSum table 122010216 495 11045 b1 = 1077505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_2 : currentSum table 122010216 495 11045 b2 = 599607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_3 : currentSum table 122010216 495 11045 b3 = 393665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_4 : currentSum table 122010216 495 11045 b4 = 276823 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_5 : currentSum table 122010216 495 11045 b5 = 195806 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_6 : currentSum table 122010216 495 11045 b6 = 142890 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_7 : currentSum table 122010216 495 11045 b7 = 98485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_8 : currentSum table 122010216 495 11045 b8 = 64770 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_9 : currentSum table 122010216 495 11045 b9 = 33909 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v122010216_10 : currentSum table 122010216 495 11045 b10 = 7439 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v122010216 : semiprimePart table test 122010216 495 0 (11045+1) = 4074669 :=
  to_semiprime table test 122010216 495 11045 11264 4074669 (by decide) eprefix11
    (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 (sum_join table 122010216 495 11045 v122010216_0 v122010216_1) v122010216_2) v122010216_3) v122010216_4) v122010216_5) v122010216_6) v122010216_7) v122010216_8) v122010216_9) v122010216_10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_0 : currentSum table 128023152 503 11314 b0 = 1192406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_1 : currentSum table 128023152 503 11314 b1 = 1126653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_2 : currentSum table 128023152 503 11314 b2 = 628269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_3 : currentSum table 128023152 503 11314 b3 = 413778 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_4 : currentSum table 128023152 503 11314 b4 = 291956 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_5 : currentSum table 128023152 503 11314 b5 = 208350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_6 : currentSum table 128023152 503 11314 b6 = 153397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_7 : currentSum table 128023152 503 11314 b7 = 107472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_8 : currentSum table 128023152 503 11314 b8 = 72941 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_9 : currentSum table 128023152 503 11314 b9 = 41397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_10 : currentSum table 128023152 503 11314 b10 = 13200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v128023152_11 : currentSum table 128023152 503 11314 b11 = 30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v128023152 : semiprimePart table test 128023152 503 0 (11314+1) = 4249849 :=
  to_semiprime table test 128023152 503 11314 12288 4249849 (by decide) eprefix12
    (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 (sum_join table 128023152 503 11314 v128023152_0 v128023152_1) v128023152_2) v128023152_3) v128023152_4) v128023152_5) v128023152_6) v128023152_7) v128023152_8) v128023152_9) v128023152_10) v128023152_11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_0 : currentSum table 132752131 510 11521 b0 = 1209923 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_1 : currentSum table 132752131 510 11521 b1 = 1165287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_2 : currentSum table 132752131 510 11521 b2 = 650625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_3 : currentSum table 132752131 510 11521 b3 = 429684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_4 : currentSum table 132752131 510 11521 b4 = 303982 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_5 : currentSum table 132752131 510 11521 b5 = 218097 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_6 : currentSum table 132752131 510 11521 b6 = 161446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_7 : currentSum table 132752131 510 11521 b7 = 114464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_8 : currentSum table 132752131 510 11521 b8 = 79545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_9 : currentSum table 132752131 510 11521 b9 = 47041 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_10 : currentSum table 132752131 510 11521 b10 = 18379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v132752131_11 : currentSum table 132752131 510 11521 b11 = 657 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v132752131 : semiprimePart table test 132752131 510 0 (11521+1) = 4399130 :=
  to_semiprime table test 132752131 510 11521 12288 4399130 (by decide) eprefix12
    (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 (sum_join table 132752131 510 11521 v132752131_0 v132752131_1) v132752131_2) v132752131_3) v132752131_4) v132752131_5) v132752131_6) v132752131_7) v132752131_8) v132752131_9) v132752131_10) v132752131_11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_0 : currentSum table 139423848 518 11807 b0 = 1265586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_1 : currentSum table 139423848 518 11807 b1 = 1219590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_2 : currentSum table 139423848 518 11807 b2 = 682089 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_3 : currentSum table 139423848 518 11807 b3 = 451809 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_4 : currentSum table 139423848 518 11807 b4 = 320952 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_5 : currentSum table 139423848 518 11807 b5 = 231637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_6 : currentSum table 139423848 518 11807 b6 = 173218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_7 : currentSum table 139423848 518 11807 b7 = 124268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_8 : currentSum table 139423848 518 11807 b8 = 88724 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_9 : currentSum table 139423848 518 11807 b9 = 54893 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_10 : currentSum table 139423848 518 11807 b10 = 25715 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v139423848_11 : currentSum table 139423848 518 11807 b11 = 3105 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v139423848 : semiprimePart table test 139423848 518 0 (11807+1) = 4641586 :=
  to_semiprime table test 139423848 518 11807 12288 4641586 (by decide) eprefix12
    (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 (sum_join table 139423848 518 11807 v139423848_0 v139423848_1) v139423848_2) v139423848_3) v139423848_4) v139423848_5) v139423848_6) v139423848_7) v139423848_8) v139423848_9) v139423848_10) v139423848_11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_0 : currentSum table 144796056 525 12033 b0 = 1261886 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_1 : currentSum table 144796056 525 12033 b1 = 1263288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_2 : currentSum table 144796056 525 12033 b2 = 707339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_3 : currentSum table 144796056 525 12033 b3 = 469422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_4 : currentSum table 144796056 525 12033 b4 = 334649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_5 : currentSum table 144796056 525 12033 b5 = 242406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_6 : currentSum table 144796056 525 12033 b6 = 182665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_7 : currentSum table 144796056 525 12033 b7 = 132044 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_8 : currentSum table 144796056 525 12033 b8 = 95890 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_9 : currentSum table 144796056 525 12033 b9 = 61365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_10 : currentSum table 144796056 525 12033 b10 = 31436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v144796056_11 : currentSum table 144796056 525 12033 b11 = 6536 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v144796056 : semiprimePart table test 144796056 525 0 (12033+1) = 4788926 :=
  to_semiprime table test 144796056 525 12033 12288 4788926 (by decide) eprefix12
    (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 (sum_join table 144796056 525 12033 v144796056_0 v144796056_1) v144796056_2) v144796056_3) v144796056_4) v144796056_5) v144796056_6) v144796056_7) v144796056_8) v144796056_9) v144796056_10) v144796056_11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_0 : currentSum table 149950950 531 12245 b0 = 1303019 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_1 : currentSum table 149950950 531 12245 b1 = 1304993 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_2 : currentSum table 149950950 531 12245 b2 = 731479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_3 : currentSum table 149950950 531 12245 b3 = 486275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_4 : currentSum table 149950950 531 12245 b4 = 347693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_5 : currentSum table 149950950 531 12245 b5 = 252673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_6 : currentSum table 149950950 531 12245 b6 = 191743 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_7 : currentSum table 149950950 531 12245 b7 = 139580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_8 : currentSum table 149950950 531 12245 b8 = 102661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_9 : currentSum table 149950950 531 12245 b9 = 67830 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_10 : currentSum table 149950950 531 12245 b10 = 36642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v149950950_11 : currentSum table 149950950 531 12245 b11 = 10943 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v149950950 : semiprimePart table test 149950950 531 0 (12245+1) = 4975531 :=
  to_semiprime table test 149950950 531 12245 12288 4975531 (by decide) eprefix12
    (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 (sum_join table 149950950 531 12245 v149950950_0 v149950950_1) v149950950_2) v149950950_3) v149950950_4) v149950950_5) v149950950_6) v149950950_7) v149950950_8) v149950950_9) v149950950_10) v149950950_11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_0 : currentSum table 154883688 537 12445 b0 = 1342332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_1 : currentSum table 154883688 537 12445 b1 = 1344774 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_2 : currentSum table 154883688 537 12445 b2 = 754610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_3 : currentSum table 154883688 537 12445 b3 = 502386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_4 : currentSum table 154883688 537 12445 b4 = 360146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_5 : currentSum table 154883688 537 12445 b5 = 262571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_6 : currentSum table 154883688 537 12445 b6 = 200347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_7 : currentSum table 154883688 537 12445 b7 = 146708 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_8 : currentSum table 154883688 537 12445 b8 = 109282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_9 : currentSum table 154883688 537 12445 b9 = 73781 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_10 : currentSum table 154883688 537 12445 b10 = 41774 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_11 : currentSum table 154883688 537 12445 b11 = 15725 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v154883688_12 : currentSum table 154883688 537 12445 b12 = 284 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v154883688 : semiprimePart table test 154883688 537 0 (12445+1) = 5154720 :=
  to_semiprime table test 154883688 537 12445 13312 5154720 (by decide) eprefix13
    (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 (sum_join table 154883688 537 12445 v154883688_0 v154883688_1) v154883688_2) v154883688_3) v154883688_4) v154883688_5) v154883688_6) v154883688_7) v154883688_8) v154883688_9) v154883688_10) v154883688_11) v154883688_12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_0 : currentSum table 159591588 542 12632 b0 = 1354144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_1 : currentSum table 159591588 542 12632 b1 = 1382728 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_2 : currentSum table 159591588 542 12632 b2 = 776567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_3 : currentSum table 159591588 542 12632 b3 = 517728 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_4 : currentSum table 159591588 542 12632 b4 = 372037 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_5 : currentSum table 159591588 542 12632 b5 = 271962 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_6 : currentSum table 159591588 542 12632 b6 = 208372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_7 : currentSum table 159591588 542 12632 b7 = 153752 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_8 : currentSum table 159591588 542 12632 b8 = 115429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_9 : currentSum table 159591588 542 12632 b9 = 79297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_10 : currentSum table 159591588 542 12632 b10 = 46676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_11 : currentSum table 159591588 542 12632 b11 = 20227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v159591588_12 : currentSum table 159591588 542 12632 b12 = 1478 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v159591588 : semiprimePart table test 159591588 542 0 (12632+1) = 5300397 :=
  to_semiprime table test 159591588 542 12632 13312 5300397 (by decide) eprefix13
    (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 (sum_join table 159591588 542 12632 v159591588_0 v159591588_1) v159591588_2) v159591588_3) v159591588_4) v159591588_5) v159591588_6) v159591588_7) v159591588_8) v159591588_9) v159591588_10) v159591588_11) v159591588_12)

end W854.IndexedGroup1
end

section
namespace W854.IndexedGroup2
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_0 : currentSum table 168357858 552 12975 b0 = 1395513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_1 : currentSum table 168357858 552 12975 b1 = 1452929 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_2 : currentSum table 168357858 552 12975 b2 = 817265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_3 : currentSum table 168357858 552 12975 b3 = 546277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_4 : currentSum table 168357858 552 12975 b4 = 394085 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_5 : currentSum table 168357858 552 12975 b5 = 289281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_6 : currentSum table 168357858 552 12975 b6 = 223297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_7 : currentSum table 168357858 552 12975 b7 = 166771 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_8 : currentSum table 168357858 552 12975 b8 = 126880 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_9 : currentSum table 168357858 552 12975 b9 = 89448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_10 : currentSum table 168357858 552 12975 b10 = 56215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_11 : currentSum table 168357858 552 12975 b11 = 28270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v168357858_12 : currentSum table 168357858 552 12975 b12 = 5719 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v168357858 : semiprimePart table test 168357858 552 0 (12975+1) = 5591950 :=
  to_semiprime table test 168357858 552 12975 13312 5591950 (by decide) eprefix13
    (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 (sum_join table 168357858 552 12975 v168357858_0 v168357858_1) v168357858_2) v168357858_3) v168357858_4) v168357858_5) v168357858_6) v168357858_7) v168357858_8) v168357858_9) v168357858_10) v168357858_11) v168357858_12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_0 : currentSum table 172424328 556 13131 b0 = 1426430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_1 : currentSum table 172424328 556 13131 b1 = 1485292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_2 : currentSum table 172424328 556 13131 b2 = 836177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_3 : currentSum table 172424328 556 13131 b3 = 559445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_4 : currentSum table 172424328 556 13131 b4 = 404214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_5 : currentSum table 172424328 556 13131 b5 = 297372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_6 : currentSum table 172424328 556 13131 b6 = 230084 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_7 : currentSum table 172424328 556 13131 b7 = 172790 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_8 : currentSum table 172424328 556 13131 b8 = 132098 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_9 : currentSum table 172424328 556 13131 b9 = 94323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_10 : currentSum table 172424328 556 13131 b10 = 60468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_11 : currentSum table 172424328 556 13131 b11 = 32021 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v172424328_12 : currentSum table 172424328 556 13131 b12 = 8553 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v172424328 : semiprimePart table test 172424328 556 0 (13131+1) = 5739267 :=
  to_semiprime table test 172424328 556 13131 13312 5739267 (by decide) eprefix13
    (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 (sum_join table 172424328 556 13131 v172424328_0 v172424328_1) v172424328_2) v172424328_3) v172424328_4) v172424328_5) v172424328_6) v172424328_7) v172424328_8) v172424328_9) v172424328_10) v172424328_11) v172424328_12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_0 : currentSum table 176289900 560 13277 b0 = 1428558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_1 : currentSum table 176289900 560 13277 b1 = 1516026 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_2 : currentSum table 176289900 560 13277 b2 = 853994 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_3 : currentSum table 176289900 560 13277 b3 = 571910 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_4 : currentSum table 176289900 560 13277 b4 = 413869 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_5 : currentSum table 176289900 560 13277 b5 = 305097 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_6 : currentSum table 176289900 560 13277 b6 = 236488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_7 : currentSum table 176289900 560 13277 b7 = 178587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_8 : currentSum table 176289900 560 13277 b8 = 137178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_9 : currentSum table 176289900 560 13277 b9 = 98797 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_10 : currentSum table 176289900 560 13277 b10 = 64404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_11 : currentSum table 176289900 560 13277 b11 = 35778 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v176289900_12 : currentSum table 176289900 560 13277 b12 = 11620 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v176289900 : semiprimePart table test 176289900 560 0 (13277+1) = 5852306 :=
  to_semiprime table test 176289900 560 13277 13312 5852306 (by decide) eprefix13
    (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 (sum_join table 176289900 560 13277 v176289900_0 v176289900_1) v176289900_2) v176289900_3) v176289900_4) v176289900_5) v176289900_6) v176289900_7) v176289900_8) v176289900_9) v176289900_10) v176289900_11) v176289900_12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_0 : currentSum table 179957220 564 13414 b0 = 1428252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_1 : currentSum table 179957220 564 13414 b1 = 1545223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_2 : currentSum table 179957220 564 13414 b2 = 870770 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_3 : currentSum table 179957220 564 13414 b3 = 583733 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_4 : currentSum table 179957220 564 13414 b4 = 422924 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_5 : currentSum table 179957220 564 13414 b5 = 312404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_6 : currentSum table 179957220 564 13414 b6 = 242736 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_7 : currentSum table 179957220 564 13414 b7 = 183903 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_8 : currentSum table 179957220 564 13414 b8 = 142105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_9 : currentSum table 179957220 564 13414 b9 = 102967 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_10 : currentSum table 179957220 564 13414 b10 = 68081 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_11 : currentSum table 179957220 564 13414 b11 = 39427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_12 : currentSum table 179957220 564 13414 b12 = 14772 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v179957220_13 : currentSum table 179957220 564 13414 b13 = 117 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v179957220 : semiprimePart table test 179957220 564 0 (13414+1) = 5957414 :=
  to_semiprime table test 179957220 564 13414 14336 5957414 (by decide) eprefix14
    (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 (sum_join table 179957220 564 13414 v179957220_0 v179957220_1) v179957220_2) v179957220_3) v179957220_4) v179957220_5) v179957220_6) v179957220_7) v179957220_8) v179957220_9) v179957220_10) v179957220_11) v179957220_12) v179957220_13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_0 : currentSum table 183436296 568 13543 b0 = 1453713 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_1 : currentSum table 183436296 568 13543 b1 = 1572861 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_2 : currentSum table 183436296 568 13543 b2 = 886714 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_3 : currentSum table 183436296 568 13543 b3 = 595005 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_4 : currentSum table 183436296 568 13543 b4 = 431580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_5 : currentSum table 183436296 568 13543 b5 = 319314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_6 : currentSum table 183436296 568 13543 b6 = 248678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_7 : currentSum table 183436296 568 13543 b7 = 188940 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_8 : currentSum table 183436296 568 13543 b8 = 146769 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_9 : currentSum table 183436296 568 13543 b9 = 106964 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_10 : currentSum table 183436296 568 13543 b10 = 71542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_11 : currentSum table 183436296 568 13543 b11 = 42859 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_12 : currentSum table 183436296 568 13543 b12 = 17900 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v183436296_13 : currentSum table 183436296 568 13543 b13 = 554 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v183436296 : semiprimePart table test 183436296 568 0 (13543+1) = 6083393 :=
  to_semiprime table test 183436296 568 13543 14336 6083393 (by decide) eprefix14
    (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 (sum_join table 183436296 568 13543 v183436296_0 v183436296_1) v183436296_2) v183436296_3) v183436296_4) v183436296_5) v183436296_6) v183436296_7) v183436296_8) v183436296_9) v183436296_10) v183436296_11) v183436296_12) v183436296_13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_0 : currentSum table 186720288 571 13664 b0 = 1421373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_1 : currentSum table 186720288 571 13664 b1 = 1598868 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_2 : currentSum table 186720288 571 13664 b2 = 901683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_3 : currentSum table 186720288 571 13664 b3 = 605580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_4 : currentSum table 186720288 571 13664 b4 = 439748 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_5 : currentSum table 186720288 571 13664 b5 = 325791 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_6 : currentSum table 186720288 571 13664 b6 = 254153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_7 : currentSum table 186720288 571 13664 b7 = 193613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_8 : currentSum table 186720288 571 13664 b8 = 151118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_9 : currentSum table 186720288 571 13664 b9 = 110704 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_10 : currentSum table 186720288 571 13664 b10 = 74916 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_11 : currentSum table 186720288 571 13664 b11 = 45987 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_12 : currentSum table 186720288 571 13664 b12 = 20822 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v186720288_13 : currentSum table 186720288 571 13664 b13 = 1350 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v186720288 : semiprimePart table test 186720288 571 0 (13664+1) = 6145706 :=
  to_semiprime table test 186720288 571 13664 14336 6145706 (by decide) eprefix14
    (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 (sum_join table 186720288 571 13664 v186720288_0 v186720288_1) v186720288_2) v186720288_3) v186720288_4) v186720288_5) v186720288_6) v186720288_7) v186720288_8) v186720288_9) v186720288_10) v186720288_11) v186720288_12) v186720288_13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_0 : currentSum table 189831444 574 13777 b0 = 1443171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_1 : currentSum table 189831444 574 13777 b1 = 1623484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_2 : currentSum table 189831444 574 13777 b2 = 915904 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_3 : currentSum table 189831444 574 13777 b3 = 615666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_4 : currentSum table 189831444 574 13777 b4 = 447396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_5 : currentSum table 189831444 574 13777 b5 = 332011 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_6 : currentSum table 189831444 574 13777 b6 = 259307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_7 : currentSum table 189831444 574 13777 b7 = 198058 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_8 : currentSum table 189831444 574 13777 b8 = 155266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_9 : currentSum table 189831444 574 13777 b9 = 114241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_10 : currentSum table 189831444 574 13777 b10 = 78175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_11 : currentSum table 189831444 574 13777 b11 = 48893 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_12 : currentSum table 189831444 574 13777 b12 = 23645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v189831444_13 : currentSum table 189831444 574 13777 b13 = 2339 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v189831444 : semiprimePart table test 189831444 574 0 (13777+1) = 6257556 :=
  to_semiprime table test 189831444 574 13777 14336 6257556 (by decide) eprefix14
    (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 (sum_join table 189831444 574 13777 v189831444_0 v189831444_1) v189831444_2) v189831444_3) v189831444_4) v189831444_5) v189831444_6) v189831444_7) v189831444_8) v189831444_9) v189831444_10) v189831444_11) v189831444_12) v189831444_13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_0 : currentSum table 195537822 580 13983 b0 = 1453849 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_1 : currentSum table 195537822 580 13983 b1 = 1668644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_2 : currentSum table 195537822 580 13983 b2 = 942088 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_3 : currentSum table 195537822 580 13983 b3 = 634050 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_4 : currentSum table 195537822 580 13983 b4 = 461306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_5 : currentSum table 195537822 580 13983 b5 = 343364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_6 : currentSum table 195537822 580 13983 b6 = 268817 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_7 : currentSum table 195537822 580 13983 b7 = 206219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_8 : currentSum table 195537822 580 13983 b8 = 162880 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_9 : currentSum table 195537822 580 13983 b9 = 120758 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_10 : currentSum table 195537822 580 13983 b10 = 84008 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_11 : currentSum table 195537822 580 13983 b11 = 54051 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_12 : currentSum table 195537822 580 13983 b12 = 29103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v195537822_13 : currentSum table 195537822 580 13983 b13 = 4728 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v195537822 : semiprimePart table test 195537822 580 0 (13983+1) = 6433865 :=
  to_semiprime table test 195537822 580 13983 14336 6433865 (by decide) eprefix14
    (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 (sum_join table 195537822 580 13983 v195537822_0 v195537822_1) v195537822_2) v195537822_3) v195537822_4) v195537822_5) v195537822_6) v195537822_7) v195537822_8) v195537822_9) v195537822_10) v195537822_11) v195537822_12) v195537822_13)

end W854.IndexedGroup2
end

section
namespace W854.IndexedGroup3
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_0 : currentSum table 198152034 582 14076 b0 = 1471786 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_1 : currentSum table 198152034 582 14076 b1 = 1689276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_2 : currentSum table 198152034 582 14076 b2 = 954071 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_3 : currentSum table 198152034 582 14076 b3 = 642485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_4 : currentSum table 198152034 582 14076 b4 = 467767 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_5 : currentSum table 198152034 582 14076 b5 = 348564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_6 : currentSum table 198152034 582 14076 b6 = 273158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_7 : currentSum table 198152034 582 14076 b7 = 209877 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_8 : currentSum table 198152034 582 14076 b8 = 166409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_9 : currentSum table 198152034 582 14076 b9 = 123884 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_10 : currentSum table 198152034 582 14076 b10 = 86551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_11 : currentSum table 198152034 582 14076 b11 = 56401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_12 : currentSum table 198152034 582 14076 b12 = 31553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v198152034_13 : currentSum table 198152034 582 14076 b13 = 6165 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v198152034 : semiprimePart table test 198152034 582 0 (14076+1) = 6527947 :=
  to_semiprime table test 198152034 582 14076 14336 6527947 (by decide) eprefix14
    (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 (sum_join table 198152034 582 14076 v198152034_0 v198152034_1) v198152034_2) v198152034_3) v198152034_4) v198152034_5) v198152034_6) v198152034_7) v198152034_8) v198152034_9) v198152034_10) v198152034_11) v198152034_12) v198152034_13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_0 : currentSum table 249968470 629 15810 b0 = 1543207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_1 : currentSum table 249968470 629 15810 b1 = 2093696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_2 : currentSum table 249968470 629 15810 b2 = 1188286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_3 : currentSum table 249968470 629 15810 b3 = 806113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_4 : currentSum table 249968470 629 15810 b4 = 593857 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_5 : currentSum table 249968470 629 15810 b5 = 448936 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_6 : currentSum table 249968470 629 15810 b6 = 359327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_7 : currentSum table 249968470 629 15810 b7 = 282951 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_8 : currentSum table 249968470 629 15810 b8 = 232717 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_9 : currentSum table 249968470 629 15810 b9 = 183567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_10 : currentSum table 249968470 629 15810 b10 = 139181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_11 : currentSum table 249968470 629 15810 b11 = 103705 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_12 : currentSum table 249968470 629 15810 b12 = 76735 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_13 : currentSum table 249968470 629 15810 b13 = 45023 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_14 : currentSum table 249968470 629 15810 b14 = 23364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v249968470_15 : currentSum table 249968470 629 15810 b15 = 2379 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v249968470 : semiprimePart table test 249968470 629 0 (15810+1) = 8123044 :=
  to_semiprime table test 249968470 629 15810 16384 8123044 (by decide) eprefix16
    (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 (sum_join table 249968470 629 15810 v249968470_0 v249968470_1) v249968470_2) v249968470_3) v249968470_4) v249968470_5) v249968470_6) v249968470_7) v249968470_8) v249968470_9) v249968470_10) v249968470_11) v249968470_12) v249968470_13) v249968470_14) v249968470_15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_0 : currentSum table 264129227 641 16252 b0 = 1553493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_1 : currentSum table 264129227 641 16252 b1 = 2202935 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_2 : currentSum table 264129227 641 16252 b2 = 1251459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_3 : currentSum table 264129227 641 16252 b3 = 850356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_4 : currentSum table 264129227 641 16252 b4 = 628009 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_5 : currentSum table 264129227 641 16252 b5 = 475917 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_6 : currentSum table 264129227 641 16252 b6 = 382493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_7 : currentSum table 264129227 641 16252 b7 = 303055 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_8 : currentSum table 264129227 641 16252 b8 = 250498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_9 : currentSum table 264129227 641 16252 b9 = 199449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_10 : currentSum table 264129227 641 16252 b10 = 153147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_11 : currentSum table 264129227 641 16252 b11 = 116872 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_12 : currentSum table 264129227 641 16252 b12 = 89240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_13 : currentSum table 264129227 641 16252 b13 = 55051 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_14 : currentSum table 264129227 641 16252 b14 = 34436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v264129227_15 : currentSum table 264129227 641 16252 b15 = 8659 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v264129227 : semiprimePart table test 264129227 641 0 (16252+1) = 8555069 :=
  to_semiprime table test 264129227 641 16252 16384 8555069 (by decide) eprefix16
    (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 (sum_join table 264129227 641 16252 v264129227_0 v264129227_1) v264129227_2) v264129227_3) v264129227_4) v264129227_5) v264129227_6) v264129227_7) v264129227_8) v264129227_9) v264129227_10) v264129227_11) v264129227_12) v264129227_13) v264129227_14) v264129227_15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_0 : currentSum table 278020431 652 16673 b0 = 1556076 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_1 : currentSum table 278020431 652 16673 b1 = 2309667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_2 : currentSum table 278020431 652 16673 b2 = 1313302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_3 : currentSum table 278020431 652 16673 b3 = 893520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_4 : currentSum table 278020431 652 16673 b4 = 661150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_5 : currentSum table 278020431 652 16673 b5 = 502180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_6 : currentSum table 278020431 652 16673 b6 = 405143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_7 : currentSum table 278020431 652 16673 b7 = 322454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_8 : currentSum table 278020431 652 16673 b8 = 267942 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_9 : currentSum table 278020431 652 16673 b9 = 215046 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_10 : currentSum table 278020431 652 16673 b10 = 166649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_11 : currentSum table 278020431 652 16673 b11 = 129609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_12 : currentSum table 278020431 652 16673 b12 = 101527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_13 : currentSum table 278020431 652 16673 b13 = 65287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_14 : currentSum table 278020431 652 16673 b14 = 45026 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_15 : currentSum table 278020431 652 16673 b15 = 17883 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v278020431_16 : currentSum table 278020431 652 16673 b16 = 771 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v278020431 : semiprimePart table test 278020431 652 0 (16673+1) = 8973232 :=
  to_semiprime table test 278020431 652 16673 17408 8973232 (by decide) eprefix17
    (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 (sum_join table 278020431 652 16673 v278020431_0 v278020431_1) v278020431_2) v278020431_3) v278020431_4) v278020431_5) v278020431_6) v278020431_7) v278020431_8) v278020431_9) v278020431_10) v278020431_11) v278020431_12) v278020431_13) v278020431_14) v278020431_15) v278020431_16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_0 : currentSum table 291614703 663 17076 b0 = 1514609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_1 : currentSum table 291614703 663 17076 b1 = 2413583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_2 : currentSum table 291614703 663 17076 b2 = 1373467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_3 : currentSum table 291614703 663 17076 b3 = 935760 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_4 : currentSum table 291614703 663 17076 b4 = 693451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_5 : currentSum table 291614703 663 17076 b5 = 528036 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_6 : currentSum table 291614703 663 17076 b6 = 427145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_7 : currentSum table 291614703 663 17076 b7 = 341101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_8 : currentSum table 291614703 663 17076 b8 = 285378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_9 : currentSum table 291614703 663 17076 b9 = 230144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_10 : currentSum table 291614703 663 17076 b10 = 179954 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_11 : currentSum table 291614703 663 17076 b11 = 141666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_12 : currentSum table 291614703 663 17076 b12 = 113555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_13 : currentSum table 291614703 663 17076 b13 = 75326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_14 : currentSum table 291614703 663 17076 b14 = 55079 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_15 : currentSum table 291614703 663 17076 b15 = 27315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v291614703_16 : currentSum table 291614703 663 17076 b16 = 4771 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v291614703 : semiprimePart table test 291614703 663 0 (17076+1) = 9340340 :=
  to_semiprime table test 291614703 663 17076 17408 9340340 (by decide) eprefix17
    (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 (sum_join table 291614703 663 17076 v291614703_0 v291614703_1) v291614703_2) v291614703_3) v291614703_4) v291614703_5) v291614703_6) v291614703_7) v291614703_8) v291614703_9) v291614703_10) v291614703_11) v291614703_12) v291614703_13) v291614703_14) v291614703_15) v291614703_16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_0 : currentSum table 304876969 673 17460 b0 = 1539996 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_1 : currentSum table 304876969 673 17460 b1 = 2514763 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_2 : currentSum table 304876969 673 17460 b2 = 1431801 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_3 : currentSum table 304876969 673 17460 b3 = 976777 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_4 : currentSum table 304876969 673 17460 b4 = 724663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_5 : currentSum table 304876969 673 17460 b5 = 553406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_6 : currentSum table 304876969 673 17460 b6 = 448415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_7 : currentSum table 304876969 673 17460 b7 = 359331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_8 : currentSum table 304876969 673 17460 b8 = 302229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_9 : currentSum table 304876969 673 17460 b9 = 244598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_10 : currentSum table 304876969 673 17460 b10 = 193029 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_11 : currentSum table 304876969 673 17460 b11 = 153208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_12 : currentSum table 304876969 673 17460 b12 = 125203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_13 : currentSum table 304876969 673 17460 b13 = 85285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_14 : currentSum table 304876969 673 17460 b14 = 65366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_15 : currentSum table 304876969 673 17460 b15 = 35720 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_16 : currentSum table 304876969 673 17460 b16 = 11959 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v304876969_17 : currentSum table 304876969 673 17460 b17 = 39 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v304876969 : semiprimePart table test 304876969 673 0 (17460+1) = 9765788 :=
  to_semiprime table test 304876969 673 17460 18432 9765788 (by decide) eprefix18
    (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 (sum_join table 304876969 673 17460 v304876969_0 v304876969_1) v304876969_2) v304876969_3) v304876969_4) v304876969_5) v304876969_6) v304876969_7) v304876969_8) v304876969_9) v304876969_10) v304876969_11) v304876969_12) v304876969_13) v304876969_14) v304876969_15) v304876969_16) v304876969_17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_0 : currentSum table 317792219 682 17826 b0 = 1560765 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_1 : currentSum table 317792219 682 17826 b1 = 2612551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_2 : currentSum table 317792219 682 17826 b2 = 1488555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_3 : currentSum table 317792219 682 17826 b3 = 1016527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_4 : currentSum table 317792219 682 17826 b4 = 754889 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_5 : currentSum table 317792219 682 17826 b5 = 577945 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_6 : currentSum table 317792219 682 17826 b6 = 468947 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_7 : currentSum table 317792219 682 17826 b7 = 377180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_8 : currentSum table 317792219 682 17826 b8 = 318251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_9 : currentSum table 317792219 682 17826 b9 = 259219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_10 : currentSum table 317792219 682 17826 b10 = 205467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_11 : currentSum table 317792219 682 17826 b11 = 164670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_12 : currentSum table 317792219 682 17826 b12 = 136065 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_13 : currentSum table 317792219 682 17826 b13 = 94879 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_14 : currentSum table 317792219 682 17826 b14 = 75313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_15 : currentSum table 317792219 682 17826 b15 = 44525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_16 : currentSum table 317792219 682 17826 b16 = 19608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v317792219_17 : currentSum table 317792219 682 17826 b17 = 1922 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v317792219 : semiprimePart table test 317792219 682 0 (17826+1) = 10177278 :=
  to_semiprime table test 317792219 682 17826 18432 10177278 (by decide) eprefix18
    (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 (sum_join table 317792219 682 17826 v317792219_0 v317792219_1) v317792219_2) v317792219_3) v317792219_4) v317792219_5) v317792219_6) v317792219_7) v317792219_8) v317792219_9) v317792219_10) v317792219_11) v317792219_12) v317792219_13) v317792219_14) v317792219_15) v317792219_16) v317792219_17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_0 : currentSum table 330342688 691 18175 b0 = 1537543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_1 : currentSum table 330342688 691 18175 b1 = 2707546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_2 : currentSum table 330342688 691 18175 b2 = 1543580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_3 : currentSum table 330342688 691 18175 b3 = 1055062 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_4 : currentSum table 330342688 691 18175 b4 = 784289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_5 : currentSum table 330342688 691 18175 b5 = 601616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_6 : currentSum table 330342688 691 18175 b6 = 488978 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_7 : currentSum table 330342688 691 18175 b7 = 394413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_8 : currentSum table 330342688 691 18175 b8 = 333702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_9 : currentSum table 330342688 691 18175 b9 = 273440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_10 : currentSum table 330342688 691 18175 b10 = 217408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_11 : currentSum table 330342688 691 18175 b11 = 175793 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_12 : currentSum table 330342688 691 18175 b12 = 146448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_13 : currentSum table 330342688 691 18175 b13 = 104171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_14 : currentSum table 330342688 691 18175 b14 = 85178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_15 : currentSum table 330342688 691 18175 b15 = 52957 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_16 : currentSum table 330342688 691 18175 b16 = 26853 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v330342688_17 : currentSum table 330342688 691 18175 b17 = 6435 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v330342688 : semiprimePart table test 330342688 691 0 (18175+1) = 10535412 :=
  to_semiprime table test 330342688 691 18175 18432 10535412 (by decide) eprefix18
    (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 (sum_join table 330342688 691 18175 v330342688_0 v330342688_1) v330342688_2) v330342688_3) v330342688_4) v330342688_5) v330342688_6) v330342688_7) v330342688_8) v330342688_9) v330342688_10) v330342688_11) v330342688_12) v330342688_13) v330342688_14) v330342688_15) v330342688_16) v330342688_17)

end W854.IndexedGroup3
end

section
namespace W854.IndexedGroup4
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_0 : currentSum table 342505158 699 18506 b0 = 1589398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_1 : currentSum table 342505158 699 18506 b1 = 2799337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_2 : currentSum table 342505158 699 18506 b2 = 1596630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_3 : currentSum table 342505158 699 18506 b3 = 1092095 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_4 : currentSum table 342505158 699 18506 b4 = 812915 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_5 : currentSum table 342505158 699 18506 b5 = 624280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_6 : currentSum table 342505158 699 18506 b6 = 508448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_7 : currentSum table 342505158 699 18506 b7 = 410973 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_8 : currentSum table 342505158 699 18506 b8 = 348626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_9 : currentSum table 342505158 699 18506 b9 = 286906 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_10 : currentSum table 342505158 699 18506 b10 = 229184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_11 : currentSum table 342505158 699 18506 b11 = 186495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_12 : currentSum table 342505158 699 18506 b12 = 156819 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_13 : currentSum table 342505158 699 18506 b13 = 112729 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_14 : currentSum table 342505158 699 18506 b14 = 94482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_15 : currentSum table 342505158 699 18506 b15 = 61258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_16 : currentSum table 342505158 699 18506 b16 = 34425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_17 : currentSum table 342505158 699 18506 b17 = 12588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v342505158_18 : currentSum table 342505158 699 18506 b18 = 84 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v342505158 : semiprimePart table test 342505158 699 0 (18506+1) = 10957672 :=
  to_semiprime table test 342505158 699 18506 19456 10957672 (by decide) eprefix19
    (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 (sum_join table 342505158 699 18506 v342505158_0 v342505158_1) v342505158_2) v342505158_3) v342505158_4) v342505158_5) v342505158_6) v342505158_7) v342505158_8) v342505158_9) v342505158_10) v342505158_11) v342505158_12) v342505158_13) v342505158_14) v342505158_15) v342505158_16) v342505158_17) v342505158_18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_0 : currentSum table 354277140 707 18822 b0 = 1597653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_1 : currentSum table 354277140 707 18822 b1 = 2888081 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_2 : currentSum table 354277140 707 18822 b2 = 1647796 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_3 : currentSum table 354277140 707 18822 b3 = 1127883 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_4 : currentSum table 354277140 707 18822 b4 = 840389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_5 : currentSum table 354277140 707 18822 b5 = 646183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_6 : currentSum table 354277140 707 18822 b6 = 527335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_7 : currentSum table 354277140 707 18822 b7 = 426667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_8 : currentSum table 354277140 707 18822 b8 = 363213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_9 : currentSum table 354277140 707 18822 b9 = 299766 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_10 : currentSum table 354277140 707 18822 b10 = 240854 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_11 : currentSum table 354277140 707 18822 b11 = 196734 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_12 : currentSum table 354277140 707 18822 b12 = 166746 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_13 : currentSum table 354277140 707 18822 b13 = 120929 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_14 : currentSum table 354277140 707 18822 b14 = 103616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_15 : currentSum table 354277140 707 18822 b15 = 69337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_16 : currentSum table 354277140 707 18822 b16 = 41554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_17 : currentSum table 354277140 707 18822 b17 = 19671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v354277140_18 : currentSum table 354277140 707 18822 b18 = 1248 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v354277140 : semiprimePart table test 354277140 707 0 (18822+1) = 11325655 :=
  to_semiprime table test 354277140 707 18822 19456 11325655 (by decide) eprefix19
    (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 (sum_join table 354277140 707 18822 v354277140_0 v354277140_1) v354277140_2) v354277140_3) v354277140_4) v354277140_5) v354277140_6) v354277140_7) v354277140_8) v354277140_9) v354277140_10) v354277140_11) v354277140_12) v354277140_13) v354277140_14) v354277140_15) v354277140_16) v354277140_17) v354277140_18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_0 : currentSum table 365648279 715 19121 b0 = 1602183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_1 : currentSum table 365648279 715 19121 b1 = 2973712 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_2 : currentSum table 365648279 715 19121 b2 = 1697197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_3 : currentSum table 365648279 715 19121 b3 = 1162327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_4 : currentSum table 365648279 715 19121 b4 = 867010 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_5 : currentSum table 365648279 715 19121 b5 = 666986 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_6 : currentSum table 365648279 715 19121 b6 = 545577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_7 : currentSum table 365648279 715 19121 b7 = 441923 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_8 : currentSum table 365648279 715 19121 b8 = 377304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_9 : currentSum table 365648279 715 19121 b9 = 312061 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_10 : currentSum table 365648279 715 19121 b10 = 252117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_11 : currentSum table 365648279 715 19121 b11 = 206350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_12 : currentSum table 365648279 715 19121 b12 = 176409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_13 : currentSum table 365648279 715 19121 b13 = 129140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_14 : currentSum table 365648279 715 19121 b14 = 112001 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_15 : currentSum table 365648279 715 19121 b15 = 76981 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_16 : currentSum table 365648279 715 19121 b16 = 48589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_17 : currentSum table 365648279 715 19121 b17 = 26696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v365648279_18 : currentSum table 365648279 715 19121 b18 = 4126 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v365648279 : semiprimePart table test 365648279 715 0 (19121+1) = 11678689 :=
  to_semiprime table test 365648279 715 19121 19456 11678689 (by decide) eprefix19
    (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 (sum_join table 365648279 715 19121 v365648279_0 v365648279_1) v365648279_2) v365648279_3) v365648279_4) v365648279_5) v365648279_6) v365648279_7) v365648279_8) v365648279_9) v365648279_10) v365648279_11) v365648279_12) v365648279_13) v365648279_14) v365648279_15) v365648279_16) v365648279_17) v365648279_18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_0 : currentSum table 376611773 722 19406 b0 = 1602933 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_1 : currentSum table 376611773 722 19406 b1 = 3055845 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_2 : currentSum table 376611773 722 19406 b2 = 1744675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_3 : currentSum table 376611773 722 19406 b3 = 1195481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_4 : currentSum table 376611773 722 19406 b4 = 892418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_5 : currentSum table 376611773 722 19406 b5 = 687080 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_6 : currentSum table 376611773 722 19406 b6 = 563168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_7 : currentSum table 376611773 722 19406 b7 = 456705 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_8 : currentSum table 376611773 722 19406 b8 = 390895 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_9 : currentSum table 376611773 722 19406 b9 = 323950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_10 : currentSum table 376611773 722 19406 b10 = 262669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_11 : currentSum table 376611773 722 19406 b11 = 216004 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_12 : currentSum table 376611773 722 19406 b12 = 185563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_13 : currentSum table 376611773 722 19406 b13 = 136950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_14 : currentSum table 376611773 722 19406 b14 = 119843 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_15 : currentSum table 376611773 722 19406 b15 = 84485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_16 : currentSum table 376611773 722 19406 b16 = 55406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_17 : currentSum table 376611773 722 19406 b17 = 33284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v376611773_18 : currentSum table 376611773 722 19406 b18 = 8676 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v376611773 : semiprimePart table test 376611773 722 0 (19406+1) = 12016030 :=
  to_semiprime table test 376611773 722 19406 19456 12016030 (by decide) eprefix19
    (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 (sum_join table 376611773 722 19406 v376611773_0 v376611773_1) v376611773_2) v376611773_3) v376611773_4) v376611773_5) v376611773_6) v376611773_7) v376611773_8) v376611773_9) v376611773_10) v376611773_11) v376611773_12) v376611773_13) v376611773_14) v376611773_15) v376611773_16) v376611773_17) v376611773_18)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_0 : currentSum table 387169636 728 19676 b0 = 1600394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_1 : currentSum table 387169636 728 19676 b1 = 3134626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_2 : currentSum table 387169636 728 19676 b2 = 1790216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_3 : currentSum table 387169636 728 19676 b3 = 1227325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_4 : currentSum table 387169636 728 19676 b4 = 916993 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_5 : currentSum table 387169636 728 19676 b5 = 706500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_6 : currentSum table 387169636 728 19676 b6 = 579826 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_7 : currentSum table 387169636 728 19676 b7 = 470966 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_8 : currentSum table 387169636 728 19676 b8 = 403781 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_9 : currentSum table 387169636 728 19676 b9 = 335274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_10 : currentSum table 387169636 728 19676 b10 = 272802 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_11 : currentSum table 387169636 728 19676 b11 = 225449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_12 : currentSum table 387169636 728 19676 b12 = 194254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_13 : currentSum table 387169636 728 19676 b13 = 144438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_14 : currentSum table 387169636 728 19676 b14 = 127717 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_15 : currentSum table 387169636 728 19676 b15 = 91374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_16 : currentSum table 387169636 728 19676 b16 = 61805 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_17 : currentSum table 387169636 728 19676 b17 = 39850 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_18 : currentSum table 387169636 728 19676 b18 = 13996 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v387169636_19 : currentSum table 387169636 728 19676 b19 = 569 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v387169636 : semiprimePart table test 387169636 728 0 (19676+1) = 12338155 :=
  to_semiprime table test 387169636 728 19676 20480 12338155 (by decide) eprefix20
    (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 (sum_join table 387169636 728 19676 v387169636_0 v387169636_1) v387169636_2) v387169636_3) v387169636_4) v387169636_5) v387169636_6) v387169636_7) v387169636_8) v387169636_9) v387169636_10) v387169636_11) v387169636_12) v387169636_13) v387169636_14) v387169636_15) v387169636_16) v387169636_17) v387169636_18) v387169636_19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_0 : currentSum table 397326352 735 19933 b0 = 1594423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_1 : currentSum table 397326352 735 19933 b1 = 3210421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_2 : currentSum table 397326352 735 19933 b2 = 1834003 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_3 : currentSum table 397326352 735 19933 b3 = 1257794 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_4 : currentSum table 397326352 735 19933 b4 = 940589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_5 : currentSum table 397326352 735 19933 b5 = 725183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_6 : currentSum table 397326352 735 19933 b6 = 595962 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_7 : currentSum table 397326352 735 19933 b7 = 484702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_8 : currentSum table 397326352 735 19933 b8 = 415864 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_9 : currentSum table 397326352 735 19933 b9 = 346488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_10 : currentSum table 397326352 735 19933 b10 = 282338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_11 : currentSum table 397326352 735 19933 b11 = 234607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_12 : currentSum table 397326352 735 19933 b12 = 202489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_13 : currentSum table 397326352 735 19933 b13 = 151735 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_14 : currentSum table 397326352 735 19933 b14 = 135322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_15 : currentSum table 397326352 735 19933 b15 = 97779 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_16 : currentSum table 397326352 735 19933 b16 = 68061 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_17 : currentSum table 397326352 735 19933 b17 = 46169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_18 : currentSum table 397326352 735 19933 b18 = 19083 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v397326352_19 : currentSum table 397326352 735 19933 b19 = 2554 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v397326352 : semiprimePart table test 397326352 735 0 (19933+1) = 12645566 :=
  to_semiprime table test 397326352 735 19933 20480 12645566 (by decide) eprefix20
    (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 (sum_join table 397326352 735 19933 v397326352_0 v397326352_1) v397326352_2) v397326352_3) v397326352_4) v397326352_5) v397326352_6) v397326352_7) v397326352_8) v397326352_9) v397326352_10) v397326352_11) v397326352_12) v397326352_13) v397326352_14) v397326352_15) v397326352_16) v397326352_17) v397326352_18) v397326352_19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_0 : currentSum table 407074454 741 20176 b0 = 1585102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_1 : currentSum table 407074454 741 20176 b1 = 3282848 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_2 : currentSum table 407074454 741 20176 b2 = 1875837 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_3 : currentSum table 407074454 741 20176 b3 = 1287047 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_4 : currentSum table 407074454 741 20176 b4 = 963146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_5 : currentSum table 407074454 741 20176 b5 = 743084 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_6 : currentSum table 407074454 741 20176 b6 = 611276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_7 : currentSum table 407074454 741 20176 b7 = 497796 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_8 : currentSum table 407074454 741 20176 b8 = 427538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_9 : currentSum table 407074454 741 20176 b9 = 357157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_10 : currentSum table 407074454 741 20176 b10 = 291596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_11 : currentSum table 407074454 741 20176 b11 = 243170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_12 : currentSum table 407074454 741 20176 b12 = 210696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_13 : currentSum table 407074454 741 20176 b13 = 158596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_14 : currentSum table 407074454 741 20176 b14 = 142474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_15 : currentSum table 407074454 741 20176 b15 = 104011 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_16 : currentSum table 407074454 741 20176 b16 = 73926 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_17 : currentSum table 407074454 741 20176 b17 = 52133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_18 : currentSum table 407074454 741 20176 b18 = 24067 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v407074454_19 : currentSum table 407074454 741 20176 b19 = 5661 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v407074454 : semiprimePart table test 407074454 741 0 (20176+1) = 12937161 :=
  to_semiprime table test 407074454 741 20176 20480 12937161 (by decide) eprefix20
    (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 (sum_join table 407074454 741 20176 v407074454_0 v407074454_1) v407074454_2) v407074454_3) v407074454_4) v407074454_5) v407074454_6) v407074454_7) v407074454_8) v407074454_9) v407074454_10) v407074454_11) v407074454_12) v407074454_13) v407074454_14) v407074454_15) v407074454_16) v407074454_17) v407074454_18) v407074454_19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_0 : currentSum table 416426311 746 20406 b0 = 1572602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_1 : currentSum table 416426311 746 20406 b1 = 3352421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_2 : currentSum table 416426311 746 20406 b2 = 1916057 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_3 : currentSum table 416426311 746 20406 b3 = 1315075 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_4 : currentSum table 416426311 746 20406 b4 = 984696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_5 : currentSum table 416426311 746 20406 b5 = 760282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_6 : currentSum table 416426311 746 20406 b6 = 625764 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_7 : currentSum table 416426311 746 20406 b7 = 510411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_8 : currentSum table 416426311 746 20406 b8 = 438804 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_9 : currentSum table 416426311 746 20406 b9 = 367384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_10 : currentSum table 416426311 746 20406 b10 = 300464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_11 : currentSum table 416426311 746 20406 b11 = 251233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_12 : currentSum table 416426311 746 20406 b12 = 218679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_13 : currentSum table 416426311 746 20406 b13 = 165010 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_14 : currentSum table 416426311 746 20406 b14 = 149418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_15 : currentSum table 416426311 746 20406 b15 = 110219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_16 : currentSum table 416426311 746 20406 b16 = 79401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_17 : currentSum table 416426311 746 20406 b17 = 57748 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_18 : currentSum table 416426311 746 20406 b18 = 28950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v416426311_19 : currentSum table 416426311 746 20406 b19 = 9697 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v416426311 : semiprimePart table test 416426311 746 0 (20406+1) = 13214315 :=
  to_semiprime table test 416426311 746 20406 20480 13214315 (by decide) eprefix20
    (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 (sum_join table 416426311 746 20406 v416426311_0 v416426311_1) v416426311_2) v416426311_3) v416426311_4) v416426311_5) v416426311_6) v416426311_7) v416426311_8) v416426311_9) v416426311_10) v416426311_11) v416426311_12) v416426311_13) v416426311_14) v416426311_15) v416426311_16) v416426311_17) v416426311_18) v416426311_19)

end W854.IndexedGroup4
end

section
namespace W854.IndexedGroup5
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_0 : currentSum table 425382132 752 20624 b0 = 1557311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_1 : currentSum table 425382132 752 20624 b1 = 3418772 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_2 : currentSum table 425382132 752 20624 b2 = 1954382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_3 : currentSum table 425382132 752 20624 b3 = 1341801 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_4 : currentSum table 425382132 752 20624 b4 = 1005265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_5 : currentSum table 425382132 752 20624 b5 = 776736 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_6 : currentSum table 425382132 752 20624 b6 = 639608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_7 : currentSum table 425382132 752 20624 b7 = 522557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_8 : currentSum table 425382132 752 20624 b8 = 449585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_9 : currentSum table 425382132 752 20624 b9 = 377086 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_10 : currentSum table 425382132 752 20624 b10 = 308784 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_11 : currentSum table 425382132 752 20624 b11 = 258975 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_12 : currentSum table 425382132 752 20624 b12 = 226375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_13 : currentSum table 425382132 752 20624 b13 = 171153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_14 : currentSum table 425382132 752 20624 b14 = 156166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_15 : currentSum table 425382132 752 20624 b15 = 116087 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_16 : currentSum table 425382132 752 20624 b16 = 84419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_17 : currentSum table 425382132 752 20624 b17 = 63299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_18 : currentSum table 425382132 752 20624 b18 = 33557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_19 : currentSum table 425382132 752 20624 b19 = 14493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v425382132_20 : currentSum table 425382132 752 20624 b20 = 160 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v425382132 : semiprimePart table test 425382132 752 0 (20624+1) = 13476571 :=
  to_semiprime table test 425382132 752 20624 21504 13476571 (by decide) eprefix21
    (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 (sum_join table 425382132 752 20624 v425382132_0 v425382132_1) v425382132_2) v425382132_3) v425382132_4) v425382132_5) v425382132_6) v425382132_7) v425382132_8) v425382132_9) v425382132_10) v425382132_11) v425382132_12) v425382132_13) v425382132_14) v425382132_15) v425382132_16) v425382132_17) v425382132_18) v425382132_19) v425382132_20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_0 : currentSum table 433951892 757 20831 b0 = 1539257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_1 : currentSum table 433951892 757 20831 b1 = 3482202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_2 : currentSum table 433951892 757 20831 b2 = 1991003 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_3 : currentSum table 433951892 757 20831 b3 = 1367543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_4 : currentSum table 433951892 757 20831 b4 = 1024990 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_5 : currentSum table 433951892 757 20831 b5 = 792508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_6 : currentSum table 433951892 757 20831 b6 = 652680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_7 : currentSum table 433951892 757 20831 b7 = 534236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_8 : currentSum table 433951892 757 20831 b8 = 460033 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_9 : currentSum table 433951892 757 20831 b9 = 386226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_10 : currentSum table 433951892 757 20831 b10 = 316893 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_11 : currentSum table 433951892 757 20831 b11 = 266241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_12 : currentSum table 433951892 757 20831 b12 = 233766 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_13 : currentSum table 433951892 757 20831 b13 = 177123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_14 : currentSum table 433951892 757 20831 b14 = 162409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_15 : currentSum table 433951892 757 20831 b15 = 121623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_16 : currentSum table 433951892 757 20831 b16 = 89406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_17 : currentSum table 433951892 757 20831 b17 = 68412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_18 : currentSum table 433951892 757 20831 b18 = 37844 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_19 : currentSum table 433951892 757 20831 b19 = 19306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v433951892_20 : currentSum table 433951892 757 20831 b20 = 1098 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v433951892 : semiprimePart table test 433951892 757 0 (20831+1) = 13724799 :=
  to_semiprime table test 433951892 757 20831 21504 13724799 (by decide) eprefix21
    (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 (sum_join table 433951892 757 20831 v433951892_0 v433951892_1) v433951892_2) v433951892_3) v433951892_4) v433951892_5) v433951892_6) v433951892_7) v433951892_8) v433951892_9) v433951892_10) v433951892_11) v433951892_12) v433951892_13) v433951892_14) v433951892_15) v433951892_16) v433951892_17) v433951892_18) v433951892_19) v433951892_20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_0 : currentSum table 442136883 761 21027 b0 = 1518482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_1 : currentSum table 442136883 761 21027 b1 = 3542543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_2 : currentSum table 442136883 761 21027 b2 = 2025950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_3 : currentSum table 442136883 761 21027 b3 = 1391977 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_4 : currentSum table 442136883 761 21027 b4 = 1043612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_5 : currentSum table 442136883 761 21027 b5 = 807589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_6 : currentSum table 442136883 761 21027 b6 = 665233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_7 : currentSum table 442136883 761 21027 b7 = 545227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_8 : currentSum table 442136883 761 21027 b8 = 469978 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_9 : currentSum table 442136883 761 21027 b9 = 394725 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_10 : currentSum table 442136883 761 21027 b10 = 324858 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_11 : currentSum table 442136883 761 21027 b11 = 273235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_12 : currentSum table 442136883 761 21027 b12 = 240598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_13 : currentSum table 442136883 761 21027 b13 = 182972 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_14 : currentSum table 442136883 761 21027 b14 = 168346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_15 : currentSum table 442136883 761 21027 b15 = 126889 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_16 : currentSum table 442136883 761 21027 b16 = 94277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_17 : currentSum table 442136883 761 21027 b17 = 73140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_18 : currentSum table 442136883 761 21027 b18 = 41988 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_19 : currentSum table 442136883 761 21027 b19 = 23830 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v442136883_20 : currentSum table 442136883 761 21027 b20 = 2802 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v442136883 : semiprimePart table test 442136883 761 0 (21027+1) = 13958251 :=
  to_semiprime table test 442136883 761 21027 21504 13958251 (by decide) eprefix21
    (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 (sum_join table 442136883 761 21027 v442136883_0 v442136883_1) v442136883_2) v442136883_3) v442136883_4) v442136883_5) v442136883_6) v442136883_7) v442136883_8) v442136883_9) v442136883_10) v442136883_11) v442136883_12) v442136883_13) v442136883_14) v442136883_15) v442136883_16) v442136883_17) v442136883_18) v442136883_19) v442136883_20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_0 : currentSum table 449957074 766 21212 b0 = 1543181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_1 : currentSum table 449957074 766 21212 b1 = 3600199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_2 : currentSum table 449957074 766 21212 b2 = 2059238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_3 : currentSum table 449957074 766 21212 b3 = 1415258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_4 : currentSum table 449957074 766 21212 b4 = 1061526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_5 : currentSum table 449957074 766 21212 b5 = 821757 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_6 : currentSum table 449957074 766 21212 b6 = 677411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_7 : currentSum table 449957074 766 21212 b7 = 555720 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_8 : currentSum table 449957074 766 21212 b8 = 479485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_9 : currentSum table 449957074 766 21212 b9 = 402951 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_10 : currentSum table 449957074 766 21212 b10 = 332289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_11 : currentSum table 449957074 766 21212 b11 = 280000 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_12 : currentSum table 449957074 766 21212 b12 = 247010 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_13 : currentSum table 449957074 766 21212 b13 = 188613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_14 : currentSum table 449957074 766 21212 b14 = 173946 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_15 : currentSum table 449957074 766 21212 b15 = 131997 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_16 : currentSum table 449957074 766 21212 b16 = 98969 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_17 : currentSum table 449957074 766 21212 b17 = 77460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_18 : currentSum table 449957074 766 21212 b18 = 46016 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_19 : currentSum table 449957074 766 21212 b19 = 28081 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v449957074_20 : currentSum table 449957074 766 21212 b20 = 5248 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v449957074 : semiprimePart table test 449957074 766 0 (21212+1) = 14226355 :=
  to_semiprime table test 449957074 766 21212 21504 14226355 (by decide) eprefix21
    (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 (sum_join table 449957074 766 21212 v449957074_0 v449957074_1) v449957074_2) v449957074_3) v449957074_4) v449957074_5) v449957074_6) v449957074_7) v449957074_8) v449957074_9) v449957074_10) v449957074_11) v449957074_12) v449957074_13) v449957074_14) v449957074_15) v449957074_16) v449957074_17) v449957074_18) v449957074_19) v449957074_20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_0 : currentSum table 457419172 770 21387 b0 = 1518081 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_1 : currentSum table 457419172 770 21387 b1 = 3655292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_2 : currentSum table 457419172 770 21387 b2 = 2090939 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_3 : currentSum table 457419172 770 21387 b3 = 1437540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_4 : currentSum table 457419172 770 21387 b4 = 1078612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_5 : currentSum table 457419172 770 21387 b5 = 835378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_6 : currentSum table 457419172 770 21387 b6 = 689012 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_7 : currentSum table 457419172 770 21387 b7 = 565637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_8 : currentSum table 457419172 770 21387 b8 = 488438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_9 : currentSum table 457419172 770 21387 b9 = 410821 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_10 : currentSum table 457419172 770 21387 b10 = 339411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_11 : currentSum table 457419172 770 21387 b11 = 286288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_12 : currentSum table 457419172 770 21387 b12 = 253153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_13 : currentSum table 457419172 770 21387 b13 = 194024 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_14 : currentSum table 457419172 770 21387 b14 = 179259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_15 : currentSum table 457419172 770 21387 b15 = 136968 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_16 : currentSum table 457419172 770 21387 b16 = 103322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_17 : currentSum table 457419172 770 21387 b17 = 81761 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_18 : currentSum table 457419172 770 21387 b18 = 49673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_19 : currentSum table 457419172 770 21387 b19 = 32077 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v457419172_20 : currentSum table 457419172 770 21387 b20 = 8268 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v457419172 : semiprimePart table test 457419172 770 0 (21387+1) = 14433954 :=
  to_semiprime table test 457419172 770 21387 21504 14433954 (by decide) eprefix21
    (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 (sum_join table 457419172 770 21387 v457419172_0 v457419172_1) v457419172_2) v457419172_3) v457419172_4) v457419172_5) v457419172_6) v457419172_7) v457419172_8) v457419172_9) v457419172_10) v457419172_11) v457419172_12) v457419172_13) v457419172_14) v457419172_15) v457419172_16) v457419172_17) v457419172_18) v457419172_19) v457419172_20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_0 : currentSum table 464532012 774 21553 b0 = 1490795 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_1 : currentSum table 464532012 774 21553 b1 = 3707691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_2 : currentSum table 464532012 774 21553 b2 = 2121136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_3 : currentSum table 464532012 774 21553 b3 = 1458684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_4 : currentSum table 464532012 774 21553 b4 = 1094872 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_5 : currentSum table 464532012 774 21553 b5 = 848230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_6 : currentSum table 464532012 774 21553 b6 = 699995 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_7 : currentSum table 464532012 774 21553 b7 = 575050 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_8 : currentSum table 464532012 774 21553 b8 = 496989 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_9 : currentSum table 464532012 774 21553 b9 = 418371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_10 : currentSum table 464532012 774 21553 b10 = 346219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_11 : currentSum table 464532012 774 21553 b11 = 292229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_12 : currentSum table 464532012 774 21553 b12 = 258987 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_13 : currentSum table 464532012 774 21553 b13 = 199271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_14 : currentSum table 464532012 774 21553 b14 = 184359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_15 : currentSum table 464532012 774 21553 b15 = 141550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_16 : currentSum table 464532012 774 21553 b16 = 107478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_17 : currentSum table 464532012 774 21553 b17 = 85977 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_18 : currentSum table 464532012 774 21553 b18 = 53200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_19 : currentSum table 464532012 774 21553 b19 = 35915 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_20 : currentSum table 464532012 774 21553 b20 = 11644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v464532012_21 : currentSum table 464532012 774 21553 b21 = 32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v464532012 : semiprimePart table test 464532012 774 0 (21553+1) = 14628674 :=
  to_semiprime table test 464532012 774 21553 22528 14628674 (by decide) eprefix22
    (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 (sum_join table 464532012 774 21553 v464532012_0 v464532012_1) v464532012_2) v464532012_3) v464532012_4) v464532012_5) v464532012_6) v464532012_7) v464532012_8) v464532012_9) v464532012_10) v464532012_11) v464532012_12) v464532012_13) v464532012_14) v464532012_15) v464532012_16) v464532012_17) v464532012_18) v464532012_19) v464532012_20) v464532012_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_0 : currentSum table 471306557 778 21709 b0 = 1510727 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_1 : currentSum table 471306557 778 21709 b1 = 3757461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_2 : currentSum table 471306557 778 21709 b2 = 2149839 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_3 : currentSum table 471306557 778 21709 b3 = 1478846 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_4 : currentSum table 471306557 778 21709 b4 = 1110218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_5 : currentSum table 471306557 778 21709 b5 = 860535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_6 : currentSum table 471306557 778 21709 b6 = 710513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_7 : currentSum table 471306557 778 21709 b7 = 583934 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_8 : currentSum table 471306557 778 21709 b8 = 505250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_9 : currentSum table 471306557 778 21709 b9 = 425595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_10 : currentSum table 471306557 778 21709 b10 = 352585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_11 : currentSum table 471306557 778 21709 b11 = 298000 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_12 : currentSum table 471306557 778 21709 b12 = 264548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_13 : currentSum table 471306557 778 21709 b13 = 204095 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_14 : currentSum table 471306557 778 21709 b14 = 189345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_15 : currentSum table 471306557 778 21709 b15 = 145836 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_16 : currentSum table 471306557 778 21709 b16 = 111363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_17 : currentSum table 471306557 778 21709 b17 = 90063 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_18 : currentSum table 471306557 778 21709 b18 = 56346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_19 : currentSum table 471306557 778 21709 b19 = 39658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_20 : currentSum table 471306557 778 21709 b20 = 14921 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v471306557_21 : currentSum table 471306557 778 21709 b21 = 527 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v471306557 : semiprimePart table test 471306557 778 0 (21709+1) = 14860205 :=
  to_semiprime table test 471306557 778 21709 22528 14860205 (by decide) eprefix22
    (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 (sum_join table 471306557 778 21709 v471306557_0 v471306557_1) v471306557_2) v471306557_3) v471306557_4) v471306557_5) v471306557_6) v471306557_7) v471306557_8) v471306557_9) v471306557_10) v471306557_11) v471306557_12) v471306557_13) v471306557_14) v471306557_15) v471306557_16) v471306557_17) v471306557_18) v471306557_19) v471306557_20) v471306557_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_0 : currentSum table 477756544 781 21857 b0 = 1529826 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_1 : currentSum table 477756544 781 21857 b1 = 3804697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_2 : currentSum table 477756544 781 21857 b2 = 2177278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_3 : currentSum table 477756544 781 21857 b3 = 1498063 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_4 : currentSum table 477756544 781 21857 b4 = 1124953 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_5 : currentSum table 477756544 781 21857 b5 = 872263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_6 : currentSum table 477756544 781 21857 b6 = 720485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_7 : currentSum table 477756544 781 21857 b7 = 592340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_8 : currentSum table 477756544 781 21857 b8 = 513078 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_9 : currentSum table 477756544 781 21857 b9 = 432459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_10 : currentSum table 477756544 781 21857 b10 = 358585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_11 : currentSum table 477756544 781 21857 b11 = 303534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_12 : currentSum table 477756544 781 21857 b12 = 269782 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_13 : currentSum table 477756544 781 21857 b13 = 208639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_14 : currentSum table 477756544 781 21857 b14 = 194211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_15 : currentSum table 477756544 781 21857 b15 = 149831 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_16 : currentSum table 477756544 781 21857 b16 = 115184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_17 : currentSum table 477756544 781 21857 b17 = 93900 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_18 : currentSum table 477756544 781 21857 b18 = 59320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_19 : currentSum table 477756544 781 21857 b19 = 43159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_20 : currentSum table 477756544 781 21857 b20 = 18083 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v477756544_21 : currentSum table 477756544 781 21857 b21 = 1485 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v477756544 : semiprimePart table test 477756544 781 0 (21857+1) = 15081155 :=
  to_semiprime table test 477756544 781 21857 22528 15081155 (by decide) eprefix22
    (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 (sum_join table 477756544 781 21857 v477756544_0 v477756544_1) v477756544_2) v477756544_3) v477756544_4) v477756544_5) v477756544_6) v477756544_7) v477756544_8) v477756544_9) v477756544_10) v477756544_11) v477756544_12) v477756544_13) v477756544_14) v477756544_15) v477756544_16) v477756544_17) v477756544_18) v477756544_19) v477756544_20) v477756544_21)

end W854.IndexedGroup5
end

section
namespace W854.IndexedGroup6
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_0 : currentSum table 483887331 785 21997 b0 = 1547969 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_1 : currentSum table 483887331 785 21997 b1 = 3849731 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_2 : currentSum table 483887331 785 21997 b2 = 2203176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_3 : currentSum table 483887331 785 21997 b3 = 1516280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_4 : currentSum table 483887331 785 21997 b4 = 1138763 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_5 : currentSum table 483887331 785 21997 b5 = 883352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_6 : currentSum table 483887331 785 21997 b6 = 729958 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_7 : currentSum table 483887331 785 21997 b7 = 600347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_8 : currentSum table 483887331 785 21997 b8 = 520516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_9 : currentSum table 483887331 785 21997 b9 = 439076 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_10 : currentSum table 483887331 785 21997 b10 = 364131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_11 : currentSum table 483887331 785 21997 b11 = 308897 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_12 : currentSum table 483887331 785 21997 b12 = 274807 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_13 : currentSum table 483887331 785 21997 b13 = 212879 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_14 : currentSum table 483887331 785 21997 b14 = 198767 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_15 : currentSum table 483887331 785 21997 b15 = 153684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_16 : currentSum table 483887331 785 21997 b16 = 118896 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_17 : currentSum table 483887331 785 21997 b17 = 97453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_18 : currentSum table 483887331 785 21997 b18 = 62266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_19 : currentSum table 483887331 785 21997 b19 = 46425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_20 : currentSum table 483887331 785 21997 b20 = 20993 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v483887331_21 : currentSum table 483887331 785 21997 b21 = 2787 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v483887331 : semiprimePart table test 483887331 785 0 (21997+1) = 15291153 :=
  to_semiprime table test 483887331 785 21997 22528 15291153 (by decide) eprefix22
    (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 (sum_join table 483887331 785 21997 v483887331_0 v483887331_1) v483887331_2) v483887331_3) v483887331_4) v483887331_5) v483887331_6) v483887331_7) v483887331_8) v483887331_9) v483887331_10) v483887331_11) v483887331_12) v483887331_13) v483887331_14) v483887331_15) v483887331_16) v483887331_17) v483887331_18) v483887331_19) v483887331_20) v483887331_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_0 : currentSum table 489716949 788 22129 b0 = 1514527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_1 : currentSum table 489716949 788 22129 b1 = 3892354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_2 : currentSum table 489716949 788 22129 b2 = 2227804 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_3 : currentSum table 489716949 788 22129 b3 = 1533631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_4 : currentSum table 489716949 788 22129 b4 = 1151935 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_5 : currentSum table 489716949 788 22129 b5 = 893947 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_6 : currentSum table 489716949 788 22129 b6 = 738930 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_7 : currentSum table 489716949 788 22129 b7 = 607907 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_8 : currentSum table 489716949 788 22129 b8 = 527625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_9 : currentSum table 489716949 788 22129 b9 = 445346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_10 : currentSum table 489716949 788 22129 b10 = 369436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_11 : currentSum table 489716949 788 22129 b11 = 313935 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_12 : currentSum table 489716949 788 22129 b12 = 279636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_13 : currentSum table 489716949 788 22129 b13 = 216831 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_14 : currentSum table 489716949 788 22129 b14 = 203177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_15 : currentSum table 489716949 788 22129 b15 = 157352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_16 : currentSum table 489716949 788 22129 b16 = 122334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_17 : currentSum table 489716949 788 22129 b17 = 100892 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_18 : currentSum table 489716949 788 22129 b18 = 65170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_19 : currentSum table 489716949 788 22129 b19 = 49393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_20 : currentSum table 489716949 788 22129 b20 = 23843 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v489716949_21 : currentSum table 489716949 788 22129 b21 = 4364 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v489716949 : semiprimePart table test 489716949 788 0 (22129+1) = 15440369 :=
  to_semiprime table test 489716949 788 22129 22528 15440369 (by decide) eprefix22
    (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 (sum_join table 489716949 788 22129 v489716949_0 v489716949_1) v489716949_2) v489716949_3) v489716949_4) v489716949_5) v489716949_6) v489716949_7) v489716949_8) v489716949_9) v489716949_10) v489716949_11) v489716949_12) v489716949_13) v489716949_14) v489716949_15) v489716949_16) v489716949_17) v489716949_18) v489716949_19) v489716949_20) v489716949_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_0 : currentSum table 495253264 791 22254 b0 = 1530308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_1 : currentSum table 495253264 791 22254 b1 = 3932982 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_2 : currentSum table 495253264 791 22254 b2 = 2251205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_3 : currentSum table 495253264 791 22254 b3 = 1550076 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_4 : currentSum table 495253264 791 22254 b4 = 1164325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_5 : currentSum table 495253264 791 22254 b5 = 904008 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_6 : currentSum table 495253264 791 22254 b6 = 747484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_7 : currentSum table 495253264 791 22254 b7 = 615036 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_8 : currentSum table 495253264 791 22254 b8 = 534402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_9 : currentSum table 495253264 791 22254 b9 = 451238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_10 : currentSum table 495253264 791 22254 b10 = 374502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_11 : currentSum table 495253264 791 22254 b11 = 318646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_12 : currentSum table 495253264 791 22254 b12 = 284131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_13 : currentSum table 495253264 791 22254 b13 = 220707 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_14 : currentSum table 495253264 791 22254 b14 = 207429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_15 : currentSum table 495253264 791 22254 b15 = 160846 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_16 : currentSum table 495253264 791 22254 b16 = 125538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_17 : currentSum table 495253264 791 22254 b17 = 104060 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_18 : currentSum table 495253264 791 22254 b18 = 67928 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_19 : currentSum table 495253264 791 22254 b19 = 52129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_20 : currentSum table 495253264 791 22254 b20 = 26585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v495253264_21 : currentSum table 495253264 791 22254 b21 = 6195 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v495253264 : semiprimePart table test 495253264 791 0 (22254+1) = 15629760 :=
  to_semiprime table test 495253264 791 22254 22528 15629760 (by decide) eprefix22
    (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 (sum_join table 495253264 791 22254 v495253264_0 v495253264_1) v495253264_2) v495253264_3) v495253264_4) v495253264_5) v495253264_6) v495253264_7) v495253264_8) v495253264_9) v495253264_10) v495253264_11) v495253264_12) v495253264_13) v495253264_14) v495253264_15) v495253264_16) v495253264_17) v495253264_18) v495253264_19) v495253264_20) v495253264_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_0 : currentSum table 500510450 793 22372 b0 = 1545268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_1 : currentSum table 500510450 793 22372 b1 = 3971496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_2 : currentSum table 500510450 793 22372 b2 = 2273401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_3 : currentSum table 500510450 793 22372 b3 = 1565633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_4 : currentSum table 500510450 793 22372 b4 = 1176173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_5 : currentSum table 500510450 793 22372 b5 = 913543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_6 : currentSum table 500510450 793 22372 b6 = 755631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_7 : currentSum table 500510450 793 22372 b7 = 621794 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_8 : currentSum table 500510450 793 22372 b8 = 540766 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_9 : currentSum table 500510450 793 22372 b9 = 456836 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_10 : currentSum table 500510450 793 22372 b10 = 379314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_11 : currentSum table 500510450 793 22372 b11 = 323227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_12 : currentSum table 500510450 793 22372 b12 = 288327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_13 : currentSum table 500510450 793 22372 b13 = 224303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_14 : currentSum table 500510450 793 22372 b14 = 211423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_15 : currentSum table 500510450 793 22372 b15 = 164204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_16 : currentSum table 500510450 793 22372 b16 = 128580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_17 : currentSum table 500510450 793 22372 b17 = 107056 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_18 : currentSum table 500510450 793 22372 b18 = 70572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_19 : currentSum table 500510450 793 22372 b19 = 54709 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_20 : currentSum table 500510450 793 22372 b20 = 29155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v500510450_21 : currentSum table 500510450 793 22372 b21 = 8276 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v500510450 : semiprimePart table test 500510450 793 0 (22372+1) = 15809687 :=
  to_semiprime table test 500510450 793 22372 22528 15809687 (by decide) eprefix22
    (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 (sum_join table 500510450 793 22372 v500510450_0 v500510450_1) v500510450_2) v500510450_3) v500510450_4) v500510450_5) v500510450_6) v500510450_7) v500510450_8) v500510450_9) v500510450_10) v500510450_11) v500510450_12) v500510450_13) v500510450_14) v500510450_15) v500510450_16) v500510450_17) v500510450_18) v500510450_19) v500510450_20) v500510450_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_0 : currentSum table 505498615 796 22483 b0 = 1559529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_1 : currentSum table 505498615 796 22483 b1 = 4007940 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_2 : currentSum table 505498615 796 22483 b2 = 2294508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_3 : currentSum table 505498615 796 22483 b3 = 1580408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_4 : currentSum table 505498615 796 22483 b4 = 1187494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_5 : currentSum table 505498615 796 22483 b5 = 922541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_6 : currentSum table 505498615 796 22483 b6 = 763404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_7 : currentSum table 505498615 796 22483 b7 = 628311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_8 : currentSum table 505498615 796 22483 b8 = 546775 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_9 : currentSum table 505498615 796 22483 b9 = 462169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_10 : currentSum table 505498615 796 22483 b10 = 383898 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_11 : currentSum table 505498615 796 22483 b11 = 327598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_12 : currentSum table 505498615 796 22483 b12 = 292281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_13 : currentSum table 505498615 796 22483 b13 = 227814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_14 : currentSum table 505498615 796 22483 b14 = 215104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_15 : currentSum table 505498615 796 22483 b15 = 167474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_16 : currentSum table 505498615 796 22483 b16 = 131365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_17 : currentSum table 505498615 796 22483 b17 = 110034 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_18 : currentSum table 505498615 796 22483 b18 = 73014 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_19 : currentSum table 505498615 796 22483 b19 = 57234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_20 : currentSum table 505498615 796 22483 b20 = 31560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v505498615_21 : currentSum table 505498615 796 22483 b21 = 10465 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v505498615 : semiprimePart table test 505498615 796 0 (22483+1) = 15980920 :=
  to_semiprime table test 505498615 796 22483 22528 15980920 (by decide) eprefix22
    (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 (sum_join table 505498615 796 22483 v505498615_0 v505498615_1) v505498615_2) v505498615_3) v505498615_4) v505498615_5) v505498615_6) v505498615_7) v505498615_8) v505498615_9) v505498615_10) v505498615_11) v505498615_12) v505498615_13) v505498615_14) v505498615_15) v505498615_16) v505498615_17) v505498615_18) v505498615_19) v505498615_20) v505498615_21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_0 : currentSum table 510218937 799 22588 b0 = 1520938 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_1 : currentSum table 510218937 799 22588 b1 = 4042514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_2 : currentSum table 510218937 799 22588 b2 = 2314342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_3 : currentSum table 510218937 799 22588 b3 = 1594273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_4 : currentSum table 510218937 799 22588 b4 = 1198115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_5 : currentSum table 510218937 799 22588 b5 = 931036 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_6 : currentSum table 510218937 799 22588 b6 = 770793 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_7 : currentSum table 510218937 799 22588 b7 = 634401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_8 : currentSum table 510218937 799 22588 b8 = 552440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_9 : currentSum table 510218937 799 22588 b9 = 467187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_10 : currentSum table 510218937 799 22588 b10 = 388265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_11 : currentSum table 510218937 799 22588 b11 = 331681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_12 : currentSum table 510218937 799 22588 b12 = 296097 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_13 : currentSum table 510218937 799 22588 b13 = 231050 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_14 : currentSum table 510218937 799 22588 b14 = 218596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_15 : currentSum table 510218937 799 22588 b15 = 170599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_16 : currentSum table 510218937 799 22588 b16 = 133997 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_17 : currentSum table 510218937 799 22588 b17 = 112872 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_18 : currentSum table 510218937 799 22588 b18 = 75287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_19 : currentSum table 510218937 799 22588 b19 = 59686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_20 : currentSum table 510218937 799 22588 b20 = 33819 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_21 : currentSum table 510218937 799 22588 b21 = 12702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v510218937_22 : currentSum table 510218937 799 22588 b22 = 43 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v510218937 : semiprimePart table test 510218937 799 0 (22588+1) = 16090733 :=
  to_semiprime table test 510218937 799 22588 23552 16090733 (by decide) eprefix23
    (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 (sum_join table 510218937 799 22588 v510218937_0 v510218937_1) v510218937_2) v510218937_3) v510218937_4) v510218937_5) v510218937_6) v510218937_7) v510218937_8) v510218937_9) v510218937_10) v510218937_11) v510218937_12) v510218937_13) v510218937_14) v510218937_15) v510218937_16) v510218937_17) v510218937_18) v510218937_19) v510218937_20) v510218937_21) v510218937_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_0 : currentSum table 514690397 801 22686 b0 = 1533147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_1 : currentSum table 514690397 801 22686 b1 = 4075240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_2 : currentSum table 514690397 801 22686 b2 = 2333253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_3 : currentSum table 514690397 801 22686 b3 = 1607399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_4 : currentSum table 514690397 801 22686 b4 = 1208226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_5 : currentSum table 514690397 801 22686 b5 = 939101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_6 : currentSum table 514690397 801 22686 b6 = 777714 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_7 : currentSum table 514690397 801 22686 b7 = 640277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_8 : currentSum table 514690397 801 22686 b8 = 557852 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_9 : currentSum table 514690397 801 22686 b9 = 471869 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_10 : currentSum table 514690397 801 22686 b10 = 392424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_11 : currentSum table 514690397 801 22686 b11 = 335515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_12 : currentSum table 514690397 801 22686 b12 = 299734 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_13 : currentSum table 514690397 801 22686 b13 = 234161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_14 : currentSum table 514690397 801 22686 b14 = 221873 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_15 : currentSum table 514690397 801 22686 b15 = 173491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_16 : currentSum table 514690397 801 22686 b16 = 136543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_17 : currentSum table 514690397 801 22686 b17 = 115574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_18 : currentSum table 514690397 801 22686 b18 = 77451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_19 : currentSum table 514690397 801 22686 b19 = 62068 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_20 : currentSum table 514690397 801 22686 b20 = 35861 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_21 : currentSum table 514690397 801 22686 b21 = 14837 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v514690397_22 : currentSum table 514690397 801 22686 b22 = 308 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v514690397 : semiprimePart table test 514690397 801 0 (22686+1) = 16243918 :=
  to_semiprime table test 514690397 801 22686 23552 16243918 (by decide) eprefix23
    (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 (sum_join table 514690397 801 22686 v514690397_0 v514690397_1) v514690397_2) v514690397_3) v514690397_4) v514690397_5) v514690397_6) v514690397_7) v514690397_8) v514690397_9) v514690397_10) v514690397_11) v514690397_12) v514690397_13) v514690397_14) v514690397_15) v514690397_16) v514690397_17) v514690397_18) v514690397_19) v514690397_20) v514690397_21) v514690397_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_0 : currentSum table 518919911 803 22779 b0 = 1544710 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_1 : currentSum table 518919911 803 22779 b1 = 4106065 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_2 : currentSum table 518919911 803 22779 b2 = 2351137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_3 : currentSum table 518919911 803 22779 b3 = 1619842 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_4 : currentSum table 518919911 803 22779 b4 = 1217725 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_5 : currentSum table 518919911 803 22779 b5 = 946658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_6 : currentSum table 518919911 803 22779 b6 = 784197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_7 : currentSum table 518919911 803 22779 b7 = 645813 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_8 : currentSum table 518919911 803 22779 b8 = 562864 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_9 : currentSum table 518919911 803 22779 b9 = 476327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_10 : currentSum table 518919911 803 22779 b10 = 396373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_11 : currentSum table 518919911 803 22779 b11 = 339048 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_12 : currentSum table 518919911 803 22779 b12 = 303256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_13 : currentSum table 518919911 803 22779 b13 = 237057 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_14 : currentSum table 518919911 803 22779 b14 = 224895 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_15 : currentSum table 518919911 803 22779 b15 = 176312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_16 : currentSum table 518919911 803 22779 b16 = 138926 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_17 : currentSum table 518919911 803 22779 b17 = 118059 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_18 : currentSum table 518919911 803 22779 b18 = 79524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_19 : currentSum table 518919911 803 22779 b19 = 64293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_20 : currentSum table 518919911 803 22779 b20 = 37757 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_21 : currentSum table 518919911 803 22779 b21 = 16875 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v518919911_22 : currentSum table 518919911 803 22779 b22 = 723 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v518919911 : semiprimePart table test 518919911 803 0 (22779+1) = 16388436 :=
  to_semiprime table test 518919911 803 22779 23552 16388436 (by decide) eprefix23
    (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 (sum_join table 518919911 803 22779 v518919911_0 v518919911_1) v518919911_2) v518919911_3) v518919911_4) v518919911_5) v518919911_6) v518919911_7) v518919911_8) v518919911_9) v518919911_10) v518919911_11) v518919911_12) v518919911_13) v518919911_14) v518919911_15) v518919911_16) v518919911_17) v518919911_18) v518919911_19) v518919911_20) v518919911_21) v518919911_22)

end W854.IndexedGroup6
end

section
namespace W854.IndexedGroup7
open CompactRank10425Wheel W854.IndexedPairs

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime
open W854.IndexedTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_0 : currentSum table 522929443 805 22867 b0 = 1555655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_1 : currentSum table 522929443 805 22867 b1 = 4135266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_2 : currentSum table 522929443 805 22867 b2 = 2368042 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_3 : currentSum table 522929443 805 22867 b3 = 1631628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_4 : currentSum table 522929443 805 22867 b4 = 1226769 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_5 : currentSum table 522929443 805 22867 b5 = 953912 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_6 : currentSum table 522929443 805 22867 b6 = 790359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_7 : currentSum table 522929443 805 22867 b7 = 651037 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_8 : currentSum table 522929443 805 22867 b8 = 567654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_9 : currentSum table 522929443 805 22867 b9 = 480579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_10 : currentSum table 522929443 805 22867 b10 = 400088 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_11 : currentSum table 522929443 805 22867 b11 = 342389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_12 : currentSum table 522929443 805 22867 b12 = 306555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_13 : currentSum table 522929443 805 22867 b13 = 239841 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_14 : currentSum table 522929443 805 22867 b14 = 227684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_15 : currentSum table 522929443 805 22867 b15 = 179015 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_16 : currentSum table 522929443 805 22867 b16 = 141231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_17 : currentSum table 522929443 805 22867 b17 = 120406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_18 : currentSum table 522929443 805 22867 b18 = 81446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_19 : currentSum table 522929443 805 22867 b19 = 66450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_20 : currentSum table 522929443 805 22867 b20 = 39478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_21 : currentSum table 522929443 805 22867 b21 = 18875 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v522929443_22 : currentSum table 522929443 805 22867 b22 = 1322 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v522929443 : semiprimePart table test 522929443 805 0 (22867+1) = 16525681 :=
  to_semiprime table test 522929443 805 22867 23552 16525681 (by decide) eprefix23
    (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 (sum_join table 522929443 805 22867 v522929443_0 v522929443_1) v522929443_2) v522929443_3) v522929443_4) v522929443_5) v522929443_6) v522929443_7) v522929443_8) v522929443_9) v522929443_10) v522929443_11) v522929443_12) v522929443_13) v522929443_14) v522929443_15) v522929443_16) v522929443_17) v522929443_18) v522929443_19) v522929443_20) v522929443_21) v522929443_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_0 : currentSum table 526723610 807 22950 b0 = 1566023 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_1 : currentSum table 526723610 807 22950 b1 = 4162956 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_2 : currentSum table 526723610 807 22950 b2 = 2384044 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_3 : currentSum table 526723610 807 22950 b3 = 1642737 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_4 : currentSum table 526723610 807 22950 b4 = 1235299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_5 : currentSum table 526723610 807 22950 b5 = 960815 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_6 : currentSum table 526723610 807 22950 b6 = 796179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_7 : currentSum table 526723610 807 22950 b7 = 655938 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_8 : currentSum table 526723610 807 22950 b8 = 572194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_9 : currentSum table 526723610 807 22950 b9 = 484679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_10 : currentSum table 526723610 807 22950 b10 = 403598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_11 : currentSum table 526723610 807 22950 b11 = 345490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_12 : currentSum table 526723610 807 22950 b12 = 309732 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_13 : currentSum table 526723610 807 22950 b13 = 242456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_14 : currentSum table 526723610 807 22950 b14 = 230408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_15 : currentSum table 526723610 807 22950 b15 = 181569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_16 : currentSum table 526723610 807 22950 b16 = 143355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_17 : currentSum table 526723610 807 22950 b17 = 122638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_18 : currentSum table 526723610 807 22950 b18 = 83216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_19 : currentSum table 526723610 807 22950 b19 = 68497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_20 : currentSum table 526723610 807 22950 b20 = 41150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_21 : currentSum table 526723610 807 22950 b21 = 20673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v526723610_22 : currentSum table 526723610 807 22950 b22 = 2025 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v526723610 : semiprimePart table test 526723610 807 0 (22950+1) = 16655671 :=
  to_semiprime table test 526723610 807 22950 23552 16655671 (by decide) eprefix23
    (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 (sum_join table 526723610 807 22950 v526723610_0 v526723610_1) v526723610_2) v526723610_3) v526723610_4) v526723610_5) v526723610_6) v526723610_7) v526723610_8) v526723610_9) v526723610_10) v526723610_11) v526723610_12) v526723610_13) v526723610_14) v526723610_15) v526723610_16) v526723610_17) v526723610_18) v526723610_19) v526723610_20) v526723610_21) v526723610_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_0 : currentSum table 530314458 809 23028 b0 = 1522742 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_1 : currentSum table 530314458 809 23028 b1 = 4189041 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_2 : currentSum table 530314458 809 23028 b2 = 2399153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_3 : currentSum table 530314458 809 23028 b3 = 1653290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_4 : currentSum table 530314458 809 23028 b4 = 1243303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_5 : currentSum table 530314458 809 23028 b5 = 967318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_6 : currentSum table 530314458 809 23028 b6 = 801667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_7 : currentSum table 530314458 809 23028 b7 = 660591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_8 : currentSum table 530314458 809 23028 b8 = 576362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_9 : currentSum table 530314458 809 23028 b9 = 488528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_10 : currentSum table 530314458 809 23028 b10 = 406974 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_11 : currentSum table 530314458 809 23028 b11 = 348419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_12 : currentSum table 530314458 809 23028 b12 = 312765 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_13 : currentSum table 530314458 809 23028 b13 = 244901 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_14 : currentSum table 530314458 809 23028 b14 = 233000 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_15 : currentSum table 530314458 809 23028 b15 = 183983 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_16 : currentSum table 530314458 809 23028 b16 = 145406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_17 : currentSum table 530314458 809 23028 b17 = 124675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_18 : currentSum table 530314458 809 23028 b18 = 84957 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_19 : currentSum table 530314458 809 23028 b19 = 70419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_20 : currentSum table 530314458 809 23028 b20 = 42759 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_21 : currentSum table 530314458 809 23028 b21 = 22406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v530314458_22 : currentSum table 530314458 809 23028 b22 = 2749 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v530314458 : semiprimePart table test 530314458 809 0 (23028+1) = 16725408 :=
  to_semiprime table test 530314458 809 23028 23552 16725408 (by decide) eprefix23
    (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 (sum_join table 530314458 809 23028 v530314458_0 v530314458_1) v530314458_2) v530314458_3) v530314458_4) v530314458_5) v530314458_6) v530314458_7) v530314458_8) v530314458_9) v530314458_10) v530314458_11) v530314458_12) v530314458_13) v530314458_14) v530314458_15) v530314458_16) v530314458_17) v530314458_18) v530314458_19) v530314458_20) v530314458_21) v530314458_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_0 : currentSum table 533714679 811 23102 b0 = 1478490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_1 : currentSum table 533714679 811 23102 b1 = 4213836 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_2 : currentSum table 533714679 811 23102 b2 = 2413482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_3 : currentSum table 533714679 811 23102 b3 = 1663247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_4 : currentSum table 533714679 811 23102 b4 = 1250993 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_5 : currentSum table 533714679 811 23102 b5 = 973362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_6 : currentSum table 533714679 811 23102 b6 = 806888 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_7 : currentSum table 533714679 811 23102 b7 = 665104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_8 : currentSum table 533714679 811 23102 b8 = 580327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_9 : currentSum table 533714679 811 23102 b9 = 492135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_10 : currentSum table 533714679 811 23102 b10 = 410203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_11 : currentSum table 533714679 811 23102 b11 = 351167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_12 : currentSum table 533714679 811 23102 b12 = 315603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_13 : currentSum table 533714679 811 23102 b13 = 247242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_14 : currentSum table 533714679 811 23102 b14 = 235464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_15 : currentSum table 533714679 811 23102 b15 = 186239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_16 : currentSum table 533714679 811 23102 b16 = 147403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_17 : currentSum table 533714679 811 23102 b17 = 126558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_18 : currentSum table 533714679 811 23102 b18 = 86632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_19 : currentSum table 533714679 811 23102 b19 = 72189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_20 : currentSum table 533714679 811 23102 b20 = 44353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_21 : currentSum table 533714679 811 23102 b21 = 23994 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v533714679_22 : currentSum table 533714679 811 23102 b22 = 3573 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v533714679 : semiprimePart table test 533714679 811 0 (23102+1) = 16788484 :=
  to_semiprime table test 533714679 811 23102 23552 16788484 (by decide) eprefix23
    (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 (sum_join table 533714679 811 23102 v533714679_0 v533714679_1) v533714679_2) v533714679_3) v533714679_4) v533714679_5) v533714679_6) v533714679_7) v533714679_8) v533714679_9) v533714679_10) v533714679_11) v533714679_12) v533714679_13) v533714679_14) v533714679_15) v533714679_16) v533714679_17) v533714679_18) v533714679_19) v533714679_20) v533714679_21) v533714679_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_0 : currentSum table 536927180 812 23171 b0 = 1486641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_1 : currentSum table 536927180 812 23171 b1 = 4237165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_2 : currentSum table 536927180 812 23171 b2 = 2426907 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_3 : currentSum table 536927180 812 23171 b3 = 1672642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_4 : currentSum table 536927180 812 23171 b4 = 1258198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_5 : currentSum table 536927180 812 23171 b5 = 979107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_6 : currentSum table 536927180 812 23171 b6 = 811777 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_7 : currentSum table 536927180 812 23171 b7 = 669289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_8 : currentSum table 536927180 812 23171 b8 = 584072 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_9 : currentSum table 536927180 812 23171 b9 = 495610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_10 : currentSum table 536927180 812 23171 b10 = 413221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_11 : currentSum table 536927180 812 23171 b11 = 353861 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_12 : currentSum table 536927180 812 23171 b12 = 318233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_13 : currentSum table 536927180 812 23171 b13 = 249415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_14 : currentSum table 536927180 812 23171 b14 = 237769 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_15 : currentSum table 536927180 812 23171 b15 = 188349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_16 : currentSum table 536927180 812 23171 b16 = 149331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_17 : currentSum table 536927180 812 23171 b17 = 128350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_18 : currentSum table 536927180 812 23171 b18 = 88222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_19 : currentSum table 536927180 812 23171 b19 = 73847 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_20 : currentSum table 536927180 812 23171 b20 = 45856 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_21 : currentSum table 536927180 812 23171 b21 = 25421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v536927180_22 : currentSum table 536927180 812 23171 b22 = 4471 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v536927180 : semiprimePart table test 536927180 812 0 (23171+1) = 16897754 :=
  to_semiprime table test 536927180 812 23171 23552 16897754 (by decide) eprefix23
    (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 (sum_join table 536927180 812 23171 v536927180_0 v536927180_1) v536927180_2) v536927180_3) v536927180_4) v536927180_5) v536927180_6) v536927180_7) v536927180_8) v536927180_9) v536927180_10) v536927180_11) v536927180_12) v536927180_13) v536927180_14) v536927180_15) v536927180_16) v536927180_17) v536927180_18) v536927180_19) v536927180_20) v536927180_21) v536927180_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_0 : currentSum table 539968529 814 23237 b0 = 1494335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_1 : currentSum table 539968529 814 23237 b1 = 4259285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_2 : currentSum table 539968529 814 23237 b2 = 2439707 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_3 : currentSum table 539968529 814 23237 b3 = 1681551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_4 : currentSum table 539968529 814 23237 b4 = 1265035 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_5 : currentSum table 539968529 814 23237 b5 = 984591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_6 : currentSum table 539968529 814 23237 b6 = 816416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_7 : currentSum table 539968529 814 23237 b7 = 673286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_8 : currentSum table 539968529 814 23237 b8 = 587603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_9 : currentSum table 539968529 814 23237 b9 = 498896 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_10 : currentSum table 539968529 814 23237 b10 = 416034 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_11 : currentSum table 539968529 814 23237 b11 = 356348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_12 : currentSum table 539968529 814 23237 b12 = 320759 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_13 : currentSum table 539968529 814 23237 b13 = 251502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_14 : currentSum table 539968529 814 23237 b14 = 239950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_15 : currentSum table 539968529 814 23237 b15 = 190338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_16 : currentSum table 539968529 814 23237 b16 = 151107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_17 : currentSum table 539968529 814 23237 b17 = 130053 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_18 : currentSum table 539968529 814 23237 b18 = 89791 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_19 : currentSum table 539968529 814 23237 b19 = 75391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_20 : currentSum table 539968529 814 23237 b20 = 47314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_21 : currentSum table 539968529 814 23237 b21 = 26774 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v539968529_22 : currentSum table 539968529 814 23237 b22 = 5419 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v539968529 : semiprimePart table test 539968529 814 0 (23237+1) = 17001485 :=
  to_semiprime table test 539968529 814 23237 23552 17001485 (by decide) eprefix23
    (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 (sum_join table 539968529 814 23237 v539968529_0 v539968529_1) v539968529_2) v539968529_3) v539968529_4) v539968529_5) v539968529_6) v539968529_7) v539968529_8) v539968529_9) v539968529_10) v539968529_11) v539968529_12) v539968529_13) v539968529_14) v539968529_15) v539968529_16) v539968529_17) v539968529_18) v539968529_19) v539968529_20) v539968529_21) v539968529_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_0 : currentSum table 542842602 815 23298 b0 = 1501665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_1 : currentSum table 542842602 815 23298 b1 = 4280334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_2 : currentSum table 542842602 815 23298 b2 = 2451784 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_3 : currentSum table 542842602 815 23298 b3 = 1689908 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_4 : currentSum table 542842602 815 23298 b4 = 1271548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_5 : currentSum table 542842602 815 23298 b5 = 989782 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_6 : currentSum table 542842602 815 23298 b6 = 820838 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_7 : currentSum table 542842602 815 23298 b7 = 677031 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_8 : currentSum table 542842602 815 23298 b8 = 590963 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_9 : currentSum table 542842602 815 23298 b9 = 501950 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_10 : currentSum table 542842602 815 23298 b10 = 418698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_11 : currentSum table 542842602 815 23298 b11 = 358743 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_12 : currentSum table 542842602 815 23298 b12 = 323155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_13 : currentSum table 542842602 815 23298 b13 = 253399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_14 : currentSum table 542842602 815 23298 b14 = 242069 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_15 : currentSum table 542842602 815 23298 b15 = 192214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_16 : currentSum table 542842602 815 23298 b16 = 152828 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_17 : currentSum table 542842602 815 23298 b17 = 131621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_18 : currentSum table 542842602 815 23298 b18 = 91218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_19 : currentSum table 542842602 815 23298 b19 = 76880 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_20 : currentSum table 542842602 815 23298 b20 = 48695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_21 : currentSum table 542842602 815 23298 b21 = 28009 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v542842602_22 : currentSum table 542842602 815 23298 b22 = 6408 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v542842602 : semiprimePart table test 542842602 815 0 (23298+1) = 17099740 :=
  to_semiprime table test 542842602 815 23298 23552 17099740 (by decide) eprefix23
    (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 (sum_join table 542842602 815 23298 v542842602_0 v542842602_1) v542842602_2) v542842602_3) v542842602_4) v542842602_5) v542842602_6) v542842602_7) v542842602_8) v542842602_9) v542842602_10) v542842602_11) v542842602_12) v542842602_13) v542842602_14) v542842602_15) v542842602_16) v542842602_17) v542842602_18) v542842602_19) v542842602_20) v542842602_21) v542842602_22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_0 : currentSum table 545554662 817 23357 b0 = 1508571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_1 : currentSum table 545554662 817 23357 b1 = 4300061 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_2 : currentSum table 545554662 817 23357 b2 = 2463109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_3 : currentSum table 545554662 817 23357 b3 = 1697941 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_4 : currentSum table 545554662 817 23357 b4 = 1277606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_5 : currentSum table 545554662 817 23357 b5 = 994653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_6 : currentSum table 545554662 817 23357 b6 = 824976 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_7 : currentSum table 545554662 817 23357 b7 = 680642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_8 : currentSum table 545554662 817 23357 b8 = 594153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_9 : currentSum table 545554662 817 23357 b9 = 504846 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_10 : currentSum table 545554662 817 23357 b10 = 421252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_11 : currentSum table 545554662 817 23357 b11 = 360949 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_12 : currentSum table 545554662 817 23357 b12 = 325395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_13 : currentSum table 545554662 817 23357 b13 = 255233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_14 : currentSum table 545554662 817 23357 b14 = 244003 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_15 : currentSum table 545554662 817 23357 b15 = 193968 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_16 : currentSum table 545554662 817 23357 b16 = 154410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_17 : currentSum table 545554662 817 23357 b17 = 133173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_18 : currentSum table 545554662 817 23357 b18 = 92552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_19 : currentSum table 545554662 817 23357 b19 = 78312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_20 : currentSum table 545554662 817 23357 b20 = 49976 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_21 : currentSum table 545554662 817 23357 b21 = 29148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem v545554662_22 : currentSum table 545554662 817 23357 b22 = 7473 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem v545554662 : semiprimePart table test 545554662 817 0 (23357+1) = 17192402 :=
  to_semiprime table test 545554662 817 23357 23552 17192402 (by decide) eprefix23
    (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 (sum_join table 545554662 817 23357 v545554662_0 v545554662_1) v545554662_2) v545554662_3) v545554662_4) v545554662_5) v545554662_6) v545554662_7) v545554662_8) v545554662_9) v545554662_10) v545554662_11) v545554662_12) v545554662_13) v545554662_14) v545554662_15) v545554662_16) v545554662_17) v545554662_18) v545554662_19) v545554662_20) v545554662_21) v545554662_22)

end W854.IndexedGroup7
end

section
/-! Legendre rough counts at all 64 selected W854 anchor points. The parameters come from W854's independently replayed Meissel certificates. -/

namespace W854.MeisselRough

open CompactRank10425Wheel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_33629361 : roughFor WheelTableA10425.fast 33629361 322 = 3254629 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_36764144 : roughFor WheelTableA10425.fast 36764144 332 = 3547116 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_39826983 : roughFor WheelTableA10425.fast 39826983 341 = 3831253 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_51187403 : roughFor WheelTableA10425.fast 51187403 371 = 4855517 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_102819660 : roughFor WheelTableA10425.fast 102819660 468 = 9348004 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_109391712 : roughFor WheelTableA10425.fast 109391712 478 = 9944936 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_115796436 : roughFor WheelTableA10425.fast 115796436 487 = 10484156 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_118537034 : roughFor WheelTableA10425.fast 118537034 491 = 10710718 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_122010216 : roughFor WheelTableA10425.fast 122010216 495 = 11024168 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_128023152 : roughFor WheelTableA10425.fast 128023152 503 = 11522037 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_132752131 : roughFor WheelTableA10425.fast 132752131 510 = 11924374 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_139423848 : roughFor WheelTableA10425.fast 139423848 518 = 12522910 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_144796056 : roughFor WheelTableA10425.fast 144796056 525 = 12956631 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_149950950 : roughFor WheelTableA10425.fast 149950950 531 = 13417277 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_154883688 : roughFor WheelTableA10425.fast 154883688 537 = 13858016 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_159591588 : roughFor WheelTableA10425.fast 159591588 542 = 14253087 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_168357858 : roughFor WheelTableA10425.fast 168357858 552 = 15008174 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_172424328 : roughFor WheelTableA10425.fast 172424328 556 = 15370245 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_176289900 : roughFor WheelTableA10425.fast 176289900 560 = 15687023 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_179957220 : roughFor WheelTableA10425.fast 179957220 564 = 15985412 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_183436296 : roughFor WheelTableA10425.fast 183436296 568 = 16293835 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_186720288 : roughFor WheelTableA10425.fast 186720288 571 = 16528988 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_189831444 : roughFor WheelTableA10425.fast 189831444 574 = 16804018 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_195537822 : roughFor WheelTableA10425.fast 195537822 580 = 17279401 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_198152034 : roughFor WheelTableA10425.fast 198152034 582 = 17510006 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_249968470 : roughFor WheelTableA10425.fast 249968470 629 = 21800645 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_264129227 : roughFor WheelTableA10425.fast 264129227 641 = 22963784 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_278020431 : roughFor WheelTableA10425.fast 278020431 652 = 24097433 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_291614703 : roughFor WheelTableA10425.fast 291614703 663 = 25162552 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_304876969 : roughFor WheelTableA10425.fast 304876969 673 = 26267749 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_317792219 : roughFor WheelTableA10425.fast 317792219 682 = 27339789 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_330342688 : roughFor WheelTableA10425.fast 330342688 691 = 28338051 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_342505158 : roughFor WheelTableA10425.fast 342505158 699 = 29379889 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_354277140 : roughFor WheelTableA10425.fast 354277140 707 = 30346352 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_365648279 : roughFor WheelTableA10425.fast 365648279 715 = 31276411 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_376611773 : roughFor WheelTableA10425.fast 376611773 722 = 32169428 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_387169636 : roughFor WheelTableA10425.fast 387169636 728 = 33026116 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_397326352 : roughFor WheelTableA10425.fast 397326352 735 = 33846584 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_407074454 : roughFor WheelTableA10425.fast 407074454 741 = 34630381 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_416426311 : roughFor WheelTableA10425.fast 416426311 746 = 35378893 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_425382132 : roughFor WheelTableA10425.fast 425382132 752 = 36092188 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_433951892 : roughFor WheelTableA10425.fast 433951892 757 = 36771204 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_442136883 : roughFor WheelTableA10425.fast 442136883 761 = 37416244 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_449957074 : roughFor WheelTableA10425.fast 449957074 766 = 38077090 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_457419172 : roughFor WheelTableA10425.fast 457419172 770 = 38659048 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_464532012 : roughFor WheelTableA10425.fast 464532012 774 = 39210322 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_471306557 : roughFor WheelTableA10425.fast 471306557 778 = 39781326 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_477756544 : roughFor WheelTableA10425.fast 477756544 781 = 40324949 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_483887331 : roughFor WheelTableA10425.fast 483887331 785 = 40841769 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_489716949 : roughFor WheelTableA10425.fast 489716949 788 = 41282369 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_495253264 : roughFor WheelTableA10425.fast 495253264 791 = 41748454 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_500510450 : roughFor WheelTableA10425.fast 500510450 793 = 42190916 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_505498615 : roughFor WheelTableA10425.fast 505498615 796 = 42610587 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_510218937 : roughFor WheelTableA10425.fast 510218937 799 = 42955739 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_514690397 : roughFor WheelTableA10425.fast 514690397 801 = 43331530 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_518919911 : roughFor WheelTableA10425.fast 518919911 803 = 43687076 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_522929443 : roughFor WheelTableA10425.fast 522929443 805 = 44024014 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_526723610 : roughFor WheelTableA10425.fast 526723610 807 = 44342996 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_530314458 : roughFor WheelTableA10425.fast 530314458 809 = 44591691 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_533714679 : roughFor WheelTableA10425.fast 533714679 811 = 44823845 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_536927180 : roughFor WheelTableA10425.fast 536927180 812 = 45093186 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_539968529 : roughFor WheelTableA10425.fast 539968529 814 = 45348184 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_542842602 : roughFor WheelTableA10425.fast 542842602 815 = 45589179 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem rough_545554662 : roughFor WheelTableA10425.fast 545554662 817 = 45816464 := by decide +kernel

end W854.MeisselRough
end

section
/-! Exact W854 ranks conditional on the selected absolute Meissel anchors.
The segment sieve, exact popcount and original attribution are retained in WideRanks and CompactBands.
Every retained interval is checked by the kernel. -/

namespace W854.Hybrid

open ForwardRanks854.Table ForwardRanks854.Bands

theorem anchorToFc {n rank : ℕ} (count : Nat.primeCounting (n-1) = rank)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2) : F (n/2) = rank+1-2700 := by
  have h := read (n := n) (i := n/2) (c := F (n/2)) rfl ⟨bounds.1,bounds.2,rfl⟩
  rw [← Nat.primeCounting_sub_one, count] at h
  omega

def anchorRows : List (ℕ × ℕ) := [(33629361,2067989),(36764144,2248156),(39826983,2423822),(51187403,3068008),(102819660,5914512),(109391712,6270330),(115796436,6615540),(118537034,6763130),(122010216,6949592),(128023152,7272283),(132752131,7525340),(139423848,7881420),(144796056,8167803),(149950950,8441844),(154883688,8703394),(159591588,8952789),(168357858,9416324),(172424328,9631078),(176289900,9834818),(179957220,10028100),(183436296,10210544),(186720288,10383386),(189831444,10546566),(195537822,10845641),(198152034,10982164),(249968470,13677714),(264129227,14408830),(278020431,15124318),(291614703,15822332),(304876969,16502082),(317792219,17162633),(330342688,17802763),(342505158,18422341),(354277140,19020822),(365648279,19597848),(376611773,20153525),(387169636,20688089),(397326352,21201147),(407074454,21693350),(416426311,22164709),(425382132,22615749),(433951892,23046538),(442136883,23458127),(449957074,23850869),(457419172,24225229),(464532012,24581784),(471306557,24921257),(477756544,25243930),(483887331,25550752),(489716949,25842137),(495253264,26118831),(500510450,26381366),(505498615,26629804),(510218937,26865144),(514690397,27087750),(518919911,27298778),(522929443,27498471),(526723610,27687463),(530314458,27866422),(533714679,28035501),(536927180,28195572),(539968529,28346839),(542842602,28489579),(545554662,28624202)]

abbrev AnchorCounts := ∀ row ∈ anchorRows, Nat.primeCounting row.1 = row.2

theorem a0 (anchors : AnchorCounts) : F 16814681 = 2065290 :=
  anchorToFc (n := 33629362) (rank := 2067989) (anchors (33629361,2067989) (by decide)) (by decide)

theorem a1 (anchors : AnchorCounts) : F 18382072 = 2245457 :=
  anchorToFc (n := 36764145) (rank := 2248156) (anchors (36764144,2248156) (by decide)) (by decide)

theorem a2 (anchors : AnchorCounts) : F 19913492 = 2421123 :=
  anchorToFc (n := 39826984) (rank := 2423822) (anchors (39826983,2423822) (by decide)) (by decide)

theorem a3 (anchors : AnchorCounts) : F 25593702 = 3065309 :=
  anchorToFc (n := 51187404) (rank := 3068008) (anchors (51187403,3068008) (by decide)) (by decide)

theorem a4 (anchors : AnchorCounts) : F 51409830 = 5911813 :=
  anchorToFc (n := 102819661) (rank := 5914512) (anchors (102819660,5914512) (by decide)) (by decide)

theorem a5 (anchors : AnchorCounts) : F 54695856 = 6267631 :=
  anchorToFc (n := 109391713) (rank := 6270330) (anchors (109391712,6270330) (by decide)) (by decide)

theorem a6 (anchors : AnchorCounts) : F 57898218 = 6612841 :=
  anchorToFc (n := 115796437) (rank := 6615540) (anchors (115796436,6615540) (by decide)) (by decide)

theorem a7 (anchors : AnchorCounts) : F 59268517 = 6760431 :=
  anchorToFc (n := 118537035) (rank := 6763130) (anchors (118537034,6763130) (by decide)) (by decide)

theorem a8 (anchors : AnchorCounts) : F 61005108 = 6946893 :=
  anchorToFc (n := 122010217) (rank := 6949592) (anchors (122010216,6949592) (by decide)) (by decide)

theorem a9 (anchors : AnchorCounts) : F 64011576 = 7269584 :=
  anchorToFc (n := 128023153) (rank := 7272283) (anchors (128023152,7272283) (by decide)) (by decide)

theorem a10 (anchors : AnchorCounts) : F 66376066 = 7522641 :=
  anchorToFc (n := 132752132) (rank := 7525340) (anchors (132752131,7525340) (by decide)) (by decide)

theorem a11 (anchors : AnchorCounts) : F 69711924 = 7878721 :=
  anchorToFc (n := 139423849) (rank := 7881420) (anchors (139423848,7881420) (by decide)) (by decide)

theorem a12 (anchors : AnchorCounts) : F 72398028 = 8165104 :=
  anchorToFc (n := 144796057) (rank := 8167803) (anchors (144796056,8167803) (by decide)) (by decide)

theorem a13 (anchors : AnchorCounts) : F 74975475 = 8439145 :=
  anchorToFc (n := 149950951) (rank := 8441844) (anchors (149950950,8441844) (by decide)) (by decide)

theorem a14 (anchors : AnchorCounts) : F 77441844 = 8700695 :=
  anchorToFc (n := 154883689) (rank := 8703394) (anchors (154883688,8703394) (by decide)) (by decide)

theorem a15 (anchors : AnchorCounts) : F 79795794 = 8950090 :=
  anchorToFc (n := 159591589) (rank := 8952789) (anchors (159591588,8952789) (by decide)) (by decide)

theorem a16 (anchors : AnchorCounts) : F 84178929 = 9413625 :=
  anchorToFc (n := 168357859) (rank := 9416324) (anchors (168357858,9416324) (by decide)) (by decide)

theorem a17 (anchors : AnchorCounts) : F 86212164 = 9628379 :=
  anchorToFc (n := 172424329) (rank := 9631078) (anchors (172424328,9631078) (by decide)) (by decide)

theorem a18 (anchors : AnchorCounts) : F 88144950 = 9832119 :=
  anchorToFc (n := 176289901) (rank := 9834818) (anchors (176289900,9834818) (by decide)) (by decide)

theorem a19 (anchors : AnchorCounts) : F 89978610 = 10025401 :=
  anchorToFc (n := 179957221) (rank := 10028100) (anchors (179957220,10028100) (by decide)) (by decide)

theorem a20 (anchors : AnchorCounts) : F 91718148 = 10207845 :=
  anchorToFc (n := 183436297) (rank := 10210544) (anchors (183436296,10210544) (by decide)) (by decide)

theorem a21 (anchors : AnchorCounts) : F 93360144 = 10380687 :=
  anchorToFc (n := 186720289) (rank := 10383386) (anchors (186720288,10383386) (by decide)) (by decide)

theorem a22 (anchors : AnchorCounts) : F 94915722 = 10543867 :=
  anchorToFc (n := 189831445) (rank := 10546566) (anchors (189831444,10546566) (by decide)) (by decide)

theorem a23 (anchors : AnchorCounts) : F 97768911 = 10842942 :=
  anchorToFc (n := 195537823) (rank := 10845641) (anchors (195537822,10845641) (by decide)) (by decide)

theorem a24 (anchors : AnchorCounts) : F 99076017 = 10979465 :=
  anchorToFc (n := 198152035) (rank := 10982164) (anchors (198152034,10982164) (by decide)) (by decide)

theorem a25 (anchors : AnchorCounts) : F 124984235 = 13675015 :=
  anchorToFc (n := 249968471) (rank := 13677714) (anchors (249968470,13677714) (by decide)) (by decide)

theorem a26 (anchors : AnchorCounts) : F 132064614 = 14406131 :=
  anchorToFc (n := 264129228) (rank := 14408830) (anchors (264129227,14408830) (by decide)) (by decide)

theorem a27 (anchors : AnchorCounts) : F 139010216 = 15121619 :=
  anchorToFc (n := 278020432) (rank := 15124318) (anchors (278020431,15124318) (by decide)) (by decide)

theorem a28 (anchors : AnchorCounts) : F 145807352 = 15819633 :=
  anchorToFc (n := 291614704) (rank := 15822332) (anchors (291614703,15822332) (by decide)) (by decide)

theorem a29 (anchors : AnchorCounts) : F 152438485 = 16499383 :=
  anchorToFc (n := 304876970) (rank := 16502082) (anchors (304876969,16502082) (by decide)) (by decide)

theorem a30 (anchors : AnchorCounts) : F 158896110 = 17159934 :=
  anchorToFc (n := 317792220) (rank := 17162633) (anchors (317792219,17162633) (by decide)) (by decide)

theorem a31 (anchors : AnchorCounts) : F 165171344 = 17800064 :=
  anchorToFc (n := 330342689) (rank := 17802763) (anchors (330342688,17802763) (by decide)) (by decide)

theorem a32 (anchors : AnchorCounts) : F 171252579 = 18419642 :=
  anchorToFc (n := 342505159) (rank := 18422341) (anchors (342505158,18422341) (by decide)) (by decide)

theorem a33 (anchors : AnchorCounts) : F 177138570 = 19018123 :=
  anchorToFc (n := 354277141) (rank := 19020822) (anchors (354277140,19020822) (by decide)) (by decide)

theorem a34 (anchors : AnchorCounts) : F 182824140 = 19595149 :=
  anchorToFc (n := 365648280) (rank := 19597848) (anchors (365648279,19597848) (by decide)) (by decide)

theorem a35 (anchors : AnchorCounts) : F 188305887 = 20150826 :=
  anchorToFc (n := 376611774) (rank := 20153525) (anchors (376611773,20153525) (by decide)) (by decide)

theorem a36 (anchors : AnchorCounts) : F 193584818 = 20685390 :=
  anchorToFc (n := 387169637) (rank := 20688089) (anchors (387169636,20688089) (by decide)) (by decide)

theorem a37 (anchors : AnchorCounts) : F 198663176 = 21198448 :=
  anchorToFc (n := 397326353) (rank := 21201147) (anchors (397326352,21201147) (by decide)) (by decide)

theorem a38 (anchors : AnchorCounts) : F 203537227 = 21690651 :=
  anchorToFc (n := 407074455) (rank := 21693350) (anchors (407074454,21693350) (by decide)) (by decide)

theorem a39 (anchors : AnchorCounts) : F 208213156 = 22162010 :=
  anchorToFc (n := 416426312) (rank := 22164709) (anchors (416426311,22164709) (by decide)) (by decide)

theorem a40 (anchors : AnchorCounts) : F 212691066 = 22613050 :=
  anchorToFc (n := 425382133) (rank := 22615749) (anchors (425382132,22615749) (by decide)) (by decide)

theorem a41 (anchors : AnchorCounts) : F 216975946 = 23043839 :=
  anchorToFc (n := 433951893) (rank := 23046538) (anchors (433951892,23046538) (by decide)) (by decide)

theorem a42 (anchors : AnchorCounts) : F 221068442 = 23455428 :=
  anchorToFc (n := 442136884) (rank := 23458127) (anchors (442136883,23458127) (by decide)) (by decide)

theorem a43 (anchors : AnchorCounts) : F 224978537 = 23848170 :=
  anchorToFc (n := 449957075) (rank := 23850869) (anchors (449957074,23850869) (by decide)) (by decide)

theorem a44 (anchors : AnchorCounts) : F 228709586 = 24222530 :=
  anchorToFc (n := 457419173) (rank := 24225229) (anchors (457419172,24225229) (by decide)) (by decide)

theorem a45 (anchors : AnchorCounts) : F 232266006 = 24579085 :=
  anchorToFc (n := 464532013) (rank := 24581784) (anchors (464532012,24581784) (by decide)) (by decide)

theorem a46 (anchors : AnchorCounts) : F 235653279 = 24918558 :=
  anchorToFc (n := 471306558) (rank := 24921257) (anchors (471306557,24921257) (by decide)) (by decide)

theorem a47 (anchors : AnchorCounts) : F 238878272 = 25241231 :=
  anchorToFc (n := 477756545) (rank := 25243930) (anchors (477756544,25243930) (by decide)) (by decide)

theorem a48 (anchors : AnchorCounts) : F 241943666 = 25548053 :=
  anchorToFc (n := 483887332) (rank := 25550752) (anchors (483887331,25550752) (by decide)) (by decide)

theorem a49 (anchors : AnchorCounts) : F 244858475 = 25839438 :=
  anchorToFc (n := 489716950) (rank := 25842137) (anchors (489716949,25842137) (by decide)) (by decide)

theorem a50 (anchors : AnchorCounts) : F 247626632 = 26116132 :=
  anchorToFc (n := 495253265) (rank := 26118831) (anchors (495253264,26118831) (by decide)) (by decide)

theorem a51 (anchors : AnchorCounts) : F 250255225 = 26378667 :=
  anchorToFc (n := 500510451) (rank := 26381366) (anchors (500510450,26381366) (by decide)) (by decide)

theorem a52 (anchors : AnchorCounts) : F 252749308 = 26627105 :=
  anchorToFc (n := 505498616) (rank := 26629804) (anchors (505498615,26629804) (by decide)) (by decide)

theorem a53 (anchors : AnchorCounts) : F 255109469 = 26862445 :=
  anchorToFc (n := 510218938) (rank := 26865144) (anchors (510218937,26865144) (by decide)) (by decide)

theorem a54 (anchors : AnchorCounts) : F 257345199 = 27085051 :=
  anchorToFc (n := 514690398) (rank := 27087750) (anchors (514690397,27087750) (by decide)) (by decide)

theorem a55 (anchors : AnchorCounts) : F 259459956 = 27296079 :=
  anchorToFc (n := 518919912) (rank := 27298778) (anchors (518919911,27298778) (by decide)) (by decide)

theorem a56 (anchors : AnchorCounts) : F 261464722 = 27495772 :=
  anchorToFc (n := 522929444) (rank := 27498471) (anchors (522929443,27498471) (by decide)) (by decide)

theorem a57 (anchors : AnchorCounts) : F 263361805 = 27684764 :=
  anchorToFc (n := 526723611) (rank := 27687463) (anchors (526723610,27687463) (by decide)) (by decide)

theorem a58 (anchors : AnchorCounts) : F 265157229 = 27863723 :=
  anchorToFc (n := 530314459) (rank := 27866422) (anchors (530314458,27866422) (by decide)) (by decide)

theorem a59 (anchors : AnchorCounts) : F 266857340 = 28032802 :=
  anchorToFc (n := 533714680) (rank := 28035501) (anchors (533714679,28035501) (by decide)) (by decide)

theorem a60 (anchors : AnchorCounts) : F 268463590 = 28192873 :=
  anchorToFc (n := 536927181) (rank := 28195572) (anchors (536927180,28195572) (by decide)) (by decide)

theorem a61 (anchors : AnchorCounts) : F 269984265 = 28344140 :=
  anchorToFc (n := 539968530) (rank := 28346839) (anchors (539968529,28346839) (by decide)) (by decide)

theorem a62 (anchors : AnchorCounts) : F 271421301 = 28486880 :=
  anchorToFc (n := 542842603) (rank := 28489579) (anchors (542842602,28489579) (by decide)) (by decide)

theorem a63 (anchors : AnchorCounts) : F 272777331 = 28621503 :=
  anchorToFc (n := 545554663) (rank := 28624202) (anchors (545554662,28624202) (by decide)) (by decide)

def r0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]
set_option maxRecDepth 250000 in
theorem b0 (anchors : AnchorCounts) : Good 0 r0 :=
  wideSeal 0 524286 24301 0 r0 ok24301 (by decide) initial (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e0 (anchors : AnchorCounts) : F 524286 = 79325 := b0 anchors (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
set_option maxRecDepth 250000 in
theorem b1 (anchors : AnchorCounts) : Good 524286 r1 :=
  wideSeal 524286 524286 1536 79325 r1 ok1536 (by decide) (e0 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e1 (anchors : AnchorCounts) : F 1048572 = 152912 := b1 anchors (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849),(790324,259214),(876143,270587),(1048572,293247)]
set_option maxRecDepth 250000 in
theorem b2 (anchors : AnchorCounts) : Good 1048572 r2 :=
  wideSeal 1048572 1048572 2048 152912 r2 ok2048 (by decide) (e1 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e2 (anchors : AnchorCounts) : F 2097144 = 293247 := b2 anchors (1048572,293247) (by decide)

def r3 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495),(655907,378497),(933282,414051),(1048572,428801)]
set_option maxRecDepth 250000 in
theorem b3 (anchors : AnchorCounts) : Good 2097144 r3 :=
  wideSeal 2097144 1048572 2560 293247 r3 ok2560 (by decide) (e2 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e3 (anchors : AnchorCounts) : F 3145716 = 428801 := b3 anchors (1048572,428801) (by decide)

def r4 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477),(955439,549761),(1048572,561461),(1200825,580583),(1417047,607542),(1572858,626984)]
set_option maxRecDepth 250000 in
theorem b4 (anchors : AnchorCounts) : Good 3145716 r4 :=
  wideSeal 3145716 1572858 3072 428801 r4 ok3072 (by decide) (e3 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e4 (anchors : AnchorCounts) : F 4718574 = 626984 := b4 anchors (1572858,626984) (by decide)

def r5 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014),(766197,721957),(892704,737558),(1043489,756056),(1048572,756700),(1221757,778032),(1572858,821049)]
set_option maxRecDepth 250000 in
theorem b5 (anchors : AnchorCounts) : Good 4718574 r5 :=
  wideSeal 4718574 1572858 3584 626984 r5 ok3584 (by decide) (e4 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e5 (anchors : AnchorCounts) : F 6291432 = 821049 := b5 anchors (1572858,821049) (by decide)

def r6 : List (ℕ × ℕ) := [(97499,833041),(524286,884941),(537571,886567),(962151,938197),(965779,938634),(1048572,948650),(1382315,989022),(1572858,1012032),(1785419,1037655),(1836129,1043763),(2097144,1075168)]
set_option maxRecDepth 250000 in
theorem b6 (anchors : AnchorCounts) : Good 6291432 r6 :=
  wideSeal 6291432 2097144 4096 821049 r6 ok4096 (by decide) (e5 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e6 (anchors : AnchorCounts) : F 8388576 = 1075168 := b6 anchors (2097144,1075168) (by decide)

def r7 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175),(812035,1172591),(1048572,1200863),(1156827,1213752),(1486115,1252941),(1572858,1263309),(1799627,1290264),(2000207,1314108),(2097144,1325528)]
set_option maxRecDepth 250000 in
theorem b7 (anchors : AnchorCounts) : Good 8388576 r7 :=
  wideSeal 8388576 2097144 4608 1075168 r7 ok4608 (by decide) (e6 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e7 (anchors : AnchorCounts) : F 10485720 = 1325528 := b7 anchors (2097144,1325528) (by decide)

def r8 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735),(552875,1391148),(808139,1421189),(1048467,1449598),(1048572,1449611),(1275739,1476358),(1489819,1501549),(1511305,1504069),(1572858,1511319),(1691347,1525314),(1881467,1547708),(1904876,1550468),(2060619,1568682),(2097144,1572957)]
set_option maxRecDepth 250000 in
theorem b8 (anchors : AnchorCounts) : Good 10485720 r8 :=
  wideSeal 10485720 2097144 5120 1325528 r8 ok5120 (by decide) (e7 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e8 (anchors : AnchorCounts) : F 12582864 = 1572957 := b8 anchors (2097144,1572957) (by decide)

def r9 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
set_option maxRecDepth 250000 in
theorem b9 (anchors : AnchorCounts) : Good 12582864 r9 :=
  wideSeal 12582864 524286 5120 1572957 r9 ok5120 (by decide) (e8 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e9 (anchors : AnchorCounts) : F 13107150 = 1634349 := b9 anchors (524286,1634349) (by decide)

def r10 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715),(617909,1706648),(710709,1717509),(736815,1720515),(797597,1727637),(878621,1737100),(954325,1745897),(1024701,1754116),(1048572,1756945),(1090453,1761794),(1151877,1768975),(1209325,1775674),(1262917,1781902),(1312741,1787641),(1358653,1793021),(1401693,1798005),(1441565,1802624),(1478517,1806890),(1512645,1810823),(1544109,1814541),(1572858,1817940),(1573853,1818058),(1601989,1821287),(1627821,1824240),(1651445,1826994),(1673477,1829558),(1693989,1831957),(1713181,1834178),(1730949,1836260),(1747605,1838208),(1763189,1840060),(1778005,1841709),(1791197,1843230),(1803365,1844631),(1814573,1845937),(1825021,1847196),(1835093,1848384),(1844597,1849502),(1853541,1850535),(1861805,1851509),(1869597,1852452),(1877141,1853313),(1884029,1854111),(1890413,1854874),(1896517,1855594),(1902277,1856283),(1907789,1856921),(1912893,1857512),(1917621,1858065),(1922045,1858572),(1926101,1859051),(1929933,1859495),(1933485,1859923),(1936909,1860346),(1940293,1860734),(1943397,1861084),(1946197,1861397),(1948701,1861685),(1951005,1861938),(1953029,1862192),(1955061,1862413),(1956829,1862629),(1958557,1862841),(1960253,1863044),(1961877,1863233),(1963389,1863400),(1964725,1863575),(1966125,1863745),(1967485,1863910),(1968805,1864054),(1969957,1864183),(1970989,1864299),(1971917,1864418),(1972869,1864521),(1973693,1864607),(1974381,1864683),(1974989,1864750),(1975525,1864806),(1975973,1864854),(1976357,1864901),(1976733,1864946),(1977093,1864985),(1977405,1865012),(1977621,1865044),(1977877,1865077),(1978141,1865108),(1978389,1865135),(1978605,1865162),(1978821,1865187),(1979021,1865215),(1979245,1865245),(1979485,1865262),(1979621,1865277),(1979741,1865295),(1979885,1865315),(1980045,1865334),(1980197,1865353),(1980349,1865367),(1980461,1865380),(1980565,1865392),(1980661,1865400),(1980725,1865408),(1980789,1865416),(1980853,1865425),(1980925,1865436),(1981013,1865443),(1981069,1865453),(1981149,1865465),(1981245,1865477),(1981341,1865484),(1981397,1865491),(1981453,1865496),(1981493,1865502),(1981541,1865506),(1981573,1865510),(1981605,1865518),(1981669,1865528),(1981749,1865537),(1981821,1865545),(1981885,1865553),(1981949,1865556),(1981973,1865558),(1981989,1865560),(1982005,1865562),(1982021,1865564),(1982037,1865566),(1982053,1865568),(1982069,1865571),(1982093,1865576),(1982133,1865581),(1982173,1865586),(1982213,1865592),(1982261,1865599),(1982317,1865605),(1982365,1865609),(1982397,1865611),(1982413,1865613),(1982429,1865616),(1982453,1865619),(1982477,1865620),(1982485,1865621),(1982493,1865622),(2097144,1879012)]
set_option maxRecDepth 250000 in
theorem b10 (anchors : AnchorCounts) : Good 13107150 r10 :=
  wideSeal 13107150 2097144 5632 1634349 r10 ok5632 (by decide) (e9 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e10 (anchors : AnchorCounts) : F 15204294 = 1879012 := b10 anchors (2097144,1879012) (by decide)

def r11 : List (ℕ × ℕ) := [(16926,1880891)]
set_option maxRecDepth 250000 in
theorem b11 (anchors : AnchorCounts) : Good 15204294 r11 :=
  wideSeal 15204294 16926 5632 1879012 r11 ok5632 (by decide) (e10 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e11 (anchors : AnchorCounts) : F 15221220 = 1880891 := b11 anchors (16926,1880891) (by decide)

def r12 : List (ℕ × ℕ) := [(66736,2073026),(159493,2083732)]
set_option maxRecDepth 250000 in
theorem b12 (anchors : AnchorCounts) : Good 16814681 r12 :=
  wideSeal 16814681 159493 6144 2065290 r12 ok6144 (by decide) (a0 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e12 (anchors : AnchorCounts) : F 16974174 = 2083732 := b12 anchors (159493,2083732) (by decide)

def r13 : List (ℕ × ℕ) := [(9376,2422195),(329635,2458763),(533662,2482062),(1057948,2541694)]
set_option maxRecDepth 250000 in
theorem b13 (anchors : AnchorCounts) : Good 19913492 r13 :=
  wideSeal 19913492 1057948 6656 2421123 r13 ok6656 (by decide) (a2 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e13 (anchors : AnchorCounts) : F 20971440 = 2541694 := b13 anchors (1057948,2541694) (by decide)

def r14 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343),(874278,2641125),(1048572,2660947)]
set_option maxRecDepth 250000 in
theorem b14 (anchors : AnchorCounts) : Good 20971440 r14 :=
  wideSeal 20971440 1048572 6656 2541694 r14 ok6656 (by decide) (e13 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e14 (anchors : AnchorCounts) : F 22020012 = 2660947 := b14 anchors (1048572,2660947) (by decide)

def r15 : List (ℕ × ℕ) := [(524286,2720557),(833230,2755710),(1048572,2780095),(1572858,2839484),(1598394,2842361),(2097144,2898602)]
set_option maxRecDepth 250000 in
theorem b15 (anchors : AnchorCounts) : Good 22020012 r15 :=
  wideSeal 22020012 2097144 7168 2660947 r15 ok7168 (by decide) (e14 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e15 (anchors : AnchorCounts) : F 24117156 = 2898602 := b15 anchors (2097144,2898602) (by decide)

def r16 : List (ℕ × ℕ) := [(133486,2913717)]
set_option maxRecDepth 250000 in
theorem b16 (anchors : AnchorCounts) : Good 24117156 r16 :=
  wideSeal 24117156 133486 7168 2898602 r16 ok7168 (by decide) (e15 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e16 (anchors : AnchorCounts) : F 24250642 = 2913717 := b16 anchors (133486,2913717) (by decide)

def r17 : List (ℕ × ℕ) := [(96312,3076191)]
set_option maxRecDepth 250000 in
theorem b17 (anchors : AnchorCounts) : Good 25593702 r17 :=
  wideSeal 25593702 96312 7168 3065309 r17 ok7168 (by decide) (a3 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e17 (anchors : AnchorCounts) : F 25690014 = 3076191 := b17 anchors (96312,3076191) (by decide)

def r18 : List (ℕ × ℕ) := [(524286,3135202),(1048572,3194166),(1192220,3210262),(1380774,3231448),(1552645,3250630),(1572858,3252896),(2097144,3311699)]
set_option maxRecDepth 250000 in
theorem b18 (anchors : AnchorCounts) : Good 25690014 r18 :=
  wideSeal 25690014 2097144 7680 3076191 r18 ok7680 (by decide) (e17 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e18 (anchors : AnchorCounts) : F 27787158 = 3311699 := b18 anchors (2097144,3311699) (by decide)

def r19 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533),(1048572,3429368),(1502582,3480088),(1572858,3487941)]
set_option maxRecDepth 250000 in
theorem b19 (anchors : AnchorCounts) : Good 27787158 r19 :=
  wideSeal 27787158 1572858 7680 3311699 r19 ok7680 (by decide) (e18 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e19 (anchors : AnchorCounts) : F 29360016 = 3487941 := b19 anchors (1572858,3487941) (by decide)

def r20 : List (ℕ × ℕ) := [(524286,3546473),(1047839,3604998),(1048572,3605076),(1212555,3623389),(1572858,3663427),(2097144,3721869)]
set_option maxRecDepth 250000 in
theorem b20 (anchors : AnchorCounts) : Good 29360016 r20 :=
  wideSeal 29360016 2097144 8192 3487941 r20 ok8192 (by decide) (e19 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e20 (anchors : AnchorCounts) : F 31457160 = 3721869 := b20 anchors (2097144,3721869) (by decide)

def r21 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329),(1017436,3835033),(1048572,3838484),(1572858,3896796),(1575796,3897142),(1967728,3940713),(2097144,3955092)]
set_option maxRecDepth 250000 in
theorem b21 (anchors : AnchorCounts) : Good 31457160 r21 :=
  wideSeal 31457160 2097144 8192 3721869 r21 ok8192 (by decide) (e20 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e21 (anchors : AnchorCounts) : F 33554304 = 3955092 := b21 anchors (2097144,3955092) (by decide)

def r22 : List (ℕ × ℕ) := [(524286,4013328),(545736,4015700),(768864,4040390),(1048572,4071329),(1572858,4129445),(1616118,4134242),(2097144,4187438)]
set_option maxRecDepth 250000 in
theorem b22 (anchors : AnchorCounts) : Good 33554304 r22 :=
  wideSeal 33554304 2097144 8704 3955092 r22 ok8704 (by decide) (e21 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e22 (anchors : AnchorCounts) : F 35651448 = 4187438 := b22 anchors (2097144,4187438) (by decide)

def r23 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556),(1048572,4303427),(1066875,4305404),(1572858,4361229),(1771593,4383125),(1979391,4406072),(2097144,4419102)]
set_option maxRecDepth 250000 in
theorem b23 (anchors : AnchorCounts) : Good 35651448 r23 :=
  wideSeal 35651448 2097144 8704 4187438 r23 ok8704 (by decide) (e22 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e23 (anchors : AnchorCounts) : F 37748592 = 4419102 := b23 anchors (2097144,4419102) (by decide)

def r24 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865),(955459,4524314),(1048572,4534562),(1426228,4576011),(1535184,4587988),(1572858,4592117),(2076413,4647520),(2097144,4649771)]
set_option maxRecDepth 250000 in
theorem b24 (anchors : AnchorCounts) : Good 37748592 r24 :=
  wideSeal 37748592 2097144 9216 4419102 r24 ok9216 (by decide) (e23 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e24 (anchors : AnchorCounts) : F 39845736 = 4649771 := b24 anchors (2097144,4649771) (by decide)

def r25 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349),(957551,4755110),(1048572,4765088),(1298451,4792474),(1399806,4803602),(1572858,4822660),(1811988,4848793),(2097144,4880089)]
set_option maxRecDepth 250000 in
theorem b25 (anchors : AnchorCounts) : Good 39845736 r25 :=
  wideSeal 39845736 2097144 9216 4649771 r25 ok9216 (by decide) (e24 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e25 (anchors : AnchorCounts) : F 41942880 = 4880089 := b25 anchors (2097144,4880089) (by decide)

def r26 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
set_option maxRecDepth 250000 in
theorem b26 (anchors : AnchorCounts) : Good 41942880 r26 :=
  wideSeal 41942880 524286 9216 4880089 r26 ok9216 (by decide) (e25 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e26 (anchors : AnchorCounts) : F 42467166 = 4937398 := b26 anchors (524286,4937398) (by decide)

def r27 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851),(575999,5000558),(864684,5032102),(1048572,5052244),(1132808,5061419),(1382003,5088618),(1572858,5109559),(1613194,5113938),(1828414,5137403),(2027867,5159323),(2097144,5166863)]
set_option maxRecDepth 250000 in
theorem b27 (anchors : AnchorCounts) : Good 42467166 r27 :=
  wideSeal 42467166 2097144 9728 4937398 r27 ok9728 (by decide) (e26 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e27 (anchors : AnchorCounts) : F 44564310 = 5166863 := b27 anchors (2097144,5166863) (by decide)

def r28 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021),(597029,5231992),(734729,5247020),(862467,5260950),(980872,5273893),(1048572,5281322),(1059766,5282543),(1090888,5286005),(1193840,5297154),(1288606,5307546),(1376938,5317100),(1458147,5325971),(1533551,5334206),(1572858,5338482),(1603548,5341800),(1668097,5348845),(1727980,5355368),(1783425,5361437),(1835012,5367061),(1882816,5372301),(1927356,5377109),(1968224,5381494),(2005496,5385526),(2039768,5389323),(2072043,5392820),(2097144,5395526)]
set_option maxRecDepth 250000 in
theorem b28 (anchors : AnchorCounts) : Good 44564310 r28 :=
  wideSeal 44564310 2097144 9728 5166863 r28 ok9728 (by decide) (e27 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e28 (anchors : AnchorCounts) : F 46661454 = 5395526 := b28 anchors (2097144,5395526) (by decide)

def r29 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
set_option maxRecDepth 250000 in
theorem b29 (anchors : AnchorCounts) : Good 46661454 r29 :=
  wideSeal 46661454 524286 9728 5395526 r29 ok9728 (by decide) (e28 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e29 (anchors : AnchorCounts) : F 47185740 = 5452661 := b29 anchors (524286,5452661) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,5509882),(862545,5546699)]
set_option maxRecDepth 250000 in
theorem b30 (anchors : AnchorCounts) : Good 47185740 r30 :=
  wideSeal 47185740 862545 10240 5452661 r30 ok10240 (by decide) (e29 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e30 (anchors : AnchorCounts) : F 48048285 = 5546699 := b30 anchors (862545,5546699) (by decide)

def r31 : List (ℕ × ℕ) := [(494484,5965377),(926300,6012268)]
set_option maxRecDepth 250000 in
theorem b31 (anchors : AnchorCounts) : Good 51409830 r31 :=
  wideSeal 51409830 926300 10240 5911813 r31 ok10240 (by decide) (a4 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e31 (anchors : AnchorCounts) : F 52336130 = 6012268 := b31 anchors (926300,6012268) (by decide)

def r32 : List (ℕ × ℕ) := [(208256,7544974),(539729,7580265)]
set_option maxRecDepth 250000 in
theorem b32 (anchors : AnchorCounts) : Good 66376066 r32 :=
  wideSeal 66376066 539729 11776 7522641 r32 ok11776 (by decide) (a10 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e32 (anchors : AnchorCounts) : F 66915795 = 7580265 := b32 anchors (539729,7580265) (by decide)

def r33 : List (ℕ × ℕ) := [(477726,8215860),(1002012,8271700)]
set_option maxRecDepth 250000 in
theorem b33 (anchors : AnchorCounts) : Good 72398028 r33 :=
  wideSeal 72398028 1002012 12288 8165104 r33 ok12288 (by decide) (a12 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e33 (anchors : AnchorCounts) : F 73400040 = 8271700 := b33 anchors (1002012,8271700) (by decide)

def r34 : List (ℕ × ℕ) := [(217021,8294860)]
set_option maxRecDepth 250000 in
theorem b34 (anchors : AnchorCounts) : Good 73400040 r34 :=
  wideSeal 73400040 217021 12288 8271700 r34 ok12288 (by decide) (e33 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e34 (anchors : AnchorCounts) : F 73617061 = 8294860 := b34 anchors (217021,8294860) (by decide)

def r35 : List (ℕ × ℕ) := [(419964,8994588),(944250,9050065),(1157347,9072581),(1468536,9105494),(1992822,9161089)]
set_option maxRecDepth 250000 in
theorem b35 (anchors : AnchorCounts) : Good 79795794 r35 :=
  wideSeal 79795794 1992822 12800 8950090 r35 ok12800 (by decide) (a15 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e35 (anchors : AnchorCounts) : F 81788616 = 9161089 := b35 anchors (1992822,9161089) (by decide)

def r36 : List (ℕ × ℕ) := [(251733,9187710)]
set_option maxRecDepth 250000 in
theorem b36 (anchors : AnchorCounts) : Good 81788616 r36 :=
  wideSeal 81788616 251733 13312 9161089 r36 ok13312 (by decide) (e35 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e36 (anchors : AnchorCounts) : F 82040349 = 9187710 := b36 anchors (251733,9187710) (by decide)

def r37 : List (ℕ × ℕ) := [(196541,9852785)]
set_option maxRecDepth 250000 in
theorem b37 (anchors : AnchorCounts) : Good 88144950 r37 :=
  wideSeal 88144950 196541 13312 9832119 r37 ok13312 (by decide) (a18 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e37 (anchors : AnchorCounts) : F 88341491 = 9852785 := b37 anchors (196541,9852785) (by decide)

def r38 : List (ℕ × ℕ) := [(504330,10596785)]
set_option maxRecDepth 250000 in
theorem b38 (anchors : AnchorCounts) : Good 94915722 r38 :=
  wideSeal 94915722 504330 13824 10543867 r38 ok13824 (by decide) (a22 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e38 (anchors : AnchorCounts) : F 95420052 = 10596785 := b38 anchors (504330,10596785) (by decide)

def r39 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494),(964290,10697708)]
set_option maxRecDepth 250000 in
theorem b39 (anchors : AnchorCounts) : Good 95420052 r39 :=
  wideSeal 95420052 964290 14336 10596785 r39 ok14336 (by decide) (e38 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e39 (anchors : AnchorCounts) : F 96384342 = 10697708 := b39 anchors (964290,10697708) (by decide)

def r40 : List (ℕ × ℕ) := [(14037,10980895),(538323,11035806)]
set_option maxRecDepth 250000 in
theorem b40 (anchors : AnchorCounts) : Good 99076017 r40 :=
  wideSeal 99076017 538323 14336 10979465 r40 ok14336 (by decide) (a24 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e40 (anchors : AnchorCounts) : F 99614340 = 11035806 := b40 anchors (538323,11035806) (by decide)

def r41 : List (ℕ × ℕ) := [(524286,11090891),(690384,11108192),(1048572,11145640),(1572858,11200488),(1848927,11229265),(2097144,11255319)]
set_option maxRecDepth 250000 in
theorem b41 (anchors : AnchorCounts) : Good 99614340 r41 :=
  wideSeal 99614340 2097144 14336 11035806 r41 ok14336 (by decide) (e40 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e41 (anchors : AnchorCounts) : F 101711484 = 11255319 := b41 anchors (2097144,11255319) (by decide)

def r42 : List (ℕ × ℕ) := [(524286,11310080),(841440,11343268),(1048572,11364911)]
set_option maxRecDepth 250000 in
theorem b42 (anchors : AnchorCounts) : Good 101711484 r42 :=
  wideSeal 101711484 1048572 14336 11255319 r42 ok14336 (by decide) (e41 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e42 (anchors : AnchorCounts) : F 102760056 = 11364911 := b42 anchors (1048572,11364911) (by decide)

def r43 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643),(818895,11450429),(1048572,11474493),(1572858,11529141),(1783344,11551059),(2097144,11584003)]
set_option maxRecDepth 250000 in
theorem b43 (anchors : AnchorCounts) : Good 102760056 r43 :=
  wideSeal 102760056 2097144 14848 11364911 r43 ok14848 (by decide) (e42 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e43 (anchors : AnchorCounts) : F 104857200 = 11584003 := b43 anchors (2097144,11584003) (by decide)

def r44 : List (ℕ × ℕ) := [(524286,11638597),(591870,11645656),(1048572,11693363),(1443243,11734473),(1572858,11747921),(2097144,11802524)]
set_option maxRecDepth 250000 in
theorem b44 (anchors : AnchorCounts) : Good 104857200 r44 :=
  wideSeal 104857200 2097144 14848 11584003 r44 ok14848 (by decide) (e43 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e44 (anchors : AnchorCounts) : F 106954344 = 11802524 := b44 anchors (2097144,11802524) (by decide)

def r45 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351),(894675,11895976),(1048572,11912001),(1572858,11966522),(1598979,11969229),(2097144,12021153)]
set_option maxRecDepth 250000 in
theorem b45 (anchors : AnchorCounts) : Good 106954344 r45 :=
  wideSeal 106954344 2097144 14848 11802524 r45 ok14848 (by decide) (e44 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e45 (anchors : AnchorCounts) : F 109051488 = 12021153 := b45 anchors (2097144,12021153) (by decide)

def r46 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739),(779259,12102240),(1048572,12130252)]
set_option maxRecDepth 250000 in
theorem b46 (anchors : AnchorCounts) : Good 109051488 r46 :=
  wideSeal 109051488 1048572 14848 12021153 r46 ok14848 (by decide) (e45 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e46 (anchors : AnchorCounts) : F 110100060 = 12130252 := b46 anchors (1048572,12130252) (by decide)

def r47 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778),(850548,12218713),(1048572,12239455),(1357896,12271577),(1572858,12294098),(1833672,12321251),(2097144,12348746)]
set_option maxRecDepth 250000 in
theorem b47 (anchors : AnchorCounts) : Good 110100060 r47 :=
  wideSeal 110100060 2097144 15360 12130252 r47 ok15360 (by decide) (e46 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e47 (anchors : AnchorCounts) : F 112197204 = 12348746 := b47 anchors (2097144,12348746) (by decide)

def r48 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090),(602112,12411160),(992775,12451815),(1048572,12457634),(1358670,12489902),(1572858,12512144),(1701453,12525394),(2020881,12558576),(2097144,12566488)]
set_option maxRecDepth 250000 in
theorem b48 (anchors : AnchorCounts) : Good 112197204 r48 :=
  wideSeal 112197204 2097144 15360 12348746 r48 ok15360 (by decide) (e47 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e48 (anchors : AnchorCounts) : F 114294348 = 12566488 := b48 anchors (2097144,12566488) (by decide)

def r49 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901),(763554,12645916),(1008435,12671346),(1048572,12675567),(1237305,12695173),(1451748,12717528),(1572858,12730070),(1652943,12738372),(1840539,12757818),(2015553,12775908),(2097144,12784420)]
set_option maxRecDepth 250000 in
theorem b49 (anchors : AnchorCounts) : Good 114294348 r49 :=
  wideSeal 114294348 2097144 15360 12566488 r49 ok15360 (by decide) (e48 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e49 (anchors : AnchorCounts) : F 116391492 = 12784420 := b49 anchors (2097144,12784420) (by decide)

def r50 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636),(630597,12849594),(744393,12861441),(851016,12872459),(950178,12882748),(1042779,12892531),(1048572,12893111),(1130826,12901647),(1212870,12910144),(1289343,12918171),(1361586,12925629),(1400445,12929712),(1428708,12932640),(1491807,12939105),(1549992,12945127),(1572858,12947500)]
set_option maxRecDepth 250000 in
theorem b50 (anchors : AnchorCounts) : Good 116391492 r50 :=
  wideSeal 116391492 1572858 15360 12784420 r50 ok15360 (by decide) (e49 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e50 (anchors : AnchorCounts) : F 117964350 = 12947500 := b50 anchors (1572858,12947500) (by decide)

def r51 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029),(526215,13002228),(545241,13004187),(562872,13006038),(579531,13007743),(594876,13009324),(609105,13010826),(622623,13012229),(635250,13013550),(647139,13014794),(658335,13015973),(668946,13017052),(678657,13018055),(687684,13018986),(696063,13019852),(703857,13020660),(711129,13021426),(718023,13022157),(724602,13022798),(730371,13023405),(735834,13023981),(741018,13024540),(746049,13025054),(750675,13025530),(754959,13025983),(759036,13026387),(762672,13026755),(765984,13027102),(769107,13027418),(771951,13027717),(774642,13027996),(777153,13028239),(779340,13028475),(781464,13028711),(783588,13028928),(785541,13029120),(787269,13029301),(788898,13029470),(790419,13029635),(791904,13029785),(793254,13029936),(794613,13030083),(795936,13030227),(797232,13030361),(798438,13030480),(799509,13030590),(800499,13030694),(801435,13030799),(802380,13030897),(803262,13030995),(804144,13031086),(804963,13031172),(805737,13031263),(806556,13031351),(807348,13031437),(808122,13031518),(808851,13031585),(809454,13031655),(810084,13031721),(810678,13031783),(811236,13031844),(811785,13031900),(812289,13031958),(812811,13032012),(813297,13032058),(813711,13032100),(814089,13032127),(814332,13032152),(814557,13032182),(814827,13032204),(815025,13032220),(815169,13032234),(815295,13032248),(815421,13032260),(815529,13032270),(815619,13032276),(815673,13032280),(815709,13032283),(815736,13032288),(815781,13032291),(815808,13032294),(815835,13032298),(815871,13032301),(815898,13032303),(815916,13032305),(815934,13032307),(815952,13032310),(815979,13032314),(816015,13032316),(816033,13032318),(816051,13032321),(816078,13032324),(816105,13032330),(816159,13032333),(816186,13032337),(816222,13032342),(816267,13032351),(816348,13032361),(816438,13032372),(816537,13032383),(816636,13032390),(816699,13032397),(816762,13032405),(816834,13032415),(816924,13032426),(817023,13032439),(817140,13032453),(817266,13032464),(817365,13032482),(817527,13032504),(817725,13032521),(817878,13032536),(818013,13032554),(818175,13032572),(818337,13032588),(818481,13032609),(818670,13032633),(818886,13032664),(819165,13032690),(819399,13032714),(819615,13032731),(819768,13032746),(819903,13032758),(820011,13032774),(820155,13032784),(820245,13032799),(820380,13032818),(820551,13032833),(820686,13032847),(820812,13032867),(820992,13032884),(821145,13032897),(821262,13032908),(821361,13032915),(821424,13032917)]
set_option maxRecDepth 250000 in
theorem b51 (anchors : AnchorCounts) : Good 117964350 r51 :=
  wideSeal 117964350 821424 15872 12947500 r51 ok15872 (by decide) (e50 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e51 (anchors : AnchorCounts) : F 118785774 = 13032917 := b51 anchors (821424,13032917) (by decide)

def r52 : List (ℕ × ℕ) := [(375675,28658896),(899961,28711089)]
set_option maxRecDepth 250000 in
theorem b52 (anchors : AnchorCounts) : Good 272777331 r52 :=
  wideSeal 272777331 899961 23552 28621503 r52 ok23552 (by decide) (a63 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e52 (anchors : AnchorCounts) : F 273677292 = 28711089 := b52 anchors (899961,28711089) (by decide)

def r53 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244),(1048572,28815351),(1572858,28867608),(1588213,28869152),(2097144,28919775)]
set_option maxRecDepth 250000 in
theorem b53 (anchors : AnchorCounts) : Good 273677292 r53 :=
  wideSeal 273677292 2097144 23552 28711089 r53 ok23552 (by decide) (e52 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e53 (anchors : AnchorCounts) : F 275774436 = 28919775 := b53 anchors (2097144,28919775) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,28971961),(634479,28982951),(1048572,29024185),(1572858,29076087)]
set_option maxRecDepth 250000 in
theorem b54 (anchors : AnchorCounts) : Good 275774436 r54 :=
  wideSeal 275774436 1572858 23552 28919775 r54 ok23552 (by decide) (e53 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e54 (anchors : AnchorCounts) : F 277347294 = 29076087 := b54 anchors (1572858,29076087) (by decide)

def r55 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223),(1048572,29180250),(1162280,29191500),(1572858,29232250),(2097144,29284427)]
set_option maxRecDepth 250000 in
theorem b55 (anchors : AnchorCounts) : Good 277347294 r55 :=
  wideSeal 277347294 2097144 24064 29076087 r55 ok24064 (by decide) (e54 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e55 (anchors : AnchorCounts) : F 279444438 = 29284427 := b55 anchors (2097144,29284427) (by decide)

def r56 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371),(934888,29377179),(1048572,29388415),(1572858,29440482),(1790734,29462189),(2097144,29492599)]
set_option maxRecDepth 250000 in
theorem b56 (anchors : AnchorCounts) : Good 279444438 r56 :=
  wideSeal 279444438 2097144 24064 29284427 r56 ok24064 (by decide) (e55 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e56 (anchors : AnchorCounts) : F 281541582 = 29492599 := b56 anchors (2097144,29492599) (by decide)

def r57 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608),(1048572,29596603),(1262486,29617767),(1572858,29648573),(1979176,29688920),(2097144,29700569)]
set_option maxRecDepth 250000 in
theorem b57 (anchors : AnchorCounts) : Good 281541582 r57 :=
  wideSeal 281541582 2097144 24064 29492599 r57 ok24064 (by decide) (e56 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e57 (anchors : AnchorCounts) : F 283638726 = 29700569 := b57 anchors (2097144,29700569) (by decide)

def r58 : List (ℕ × ℕ) := [(524286,29752695),(557985,29755993),(1048572,29804652),(1195179,29819218),(1572858,29856593),(1795816,29878629),(2097144,29908507)]
set_option maxRecDepth 250000 in
theorem b58 (anchors : AnchorCounts) : Good 283638726 r58 :=
  wideSeal 283638726 2097144 24064 29700569 r58 ok24064 (by decide) (e57 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e58 (anchors : AnchorCounts) : F 285735870 = 29908507 := b58 anchors (2097144,29908507) (by decide)

def r59 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594),(794830,29987462),(1048572,30012683),(1296990,30037296),(1572858,30064507),(1770413,30084238),(2097144,30116570)]
set_option maxRecDepth 250000 in
theorem b59 (anchors : AnchorCounts) : Good 285735870 r59 :=
  wideSeal 285735870 2097144 24064 29908507 r59 ok24064 (by decide) (e58 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e59 (anchors : AnchorCounts) : F 287833014 = 30116570 := b59 anchors (2097144,30116570) (by decide)

def r60 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588),(538596,30170060),(934527,30209289),(1048572,30220607),(1307203,30246151),(1572858,30272457)]
set_option maxRecDepth 250000 in
theorem b60 (anchors : AnchorCounts) : Good 287833014 r60 :=
  wideSeal 287833014 1572858 24064 30116570 r60 ok24064 (by decide) (e59 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e60 (anchors : AnchorCounts) : F 289405872 = 30272457 := b60 anchors (1572858,30272457) (by decide)

def r61 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533),(725784,30344458),(1018450,30373577),(1048572,30376530),(1295081,30400808),(1553775,30426533),(1572858,30428397),(1798163,30450764),(2028357,30473651),(2097144,30480538)]
set_option maxRecDepth 250000 in
theorem b61 (anchors : AnchorCounts) : Good 289405872 r61 :=
  wideSeal 289405872 2097144 24301 30272457 r61 ok24301 (by decide) (e60 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e61 (anchors : AnchorCounts) : F 291503016 = 30480538 := b61 anchors (2097144,30480538) (by decide)

def r62 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532),(547583,30534789),(729451,30552692),(899529,30569641),(1048572,30584309),(1060545,30585472),(1210939,30600338),(1352166,30614459),(1486316,30627635),(1572858,30636080),(1611488,30639952),(1728499,30651541),(1838595,30662563),(1943304,30672916),(2041657,30682621),(2097144,30688095)]
set_option maxRecDepth 250000 in
theorem b62 (anchors : AnchorCounts) : Good 291503016 r62 :=
  wideSeal 291503016 2097144 24301 30480538 r62 ok24301 (by decide) (e61 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e62 (anchors : AnchorCounts) : F 293600160 = 30688095 := b62 anchors (2097144,30688095) (by decide)

def r63 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869),(544210,30741905),(599909,30747435),(652444,30752648),(701967,30757459),(747672,30761943),(790270,30766158),(830312,30770146),(868198,30773949),(904327,30777576),(938783,30780985),(971169,30784213),(1001835,30787306),(1031218,30790232),(1048572,30791925),(1059015,30792989),(1085207,30795543),(1109470,30797979),(1132612,30800282),(1154490,30802430),(1174896,30804443),(1194020,30806373),(1212355,30808150),(1229236,30809827),(1245168,30811413),(1260235,30812913),(1274485,30814314),(1287794,30815656),(1300543,30816904),(1312399,30818117),(1323923,30819267),(1334848,30820373),(1345355,30821418),(1355282,30822405),(1364659,30823330),(1373446,30824219),(1381892,30825029),(1389587,30825819),(1397092,30826565),(1404179,30827305),(1411209,30827977),(1417593,30828604),(1423549,30829180),(1429021,30829727),(1434218,30830248),(1439167,30830743),(1443870,30831214),(1448344,30831663),(1452610,30832052),(1456305,30832414),(1459744,30832777),(1463193,30833101),(1466271,30833411),(1469216,30833703),(1471990,30833979),(1474612,30834225),(1476949,30834460),(1479181,30834682),(1481290,30834903),(1483390,30835115),(1485404,30835311),(1487266,30835503),(1489090,30835675),(1490724,30835832),(1492215,30835981),(1493631,30836122),(1494970,30836263),(1496310,30836393),(1497545,30836511),(1498666,30836613),(1499635,30836705),(1500509,30836797),(1501383,30836891),(1502276,30836982),(1503140,30837074),(1504014,30837164),(1504869,30837253),(1505715,30837339),(1506532,30837416),(1507263,30837490),(1507966,30837569),(1508717,30837645),(1509439,30837718),(1510132,30837789),(1510807,30837847),(1511358,30837908),(1511937,30837959),(1512422,30838002),(1512830,30838046),(1513248,30838092),(1513685,30838130),(1514046,30838168),(1514407,30838202),(1514730,30838231),(1515006,30838254),(1515224,30838277),(1515443,30838300),(1515661,30838319),(1515842,30838342),(1516060,30838361),(1516241,30838375),(1516374,30838390),(1516516,30838408),(1516687,30838422),(1516820,30838439),(1516982,30838453),(1517115,30838470),(1517276,30838485),(1517419,30838503),(1517590,30838522),(1517770,30838535),(1517894,30838544),(1517979,30838552),(1518055,30838559),(1518122,30838567),(1518198,30838580),(1518321,30838589),(1518407,30838598),(1518492,30838602),(1518530,30838605),(1518559,30838608),(1518587,30838610),(1518606,30838611)]
set_option maxRecDepth 250000 in
theorem b63 (anchors : AnchorCounts) : Good 293600160 r63 :=
  wideSeal 293600160 1518606 24301 30688095 r63 ok24301 (by decide) (e62 anchors) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e63 (anchors : AnchorCounts) : F 295118766 = 30838611 := b63 anchors (1518606,30838611) (by decide)

set_option maxRecDepth 250000 in
theorem q16_1 (anchors : AnchorCounts) : Nat.primeCounting' 286167 = 24931 :=
  read (n := 286167) (b0 anchors (143083,22232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_2 (anchors : AnchorCounts) : Nat.primeCounting' 685063 = 55438 :=
  read (n := 685063) (b0 anchors (342531,52739) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_3 (anchors : AnchorCounts) : Nat.primeCounting' 1173175 = 90991 :=
  read (n := 1173175) (b1 anchors (62301,88292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_4 (anchors : AnchorCounts) : Nat.primeCounting' 1742023 = 131039 :=
  read (n := 1742023) (b1 anchors (346725,128340) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_5 (anchors : AnchorCounts) : Nat.primeCounting' 2382791 = 175121 :=
  read (n := 2382791) (b2 anchors (142823,172422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_6 (anchors : AnchorCounts) : Nat.primeCounting' 3088103 = 222704 :=
  read (n := 3088103) (b2 anchors (495479,220005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_7 (anchors : AnchorCounts) : Nat.primeCounting' 3849431 = 273286 :=
  read (n := 3849431) (b2 anchors (876143,270587) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_8 (anchors : AnchorCounts) : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b3 anchors (232227,323547) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_9 (anchors : AnchorCounts) : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b3 anchors (655907,378497) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_10 (anchors : AnchorCounts) : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b4 anchors (46935,434779) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_11 (anchors : AnchorCounts) : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b4 anchors (497191,492060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_12 (anchors : AnchorCounts) : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b4 anchors (955439,549761) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_13 (anchors : AnchorCounts) : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b4 anchors (1417047,607542) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_14 (anchors : AnchorCounts) : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b5 anchors (306437,665012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_15 (anchors : AnchorCounts) : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b5 anchors (766197,721957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_16 (anchors : AnchorCounts) : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b5 anchors (1221757,778032) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_17 (anchors : AnchorCounts) : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b6 anchors (97499,833041) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_18 (anchors : AnchorCounts) : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b6 anchors (537571,886567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_19 (anchors : AnchorCounts) : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b6 anchors (965779,938634) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_20 (anchors : AnchorCounts) : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b6 anchors (1382315,989022) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_21 (anchors : AnchorCounts) : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b6 anchors (1785419,1037655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_22 (anchors : AnchorCounts) : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b7 anchors (77339,1084455) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_23 (anchors : AnchorCounts) : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b7 anchors (451739,1129492) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_24 (anchors : AnchorCounts) : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b7 anchors (812035,1172591) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_25 (anchors : AnchorCounts) : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b7 anchors (1156827,1213752) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_26 (anchors : AnchorCounts) : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b7 anchors (1486115,1252941) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_27 (anchors : AnchorCounts) : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b7 anchors (1799627,1290264) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_28 (anchors : AnchorCounts) : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b8 anchors (1067,1325659) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_29 (anchors : AnchorCounts) : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b8 anchors (284227,1359240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_30 (anchors : AnchorCounts) : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b8 anchors (552875,1391148) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_31 (anchors : AnchorCounts) : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b8 anchors (808139,1421189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_32 (anchors : AnchorCounts) : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b8 anchors (1048467,1449598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_33 (anchors : AnchorCounts) : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b8 anchors (1275739,1476358) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_34 (anchors : AnchorCounts) : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b8 anchors (1489819,1501549) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_35 (anchors : AnchorCounts) : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b8 anchors (1691347,1525314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_36 (anchors : AnchorCounts) : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b8 anchors (1881467,1547708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_37 (anchors : AnchorCounts) : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b8 anchors (2060619,1568682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_38 (anchors : AnchorCounts) : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b9 anchors (131267,1588241) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_39 (anchors : AnchorCounts) : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b9 anchors (287739,1606610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_40 (anchors : AnchorCounts) : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b9 anchors (434691,1623869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_41 (anchors : AnchorCounts) : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b10 anchors (48477,1640000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_42 (anchors : AnchorCounts) : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b10 anchors (177525,1655191) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_43 (anchors : AnchorCounts) : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b10 anchors (299053,1669347) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_44 (anchors : AnchorCounts) : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b10 anchors (412301,1682622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_45 (anchors : AnchorCounts) : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b10 anchors (518501,1695048) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_46 (anchors : AnchorCounts) : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b10 anchors (617909,1706648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_47 (anchors : AnchorCounts) : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b10 anchors (710709,1717509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_48 (anchors : AnchorCounts) : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b10 anchors (797597,1727637) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_49 (anchors : AnchorCounts) : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b10 anchors (878621,1737100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_50 (anchors : AnchorCounts) : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b10 anchors (954325,1745897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_51 (anchors : AnchorCounts) : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b10 anchors (1024701,1754116) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_52 (anchors : AnchorCounts) : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b10 anchors (1090453,1761794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_53 (anchors : AnchorCounts) : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b10 anchors (1151877,1768975) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_54 (anchors : AnchorCounts) : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b10 anchors (1209325,1775674) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_55 (anchors : AnchorCounts) : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b10 anchors (1262917,1781902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_56 (anchors : AnchorCounts) : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b10 anchors (1312741,1787641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_57 (anchors : AnchorCounts) : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b10 anchors (1358653,1793021) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_58 (anchors : AnchorCounts) : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b10 anchors (1401693,1798005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_59 (anchors : AnchorCounts) : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b10 anchors (1441565,1802624) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_60 (anchors : AnchorCounts) : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b10 anchors (1478517,1806890) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_61 (anchors : AnchorCounts) : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b10 anchors (1512645,1810823) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_62 (anchors : AnchorCounts) : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b10 anchors (1544109,1814541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_63 (anchors : AnchorCounts) : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b10 anchors (1573853,1818058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_64 (anchors : AnchorCounts) : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b10 anchors (1601989,1821287) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_65 (anchors : AnchorCounts) : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b10 anchors (1627821,1824240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_66 (anchors : AnchorCounts) : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b10 anchors (1651445,1826994) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_67 (anchors : AnchorCounts) : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b10 anchors (1673477,1829558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_68 (anchors : AnchorCounts) : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b10 anchors (1693989,1831957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_69 (anchors : AnchorCounts) : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b10 anchors (1713181,1834178) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_70 (anchors : AnchorCounts) : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b10 anchors (1730949,1836260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_71 (anchors : AnchorCounts) : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b10 anchors (1747605,1838208) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_72 (anchors : AnchorCounts) : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b10 anchors (1763189,1840060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_73 (anchors : AnchorCounts) : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b10 anchors (1778005,1841709) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_74 (anchors : AnchorCounts) : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b10 anchors (1791197,1843230) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_75 (anchors : AnchorCounts) : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b10 anchors (1803365,1844631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_76 (anchors : AnchorCounts) : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b10 anchors (1814573,1845937) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_77 (anchors : AnchorCounts) : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b10 anchors (1825021,1847196) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_78 (anchors : AnchorCounts) : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b10 anchors (1835093,1848384) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_79 (anchors : AnchorCounts) : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b10 anchors (1844597,1849502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_80 (anchors : AnchorCounts) : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b10 anchors (1853541,1850535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_81 (anchors : AnchorCounts) : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b10 anchors (1861805,1851509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_82 (anchors : AnchorCounts) : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b10 anchors (1869597,1852452) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_83 (anchors : AnchorCounts) : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b10 anchors (1877141,1853313) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_84 (anchors : AnchorCounts) : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b10 anchors (1884029,1854111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_85 (anchors : AnchorCounts) : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b10 anchors (1890413,1854874) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_86 (anchors : AnchorCounts) : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b10 anchors (1896517,1855594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_87 (anchors : AnchorCounts) : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b10 anchors (1902277,1856283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_88 (anchors : AnchorCounts) : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b10 anchors (1907789,1856921) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_89 (anchors : AnchorCounts) : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b10 anchors (1912893,1857512) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_90 (anchors : AnchorCounts) : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b10 anchors (1917621,1858065) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_91 (anchors : AnchorCounts) : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b10 anchors (1922045,1858572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_92 (anchors : AnchorCounts) : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b10 anchors (1926101,1859051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_93 (anchors : AnchorCounts) : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b10 anchors (1929933,1859495) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_94 (anchors : AnchorCounts) : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b10 anchors (1933485,1859923) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_95 (anchors : AnchorCounts) : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b10 anchors (1936909,1860346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_96 (anchors : AnchorCounts) : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b10 anchors (1940293,1860734) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_97 (anchors : AnchorCounts) : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b10 anchors (1943397,1861084) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_98 (anchors : AnchorCounts) : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b10 anchors (1946197,1861397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_99 (anchors : AnchorCounts) : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b10 anchors (1948701,1861685) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_100 (anchors : AnchorCounts) : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b10 anchors (1951005,1861938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_101 (anchors : AnchorCounts) : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b10 anchors (1953029,1862192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_102 (anchors : AnchorCounts) : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b10 anchors (1955061,1862413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_103 (anchors : AnchorCounts) : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b10 anchors (1956829,1862629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_104 (anchors : AnchorCounts) : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b10 anchors (1958557,1862841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_105 (anchors : AnchorCounts) : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b10 anchors (1960253,1863044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_106 (anchors : AnchorCounts) : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b10 anchors (1961877,1863233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_107 (anchors : AnchorCounts) : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b10 anchors (1963389,1863400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_108 (anchors : AnchorCounts) : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b10 anchors (1964725,1863575) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_109 (anchors : AnchorCounts) : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b10 anchors (1966125,1863745) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_110 (anchors : AnchorCounts) : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b10 anchors (1967485,1863910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_111 (anchors : AnchorCounts) : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b10 anchors (1968805,1864054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_112 (anchors : AnchorCounts) : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b10 anchors (1969957,1864183) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_113 (anchors : AnchorCounts) : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b10 anchors (1970989,1864299) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_114 (anchors : AnchorCounts) : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b10 anchors (1971917,1864418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_115 (anchors : AnchorCounts) : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b10 anchors (1972869,1864521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_116 (anchors : AnchorCounts) : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b10 anchors (1973693,1864607) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_117 (anchors : AnchorCounts) : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b10 anchors (1974381,1864683) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_118 (anchors : AnchorCounts) : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b10 anchors (1974989,1864750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_119 (anchors : AnchorCounts) : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b10 anchors (1975525,1864806) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_120 (anchors : AnchorCounts) : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b10 anchors (1975973,1864854) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_121 (anchors : AnchorCounts) : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b10 anchors (1976357,1864901) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_122 (anchors : AnchorCounts) : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b10 anchors (1976733,1864946) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_123 (anchors : AnchorCounts) : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b10 anchors (1977093,1864985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_124 (anchors : AnchorCounts) : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b10 anchors (1977405,1865012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_125 (anchors : AnchorCounts) : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b10 anchors (1977621,1865044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_126 (anchors : AnchorCounts) : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b10 anchors (1977877,1865077) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_127 (anchors : AnchorCounts) : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b10 anchors (1978141,1865108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_128 (anchors : AnchorCounts) : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b10 anchors (1978389,1865135) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_129 (anchors : AnchorCounts) : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b10 anchors (1978605,1865162) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_130 (anchors : AnchorCounts) : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b10 anchors (1978821,1865187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_131 (anchors : AnchorCounts) : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b10 anchors (1979021,1865215) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_132 (anchors : AnchorCounts) : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b10 anchors (1979245,1865245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_133 (anchors : AnchorCounts) : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b10 anchors (1979485,1865262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_134 (anchors : AnchorCounts) : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b10 anchors (1979621,1865277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_135 (anchors : AnchorCounts) : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b10 anchors (1979741,1865295) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_136 (anchors : AnchorCounts) : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b10 anchors (1979885,1865315) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_137 (anchors : AnchorCounts) : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b10 anchors (1980045,1865334) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_138 (anchors : AnchorCounts) : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b10 anchors (1980197,1865353) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_139 (anchors : AnchorCounts) : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b10 anchors (1980349,1865367) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_140 (anchors : AnchorCounts) : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b10 anchors (1980461,1865380) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_141 (anchors : AnchorCounts) : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b10 anchors (1980565,1865392) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_142 (anchors : AnchorCounts) : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b10 anchors (1980661,1865400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_143 (anchors : AnchorCounts) : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b10 anchors (1980725,1865408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_144 (anchors : AnchorCounts) : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b10 anchors (1980789,1865416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_145 (anchors : AnchorCounts) : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b10 anchors (1980853,1865425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_146 (anchors : AnchorCounts) : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b10 anchors (1980925,1865436) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_147 (anchors : AnchorCounts) : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b10 anchors (1981013,1865443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_148 (anchors : AnchorCounts) : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b10 anchors (1981069,1865453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_149 (anchors : AnchorCounts) : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b10 anchors (1981149,1865465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_150 (anchors : AnchorCounts) : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b10 anchors (1981245,1865477) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_151 (anchors : AnchorCounts) : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b10 anchors (1981341,1865484) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_152 (anchors : AnchorCounts) : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b10 anchors (1981397,1865491) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_153 (anchors : AnchorCounts) : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b10 anchors (1981453,1865496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_154 (anchors : AnchorCounts) : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b10 anchors (1981493,1865502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_155 (anchors : AnchorCounts) : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b10 anchors (1981541,1865506) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_156 (anchors : AnchorCounts) : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b10 anchors (1981573,1865510) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_157 (anchors : AnchorCounts) : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b10 anchors (1981605,1865518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_158 (anchors : AnchorCounts) : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b10 anchors (1981669,1865528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_159 (anchors : AnchorCounts) : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b10 anchors (1981749,1865537) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_160 (anchors : AnchorCounts) : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b10 anchors (1981821,1865545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_161 (anchors : AnchorCounts) : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b10 anchors (1981885,1865553) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_162 (anchors : AnchorCounts) : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b10 anchors (1981949,1865556) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_163 (anchors : AnchorCounts) : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b10 anchors (1981973,1865558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_164 (anchors : AnchorCounts) : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b10 anchors (1981989,1865560) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_165 (anchors : AnchorCounts) : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b10 anchors (1982005,1865562) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_166 (anchors : AnchorCounts) : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b10 anchors (1982021,1865564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_167 (anchors : AnchorCounts) : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b10 anchors (1982037,1865566) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_168 (anchors : AnchorCounts) : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b10 anchors (1982053,1865568) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_169 (anchors : AnchorCounts) : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b10 anchors (1982069,1865571) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_170 (anchors : AnchorCounts) : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b10 anchors (1982093,1865576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_171 (anchors : AnchorCounts) : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b10 anchors (1982133,1865581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_172 (anchors : AnchorCounts) : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b10 anchors (1982173,1865586) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_173 (anchors : AnchorCounts) : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b10 anchors (1982213,1865592) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_174 (anchors : AnchorCounts) : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b10 anchors (1982261,1865599) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_175 (anchors : AnchorCounts) : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b10 anchors (1982317,1865605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_176 (anchors : AnchorCounts) : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b10 anchors (1982365,1865609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_177 (anchors : AnchorCounts) : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b10 anchors (1982397,1865611) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_178 (anchors : AnchorCounts) : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b10 anchors (1982413,1865613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_179 (anchors : AnchorCounts) : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b10 anchors (1982429,1865616) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_180 (anchors : AnchorCounts) : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b10 anchors (1982453,1865619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_181 (anchors : AnchorCounts) : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b10 anchors (1982477,1865620) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_182 (anchors : AnchorCounts) : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b10 anchors (1982485,1865621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_183 (anchors : AnchorCounts) : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b10 anchors (1982493,1865622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_1 (anchors : AnchorCounts) : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 anchors (279880,119034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_2 (anchors : AnchorCounts) : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b2 anchors (790324,259214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_3 (anchors : AnchorCounts) : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b3 anchors (933282,414051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_4 (anchors : AnchorCounts) : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b4 anchors (1200825,580583) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_5 (anchors : AnchorCounts) : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b5 anchors (1043489,756056) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_6 (anchors : AnchorCounts) : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b6 anchors (962151,938197) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_7 (anchors : AnchorCounts) : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b7 anchors (413206,1124903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_8 (anchors : AnchorCounts) : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b7 anchors (2000207,1314108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_9 (anchors : AnchorCounts) : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b8 anchors (1511305,1504069) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_10 (anchors : AnchorCounts) : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b10 anchors (504544,1693425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_11 (anchors : AnchorCounts) : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b11 anchors (16926,1880891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_12 (anchors : AnchorCounts) : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (a0 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_13 (anchors : AnchorCounts) : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (a1 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_14 (anchors : AnchorCounts) : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (a2 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_15 (anchors : AnchorCounts) : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b14 anchors (435213,2591310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_16 (anchors : AnchorCounts) : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b15 anchors (833230,2755710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_17 (anchors : AnchorCounts) : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b16 anchors (133486,2913717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_18 (anchors : AnchorCounts) : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (a3 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q17_19 (anchors : AnchorCounts) : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b18 anchors (1192220,3210262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_20 (anchors : AnchorCounts) : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b19 anchors (327176,3348545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_21 (anchors : AnchorCounts) : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b19 anchors (1502582,3480088) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_22 (anchors : AnchorCounts) : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b20 anchors (1047839,3604998) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_23 (anchors : AnchorCounts) : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b21 anchors (12430,3723234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_24 (anchors : AnchorCounts) : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b21 anchors (1017436,3835033) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_25 (anchors : AnchorCounts) : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b21 anchors (1967728,3940713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_26 (anchors : AnchorCounts) : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b22 anchors (768864,4040390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_27 (anchors : AnchorCounts) : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b22 anchors (1616118,4134242) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_28 (anchors : AnchorCounts) : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b23 anchors (316716,4222496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_29 (anchors : AnchorCounts) : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b23 anchors (1066875,4305404) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_30 (anchors : AnchorCounts) : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b23 anchors (1771593,4383125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_31 (anchors : AnchorCounts) : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b24 anchors (335078,4456111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_32 (anchors : AnchorCounts) : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b24 anchors (955459,4524314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_33 (anchors : AnchorCounts) : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b24 anchors (1535184,4587988) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_34 (anchors : AnchorCounts) : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b24 anchors (2076413,4647520) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_35 (anchors : AnchorCounts) : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b25 anchors (485291,4703080) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_36 (anchors : AnchorCounts) : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b25 anchors (957551,4755110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_37 (anchors : AnchorCounts) : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b25 anchors (1399806,4803602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_38 (anchors : AnchorCounts) : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b25 anchors (1811988,4848793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_39 (anchors : AnchorCounts) : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b26 anchors (98968,4890949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_40 (anchors : AnchorCounts) : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b26 anchors (457294,4930147) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_41 (anchors : AnchorCounts) : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b27 anchors (266191,4966595) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_42 (anchors : AnchorCounts) : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b27 anchors (575999,5000558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_43 (anchors : AnchorCounts) : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b27 anchors (864684,5032102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_44 (anchors : AnchorCounts) : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b27 anchors (1132808,5061419) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_45 (anchors : AnchorCounts) : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b27 anchors (1382003,5088618) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_46 (anchors : AnchorCounts) : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b27 anchors (1613194,5113938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_47 (anchors : AnchorCounts) : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b27 anchors (1828414,5137403) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_48 (anchors : AnchorCounts) : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b27 anchors (2027867,5159323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_49 (anchors : AnchorCounts) : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b28 anchors (117043,5179684) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_50 (anchors : AnchorCounts) : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b28 anchors (290111,5198433) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_51 (anchors : AnchorCounts) : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b28 anchors (449478,5215792) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_52 (anchors : AnchorCounts) : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b28 anchors (597029,5231992) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_53 (anchors : AnchorCounts) : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b28 anchors (734729,5247020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_54 (anchors : AnchorCounts) : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b28 anchors (862467,5260950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_55 (anchors : AnchorCounts) : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b28 anchors (980872,5273893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_56 (anchors : AnchorCounts) : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b28 anchors (1090888,5286005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_57 (anchors : AnchorCounts) : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b28 anchors (1193840,5297154) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_58 (anchors : AnchorCounts) : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b28 anchors (1288606,5307546) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_59 (anchors : AnchorCounts) : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b28 anchors (1376938,5317100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_60 (anchors : AnchorCounts) : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b28 anchors (1458147,5325971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_61 (anchors : AnchorCounts) : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b28 anchors (1533551,5334206) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_62 (anchors : AnchorCounts) : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b28 anchors (1603548,5341800) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_63 (anchors : AnchorCounts) : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b28 anchors (1668097,5348845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_64 (anchors : AnchorCounts) : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b28 anchors (1727980,5355368) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_65 (anchors : AnchorCounts) : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b28 anchors (1783425,5361437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_66 (anchors : AnchorCounts) : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b28 anchors (1835012,5367061) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_67 (anchors : AnchorCounts) : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b28 anchors (1882816,5372301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_68 (anchors : AnchorCounts) : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b28 anchors (1927356,5377109) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_69 (anchors : AnchorCounts) : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b28 anchors (1968224,5381494) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_70 (anchors : AnchorCounts) : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b28 anchors (2005496,5385526) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_71 (anchors : AnchorCounts) : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b28 anchors (2039768,5389323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_72 (anchors : AnchorCounts) : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b28 anchors (2072043,5392820) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_73 (anchors : AnchorCounts) : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b29 anchors (4623,5396054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_74 (anchors : AnchorCounts) : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b29 anchors (32112,5399087) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_75 (anchors : AnchorCounts) : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b29 anchors (57893,5401860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_76 (anchors : AnchorCounts) : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b29 anchors (81463,5404474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_77 (anchors : AnchorCounts) : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b29 anchors (103682,5406883) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_78 (anchors : AnchorCounts) : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b29 anchors (124159,5409098) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_79 (anchors : AnchorCounts) : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b29 anchors (142986,5411117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_80 (anchors : AnchorCounts) : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b29 anchors (160148,5413001) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_81 (anchors : AnchorCounts) : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b29 anchors (176162,5414740) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_82 (anchors : AnchorCounts) : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b29 anchors (190943,5416312) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_83 (anchors : AnchorCounts) : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b29 anchors (204305,5417771) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_84 (anchors : AnchorCounts) : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b29 anchors (216707,5419133) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_85 (anchors : AnchorCounts) : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b29 anchors (228284,5420373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_86 (anchors : AnchorCounts) : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b29 anchors (238824,5421493) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_87 (anchors : AnchorCounts) : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b29 anchors (248344,5422577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_88 (anchors : AnchorCounts) : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b29 anchors (257558,5423570) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_89 (anchors : AnchorCounts) : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b29 anchors (265998,5424487) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_90 (anchors : AnchorCounts) : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b29 anchors (273793,5425333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_91 (anchors : AnchorCounts) : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b29 anchors (280984,5426131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_92 (anchors : AnchorCounts) : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b29 anchors (287767,5426889) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_93 (anchors : AnchorCounts) : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b29 anchors (294210,5427596) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_94 (anchors : AnchorCounts) : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b29 anchors (300219,5428267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_95 (anchors : AnchorCounts) : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b29 anchors (305923,5428894) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_96 (anchors : AnchorCounts) : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b29 anchors (311252,5429459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_97 (anchors : AnchorCounts) : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b29 anchors (316055,5429963) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_98 (anchors : AnchorCounts) : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b29 anchors (320339,5430453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_99 (anchors : AnchorCounts) : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b29 anchors (324504,5430896) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_100 (anchors : AnchorCounts) : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b29 anchors (328269,5431301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_101 (anchors : AnchorCounts) : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b29 anchors (331712,5431668) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_102 (anchors : AnchorCounts) : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b29 anchors (334831,5432013) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_103 (anchors : AnchorCounts) : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b29 anchors (337764,5432322) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_104 (anchors : AnchorCounts) : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b29 anchors (340390,5432622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_105 (anchors : AnchorCounts) : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b29 anchors (342940,5432898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_106 (anchors : AnchorCounts) : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b29 anchors (345286,5433138) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_107 (anchors : AnchorCounts) : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b29 anchors (347326,5433369) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_108 (anchors : AnchorCounts) : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b29 anchors (349290,5433588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_109 (anchors : AnchorCounts) : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b29 anchors (351151,5433819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_110 (anchors : AnchorCounts) : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b29 anchors (353115,5434045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_111 (anchors : AnchorCounts) : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b29 anchors (355036,5434256) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_112 (anchors : AnchorCounts) : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b29 anchors (356829,5434460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_113 (anchors : AnchorCounts) : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b29 anchors (358563,5434647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_114 (anchors : AnchorCounts) : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b29 anchors (360153,5434813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_115 (anchors : AnchorCounts) : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b29 anchors (361564,5434965) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_116 (anchors : AnchorCounts) : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b29 anchors (362856,5435111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_117 (anchors : AnchorCounts) : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b29 anchors (364097,5435232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_118 (anchors : AnchorCounts) : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b29 anchors (365125,5435352) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_119 (anchors : AnchorCounts) : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b29 anchors (366145,5435466) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_120 (anchors : AnchorCounts) : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b29 anchors (367114,5435576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_121 (anchors : AnchorCounts) : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b29 anchors (368049,5435680) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_122 (anchors : AnchorCounts) : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b29 anchors (368933,5435789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_123 (anchors : AnchorCounts) : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b29 anchors (369860,5435898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_124 (anchors : AnchorCounts) : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b29 anchors (370786,5435997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_125 (anchors : AnchorCounts) : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b29 anchors (371628,5436083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_126 (anchors : AnchorCounts) : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b29 anchors (372359,5436164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_127 (anchors : AnchorCounts) : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b29 anchors (373047,5436245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_128 (anchors : AnchorCounts) : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b29 anchors (373736,5436326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_129 (anchors : AnchorCounts) : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b29 anchors (374424,5436398) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_130 (anchors : AnchorCounts) : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b29 anchors (375036,5436456) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_131 (anchors : AnchorCounts) : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b29 anchors (375529,5436518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_132 (anchors : AnchorCounts) : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b29 anchors (376056,5436577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_133 (anchors : AnchorCounts) : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b29 anchors (376558,5436622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_134 (anchors : AnchorCounts) : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b29 anchors (376940,5436664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_135 (anchors : AnchorCounts) : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b29 anchors (377297,5436713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_136 (anchors : AnchorCounts) : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b29 anchors (377714,5436762) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_137 (anchors : AnchorCounts) : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b29 anchors (378130,5436803) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_138 (anchors : AnchorCounts) : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b29 anchors (378479,5436837) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_139 (anchors : AnchorCounts) : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b29 anchors (378768,5436869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_140 (anchors : AnchorCounts) : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b29 anchors (379040,5436906) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_141 (anchors : AnchorCounts) : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b29 anchors (379354,5436943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_142 (anchors : AnchorCounts) : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b29 anchors (379669,5436972) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_143 (anchors : AnchorCounts) : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b29 anchors (379915,5436997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_144 (anchors : AnchorCounts) : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b29 anchors (380128,5437020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_145 (anchors : AnchorCounts) : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b29 anchors (380323,5437034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_146 (anchors : AnchorCounts) : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b29 anchors (380442,5437047) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_147 (anchors : AnchorCounts) : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b29 anchors (380553,5437058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_148 (anchors : AnchorCounts) : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b29 anchors (380646,5437067) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_149 (anchors : AnchorCounts) : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b29 anchors (380723,5437078) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_150 (anchors : AnchorCounts) : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b29 anchors (380816,5437085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_151 (anchors : AnchorCounts) : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b29 anchors (380876,5437089) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_152 (anchors : AnchorCounts) : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b29 anchors (380910,5437092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_153 (anchors : AnchorCounts) : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b29 anchors (380935,5437094) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_154 (anchors : AnchorCounts) : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b29 anchors (380952,5437096) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_155 (anchors : AnchorCounts) : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b29 anchors (380969,5437097) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_156 (anchors : AnchorCounts) : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b29 anchors (380978,5437099) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_157 (anchors : AnchorCounts) : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b29 anchors (380995,5437102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_158 (anchors : AnchorCounts) : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b29 anchors (381020,5437106) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_159 (anchors : AnchorCounts) : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b29 anchors (381054,5437108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_160 (anchors : AnchorCounts) : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b29 anchors (381071,5437110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_161 (anchors : AnchorCounts) : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b29 anchors (381088,5437115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_162 (anchors : AnchorCounts) : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b29 anchors (381131,5437119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_163 (anchors : AnchorCounts) : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b29 anchors (381165,5437122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_164 (anchors : AnchorCounts) : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b29 anchors (381190,5437123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_165 (anchors : AnchorCounts) : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b29 anchors (381199,5437125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_166 (anchors : AnchorCounts) : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b29 anchors (381216,5437128) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_167 (anchors : AnchorCounts) : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b29 anchors (381241,5437129) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_168 (anchors : AnchorCounts) : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b29 anchors (381250,5437130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_169 (anchors : AnchorCounts) : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b29 anchors (381258,5437131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 (anchors : AnchorCounts) : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 anchors (416676,209459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_2 (anchors : AnchorCounts) : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b4 anchors (228954,457971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_3 (anchors : AnchorCounts) : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b5 anchors (892704,737558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_4 (anchors : AnchorCounts) : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b6 anchors (1836129,1043763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_5 (anchors : AnchorCounts) : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b8 anchors (397686,1372714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_6 (anchors : AnchorCounts) : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b10 anchors (736815,1720515) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_7 (anchors : AnchorCounts) : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b12 anchors (159493,2083732) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_8 (anchors : AnchorCounts) : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b13 anchors (329635,2458763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_9 (anchors : AnchorCounts) : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b15 anchors (1598394,2842361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_10 (anchors : AnchorCounts) : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b18 anchors (1380774,3231448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_11 (anchors : AnchorCounts) : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b20 anchors (1212555,3623389) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_12 (anchors : AnchorCounts) : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b22 anchors (545736,4015700) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_13 (anchors : AnchorCounts) : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b23 anchors (1979391,4406072) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_14 (anchors : AnchorCounts) : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b25 anchors (1298451,4792474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_15 (anchors : AnchorCounts) : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b28 anchors (57495,5173194) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_16 (anchors : AnchorCounts) : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b30 anchors (862545,5546699) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_17 (anchors : AnchorCounts) : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (a4 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_18 (anchors : AnchorCounts) : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (a5 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_19 (anchors : AnchorCounts) : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (a6 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_20 (anchors : AnchorCounts) : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (a8 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_21 (anchors : AnchorCounts) : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (a9 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_22 (anchors : AnchorCounts) : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b32 anchors (539729,7580265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_23 (anchors : AnchorCounts) : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (a11 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_24 (anchors : AnchorCounts) : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (a12 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_25 (anchors : AnchorCounts) : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (a13 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_26 (anchors : AnchorCounts) : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (a14 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_27 (anchors : AnchorCounts) : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (a15 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_28 (anchors : AnchorCounts) : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b36 anchors (251733,9187710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_29 (anchors : AnchorCounts) : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (a16 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_30 (anchors : AnchorCounts) : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (a17 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_31 (anchors : AnchorCounts) : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (a18 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_32 (anchors : AnchorCounts) : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (a19 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_33 (anchors : AnchorCounts) : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (a20 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_34 (anchors : AnchorCounts) : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (a21 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_35 (anchors : AnchorCounts) : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (a22 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_36 (anchors : AnchorCounts) : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b39 anchors (964290,10697708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_37 (anchors : AnchorCounts) : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (a23 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_38 (anchors : AnchorCounts) : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (a24 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q18_39 (anchors : AnchorCounts) : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b41 anchors (690384,11108192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_40 (anchors : AnchorCounts) : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b41 anchors (1848927,11229265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_41 (anchors : AnchorCounts) : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b42 anchors (841440,11343268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_42 (anchors : AnchorCounts) : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b43 anchors (818895,11450429) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_43 (anchors : AnchorCounts) : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b43 anchors (1783344,11551059) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_44 (anchors : AnchorCounts) : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b44 anchors (591870,11645656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_45 (anchors : AnchorCounts) : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b44 anchors (1443243,11734473) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_46 (anchors : AnchorCounts) : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b45 anchors (145452,11817720) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_47 (anchors : AnchorCounts) : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b45 anchors (894675,11895976) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_48 (anchors : AnchorCounts) : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b45 anchors (1598979,11969229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_49 (anchors : AnchorCounts) : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b46 anchors (161112,12037912) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_50 (anchors : AnchorCounts) : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b46 anchors (779259,12102240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_51 (anchors : AnchorCounts) : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b47 anchors (309639,12162341) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_52 (anchors : AnchorCounts) : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b47 anchors (850548,12218713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_53 (anchors : AnchorCounts) : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b47 anchors (1357896,12271577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_54 (anchors : AnchorCounts) : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b47 anchors (1833672,12321251) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_55 (anchors : AnchorCounts) : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b48 anchors (183594,12367753) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_56 (anchors : AnchorCounts) : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b48 anchors (602112,12411160) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_57 (anchors : AnchorCounts) : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b48 anchors (992775,12451815) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_58 (anchors : AnchorCounts) : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b48 anchors (1358670,12489902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_59 (anchors : AnchorCounts) : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b48 anchors (1701453,12525394) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_60 (anchors : AnchorCounts) : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b48 anchors (2020881,12558576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_61 (anchors : AnchorCounts) : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b49 anchors (222375,12589712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_62 (anchors : AnchorCounts) : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b49 anchors (502599,12618707) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_63 (anchors : AnchorCounts) : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b49 anchors (763554,12645916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_64 (anchors : AnchorCounts) : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b49 anchors (1008435,12671346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_65 (anchors : AnchorCounts) : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b49 anchors (1237305,12695173) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_66 (anchors : AnchorCounts) : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b49 anchors (1451748,12717528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_67 (anchors : AnchorCounts) : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b49 anchors (1652943,12738372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_68 (anchors : AnchorCounts) : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b49 anchors (1840539,12757818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_69 (anchors : AnchorCounts) : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b49 anchors (2015553,12775908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_70 (anchors : AnchorCounts) : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b50 anchors (81219,12792900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_71 (anchors : AnchorCounts) : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b50 anchors (234147,12808652) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_72 (anchors : AnchorCounts) : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b50 anchors (375915,12823288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_73 (anchors : AnchorCounts) : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b50 anchors (507639,12836950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_74 (anchors : AnchorCounts) : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b50 anchors (630597,12849594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_75 (anchors : AnchorCounts) : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b50 anchors (744393,12861441) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_76 (anchors : AnchorCounts) : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b50 anchors (851016,12872459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_77 (anchors : AnchorCounts) : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b50 anchors (950178,12882748) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_78 (anchors : AnchorCounts) : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b50 anchors (1042779,12892531) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_79 (anchors : AnchorCounts) : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b50 anchors (1130826,12901647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_80 (anchors : AnchorCounts) : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b50 anchors (1212870,12910144) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_81 (anchors : AnchorCounts) : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b50 anchors (1289343,12918171) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_82 (anchors : AnchorCounts) : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b50 anchors (1361586,12925629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_83 (anchors : AnchorCounts) : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b50 anchors (1428708,12932640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_84 (anchors : AnchorCounts) : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b50 anchors (1491807,12939105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_85 (anchors : AnchorCounts) : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b50 anchors (1549992,12945127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_86 (anchors : AnchorCounts) : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b51 anchors (31332,12950743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_87 (anchors : AnchorCounts) : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b51 anchors (81876,12956017) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_88 (anchors : AnchorCounts) : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b51 anchors (129342,12960997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_89 (anchors : AnchorCounts) : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b51 anchors (174162,12965640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_90 (anchors : AnchorCounts) : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b51 anchors (215949,12969986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_91 (anchors : AnchorCounts) : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b51 anchors (255063,12974005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_92 (anchors : AnchorCounts) : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b51 anchors (291234,12977712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_93 (anchors : AnchorCounts) : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b51 anchors (324597,12981233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_94 (anchors : AnchorCounts) : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b51 anchors (356286,12984525) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_95 (anchors : AnchorCounts) : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b51 anchors (385914,12987561) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_96 (anchors : AnchorCounts) : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b51 anchors (413238,12990385) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_97 (anchors : AnchorCounts) : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b51 anchors (438654,12993045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_98 (anchors : AnchorCounts) : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b51 anchors (462594,12995564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_99 (anchors : AnchorCounts) : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b51 anchors (485265,12997910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_100 (anchors : AnchorCounts) : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b51 anchors (506379,13000114) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_101 (anchors : AnchorCounts) : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b51 anchors (526215,13002228) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_102 (anchors : AnchorCounts) : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b51 anchors (545241,13004187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_103 (anchors : AnchorCounts) : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b51 anchors (562872,13006038) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_104 (anchors : AnchorCounts) : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b51 anchors (579531,13007743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_105 (anchors : AnchorCounts) : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b51 anchors (594876,13009324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_106 (anchors : AnchorCounts) : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b51 anchors (609105,13010826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_107 (anchors : AnchorCounts) : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b51 anchors (622623,13012229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_108 (anchors : AnchorCounts) : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b51 anchors (635250,13013550) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_109 (anchors : AnchorCounts) : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b51 anchors (647139,13014794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_110 (anchors : AnchorCounts) : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b51 anchors (658335,13015973) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_111 (anchors : AnchorCounts) : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b51 anchors (668946,13017052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_112 (anchors : AnchorCounts) : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b51 anchors (678657,13018055) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_113 (anchors : AnchorCounts) : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b51 anchors (687684,13018986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_114 (anchors : AnchorCounts) : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b51 anchors (696063,13019852) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_115 (anchors : AnchorCounts) : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b51 anchors (703857,13020660) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_116 (anchors : AnchorCounts) : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b51 anchors (711129,13021426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_117 (anchors : AnchorCounts) : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b51 anchors (718023,13022157) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_118 (anchors : AnchorCounts) : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b51 anchors (724602,13022798) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_119 (anchors : AnchorCounts) : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b51 anchors (730371,13023405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_120 (anchors : AnchorCounts) : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b51 anchors (735834,13023981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_121 (anchors : AnchorCounts) : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b51 anchors (741018,13024540) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_122 (anchors : AnchorCounts) : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b51 anchors (746049,13025054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_123 (anchors : AnchorCounts) : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b51 anchors (750675,13025530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_124 (anchors : AnchorCounts) : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b51 anchors (754959,13025983) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_125 (anchors : AnchorCounts) : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b51 anchors (759036,13026387) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_126 (anchors : AnchorCounts) : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b51 anchors (762672,13026755) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_127 (anchors : AnchorCounts) : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b51 anchors (765984,13027102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_128 (anchors : AnchorCounts) : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b51 anchors (769107,13027418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_129 (anchors : AnchorCounts) : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b51 anchors (771951,13027717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_130 (anchors : AnchorCounts) : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b51 anchors (774642,13027996) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_131 (anchors : AnchorCounts) : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b51 anchors (777153,13028239) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_132 (anchors : AnchorCounts) : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b51 anchors (779340,13028475) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_133 (anchors : AnchorCounts) : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b51 anchors (781464,13028711) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_134 (anchors : AnchorCounts) : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b51 anchors (783588,13028928) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_135 (anchors : AnchorCounts) : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b51 anchors (785541,13029120) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_136 (anchors : AnchorCounts) : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b51 anchors (787269,13029301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_137 (anchors : AnchorCounts) : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b51 anchors (788898,13029470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_138 (anchors : AnchorCounts) : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b51 anchors (790419,13029635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_139 (anchors : AnchorCounts) : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b51 anchors (791904,13029785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_140 (anchors : AnchorCounts) : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b51 anchors (793254,13029936) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_141 (anchors : AnchorCounts) : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b51 anchors (794613,13030083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_142 (anchors : AnchorCounts) : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b51 anchors (795936,13030227) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_143 (anchors : AnchorCounts) : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b51 anchors (797232,13030361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_144 (anchors : AnchorCounts) : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b51 anchors (798438,13030480) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_145 (anchors : AnchorCounts) : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b51 anchors (799509,13030590) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_146 (anchors : AnchorCounts) : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b51 anchors (800499,13030694) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_147 (anchors : AnchorCounts) : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b51 anchors (801435,13030799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_148 (anchors : AnchorCounts) : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b51 anchors (802380,13030897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_149 (anchors : AnchorCounts) : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b51 anchors (803262,13030995) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_150 (anchors : AnchorCounts) : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b51 anchors (804144,13031086) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_151 (anchors : AnchorCounts) : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b51 anchors (804963,13031172) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_152 (anchors : AnchorCounts) : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b51 anchors (805737,13031263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_153 (anchors : AnchorCounts) : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b51 anchors (806556,13031351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_154 (anchors : AnchorCounts) : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b51 anchors (807348,13031437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_155 (anchors : AnchorCounts) : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b51 anchors (808122,13031518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_156 (anchors : AnchorCounts) : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b51 anchors (808851,13031585) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_157 (anchors : AnchorCounts) : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b51 anchors (809454,13031655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_158 (anchors : AnchorCounts) : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b51 anchors (810084,13031721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_159 (anchors : AnchorCounts) : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b51 anchors (810678,13031783) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_160 (anchors : AnchorCounts) : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b51 anchors (811236,13031844) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_161 (anchors : AnchorCounts) : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b51 anchors (811785,13031900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_162 (anchors : AnchorCounts) : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b51 anchors (812289,13031958) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_163 (anchors : AnchorCounts) : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b51 anchors (812811,13032012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_164 (anchors : AnchorCounts) : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b51 anchors (813297,13032058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_165 (anchors : AnchorCounts) : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b51 anchors (813711,13032100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_166 (anchors : AnchorCounts) : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b51 anchors (814089,13032127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_167 (anchors : AnchorCounts) : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b51 anchors (814332,13032152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_168 (anchors : AnchorCounts) : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b51 anchors (814557,13032182) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_169 (anchors : AnchorCounts) : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b51 anchors (814827,13032204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_170 (anchors : AnchorCounts) : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b51 anchors (815025,13032220) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_171 (anchors : AnchorCounts) : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b51 anchors (815169,13032234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_172 (anchors : AnchorCounts) : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b51 anchors (815295,13032248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_173 (anchors : AnchorCounts) : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b51 anchors (815421,13032260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_174 (anchors : AnchorCounts) : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b51 anchors (815529,13032270) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_175 (anchors : AnchorCounts) : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b51 anchors (815619,13032276) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_176 (anchors : AnchorCounts) : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b51 anchors (815673,13032280) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_177 (anchors : AnchorCounts) : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b51 anchors (815709,13032283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_178 (anchors : AnchorCounts) : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b51 anchors (815736,13032288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_179 (anchors : AnchorCounts) : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b51 anchors (815781,13032291) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_180 (anchors : AnchorCounts) : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b51 anchors (815808,13032294) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_181 (anchors : AnchorCounts) : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b51 anchors (815835,13032298) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_182 (anchors : AnchorCounts) : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b51 anchors (815871,13032301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_183 (anchors : AnchorCounts) : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b51 anchors (815898,13032303) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_184 (anchors : AnchorCounts) : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b51 anchors (815916,13032305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_185 (anchors : AnchorCounts) : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b51 anchors (815934,13032307) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_186 (anchors : AnchorCounts) : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b51 anchors (815952,13032310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_187 (anchors : AnchorCounts) : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b51 anchors (815979,13032314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_188 (anchors : AnchorCounts) : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b51 anchors (816015,13032316) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_189 (anchors : AnchorCounts) : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b51 anchors (816033,13032318) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_190 (anchors : AnchorCounts) : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b51 anchors (816051,13032321) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_191 (anchors : AnchorCounts) : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b51 anchors (816078,13032324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_192 (anchors : AnchorCounts) : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b51 anchors (816105,13032330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_193 (anchors : AnchorCounts) : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b51 anchors (816159,13032333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_194 (anchors : AnchorCounts) : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b51 anchors (816186,13032337) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_195 (anchors : AnchorCounts) : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b51 anchors (816222,13032342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_196 (anchors : AnchorCounts) : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b51 anchors (816267,13032351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_197 (anchors : AnchorCounts) : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b51 anchors (816348,13032361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_198 (anchors : AnchorCounts) : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b51 anchors (816438,13032372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_199 (anchors : AnchorCounts) : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b51 anchors (816537,13032383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_200 (anchors : AnchorCounts) : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b51 anchors (816636,13032390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_201 (anchors : AnchorCounts) : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b51 anchors (816699,13032397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_202 (anchors : AnchorCounts) : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b51 anchors (816762,13032405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_203 (anchors : AnchorCounts) : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b51 anchors (816834,13032415) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_204 (anchors : AnchorCounts) : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b51 anchors (816924,13032426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_205 (anchors : AnchorCounts) : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b51 anchors (817023,13032439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_206 (anchors : AnchorCounts) : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b51 anchors (817140,13032453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_207 (anchors : AnchorCounts) : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b51 anchors (817266,13032464) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_208 (anchors : AnchorCounts) : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b51 anchors (817365,13032482) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_209 (anchors : AnchorCounts) : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b51 anchors (817527,13032504) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_210 (anchors : AnchorCounts) : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b51 anchors (817725,13032521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_211 (anchors : AnchorCounts) : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b51 anchors (817878,13032536) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_212 (anchors : AnchorCounts) : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b51 anchors (818013,13032554) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_213 (anchors : AnchorCounts) : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b51 anchors (818175,13032572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_214 (anchors : AnchorCounts) : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b51 anchors (818337,13032588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_215 (anchors : AnchorCounts) : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b51 anchors (818481,13032609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_216 (anchors : AnchorCounts) : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b51 anchors (818670,13032633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_217 (anchors : AnchorCounts) : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b51 anchors (818886,13032664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_218 (anchors : AnchorCounts) : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b51 anchors (819165,13032690) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_219 (anchors : AnchorCounts) : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b51 anchors (819399,13032714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_220 (anchors : AnchorCounts) : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b51 anchors (819615,13032731) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_221 (anchors : AnchorCounts) : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b51 anchors (819768,13032746) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_222 (anchors : AnchorCounts) : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b51 anchors (819903,13032758) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_223 (anchors : AnchorCounts) : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b51 anchors (820011,13032774) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_224 (anchors : AnchorCounts) : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b51 anchors (820155,13032784) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_225 (anchors : AnchorCounts) : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b51 anchors (820245,13032799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_226 (anchors : AnchorCounts) : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b51 anchors (820380,13032818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_227 (anchors : AnchorCounts) : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b51 anchors (820551,13032833) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_228 (anchors : AnchorCounts) : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b51 anchors (820686,13032847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_229 (anchors : AnchorCounts) : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b51 anchors (820812,13032867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_230 (anchors : AnchorCounts) : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b51 anchors (820992,13032884) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_231 (anchors : AnchorCounts) : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b51 anchors (821145,13032897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_232 (anchors : AnchorCounts) : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b51 anchors (821262,13032908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_233 (anchors : AnchorCounts) : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b51 anchors (821361,13032915) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_234 (anchors : AnchorCounts) : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b51 anchors (821424,13032917) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_1 (anchors : AnchorCounts) : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b3 anchors (29187,297063) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_2 (anchors : AnchorCounts) : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b5 anchors (255496,658710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_3 (anchors : AnchorCounts) : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b7 anchors (21140,1077750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_4 (anchors : AnchorCounts) : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b8 anchors (1904876,1550468) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_5 (anchors : AnchorCounts) : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b12 anchors (66736,2073026) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_6 (anchors : AnchorCounts) : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b14 anchors (874278,2641125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_7 (anchors : AnchorCounts) : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b18 anchors (1552645,3250630) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_8 (anchors : AnchorCounts) : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b21 anchors (1575796,3897142) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_9 (anchors : AnchorCounts) : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b24 anchors (1426228,4576011) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_10 (anchors : AnchorCounts) : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b28 anchors (1059766,5282543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_11 (anchors : AnchorCounts) : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b31 anchors (926300,6012268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_12 (anchors : AnchorCounts) : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (a7 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_13 (anchors : AnchorCounts) : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (a10 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_14 (anchors : AnchorCounts) : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b34 anchors (217021,8294860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_15 (anchors : AnchorCounts) : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b35 anchors (1157347,9072581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_16 (anchors : AnchorCounts) : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b37 anchors (196541,9852785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_17 (anchors : AnchorCounts) : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b39 anchors (333377,10631614) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_18 (anchors : AnchorCounts) : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b43 anchors (392248,11405867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_19 (anchors : AnchorCounts) : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b47 anchors (407648,12172628) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_20 (anchors : AnchorCounts) : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b50 anchors (1400445,12929712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_21 (anchors : AnchorCounts) : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (a25 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_22 (anchors : AnchorCounts) : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (a26 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_23 (anchors : AnchorCounts) : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (a27 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_24 (anchors : AnchorCounts) : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (a28 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_25 (anchors : AnchorCounts) : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (a29 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_26 (anchors : AnchorCounts) : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (a30 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_27 (anchors : AnchorCounts) : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (a31 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_28 (anchors : AnchorCounts) : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (a32 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_29 (anchors : AnchorCounts) : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (a33 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_30 (anchors : AnchorCounts) : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (a34 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_31 (anchors : AnchorCounts) : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (a35 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_32 (anchors : AnchorCounts) : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (a36 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_33 (anchors : AnchorCounts) : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (a37 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_34 (anchors : AnchorCounts) : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (a38 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_35 (anchors : AnchorCounts) : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (a39 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_36 (anchors : AnchorCounts) : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (a40 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_37 (anchors : AnchorCounts) : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (a41 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_38 (anchors : AnchorCounts) : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (a42 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_39 (anchors : AnchorCounts) : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (a43 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_40 (anchors : AnchorCounts) : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (a44 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_41 (anchors : AnchorCounts) : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (a45 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_42 (anchors : AnchorCounts) : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (a46 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_43 (anchors : AnchorCounts) : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (a47 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_44 (anchors : AnchorCounts) : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (a48 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_45 (anchors : AnchorCounts) : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (a49 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_46 (anchors : AnchorCounts) : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (a50 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_47 (anchors : AnchorCounts) : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (a51 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_48 (anchors : AnchorCounts) : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (a52 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_49 (anchors : AnchorCounts) : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (a53 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_50 (anchors : AnchorCounts) : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (a54 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_51 (anchors : AnchorCounts) : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (a55 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_52 (anchors : AnchorCounts) : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (a56 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_53 (anchors : AnchorCounts) : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (a57 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_54 (anchors : AnchorCounts) : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (a58 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_55 (anchors : AnchorCounts) : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (a59 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_56 (anchors : AnchorCounts) : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (a60 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_57 (anchors : AnchorCounts) : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (a61 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_58 (anchors : AnchorCounts) : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (a62 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_59 (anchors : AnchorCounts) : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (a63 anchors) (by decide)

set_option maxRecDepth 250000 in
theorem q19_60 (anchors : AnchorCounts) : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b53 anchors (378958,28748793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_61 (anchors : AnchorCounts) : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b53 anchors (1588213,28869152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_62 (anchors : AnchorCounts) : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b54 anchors (634479,28982951) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_63 (anchors : AnchorCounts) : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b55 anchors (142712,29090274) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_64 (anchors : AnchorCounts) : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b55 anchors (1162280,29191500) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_65 (anchors : AnchorCounts) : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b56 anchors (26783,29287090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_66 (anchors : AnchorCounts) : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b56 anchors (934888,29377179) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_67 (anchors : AnchorCounts) : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b56 anchors (1790734,29462189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_68 (anchors : AnchorCounts) : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b57 anchors (501185,29542326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_69 (anchors : AnchorCounts) : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b57 anchors (1262486,29617767) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_70 (anchors : AnchorCounts) : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b57 anchors (1979176,29688920) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_71 (anchors : AnchorCounts) : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b58 anchors (557985,29755993) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_72 (anchors : AnchorCounts) : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b58 anchors (1195179,29819218) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_73 (anchors : AnchorCounts) : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b58 anchors (1795816,29878629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_74 (anchors : AnchorCounts) : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b59 anchors (263077,29934603) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_75 (anchors : AnchorCounts) : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b59 anchors (794830,29987462) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_76 (anchors : AnchorCounts) : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b59 anchors (1296990,30037296) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_77 (anchors : AnchorCounts) : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b59 anchors (1770413,30084238) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_78 (anchors : AnchorCounts) : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b60 anchors (119218,30128383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_79 (anchors : AnchorCounts) : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b60 anchors (538596,30170060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_80 (anchors : AnchorCounts) : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b60 anchors (934527,30209289) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_81 (anchors : AnchorCounts) : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b60 anchors (1307203,30246151) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_82 (anchors : AnchorCounts) : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b61 anchors (84534,30280850) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_83 (anchors : AnchorCounts) : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b61 anchors (414174,30313651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_84 (anchors : AnchorCounts) : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b61 anchors (725784,30344458) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_85 (anchors : AnchorCounts) : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b61 anchors (1018450,30373577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_86 (anchors : AnchorCounts) : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b61 anchors (1295081,30400808) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_87 (anchors : AnchorCounts) : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b61 anchors (1553775,30426533) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_88 (anchors : AnchorCounts) : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b61 anchors (1798163,30450764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_89 (anchors : AnchorCounts) : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b61 anchors (2028357,30473651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_90 (anchors : AnchorCounts) : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b62 anchors (148640,30495204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_91 (anchors : AnchorCounts) : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b62 anchors (353393,30515645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_92 (anchors : AnchorCounts) : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b62 anchors (547583,30534789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_93 (anchors : AnchorCounts) : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b62 anchors (729451,30552692) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_94 (anchors : AnchorCounts) : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b62 anchors (899529,30569641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_95 (anchors : AnchorCounts) : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b62 anchors (1060545,30585472) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_96 (anchors : AnchorCounts) : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b62 anchors (1210939,30600338) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_97 (anchors : AnchorCounts) : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b62 anchors (1352166,30614459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_98 (anchors : AnchorCounts) : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b62 anchors (1486316,30627635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_99 (anchors : AnchorCounts) : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b62 anchors (1611488,30639952) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_100 (anchors : AnchorCounts) : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b62 anchors (1728499,30651541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_101 (anchors : AnchorCounts) : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b62 anchors (1838595,30662563) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_102 (anchors : AnchorCounts) : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b62 anchors (1943304,30672916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_103 (anchors : AnchorCounts) : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b62 anchors (2041657,30682621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_104 (anchors : AnchorCounts) : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b63 anchors (36711,30691698) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_105 (anchors : AnchorCounts) : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b63 anchors (122942,30700292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_106 (anchors : AnchorCounts) : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b63 anchors (204585,30708417) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_107 (anchors : AnchorCounts) : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b63 anchors (281773,30716000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_108 (anchors : AnchorCounts) : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b63 anchors (353811,30723159) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_109 (anchors : AnchorCounts) : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b63 anchors (421822,30729790) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_110 (anchors : AnchorCounts) : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b63 anchors (484816,30736042) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_111 (anchors : AnchorCounts) : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b63 anchors (544210,30741905) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_112 (anchors : AnchorCounts) : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b63 anchors (599909,30747435) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_113 (anchors : AnchorCounts) : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b63 anchors (652444,30752648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_114 (anchors : AnchorCounts) : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b63 anchors (701967,30757459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_115 (anchors : AnchorCounts) : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b63 anchors (747672,30761943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_116 (anchors : AnchorCounts) : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b63 anchors (790270,30766158) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_117 (anchors : AnchorCounts) : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b63 anchors (830312,30770146) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_118 (anchors : AnchorCounts) : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b63 anchors (868198,30773949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_119 (anchors : AnchorCounts) : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b63 anchors (904327,30777576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_120 (anchors : AnchorCounts) : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b63 anchors (938783,30780985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_121 (anchors : AnchorCounts) : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b63 anchors (971169,30784213) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_122 (anchors : AnchorCounts) : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b63 anchors (1001835,30787306) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_123 (anchors : AnchorCounts) : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b63 anchors (1031218,30790232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_124 (anchors : AnchorCounts) : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b63 anchors (1059015,30792989) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_125 (anchors : AnchorCounts) : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b63 anchors (1085207,30795543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_126 (anchors : AnchorCounts) : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b63 anchors (1109470,30797979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_127 (anchors : AnchorCounts) : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b63 anchors (1132612,30800282) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_128 (anchors : AnchorCounts) : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b63 anchors (1154490,30802430) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_129 (anchors : AnchorCounts) : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b63 anchors (1174896,30804443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_130 (anchors : AnchorCounts) : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b63 anchors (1194020,30806373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_131 (anchors : AnchorCounts) : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b63 anchors (1212355,30808150) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_132 (anchors : AnchorCounts) : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b63 anchors (1229236,30809827) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_133 (anchors : AnchorCounts) : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b63 anchors (1245168,30811413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_134 (anchors : AnchorCounts) : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b63 anchors (1260235,30812913) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_135 (anchors : AnchorCounts) : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b63 anchors (1274485,30814314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_136 (anchors : AnchorCounts) : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b63 anchors (1287794,30815656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_137 (anchors : AnchorCounts) : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b63 anchors (1300543,30816904) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_138 (anchors : AnchorCounts) : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b63 anchors (1312399,30818117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_139 (anchors : AnchorCounts) : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b63 anchors (1323923,30819267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_140 (anchors : AnchorCounts) : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b63 anchors (1334848,30820373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_141 (anchors : AnchorCounts) : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b63 anchors (1345355,30821418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_142 (anchors : AnchorCounts) : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b63 anchors (1355282,30822405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_143 (anchors : AnchorCounts) : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b63 anchors (1364659,30823330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_144 (anchors : AnchorCounts) : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b63 anchors (1373446,30824219) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_145 (anchors : AnchorCounts) : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b63 anchors (1381892,30825029) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_146 (anchors : AnchorCounts) : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b63 anchors (1389587,30825819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_147 (anchors : AnchorCounts) : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b63 anchors (1397092,30826565) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_148 (anchors : AnchorCounts) : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b63 anchors (1404179,30827305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_149 (anchors : AnchorCounts) : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b63 anchors (1411209,30827977) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_150 (anchors : AnchorCounts) : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b63 anchors (1417593,30828604) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_151 (anchors : AnchorCounts) : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b63 anchors (1423549,30829180) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_152 (anchors : AnchorCounts) : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b63 anchors (1429021,30829727) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_153 (anchors : AnchorCounts) : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b63 anchors (1434218,30830248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_154 (anchors : AnchorCounts) : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b63 anchors (1439167,30830743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_155 (anchors : AnchorCounts) : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b63 anchors (1443870,30831214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_156 (anchors : AnchorCounts) : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b63 anchors (1448344,30831663) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_157 (anchors : AnchorCounts) : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b63 anchors (1452610,30832052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_158 (anchors : AnchorCounts) : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b63 anchors (1456305,30832414) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_159 (anchors : AnchorCounts) : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b63 anchors (1459744,30832777) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_160 (anchors : AnchorCounts) : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b63 anchors (1463193,30833101) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_161 (anchors : AnchorCounts) : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b63 anchors (1466271,30833411) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_162 (anchors : AnchorCounts) : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b63 anchors (1469216,30833703) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_163 (anchors : AnchorCounts) : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b63 anchors (1471990,30833979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_164 (anchors : AnchorCounts) : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b63 anchors (1474612,30834225) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_165 (anchors : AnchorCounts) : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b63 anchors (1476949,30834460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_166 (anchors : AnchorCounts) : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b63 anchors (1479181,30834682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_167 (anchors : AnchorCounts) : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b63 anchors (1481290,30834903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_168 (anchors : AnchorCounts) : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b63 anchors (1483390,30835115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_169 (anchors : AnchorCounts) : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b63 anchors (1485404,30835311) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_170 (anchors : AnchorCounts) : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b63 anchors (1487266,30835503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_171 (anchors : AnchorCounts) : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b63 anchors (1489090,30835675) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_172 (anchors : AnchorCounts) : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b63 anchors (1490724,30835832) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_173 (anchors : AnchorCounts) : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b63 anchors (1492215,30835981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_174 (anchors : AnchorCounts) : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b63 anchors (1493631,30836122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_175 (anchors : AnchorCounts) : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b63 anchors (1494970,30836263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_176 (anchors : AnchorCounts) : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b63 anchors (1496310,30836393) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_177 (anchors : AnchorCounts) : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b63 anchors (1497545,30836511) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_178 (anchors : AnchorCounts) : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b63 anchors (1498666,30836613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_179 (anchors : AnchorCounts) : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b63 anchors (1499635,30836705) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_180 (anchors : AnchorCounts) : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b63 anchors (1500509,30836797) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_181 (anchors : AnchorCounts) : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b63 anchors (1501383,30836891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_182 (anchors : AnchorCounts) : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b63 anchors (1502276,30836982) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_183 (anchors : AnchorCounts) : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b63 anchors (1503140,30837074) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_184 (anchors : AnchorCounts) : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b63 anchors (1504014,30837164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_185 (anchors : AnchorCounts) : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b63 anchors (1504869,30837253) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_186 (anchors : AnchorCounts) : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b63 anchors (1505715,30837339) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_187 (anchors : AnchorCounts) : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b63 anchors (1506532,30837416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_188 (anchors : AnchorCounts) : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b63 anchors (1507263,30837490) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_189 (anchors : AnchorCounts) : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b63 anchors (1507966,30837569) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_190 (anchors : AnchorCounts) : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b63 anchors (1508717,30837645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_191 (anchors : AnchorCounts) : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b63 anchors (1509439,30837718) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_192 (anchors : AnchorCounts) : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b63 anchors (1510132,30837789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_193 (anchors : AnchorCounts) : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b63 anchors (1510807,30837847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_194 (anchors : AnchorCounts) : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b63 anchors (1511358,30837908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_195 (anchors : AnchorCounts) : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b63 anchors (1511937,30837959) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_196 (anchors : AnchorCounts) : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b63 anchors (1512422,30838002) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_197 (anchors : AnchorCounts) : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b63 anchors (1512830,30838046) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_198 (anchors : AnchorCounts) : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b63 anchors (1513248,30838092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_199 (anchors : AnchorCounts) : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b63 anchors (1513685,30838130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_200 (anchors : AnchorCounts) : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b63 anchors (1514046,30838168) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_201 (anchors : AnchorCounts) : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b63 anchors (1514407,30838202) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_202 (anchors : AnchorCounts) : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b63 anchors (1514730,30838231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_203 (anchors : AnchorCounts) : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b63 anchors (1515006,30838254) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_204 (anchors : AnchorCounts) : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b63 anchors (1515224,30838277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_205 (anchors : AnchorCounts) : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b63 anchors (1515443,30838300) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_206 (anchors : AnchorCounts) : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b63 anchors (1515661,30838319) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_207 (anchors : AnchorCounts) : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b63 anchors (1515842,30838342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_208 (anchors : AnchorCounts) : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b63 anchors (1516060,30838361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_209 (anchors : AnchorCounts) : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b63 anchors (1516241,30838375) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_210 (anchors : AnchorCounts) : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b63 anchors (1516374,30838390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_211 (anchors : AnchorCounts) : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b63 anchors (1516516,30838408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_212 (anchors : AnchorCounts) : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b63 anchors (1516687,30838422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_213 (anchors : AnchorCounts) : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b63 anchors (1516820,30838439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_214 (anchors : AnchorCounts) : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b63 anchors (1516982,30838453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_215 (anchors : AnchorCounts) : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b63 anchors (1517115,30838470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_216 (anchors : AnchorCounts) : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b63 anchors (1517276,30838485) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_217 (anchors : AnchorCounts) : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b63 anchors (1517419,30838503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_218 (anchors : AnchorCounts) : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b63 anchors (1517590,30838522) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_219 (anchors : AnchorCounts) : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b63 anchors (1517770,30838535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_220 (anchors : AnchorCounts) : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b63 anchors (1517894,30838544) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_221 (anchors : AnchorCounts) : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b63 anchors (1517979,30838552) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_222 (anchors : AnchorCounts) : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b63 anchors (1518055,30838559) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_223 (anchors : AnchorCounts) : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b63 anchors (1518122,30838567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_224 (anchors : AnchorCounts) : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b63 anchors (1518198,30838580) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_225 (anchors : AnchorCounts) : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b63 anchors (1518321,30838589) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_226 (anchors : AnchorCounts) : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b63 anchors (1518407,30838598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_227 (anchors : AnchorCounts) : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b63 anchors (1518492,30838602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_228 (anchors : AnchorCounts) : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b63 anchors (1518530,30838605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_229 (anchors : AnchorCounts) : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b63 anchors (1518559,30838608) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_230 (anchors : AnchorCounts) : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b63 anchors (1518587,30838610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_231 (anchors : AnchorCounts) : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b63 anchors (1518606,30838611) (by decide)) (by decide)

end W854.Hybrid
end

section
/-! Absolute W854 anchor ranks conditional on their semiprime sums. The 64 rough counts use the period-30030 sieve from PR #125387. -/

namespace W854.MeisselAssembly

open CompactRank10425Wheel W854.MeisselRough

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

def semiprimeRows : List (ℕ × ℕ × ℕ × ℕ) := [
  (33629361,322,5799,1186705),
  (36764144,332,6063,1299026),
  (39826983,341,6310,1407498),
  (51187403,371,7154,1787581),
  (102819660,468,10140,3433582),
  (109391712,478,10459,3674696),
  (115796436,487,10760,3868708),
  (118537034,491,10887,3947681),
  (122010216,495,11045,4074669),
  (128023152,503,11314,4249849),
  (132752131,510,11521,4399130),
  (139423848,518,11807,4641586),
  (144796056,525,12033,4788926),
  (149950950,531,12245,4975531),
  (154883688,537,12445,5154720),
  (159591588,542,12632,5300397),
  (168357858,552,12975,5591950),
  (172424328,556,13131,5739267),
  (176289900,560,13277,5852306),
  (179957220,564,13414,5957414),
  (183436296,568,13543,6083393),
  (186720288,571,13664,6145706),
  (189831444,574,13777,6257556),
  (195537822,580,13983,6433865),
  (198152034,582,14076,6527947),
  (249968470,629,15810,8123044),
  (264129227,641,16252,8555069),
  (278020431,652,16673,8973232),
  (291614703,663,17076,9340340),
  (304876969,673,17460,9765788),
  (317792219,682,17826,10177278),
  (330342688,691,18175,10535412),
  (342505158,699,18506,10957672),
  (354277140,707,18822,11325655),
  (365648279,715,19121,11678689),
  (376611773,722,19406,12016030),
  (387169636,728,19676,12338155),
  (397326352,735,19933,12645566),
  (407074454,741,20176,12937161),
  (416426311,746,20406,13214315),
  (425382132,752,20624,13476571),
  (433951892,757,20831,13724799),
  (442136883,761,21027,13958251),
  (449957074,766,21212,14226355),
  (457419172,770,21387,14433954),
  (464532012,774,21553,14628674),
  (471306557,778,21709,14860205),
  (477756544,781,21857,15081155),
  (483887331,785,21997,15291153),
  (489716949,788,22129,15440369),
  (495253264,791,22254,15629760),
  (500510450,793,22372,15809687),
  (505498615,796,22483,15980920),
  (510218937,799,22588,16090733),
  (514690397,801,22686,16243918),
  (518919911,803,22779,16388436),
  (522929443,805,22867,16525681),
  (526723610,807,22950,16655671),
  (530314458,809,23028,16725408),
  (533714679,811,23102,16788484),
  (536927180,812,23171,16897754),
  (539968529,814,23237,17001485),
  (542842602,815,23298,17099740),
  (545554662,817,23357,17192402)]

abbrev SemiprimeAnchors := ∀ x y z s, (x,y,z,s) ∈ semiprimeRows →
  semiprimePart table test x y 0 (z+1) = s

theorem count_33629361 (pairs : SemiprimeAnchors) : Nat.primeCounting 33629361 = 2067989 :=
  rank_of_computed (x := 33629361) (y := 322) (z := 5799) (rough := 3254629) (pairs := 1186705)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_33629361
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_36764144 (pairs : SemiprimeAnchors) : Nat.primeCounting 36764144 = 2248156 :=
  rank_of_computed (x := 36764144) (y := 332) (z := 6063) (rough := 3547116) (pairs := 1299026)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_36764144
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_39826983 (pairs : SemiprimeAnchors) : Nat.primeCounting 39826983 = 2423822 :=
  rank_of_computed (x := 39826983) (y := 341) (z := 6310) (rough := 3831253) (pairs := 1407498)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_39826983
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_51187403 (pairs : SemiprimeAnchors) : Nat.primeCounting 51187403 = 3068008 :=
  rank_of_computed (x := 51187403) (y := 371) (z := 7154) (rough := 4855517) (pairs := 1787581)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_51187403
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_102819660 (pairs : SemiprimeAnchors) : Nat.primeCounting 102819660 = 5914512 :=
  rank_of_computed (x := 102819660) (y := 468) (z := 10140) (rough := 9348004) (pairs := 3433582)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_102819660
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_109391712 (pairs : SemiprimeAnchors) : Nat.primeCounting 109391712 = 6270330 :=
  rank_of_computed (x := 109391712) (y := 478) (z := 10459) (rough := 9944936) (pairs := 3674696)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_109391712
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_115796436 (pairs : SemiprimeAnchors) : Nat.primeCounting 115796436 = 6615540 :=
  rank_of_computed (x := 115796436) (y := 487) (z := 10760) (rough := 10484156) (pairs := 3868708)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_115796436
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_118537034 (pairs : SemiprimeAnchors) : Nat.primeCounting 118537034 = 6763130 :=
  rank_of_computed (x := 118537034) (y := 491) (z := 10887) (rough := 10710718) (pairs := 3947681)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_118537034
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_122010216 (pairs : SemiprimeAnchors) : Nat.primeCounting 122010216 = 6949592 :=
  rank_of_computed (x := 122010216) (y := 495) (z := 11045) (rough := 11024168) (pairs := 4074669)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_122010216
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_128023152 (pairs : SemiprimeAnchors) : Nat.primeCounting 128023152 = 7272283 :=
  rank_of_computed (x := 128023152) (y := 503) (z := 11314) (rough := 11522037) (pairs := 4249849)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_128023152
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_132752131 (pairs : SemiprimeAnchors) : Nat.primeCounting 132752131 = 7525340 :=
  rank_of_computed (x := 132752131) (y := 510) (z := 11521) (rough := 11924374) (pairs := 4399130)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_132752131
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_139423848 (pairs : SemiprimeAnchors) : Nat.primeCounting 139423848 = 7881420 :=
  rank_of_computed (x := 139423848) (y := 518) (z := 11807) (rough := 12522910) (pairs := 4641586)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_139423848
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_144796056 (pairs : SemiprimeAnchors) : Nat.primeCounting 144796056 = 8167803 :=
  rank_of_computed (x := 144796056) (y := 525) (z := 12033) (rough := 12956631) (pairs := 4788926)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_144796056
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_149950950 (pairs : SemiprimeAnchors) : Nat.primeCounting 149950950 = 8441844 :=
  rank_of_computed (x := 149950950) (y := 531) (z := 12245) (rough := 13417277) (pairs := 4975531)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_149950950
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_154883688 (pairs : SemiprimeAnchors) : Nat.primeCounting 154883688 = 8703394 :=
  rank_of_computed (x := 154883688) (y := 537) (z := 12445) (rough := 13858016) (pairs := 5154720)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_154883688
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_159591588 (pairs : SemiprimeAnchors) : Nat.primeCounting 159591588 = 8952789 :=
  rank_of_computed (x := 159591588) (y := 542) (z := 12632) (rough := 14253087) (pairs := 5300397)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_159591588
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_168357858 (pairs : SemiprimeAnchors) : Nat.primeCounting 168357858 = 9416324 :=
  rank_of_computed (x := 168357858) (y := 552) (z := 12975) (rough := 15008174) (pairs := 5591950)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_168357858
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_172424328 (pairs : SemiprimeAnchors) : Nat.primeCounting 172424328 = 9631078 :=
  rank_of_computed (x := 172424328) (y := 556) (z := 13131) (rough := 15370245) (pairs := 5739267)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_172424328
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_176289900 (pairs : SemiprimeAnchors) : Nat.primeCounting 176289900 = 9834818 :=
  rank_of_computed (x := 176289900) (y := 560) (z := 13277) (rough := 15687023) (pairs := 5852306)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_176289900
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_179957220 (pairs : SemiprimeAnchors) : Nat.primeCounting 179957220 = 10028100 :=
  rank_of_computed (x := 179957220) (y := 564) (z := 13414) (rough := 15985412) (pairs := 5957414)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_179957220
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_183436296 (pairs : SemiprimeAnchors) : Nat.primeCounting 183436296 = 10210544 :=
  rank_of_computed (x := 183436296) (y := 568) (z := 13543) (rough := 16293835) (pairs := 6083393)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_183436296
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_186720288 (pairs : SemiprimeAnchors) : Nat.primeCounting 186720288 = 10383386 :=
  rank_of_computed (x := 186720288) (y := 571) (z := 13664) (rough := 16528988) (pairs := 6145706)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_186720288
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_189831444 (pairs : SemiprimeAnchors) : Nat.primeCounting 189831444 = 10546566 :=
  rank_of_computed (x := 189831444) (y := 574) (z := 13777) (rough := 16804018) (pairs := 6257556)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_189831444
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_195537822 (pairs : SemiprimeAnchors) : Nat.primeCounting 195537822 = 10845641 :=
  rank_of_computed (x := 195537822) (y := 580) (z := 13983) (rough := 17279401) (pairs := 6433865)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_195537822
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_198152034 (pairs : SemiprimeAnchors) : Nat.primeCounting 198152034 = 10982164 :=
  rank_of_computed (x := 198152034) (y := 582) (z := 14076) (rough := 17510006) (pairs := 6527947)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_198152034
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_249968470 (pairs : SemiprimeAnchors) : Nat.primeCounting 249968470 = 13677714 :=
  rank_of_computed (x := 249968470) (y := 629) (z := 15810) (rough := 21800645) (pairs := 8123044)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_249968470
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_264129227 (pairs : SemiprimeAnchors) : Nat.primeCounting 264129227 = 14408830 :=
  rank_of_computed (x := 264129227) (y := 641) (z := 16252) (rough := 22963784) (pairs := 8555069)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_264129227
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_278020431 (pairs : SemiprimeAnchors) : Nat.primeCounting 278020431 = 15124318 :=
  rank_of_computed (x := 278020431) (y := 652) (z := 16673) (rough := 24097433) (pairs := 8973232)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_278020431
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_291614703 (pairs : SemiprimeAnchors) : Nat.primeCounting 291614703 = 15822332 :=
  rank_of_computed (x := 291614703) (y := 663) (z := 17076) (rough := 25162552) (pairs := 9340340)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_291614703
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_304876969 (pairs : SemiprimeAnchors) : Nat.primeCounting 304876969 = 16502082 :=
  rank_of_computed (x := 304876969) (y := 673) (z := 17460) (rough := 26267749) (pairs := 9765788)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_304876969
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_317792219 (pairs : SemiprimeAnchors) : Nat.primeCounting 317792219 = 17162633 :=
  rank_of_computed (x := 317792219) (y := 682) (z := 17826) (rough := 27339789) (pairs := 10177278)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_317792219
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_330342688 (pairs : SemiprimeAnchors) : Nat.primeCounting 330342688 = 17802763 :=
  rank_of_computed (x := 330342688) (y := 691) (z := 18175) (rough := 28338051) (pairs := 10535412)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_330342688
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_342505158 (pairs : SemiprimeAnchors) : Nat.primeCounting 342505158 = 18422341 :=
  rank_of_computed (x := 342505158) (y := 699) (z := 18506) (rough := 29379889) (pairs := 10957672)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_342505158
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_354277140 (pairs : SemiprimeAnchors) : Nat.primeCounting 354277140 = 19020822 :=
  rank_of_computed (x := 354277140) (y := 707) (z := 18822) (rough := 30346352) (pairs := 11325655)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_354277140
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_365648279 (pairs : SemiprimeAnchors) : Nat.primeCounting 365648279 = 19597848 :=
  rank_of_computed (x := 365648279) (y := 715) (z := 19121) (rough := 31276411) (pairs := 11678689)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_365648279
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_376611773 (pairs : SemiprimeAnchors) : Nat.primeCounting 376611773 = 20153525 :=
  rank_of_computed (x := 376611773) (y := 722) (z := 19406) (rough := 32169428) (pairs := 12016030)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_376611773
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_387169636 (pairs : SemiprimeAnchors) : Nat.primeCounting 387169636 = 20688089 :=
  rank_of_computed (x := 387169636) (y := 728) (z := 19676) (rough := 33026116) (pairs := 12338155)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_387169636
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_397326352 (pairs : SemiprimeAnchors) : Nat.primeCounting 397326352 = 21201147 :=
  rank_of_computed (x := 397326352) (y := 735) (z := 19933) (rough := 33846584) (pairs := 12645566)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_397326352
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_407074454 (pairs : SemiprimeAnchors) : Nat.primeCounting 407074454 = 21693350 :=
  rank_of_computed (x := 407074454) (y := 741) (z := 20176) (rough := 34630381) (pairs := 12937161)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_407074454
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_416426311 (pairs : SemiprimeAnchors) : Nat.primeCounting 416426311 = 22164709 :=
  rank_of_computed (x := 416426311) (y := 746) (z := 20406) (rough := 35378893) (pairs := 13214315)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_416426311
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_425382132 (pairs : SemiprimeAnchors) : Nat.primeCounting 425382132 = 22615749 :=
  rank_of_computed (x := 425382132) (y := 752) (z := 20624) (rough := 36092188) (pairs := 13476571)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_425382132
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_433951892 (pairs : SemiprimeAnchors) : Nat.primeCounting 433951892 = 23046538 :=
  rank_of_computed (x := 433951892) (y := 757) (z := 20831) (rough := 36771204) (pairs := 13724799)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_433951892
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_442136883 (pairs : SemiprimeAnchors) : Nat.primeCounting 442136883 = 23458127 :=
  rank_of_computed (x := 442136883) (y := 761) (z := 21027) (rough := 37416244) (pairs := 13958251)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_442136883
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_449957074 (pairs : SemiprimeAnchors) : Nat.primeCounting 449957074 = 23850869 :=
  rank_of_computed (x := 449957074) (y := 766) (z := 21212) (rough := 38077090) (pairs := 14226355)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_449957074
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_457419172 (pairs : SemiprimeAnchors) : Nat.primeCounting 457419172 = 24225229 :=
  rank_of_computed (x := 457419172) (y := 770) (z := 21387) (rough := 38659048) (pairs := 14433954)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_457419172
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_464532012 (pairs : SemiprimeAnchors) : Nat.primeCounting 464532012 = 24581784 :=
  rank_of_computed (x := 464532012) (y := 774) (z := 21553) (rough := 39210322) (pairs := 14628674)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_464532012
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_471306557 (pairs : SemiprimeAnchors) : Nat.primeCounting 471306557 = 24921257 :=
  rank_of_computed (x := 471306557) (y := 778) (z := 21709) (rough := 39781326) (pairs := 14860205)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_471306557
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_477756544 (pairs : SemiprimeAnchors) : Nat.primeCounting 477756544 = 25243930 :=
  rank_of_computed (x := 477756544) (y := 781) (z := 21857) (rough := 40324949) (pairs := 15081155)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_477756544
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_483887331 (pairs : SemiprimeAnchors) : Nat.primeCounting 483887331 = 25550752 :=
  rank_of_computed (x := 483887331) (y := 785) (z := 21997) (rough := 40841769) (pairs := 15291153)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_483887331
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_489716949 (pairs : SemiprimeAnchors) : Nat.primeCounting 489716949 = 25842137 :=
  rank_of_computed (x := 489716949) (y := 788) (z := 22129) (rough := 41282369) (pairs := 15440369)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_489716949
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_495253264 (pairs : SemiprimeAnchors) : Nat.primeCounting 495253264 = 26118831 :=
  rank_of_computed (x := 495253264) (y := 791) (z := 22254) (rough := 41748454) (pairs := 15629760)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_495253264
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_500510450 (pairs : SemiprimeAnchors) : Nat.primeCounting 500510450 = 26381366 :=
  rank_of_computed (x := 500510450) (y := 793) (z := 22372) (rough := 42190916) (pairs := 15809687)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_500510450
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_505498615 (pairs : SemiprimeAnchors) : Nat.primeCounting 505498615 = 26629804 :=
  rank_of_computed (x := 505498615) (y := 796) (z := 22483) (rough := 42610587) (pairs := 15980920)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_505498615
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_510218937 (pairs : SemiprimeAnchors) : Nat.primeCounting 510218937 = 26865144 :=
  rank_of_computed (x := 510218937) (y := 799) (z := 22588) (rough := 42955739) (pairs := 16090733)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_510218937
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_514690397 (pairs : SemiprimeAnchors) : Nat.primeCounting 514690397 = 27087750 :=
  rank_of_computed (x := 514690397) (y := 801) (z := 22686) (rough := 43331530) (pairs := 16243918)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_514690397
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_518919911 (pairs : SemiprimeAnchors) : Nat.primeCounting 518919911 = 27298778 :=
  rank_of_computed (x := 518919911) (y := 803) (z := 22779) (rough := 43687076) (pairs := 16388436)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_518919911
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_522929443 (pairs : SemiprimeAnchors) : Nat.primeCounting 522929443 = 27498471 :=
  rank_of_computed (x := 522929443) (y := 805) (z := 22867) (rough := 44024014) (pairs := 16525681)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_522929443
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_526723610 (pairs : SemiprimeAnchors) : Nat.primeCounting 526723610 = 27687463 :=
  rank_of_computed (x := 526723610) (y := 807) (z := 22950) (rough := 44342996) (pairs := 16655671)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_526723610
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_530314458 (pairs : SemiprimeAnchors) : Nat.primeCounting 530314458 = 27866422 :=
  rank_of_computed (x := 530314458) (y := 809) (z := 23028) (rough := 44591691) (pairs := 16725408)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_530314458
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_533714679 (pairs : SemiprimeAnchors) : Nat.primeCounting 533714679 = 28035501 :=
  rank_of_computed (x := 533714679) (y := 811) (z := 23102) (rough := 44823845) (pairs := 16788484)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_533714679
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_536927180 (pairs : SemiprimeAnchors) : Nat.primeCounting 536927180 = 28195572 :=
  rank_of_computed (x := 536927180) (y := 812) (z := 23171) (rough := 45093186) (pairs := 16897754)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_536927180
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_539968529 (pairs : SemiprimeAnchors) : Nat.primeCounting 539968529 = 28346839 :=
  rank_of_computed (x := 539968529) (y := 814) (z := 23237) (rough := 45348184) (pairs := 17001485)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_539968529
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_542842602 (pairs : SemiprimeAnchors) : Nat.primeCounting 542842602 = 28489579 :=
  rank_of_computed (x := 542842602) (y := 815) (z := 23298) (rough := 45589179) (pairs := 17099740)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_542842602
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

theorem count_545554662 (pairs : SemiprimeAnchors) : Nat.primeCounting 545554662 = 28624202 :=
  rank_of_computed (x := 545554662) (y := 817) (z := 23357) (rough := 45816464) (pairs := 17192402)
    table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rough_545554662
    (pairs _ _ _ _ (by decide)) (by decide +kernel)

private abbrev Holds (rows : List (ℕ × ℕ)) : Prop :=
  ∀ row ∈ rows, Nat.primeCounting row.1 = row.2

private theorem pushRank (x r : ℕ) {rows : List (ℕ × ℕ)}
    (head : Nat.primeCounting x = r) (tail : Holds rows) : Holds ((x,r)::rows) := by
  intro p hp
  rcases List.mem_cons.mp hp with hp | hp
  · subst p
    exact head
  · exact tail p hp

set_option maxRecDepth 20000 in
theorem all64 (pairs : SemiprimeAnchors) : W854.Hybrid.AnchorCounts := by
  have empty : Holds [] := by simp [Holds]
  change Holds W854.Hybrid.anchorRows
  unfold W854.Hybrid.anchorRows
  exact pushRank 33629361 2067989 (count_33629361 pairs) (pushRank 36764144 2248156 (count_36764144 pairs) (pushRank 39826983 2423822 (count_39826983 pairs) (pushRank 51187403 3068008 (count_51187403 pairs) (pushRank 102819660 5914512 (count_102819660 pairs) (pushRank 109391712 6270330 (count_109391712 pairs) (pushRank 115796436 6615540 (count_115796436 pairs) (pushRank 118537034 6763130 (count_118537034 pairs) (pushRank 122010216 6949592 (count_122010216 pairs) (pushRank 128023152 7272283 (count_128023152 pairs) (pushRank 132752131 7525340 (count_132752131 pairs) (pushRank 139423848 7881420 (count_139423848 pairs) (pushRank 144796056 8167803 (count_144796056 pairs) (pushRank 149950950 8441844 (count_149950950 pairs) (pushRank 154883688 8703394 (count_154883688 pairs) (pushRank 159591588 8952789 (count_159591588 pairs) (pushRank 168357858 9416324 (count_168357858 pairs) (pushRank 172424328 9631078 (count_172424328 pairs) (pushRank 176289900 9834818 (count_176289900 pairs) (pushRank 179957220 10028100 (count_179957220 pairs) (pushRank 183436296 10210544 (count_183436296 pairs) (pushRank 186720288 10383386 (count_186720288 pairs) (pushRank 189831444 10546566 (count_189831444 pairs) (pushRank 195537822 10845641 (count_195537822 pairs) (pushRank 198152034 10982164 (count_198152034 pairs) (pushRank 249968470 13677714 (count_249968470 pairs) (pushRank 264129227 14408830 (count_264129227 pairs) (pushRank 278020431 15124318 (count_278020431 pairs) (pushRank 291614703 15822332 (count_291614703 pairs) (pushRank 304876969 16502082 (count_304876969 pairs) (pushRank 317792219 17162633 (count_317792219 pairs) (pushRank 330342688 17802763 (count_330342688 pairs) (pushRank 342505158 18422341 (count_342505158 pairs) (pushRank 354277140 19020822 (count_354277140 pairs) (pushRank 365648279 19597848 (count_365648279 pairs) (pushRank 376611773 20153525 (count_376611773 pairs) (pushRank 387169636 20688089 (count_387169636 pairs) (pushRank 397326352 21201147 (count_397326352 pairs) (pushRank 407074454 21693350 (count_407074454 pairs) (pushRank 416426311 22164709 (count_416426311 pairs) (pushRank 425382132 22615749 (count_425382132 pairs) (pushRank 433951892 23046538 (count_433951892 pairs) (pushRank 442136883 23458127 (count_442136883 pairs) (pushRank 449957074 23850869 (count_449957074 pairs) (pushRank 457419172 24225229 (count_457419172 pairs) (pushRank 464532012 24581784 (count_464532012 pairs) (pushRank 471306557 24921257 (count_471306557 pairs) (pushRank 477756544 25243930 (count_477756544 pairs) (pushRank 483887331 25550752 (count_483887331 pairs) (pushRank 489716949 25842137 (count_489716949 pairs) (pushRank 495253264 26118831 (count_495253264 pairs) (pushRank 500510450 26381366 (count_500510450 pairs) (pushRank 505498615 26629804 (count_505498615 pairs) (pushRank 510218937 26865144 (count_510218937 pairs) (pushRank 514690397 27087750 (count_514690397 pairs) (pushRank 518919911 27298778 (count_518919911 pairs) (pushRank 522929443 27498471 (count_522929443 pairs) (pushRank 526723610 27687463 (count_526723610 pairs) (pushRank 530314458 27866422 (count_530314458 pairs) (pushRank 533714679 28035501 (count_533714679 pairs) (pushRank 536927180 28195572 (count_536927180 pairs) (pushRank 539968529 28346839 (count_539968529 pairs) (pushRank 542842602 28489579 (count_542842602 pairs) (pushRank 545554662 28624202 (count_545554662 pairs) (empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end W854.MeisselAssembly
end

section
namespace W854.IndexedAssembly
open W854.MeisselAssembly CompactRank10425Wheel

private abbrev R (r : ℕ × ℕ × ℕ × ℕ) : Prop := semiprimePart WheelTableA10425.fast WheelTableA10425.prime r.1 r.2.1 0 (r.2.2.1+1) = r.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def Good (rs : List (ℕ × ℕ × ℕ × ℕ)) : Prop := ∀ r ∈ rs, R r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem prepend (r : ℕ × ℕ × ℕ × ℕ) {t : List (ℕ × ℕ × ℕ × ℕ)} (h : R r) (hs : Good t) : Good (r :: t) := by
  intro q hq
  rcases List.mem_cons.mp hq with eq | mem
  · subst q
    exact h
  · exact hs q mem
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem empty : Good [] := by simp [Good]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem allRows : Good semiprimeRows :=
  (prepend (33629361,322,5799,1186705) W854.IndexedGroup0.v33629361 (prepend (36764144,332,6063,1299026) W854.IndexedGroup0.v36764144 (prepend (39826983,341,6310,1407498) W854.IndexedGroup0.v39826983 (prepend (51187403,371,7154,1787581) W854.IndexedGroup0.v51187403 (prepend (102819660,468,10140,3433582) W854.IndexedGroup0.v102819660 (prepend (109391712,478,10459,3674696) W854.IndexedGroup0.v109391712 (prepend (115796436,487,10760,3868708) W854.IndexedGroup0.v115796436 (prepend (118537034,491,10887,3947681) W854.IndexedGroup0.v118537034 (prepend (122010216,495,11045,4074669) W854.IndexedGroup1.v122010216 (prepend (128023152,503,11314,4249849) W854.IndexedGroup1.v128023152 (prepend (132752131,510,11521,4399130) W854.IndexedGroup1.v132752131 (prepend (139423848,518,11807,4641586) W854.IndexedGroup1.v139423848 (prepend (144796056,525,12033,4788926) W854.IndexedGroup1.v144796056 (prepend (149950950,531,12245,4975531) W854.IndexedGroup1.v149950950 (prepend (154883688,537,12445,5154720) W854.IndexedGroup1.v154883688 (prepend (159591588,542,12632,5300397) W854.IndexedGroup1.v159591588 (prepend (168357858,552,12975,5591950) W854.IndexedGroup2.v168357858 (prepend (172424328,556,13131,5739267) W854.IndexedGroup2.v172424328 (prepend (176289900,560,13277,5852306) W854.IndexedGroup2.v176289900 (prepend (179957220,564,13414,5957414) W854.IndexedGroup2.v179957220 (prepend (183436296,568,13543,6083393) W854.IndexedGroup2.v183436296 (prepend (186720288,571,13664,6145706) W854.IndexedGroup2.v186720288 (prepend (189831444,574,13777,6257556) W854.IndexedGroup2.v189831444 (prepend (195537822,580,13983,6433865) W854.IndexedGroup2.v195537822 (prepend (198152034,582,14076,6527947) W854.IndexedGroup3.v198152034 (prepend (249968470,629,15810,8123044) W854.IndexedGroup3.v249968470 (prepend (264129227,641,16252,8555069) W854.IndexedGroup3.v264129227 (prepend (278020431,652,16673,8973232) W854.IndexedGroup3.v278020431 (prepend (291614703,663,17076,9340340) W854.IndexedGroup3.v291614703 (prepend (304876969,673,17460,9765788) W854.IndexedGroup3.v304876969 (prepend (317792219,682,17826,10177278) W854.IndexedGroup3.v317792219 (prepend (330342688,691,18175,10535412) W854.IndexedGroup3.v330342688 (prepend (342505158,699,18506,10957672) W854.IndexedGroup4.v342505158 (prepend (354277140,707,18822,11325655) W854.IndexedGroup4.v354277140 (prepend (365648279,715,19121,11678689) W854.IndexedGroup4.v365648279 (prepend (376611773,722,19406,12016030) W854.IndexedGroup4.v376611773 (prepend (387169636,728,19676,12338155) W854.IndexedGroup4.v387169636 (prepend (397326352,735,19933,12645566) W854.IndexedGroup4.v397326352 (prepend (407074454,741,20176,12937161) W854.IndexedGroup4.v407074454 (prepend (416426311,746,20406,13214315) W854.IndexedGroup4.v416426311 (prepend (425382132,752,20624,13476571) W854.IndexedGroup5.v425382132 (prepend (433951892,757,20831,13724799) W854.IndexedGroup5.v433951892 (prepend (442136883,761,21027,13958251) W854.IndexedGroup5.v442136883 (prepend (449957074,766,21212,14226355) W854.IndexedGroup5.v449957074 (prepend (457419172,770,21387,14433954) W854.IndexedGroup5.v457419172 (prepend (464532012,774,21553,14628674) W854.IndexedGroup5.v464532012 (prepend (471306557,778,21709,14860205) W854.IndexedGroup5.v471306557 (prepend (477756544,781,21857,15081155) W854.IndexedGroup5.v477756544 (prepend (483887331,785,21997,15291153) W854.IndexedGroup6.v483887331 (prepend (489716949,788,22129,15440369) W854.IndexedGroup6.v489716949 (prepend (495253264,791,22254,15629760) W854.IndexedGroup6.v495253264 (prepend (500510450,793,22372,15809687) W854.IndexedGroup6.v500510450 (prepend (505498615,796,22483,15980920) W854.IndexedGroup6.v505498615 (prepend (510218937,799,22588,16090733) W854.IndexedGroup6.v510218937 (prepend (514690397,801,22686,16243918) W854.IndexedGroup6.v514690397 (prepend (518919911,803,22779,16388436) W854.IndexedGroup6.v518919911 (prepend (522929443,805,22867,16525681) W854.IndexedGroup7.v522929443 (prepend (526723610,807,22950,16655671) W854.IndexedGroup7.v526723610 (prepend (530314458,809,23028,16725408) W854.IndexedGroup7.v530314458 (prepend (533714679,811,23102,16788484) W854.IndexedGroup7.v533714679 (prepend (536927180,812,23171,16897754) W854.IndexedGroup7.v536927180 (prepend (539968529,814,23237,17001485) W854.IndexedGroup7.v539968529 (prepend (542842602,815,23298,17099740) W854.IndexedGroup7.v542842602 (prepend (545554662,817,23357,17192402) W854.IndexedGroup7.v545554662 empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem allPairs : SemiprimeAnchors := by
  intro x y z s h
  exact allRows (x,y,z,s) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactAnchors : W854.Hybrid.AnchorCounts := all64 allPairs
end W854.IndexedAssembly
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
open W854.Forward

def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨
    (W854.Hybrid.q16_1 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_2 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_3 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_4 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_5 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_6 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_7 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_8 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_9 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_10 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_11 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_12 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_13 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_14 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_15 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_16 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_17 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_18 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_19 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_20 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_21 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_22 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_23 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_24 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_25 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_26 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_27 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_28 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_29 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_30 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_31 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_32 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_33 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_34 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_35 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_36 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_37 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_38 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_39 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_40 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_41 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_42 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_43 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_44 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_45 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_46 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_47 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_48 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_49 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_50 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_51 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_52 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_53 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_54 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_55 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_56 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_57 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_58 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_59 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_60 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_61 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_62 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_63 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_64 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_65 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_66 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_67 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_68 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_69 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_70 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_71 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_72 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_73 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_74 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_75 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_76 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_77 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_78 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_79 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_80 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_81 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_82 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_83 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_84 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_85 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_86 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_87 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_88 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_89 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_90 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_91 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_92 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_93 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_94 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_95 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_96 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_97 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_98 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_99 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_100 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_101 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_102 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_103 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_104 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_105 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_106 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_107 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_108 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_109 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_110 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_111 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_112 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_113 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_114 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_115 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_116 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_117 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_118 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_119 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_120 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_121 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_122 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_123 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_124 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_125 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_126 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_127 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_128 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_129 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_130 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_131 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_132 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_133 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_134 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_135 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_136 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_137 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_138 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_139 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_140 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_141 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_142 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_143 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_144 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_145 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_146 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_147 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_148 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_149 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_150 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_151 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_152 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_153 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_154 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_155 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_156 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_157 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_158 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_159 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_160 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_161 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_162 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_163 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_164 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_165 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_166 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_167 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_168 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_169 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_170 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_171 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_172 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_173 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_174 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_175 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_176 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_177 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_178 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_179 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_180 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q16_181 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_182 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q16_183 W854.IndexedAssembly.exactAnchors).ge, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope16 : 1868322 ≤ (step 16)^[850] 1 :=
  certified values16 (fromRanks 16 values16 (by decide +kernel) (allRanks_sound counts16))
    (by decide +kernel) (by decide +kernel)

def values17 : List ℕ := [121734,261914,416751,583283,758756,940897,1127603,1316808,1506769,1696125,1883591,2067990,2248157,2423823,2594010,2758410,2916417,3068009,3212962,3351245,3482788,3607698,3725934,3837733,3943413,4043090,4136942,4225196,4308104,4385825,4458811,4527014,4590688,4650220,4705780,4757810,4806302,4851493,4893649,4932847,4969295,5003258,5034802,5064119,5091318,5116638,5140103,5162023,5182384,5201133,5218492,5234692,5249720,5263650,5276593,5288705,5299854,5310246,5319800,5328671,5336906,5344500,5351545,5358068,5364137,5369761,5375001,5379809,5384194,5388226,5392023,5395520,5398754,5401787,5404560,5407174,5409583,5411798,5413817,5415701,5417440,5419012,5420471,5421833,5423073,5424193,5425277,5426270,5427187,5428033,5428831,5429589,5430296,5430967,5431594,5432159,5432663,5433153,5433596,5434001,5434368,5434713,5435022,5435322,5435598,5435838,5436069,5436288,5436519,5436745,5436956,5437160,5437347,5437513,5437665,5437811,5437932,5438052,5438166,5438276,5438380,5438489,5438598,5438697,5438783,5438864,5438945,5439026,5439098,5439156,5439218,5439277,5439322,5439364,5439413,5439462,5439503,5439537,5439569,5439606,5439643,5439672,5439697,5439720,5439734,5439747,5439758,5439767,5439778,5439785,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439810,5439815,5439819,5439822,5439823,5439825,5439828,5439829,5439830,5439831]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts17 : AllRanks (requirements 17 1 values17) :=
  ⟨
    (W854.Hybrid.q17_1 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_2 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_3 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_4 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_5 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_6 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_7 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_8 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_9 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_10 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_11 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_12 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_13 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_14 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_15 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_16 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_17 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_18 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_19 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_20 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_21 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_22 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_23 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_24 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_25 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_26 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_27 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_28 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_29 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_30 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_31 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_32 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_33 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_34 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_35 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_36 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_37 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_38 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_39 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_40 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_41 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_42 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_43 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_44 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_45 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_46 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_47 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_48 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_49 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_50 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_51 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_52 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_53 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_54 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_55 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_56 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_57 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_58 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_59 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_60 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_61 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_62 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_63 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_64 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_65 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_66 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_67 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_68 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_69 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_70 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_71 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_72 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_73 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_74 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_75 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_76 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_77 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_78 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_79 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_80 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_81 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_82 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_83 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_84 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_85 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_86 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_87 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_88 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_89 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_90 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_91 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_92 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_93 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_94 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_95 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_96 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_97 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_98 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_99 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_100 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_101 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_102 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_103 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_104 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_105 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_106 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_107 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_108 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_109 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_110 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_111 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_112 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_113 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_114 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_115 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_116 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_117 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_118 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_119 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_120 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_121 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_122 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_123 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_124 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_125 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_126 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_127 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_128 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_129 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_130 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_131 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_132 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_133 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_134 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_135 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_136 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_137 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_138 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_139 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_140 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_141 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_142 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_143 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_144 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_145 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_146 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_147 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_148 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_149 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_150 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_151 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_152 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_153 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_154 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_155 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_156 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_157 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_158 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_159 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_160 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_161 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_162 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_163 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_164 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_165 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_166 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_167 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q17_168 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q17_169 W854.IndexedAssembly.exactAnchors).ge, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope17 : 5439831 ≤ (step 17)^[850] 1 :=
  certified values17 (fromRanks 17 values17 (by decide +kernel) (allRanks_sound counts17))
    (by decide +kernel) (by decide +kernel)

def values18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,4018400,4408772,4795174,5175894,5549399,5914513,6270331,6615541,6949593,7272284,7582965,7881421,8167804,8441845,8703395,8952790,9190410,9416325,9631079,9834819,10028101,10210545,10383387,10546567,10700408,10845642,10982165,11110892,11231965,11345968,11453129,11553759,11648356,11737173,11820420,11898676,11971929,12040612,12104940,12165041,12221413,12274277,12323951,12370453,12413860,12454515,12492602,12528094,12561276,12592412,12621407,12648616,12674046,12697873,12720228,12741072,12760518,12778608,12795600,12811352,12825988,12839650,12852294,12864141,12875159,12885448,12895231,12904347,12912844,12920871,12928329,12935340,12941805,12947827,12953443,12958717,12963697,12968340,12972686,12976705,12980412,12983933,12987225,12990261,12993085,12995745,12998264,13000610,13002814,13004928,13006887,13008738,13010443,13012024,13013526,13014929,13016250,13017494,13018673,13019752,13020755,13021686,13022552,13023360,13024126,13024857,13025498,13026105,13026681,13027240,13027754,13028230,13028683,13029087,13029455,13029802,13030118,13030417,13030696,13030939,13031175,13031411,13031628,13031820,13032001,13032170,13032335,13032485,13032636,13032783,13032927,13033061,13033180,13033290,13033394,13033499,13033597,13033695,13033786,13033872,13033963,13034051,13034137,13034218,13034285,13034355,13034421,13034483,13034544,13034600,13034658,13034712,13034758,13034800,13034827,13034852,13034882,13034904,13034920,13034934,13034948,13034960,13034970,13034976,13034980,13034983,13034988,13034991,13034994,13034998,13035001,13035003,13035005,13035007,13035010,13035014,13035016,13035018,13035021,13035024,13035030,13035033,13035037,13035042,13035051,13035061,13035072,13035083,13035090,13035097,13035105,13035115,13035126,13035139,13035153,13035164,13035182,13035204,13035221,13035236,13035254,13035272,13035288,13035309,13035333,13035364,13035390,13035414,13035431,13035446,13035458,13035474,13035484,13035499,13035518,13035533,13035547,13035567,13035584,13035597,13035608,13035615,13035617]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts18 : AllRanks (requirements 18 1 values18) :=
  ⟨
    (W854.Hybrid.q18_1 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_2 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_3 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_4 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_5 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_6 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_7 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_8 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_9 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_10 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_11 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_12 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_13 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_14 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_15 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_16 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_17 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_18 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_19 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_20 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_21 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_22 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_23 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_24 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_25 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_26 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_27 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_28 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_29 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_30 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_31 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_32 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_33 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_34 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_35 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_36 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_37 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_38 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_39 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_40 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_41 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_42 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_43 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_44 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_45 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_46 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_47 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_48 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_49 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_50 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_51 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_52 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_53 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_54 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_55 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_56 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_57 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_58 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_59 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_60 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_61 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_62 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_63 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_64 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_65 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_66 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_67 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_68 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_69 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_70 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_71 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_72 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_73 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_74 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_75 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_76 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_77 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_78 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_79 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_80 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_81 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_82 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_83 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_84 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_85 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_86 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_87 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_88 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_89 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_90 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_91 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_92 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_93 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_94 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_95 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_96 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_97 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_98 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_99 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_100 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_101 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_102 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_103 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_104 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_105 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_106 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_107 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_108 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_109 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_110 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_111 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_112 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_113 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_114 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_115 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_116 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_117 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_118 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_119 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_120 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_121 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_122 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_123 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_124 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_125 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_126 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_127 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_128 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_129 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_130 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_131 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_132 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_133 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_134 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_135 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_136 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_137 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_138 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_139 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_140 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_141 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_142 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_143 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_144 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_145 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_146 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_147 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_148 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_149 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_150 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_151 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_152 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_153 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_154 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_155 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_156 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_157 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_158 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_159 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_160 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_161 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_162 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_163 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_164 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_165 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_166 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_167 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_168 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_169 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_170 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_171 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_172 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_173 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_174 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_175 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_176 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_177 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_178 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_179 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_180 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_181 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_182 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_183 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_184 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_185 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_186 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_187 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_188 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_189 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_190 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_191 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_192 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_193 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_194 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_195 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_196 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_197 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_198 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_199 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_200 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_201 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_202 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_203 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_204 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_205 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_206 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_207 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_208 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_209 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_210 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_211 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_212 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_213 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_214 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_215 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_216 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_217 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_218 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_219 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_220 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_221 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_222 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_223 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_224 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_225 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_226 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_227 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_228 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q18_229 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_230 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_231 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_232 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_233 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q18_234 W854.IndexedAssembly.exactAnchors).ge, trivial⟩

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
    (W854.Hybrid.q19_1 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_2 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_3 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_4 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_5 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_6 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_7 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_8 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_9 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_10 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_11 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_12 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_13 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_14 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_15 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_16 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_17 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_18 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_19 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_20 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_21 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_22 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_23 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_24 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_25 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_26 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_27 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_28 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_29 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_30 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_31 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_32 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_33 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_34 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_35 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_36 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_37 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_38 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_39 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_40 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_41 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_42 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_43 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_44 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_45 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_46 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_47 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_48 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_49 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_50 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_51 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_52 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_53 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_54 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_55 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_56 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_57 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_58 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_59 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_60 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_61 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_62 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_63 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_64 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_65 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_66 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_67 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_68 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_69 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_70 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_71 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_72 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_73 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_74 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_75 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_76 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_77 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_78 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_79 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_80 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_81 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_82 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_83 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_84 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_85 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_86 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_87 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_88 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_89 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_90 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_91 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_92 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_93 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_94 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_95 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_96 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_97 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_98 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_99 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_100 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_101 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_102 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_103 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_104 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_105 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_106 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_107 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_108 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_109 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_110 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_111 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_112 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_113 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_114 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_115 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_116 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_117 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_118 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_119 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_120 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_121 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_122 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_123 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_124 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_125 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_126 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_127 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_128 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_129 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_130 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_131 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_132 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_133 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_134 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_135 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_136 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_137 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_138 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_139 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_140 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_141 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_142 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_143 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_144 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_145 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_146 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_147 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_148 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_149 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_150 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_151 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_152 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_153 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_154 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_155 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_156 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_157 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_158 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_159 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_160 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_161 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_162 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_163 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_164 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_165 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_166 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_167 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_168 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_169 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_170 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_171 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_172 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_173 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_174 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_175 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_176 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_177 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_178 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_179 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_180 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_181 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_182 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_183 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_184 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_185 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_186 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_187 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_188 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_189 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_190 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_191 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_192 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_193 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_194 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_195 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_196 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_197 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_198 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_199 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_200 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_201 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_202 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_203 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_204 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_205 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_206 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_207 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_208 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_209 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_210 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_211 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_212 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_213 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_214 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_215 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_216 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_217 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_218 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_219 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_220 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_221 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_222 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_223 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_224 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_225 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_226 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_227 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_228 W854.IndexedAssembly.exactAnchors).ge,
    (W854.Hybrid.q19_229 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_230 W854.IndexedAssembly.exactAnchors).ge, (W854.Hybrid.q19_231 W854.IndexedAssembly.exactAnchors).ge, trivial⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 : 30841311 ≤ (step 19)^[850] 1 :=
  certified values19 (fromRanks 19 values19 (by decide +kernel) (allRanks_sound counts19))
    (by decide +kernel) (by decide +kernel)

end W854.Assembly

/-- All four forward slopes in the first band attain their registered lower bounds. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact W854.Assembly.slope16
  · exact W854.Assembly.slope17
  · exact W854.Assembly.slope18
  · exact W854.Assembly.slope19
end
