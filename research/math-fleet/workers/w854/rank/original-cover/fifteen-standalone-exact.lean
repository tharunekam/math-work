import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Function.Iterate

/-! The prime-counting sieve is due to @tushargupta-hy. The original W854 source of these fixed boundary certificates is 4116a25e8b325170e6470d49e44827119d24b8a8. The backward bound is for @connoranderson's reduction of Khai-Hoan Nguyen-Dang's A247824 counterexample. -/


-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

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
open Finset
open H2Seg H2Enum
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
open Finset
open H2Phi H2Seg H2Pop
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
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
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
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
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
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
# Simultaneous prime-rank certificates inside a segmented sieve block

The segmented sieve, bit population count and Legendre identity are due to
@tushargupta-hy. The W854 certificate computes every requested strict rank
from a common sieved bitmap and a kernel-checked previous boundary.
-/

namespace W854.RankBlocks

open H2Masks H2SegT H2Pop H1P2E H2TargetRank

/-- Check all odd-prefix cutoffs and their prescribed cumulative counts. -/
noncomputable def validRows (size mask base : ℕ) (queries : List (ℕ × ℕ)) : Bool :=
  queries.all fun q => decide (q.1 ≤ size) &&
    decide (base + ecnt (mask &&& (2 ^ q.1 - 1)) q.1 = q.2)

theorem readBlock {k start size base : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k) (small : size ≤ 524286)
    (anchor : Fc k start = base) {queries : List (ℕ × ℕ)}
    (checked : validRows size (segTab start size primes) base queries = true)
    (q : ℕ × ℕ) (present : q ∈ queries) : Fc k (start + q.1) = q.2 := by
  have both := List.all_eq_true.mp checked q present
  change (decide (q.1 ≤ size) &&
    decide (base + ecnt (segTab start size primes &&& (2 ^ q.1 - 1)) q.1 = q.2)) = true at both
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨within, value⟩ := both
  rw [Nat.and_two_pow_sub_one_eq_mod,
      ecnt_spec (N := size) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans small) within] at value
  rw [Fc_exact (A := start) (S := size) (t := q.1) (Y := k) valid hk (Or.inl rfl) within, anchor]
  exact value

theorem strictRank {k arg r n : ℕ} (hk : 3 ≤ k) (pos : 0 < arg)
    (upper : arg - 1 < k ^ 2) (lower : k ≤ arg) (hf : Fc k (arg / 2) = r)
    (hp : Nat.primeCounting (k - 1) = n) : Nat.primeCounting' arg = r + n - 1 := by
  rw [← Nat.primeCounting_sub_one]
  exact pi_from_fc (z := arg - 1) (k := k) hk upper (by omega) (by congr 1 <;> omega)
    rfl hf hp

end W854.RankBlocks





namespace W854.SingleRank18
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 15429 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (15430 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (15430-1) = 1802 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 15430 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 15430 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 15430 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 15430 ≤ arg := by decide) (upper : arg - 1 < 15430^2 := by decide)
    (count : f + 1802 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 15430 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 15430) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 15430 0 = 0 := by simp [Fc]

private abbrev FullBlock (i base total : ℕ) := Checked (i * 262144) base [(262144,total)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed0 : PLift (FullBlock 0 0 41589) := ⟨by decide +kernel⟩

theorem boundary1 : Fc 15430 262144 = 41589 := boundary boundary0 sealed0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed1 : PLift (FullBlock 1 41589 80224) := ⟨by decide +kernel⟩

theorem boundary2 : Fc 15430 524288 = 80224 := boundary boundary1 sealed1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed2 : PLift (FullBlock 2 80224 117467) := ⟨by decide +kernel⟩

theorem boundary3 : Fc 15430 786432 = 117467 := boundary boundary2 sealed2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed3 : PLift (FullBlock 3 117467 153810) := ⟨by decide +kernel⟩

theorem boundary4 : Fc 15430 1048576 = 153810 := boundary boundary3 sealed3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed4 : PLift (FullBlock 4 153810 189507) := ⟨by decide +kernel⟩

theorem boundary5 : Fc 15430 1310720 = 189507 := boundary boundary4 sealed4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed5 : PLift (FullBlock 5 189507 224748) := ⟨by decide +kernel⟩

theorem boundary6 : Fc 15430 1572864 = 224748 := boundary boundary5 sealed5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed6 : PLift (FullBlock 6 224748 259577) := ⟨by decide +kernel⟩

theorem boundary7 : Fc 15430 1835008 = 259577 := boundary boundary6 sealed6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed7 : PLift (FullBlock 7 259577 294146) := ⟨by decide +kernel⟩

theorem boundary8 : Fc 15430 2097152 = 294146 := boundary boundary7 sealed7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed8 : PLift (FullBlock 8 294146 328376) := ⟨by decide +kernel⟩

theorem boundary9 : Fc 15430 2359296 = 328376 := boundary boundary8 sealed8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed9 : PLift (FullBlock 9 328376 362394) := ⟨by decide +kernel⟩

theorem boundary10 : Fc 15430 2621440 = 362394 := boundary boundary9 sealed9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed10 : PLift (FullBlock 10 362394 396105) := ⟨by decide +kernel⟩

theorem boundary11 : Fc 15430 2883584 = 396105 := boundary boundary10 sealed10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed11 : PLift (FullBlock 11 396105 429701) := ⟨by decide +kernel⟩

theorem boundary12 : Fc 15430 3145728 = 429701 := boundary boundary11 sealed11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed12 : PLift (FullBlock 12 429701 463080) := ⟨by decide +kernel⟩

theorem boundary13 : Fc 15430 3407872 = 463080 := boundary boundary12 sealed12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed13 : PLift (FullBlock 13 463080 496376) := ⟨by decide +kernel⟩

theorem boundary14 : Fc 15430 3670016 = 496376 := boundary boundary13 sealed13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed14 : PLift (FullBlock 14 496376 529451) := ⟨by decide +kernel⟩

theorem boundary15 : Fc 15430 3932160 = 529451 := boundary boundary14 sealed14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed15 : PLift (FullBlock 15 529451 562362) := ⟨by decide +kernel⟩

theorem boundary16 : Fc 15430 4194304 = 562362 := boundary boundary15 sealed15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed16 : PLift (FullBlock 16 562362 595215) := ⟨by decide +kernel⟩

theorem boundary17 : Fc 15430 4456448 = 595215 := boundary boundary16 sealed16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed17 : PLift (FullBlock 17 595215 627885) := ⟨by decide +kernel⟩

theorem boundary18 : Fc 15430 4718592 = 627885 := boundary boundary17 sealed17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed18 : PLift (FullBlock 18 627885 660425) := ⟨by decide +kernel⟩

theorem boundary19 : Fc 15430 4980736 = 660425 := boundary boundary18 sealed18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed19 : PLift (FullBlock 19 660425 692915) := ⟨by decide +kernel⟩

theorem boundary20 : Fc 15430 5242880 = 692915 := boundary boundary19 sealed19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed20 : PLift (FullBlock 20 692915 725327) := ⟨by decide +kernel⟩

theorem boundary21 : Fc 15430 5505024 = 725327 := boundary boundary20 sealed20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed21 : PLift (FullBlock 21 725327 757600) := ⟨by decide +kernel⟩

theorem boundary22 : Fc 15430 5767168 = 757600 := boundary boundary21 sealed21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed22 : PLift (FullBlock 22 757600 789851) := ⟨by decide +kernel⟩

theorem boundary23 : Fc 15430 6029312 = 789851 := boundary boundary22 sealed22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed23 : PLift (FullBlock 23 789851 821948) := ⟨by decide +kernel⟩

theorem boundary24 : Fc 15430 6291456 = 821948 := boundary boundary23 sealed23.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed24 : PLift (FullBlock 24 821948 853931) := ⟨by decide +kernel⟩

theorem boundary25 : Fc 15430 6553600 = 853931 := boundary boundary24 sealed24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed25 : PLift (FullBlock 25 853931 885841) := ⟨by decide +kernel⟩

theorem boundary26 : Fc 15430 6815744 = 885841 := boundary boundary25 sealed25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed26 : PLift (FullBlock 26 885841 917751) := ⟨by decide +kernel⟩

theorem boundary27 : Fc 15430 7077888 = 917751 := boundary boundary26 sealed26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed27 : PLift (FullBlock 27 917751 949550) := ⟨by decide +kernel⟩

theorem boundary28 : Fc 15430 7340032 = 949550 := boundary boundary27 sealed27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed28 : PLift (FullBlock 28 949550 981228) := ⟨by decide +kernel⟩

theorem boundary29 : Fc 15430 7602176 = 981228 := boundary boundary28 sealed28.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed29 : PLift (FullBlock 29 981228 1012932) := ⟨by decide +kernel⟩

theorem boundary30 : Fc 15430 7864320 = 1012932 := boundary boundary29 sealed29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed30 : PLift (FullBlock 30 1012932 1044523) := ⟨by decide +kernel⟩

theorem boundary31 : Fc 15430 8126464 = 1044523 := boundary boundary30 sealed30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed31 : PLift (FullBlock 31 1044523 1076070) := ⟨by decide +kernel⟩

theorem boundary32 : Fc 15430 8388608 = 1076070 := boundary boundary31 sealed31.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed32 : PLift (FullBlock 32 1076070 1107575) := ⟨by decide +kernel⟩

theorem boundary33 : Fc 15430 8650752 = 1107575 := boundary boundary32 sealed32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed33 : PLift (FullBlock 33 1107575 1139078) := ⟨by decide +kernel⟩

theorem boundary34 : Fc 15430 8912896 = 1139078 := boundary boundary33 sealed33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed34 : PLift (FullBlock 34 1139078 1170466) := ⟨by decide +kernel⟩

theorem boundary35 : Fc 15430 9175040 = 1170466 := boundary boundary34 sealed34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed35 : PLift (FullBlock 35 1170466 1201768) := ⟨by decide +kernel⟩

theorem boundary36 : Fc 15430 9437184 = 1201768 := boundary boundary35 sealed35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed36 : PLift (FullBlock 36 1201768 1232997) := ⟨by decide +kernel⟩

theorem boundary37 : Fc 15430 9699328 = 1232997 := boundary boundary36 sealed36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed37 : PLift (FullBlock 37 1232997 1264210) := ⟨by decide +kernel⟩

theorem boundary38 : Fc 15430 9961472 = 1264210 := boundary boundary37 sealed37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed38 : PLift (FullBlock 38 1264210 1295305) := ⟨by decide +kernel⟩

theorem boundary39 : Fc 15430 10223616 = 1295305 := boundary boundary38 sealed38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed39 : PLift (FullBlock 39 1295305 1326429) := ⟨by decide +kernel⟩

theorem boundary40 : Fc 15430 10485760 = 1326429 := boundary boundary39 sealed39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed40 : PLift (FullBlock 40 1326429 1357581) := ⟨by decide +kernel⟩

theorem boundary41 : Fc 15430 10747904 = 1357581 := boundary boundary40 sealed40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed41 : PLift (FullBlock 41 1357581 1388638) := ⟨by decide +kernel⟩

theorem boundary42 : Fc 15430 11010048 = 1388638 := boundary boundary41 sealed41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed42 : PLift (FullBlock 42 1388638 1419483) := ⟨by decide +kernel⟩

theorem boundary43 : Fc 15430 11272192 = 1419483 := boundary boundary42 sealed42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed43 : PLift (FullBlock 43 1419483 1450512) := ⟨by decide +kernel⟩

theorem boundary44 : Fc 15430 11534336 = 1450512 := boundary boundary43 sealed43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed44 : PLift (FullBlock 44 1450512 1481372) := ⟨by decide +kernel⟩

theorem boundary45 : Fc 15430 11796480 = 1481372 := boundary boundary44 sealed44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed45 : PLift (FullBlock 45 1481372 1512221) := ⟨by decide +kernel⟩

theorem boundary46 : Fc 15430 12058624 = 1512221 := boundary boundary45 sealed45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed46 : PLift (FullBlock 46 1512221 1543077) := ⟨by decide +kernel⟩

theorem boundary47 : Fc 15430 12320768 = 1543077 := boundary boundary46 sealed46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed47 : PLift (FullBlock 47 1543077 1573860) := ⟨by decide +kernel⟩

theorem boundary48 : Fc 15430 12582912 = 1573860 := boundary boundary47 sealed47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed48 : PLift (FullBlock 48 1573860 1604509) := ⟨by decide +kernel⟩

theorem boundary49 : Fc 15430 12845056 = 1604509 := boundary boundary48 sealed48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed49 : PLift (FullBlock 49 1604509 1635253) := ⟨by decide +kernel⟩

theorem boundary50 : Fc 15430 13107200 = 1635253 := boundary boundary49 sealed49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed50 : PLift (FullBlock 50 1635253 1665975) := ⟨by decide +kernel⟩

theorem boundary51 : Fc 15430 13369344 = 1665975 := boundary boundary50 sealed50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed51 : PLift (FullBlock 51 1665975 1696615) := ⟨by decide +kernel⟩

theorem boundary52 : Fc 15430 13631488 = 1696615 := boundary boundary51 sealed51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed52 : PLift (FullBlock 52 1696615 1727239) := ⟨by decide +kernel⟩

theorem boundary53 : Fc 15430 13893632 = 1727239 := boundary boundary52 sealed52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed53 : PLift (FullBlock 53 1727239 1757850) := ⟨by decide +kernel⟩

theorem boundary54 : Fc 15430 14155776 = 1757850 := boundary boundary53 sealed53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed54 : PLift (FullBlock 54 1757850 1788307) := ⟨by decide +kernel⟩

theorem boundary55 : Fc 15430 14417920 = 1788307 := boundary boundary54 sealed54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed55 : PLift (FullBlock 55 1788307 1818844) := ⟨by decide +kernel⟩

theorem boundary56 : Fc 15430 14680064 = 1818844 := boundary boundary55 sealed55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed56 : PLift (FullBlock 56 1818844 1849279) := ⟨by decide +kernel⟩

theorem boundary57 : Fc 15430 14942208 = 1849279 := boundary boundary56 sealed56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed57 : PLift (FullBlock 57 1849279 1879919) := ⟨by decide +kernel⟩

theorem boundary58 : Fc 15430 15204352 = 1879919 := boundary boundary57 sealed57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed58 : PLift (FullBlock 58 1879919 1910353) := ⟨by decide +kernel⟩

theorem boundary59 : Fc 15430 15466496 = 1910353 := boundary boundary58 sealed58.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed59 : PLift (FullBlock 59 1910353 1940583) := ⟨by decide +kernel⟩

theorem boundary60 : Fc 15430 15728640 = 1940583 := boundary boundary59 sealed59.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed60 : PLift (FullBlock 60 1940583 1970940) := ⟨by decide +kernel⟩

theorem boundary61 : Fc 15430 15990784 = 1970940 := boundary boundary60 sealed60.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed61 : PLift (FullBlock 61 1970940 2001290) := ⟨by decide +kernel⟩

theorem boundary62 : Fc 15430 16252928 = 2001290 := boundary boundary61 sealed61.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed62 : PLift (FullBlock 62 2001290 2031598) := ⟨by decide +kernel⟩

theorem boundary63 : Fc 15430 16515072 = 2031598 := boundary boundary62 sealed62.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed63 : PLift (FullBlock 63 2031598 2061888) := ⟨by decide +kernel⟩

theorem boundary64 : Fc 15430 16777216 = 2061888 := boundary boundary63 sealed63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed64 : PLift (FullBlock 64 2061888 2092061) := ⟨by decide +kernel⟩

theorem boundary65 : Fc 15430 17039360 = 2092061 := boundary boundary64 sealed64.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed65 : PLift (FullBlock 65 2092061 2122171) := ⟨by decide +kernel⟩

theorem boundary66 : Fc 15430 17301504 = 2122171 := boundary boundary65 sealed65.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed66 : PLift (FullBlock 66 2122171 2152251) := ⟨by decide +kernel⟩

theorem boundary67 : Fc 15430 17563648 = 2152251 := boundary boundary66 sealed66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed67 : PLift (FullBlock 67 2152251 2182454) := ⟨by decide +kernel⟩

theorem boundary68 : Fc 15430 17825792 = 2182454 := boundary boundary67 sealed67.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed68 : PLift (FullBlock 68 2182454 2212554) := ⟨by decide +kernel⟩

theorem boundary69 : Fc 15430 18087936 = 2212554 := boundary boundary68 sealed68.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed69 : PLift (FullBlock 69 2212554 2242680) := ⟨by decide +kernel⟩

theorem boundary70 : Fc 15430 18350080 = 2242680 := boundary boundary69 sealed69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed70 : PLift (FullBlock 70 2242680 2272782) := ⟨by decide +kernel⟩

theorem boundary71 : Fc 15430 18612224 = 2272782 := boundary boundary70 sealed70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed71 : PLift (FullBlock 71 2272782 2302854) := ⟨by decide +kernel⟩

theorem boundary72 : Fc 15430 18874368 = 2302854 := boundary boundary71 sealed71.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed72 : PLift (FullBlock 72 2302854 2332917) := ⟨by decide +kernel⟩

theorem boundary73 : Fc 15430 19136512 = 2332917 := boundary boundary72 sealed72.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed73 : PLift (FullBlock 73 2332917 2362988) := ⟨by decide +kernel⟩

theorem boundary74 : Fc 15430 19398656 = 2362988 := boundary boundary73 sealed73.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed74 : PLift (FullBlock 74 2362988 2393089) := ⟨by decide +kernel⟩

theorem boundary75 : Fc 15430 19660800 = 2393089 := boundary boundary74 sealed74.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed75 : PLift (FullBlock 75 2393089 2423106) := ⟨by decide +kernel⟩

theorem boundary76 : Fc 15430 19922944 = 2423106 := boundary boundary75 sealed75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed76 : PLift (FullBlock 76 2423106 2453057) := ⟨by decide +kernel⟩

theorem boundary77 : Fc 15430 20185088 = 2453057 := boundary boundary76 sealed76.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed77 : PLift (FullBlock 77 2453057 2482974) := ⟨by decide +kernel⟩

theorem boundary78 : Fc 15430 20447232 = 2482974 := boundary boundary77 sealed77.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed78 : PLift (FullBlock 78 2482974 2512793) := ⟨by decide +kernel⟩

theorem boundary79 : Fc 15430 20709376 = 2512793 := boundary boundary78 sealed78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed79 : PLift (FullBlock 79 2512793 2542600) := ⟨by decide +kernel⟩

theorem boundary80 : Fc 15430 20971520 = 2542600 := boundary boundary79 sealed79.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed80 : PLift (FullBlock 80 2542600 2572496) := ⟨by decide +kernel⟩

theorem boundary81 : Fc 15430 21233664 = 2572496 := boundary boundary80 sealed80.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed81 : PLift (FullBlock 81 2572496 2602252) := ⟨by decide +kernel⟩

theorem boundary82 : Fc 15430 21495808 = 2602252 := boundary boundary81 sealed81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed82 : PLift (FullBlock 82 2602252 2632104) := ⟨by decide +kernel⟩

theorem boundary83 : Fc 15430 21757952 = 2632104 := boundary boundary82 sealed82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed83 : PLift (FullBlock 83 2632104 2661854) := ⟨by decide +kernel⟩

theorem boundary84 : Fc 15430 22020096 = 2661854 := boundary boundary83 sealed83.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed84 : PLift (FullBlock 84 2661854 2691592) := ⟨by decide +kernel⟩

theorem boundary85 : Fc 15430 22282240 = 2691592 := boundary boundary84 sealed84.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed85 : PLift (FullBlock 85 2691592 2721461) := ⟨by decide +kernel⟩

theorem boundary86 : Fc 15430 22544384 = 2721461 := boundary boundary85 sealed85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed86 : PLift (FullBlock 86 2721461 2751323) := ⟨by decide +kernel⟩

theorem boundary87 : Fc 15430 22806528 = 2751323 := boundary boundary86 sealed86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed87 : PLift (FullBlock 87 2751323 2781004) := ⟨by decide +kernel⟩

theorem boundary88 : Fc 15430 23068672 = 2781004 := boundary boundary87 sealed87.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed88 : PLift (FullBlock 88 2781004 2810708) := ⟨by decide +kernel⟩

theorem boundary89 : Fc 15430 23330816 = 2810708 := boundary boundary88 sealed88.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed89 : PLift (FullBlock 89 2810708 2840390) := ⟨by decide +kernel⟩

theorem boundary90 : Fc 15430 23592960 = 2840390 := boundary boundary89 sealed89.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed90 : PLift (FullBlock 90 2840390 2869969) := ⟨by decide +kernel⟩

theorem boundary91 : Fc 15430 23855104 = 2869969 := boundary boundary90 sealed90.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed91 : PLift (FullBlock 91 2869969 2899506) := ⟨by decide +kernel⟩

theorem boundary92 : Fc 15430 24117248 = 2899506 := boundary boundary91 sealed91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed92 : PLift (FullBlock 92 2899506 2929082) := ⟨by decide +kernel⟩

theorem boundary93 : Fc 15430 24379392 = 2929082 := boundary boundary92 sealed92.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed93 : PLift (FullBlock 93 2929082 2958737) := ⟨by decide +kernel⟩

theorem boundary94 : Fc 15430 24641536 = 2958737 := boundary boundary93 sealed93.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed94 : PLift (FullBlock 94 2958737 2988434) := ⟨by decide +kernel⟩

theorem boundary95 : Fc 15430 24903680 = 2988434 := boundary boundary94 sealed94.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed95 : PLift (FullBlock 95 2988434 3018014) := ⟨by decide +kernel⟩

theorem boundary96 : Fc 15430 25165824 = 3018014 := boundary boundary95 sealed95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed96 : PLift (FullBlock 96 3018014 3047624) := ⟨by decide +kernel⟩

theorem boundary97 : Fc 15430 25427968 = 3047624 := boundary boundary96 sealed96.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed97 : PLift (FullBlock 97 3047624 3077101) := ⟨by decide +kernel⟩

theorem boundary98 : Fc 15430 25690112 = 3077101 := boundary boundary97 sealed97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed98 : PLift (FullBlock 98 3077101 3106669) := ⟨by decide +kernel⟩

theorem boundary99 : Fc 15430 25952256 = 3106669 := boundary boundary98 sealed98.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed99 : PLift (FullBlock 99 3106669 3136111) := ⟨by decide +kernel⟩

theorem boundary100 : Fc 15430 26214400 = 3136111 := boundary boundary99 sealed99.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed100 : PLift (FullBlock 100 3136111 3165610) := ⟨by decide +kernel⟩

theorem boundary101 : Fc 15430 26476544 = 3165610 := boundary boundary100 sealed100.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed101 : PLift (FullBlock 101 3165610 3195076) := ⟨by decide +kernel⟩

theorem boundary102 : Fc 15430 26738688 = 3195076 := boundary boundary101 sealed101.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed102 : PLift (FullBlock 102 3195076 3224488) := ⟨by decide +kernel⟩

theorem boundary103 : Fc 15430 27000832 = 3224488 := boundary boundary102 sealed102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed103 : PLift (FullBlock 103 3224488 3253801) := ⟨by decide +kernel⟩

theorem boundary104 : Fc 15430 27262976 = 3253801 := boundary boundary103 sealed103.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed104 : PLift (FullBlock 104 3253801 3283230) := ⟨by decide +kernel⟩

theorem boundary105 : Fc 15430 27525120 = 3283230 := boundary boundary104 sealed104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed105 : PLift (FullBlock 105 3283230 3312606) := ⟨by decide +kernel⟩

theorem boundary106 : Fc 15430 27787264 = 3312606 := boundary boundary105 sealed105.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed106 : PLift (FullBlock 106 3312606 3342084) := ⟨by decide +kernel⟩

theorem boundary107 : Fc 15430 28049408 = 3342084 := boundary boundary106 sealed106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed107 : PLift (FullBlock 107 3342084 3371442) := ⟨by decide +kernel⟩

theorem boundary108 : Fc 15430 28311552 = 3371442 := boundary boundary107 sealed107.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed108 : PLift (FullBlock 108 3371442 3400903) := ⟨by decide +kernel⟩

theorem boundary109 : Fc 15430 28573696 = 3400903 := boundary boundary108 sealed108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed109 : PLift (FullBlock 109 3400903 3430278) := ⟨by decide +kernel⟩

theorem boundary110 : Fc 15430 28835840 = 3430278 := boundary boundary109 sealed109.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed110 : PLift (FullBlock 110 3430278 3459502) := ⟨by decide +kernel⟩

theorem boundary111 : Fc 15430 29097984 = 3459502 := boundary boundary110 sealed110.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed111 : PLift (FullBlock 111 3459502 3488853) := ⟨by decide +kernel⟩

theorem boundary112 : Fc 15430 29360128 = 3488853 := boundary boundary111 sealed111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed112 : PLift (FullBlock 112 3488853 3518115) := ⟨by decide +kernel⟩

theorem boundary113 : Fc 15430 29622272 = 3518115 := boundary boundary112 sealed112.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed113 : PLift (FullBlock 113 3518115 3547386) := ⟨by decide +kernel⟩

theorem boundary114 : Fc 15430 29884416 = 3547386 := boundary boundary113 sealed113.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed114 : PLift (FullBlock 114 3547386 3576635) := ⟨by decide +kernel⟩

theorem boundary115 : Fc 15430 30146560 = 3576635 := boundary boundary114 sealed114.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed115 : PLift (FullBlock 115 3576635 3605990) := ⟨by decide +kernel⟩

theorem boundary116 : Fc 15430 30408704 = 3605990 := boundary boundary115 sealed115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed116 : PLift (FullBlock 116 3605990 3635139) := ⟨by decide +kernel⟩

theorem boundary117 : Fc 15430 30670848 = 3635139 := boundary boundary116 sealed116.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed117 : PLift (FullBlock 117 3635139 3664332) := ⟨by decide +kernel⟩

theorem boundary118 : Fc 15430 30932992 = 3664332 := boundary boundary117 sealed117.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed118 : PLift (FullBlock 118 3664332 3693595) := ⟨by decide +kernel⟩

theorem boundary119 : Fc 15430 31195136 = 3693595 := boundary boundary118 sealed118.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed119 : PLift (FullBlock 119 3693595 3722777) := ⟨by decide +kernel⟩

theorem boundary120 : Fc 15430 31457280 = 3722777 := boundary boundary119 sealed119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed120 : PLift (FullBlock 120 3722777 3751955) := ⟨by decide +kernel⟩

theorem boundary121 : Fc 15430 31719424 = 3751955 := boundary boundary120 sealed120.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed121 : PLift (FullBlock 121 3751955 3781239) := ⟨by decide +kernel⟩

theorem boundary122 : Fc 15430 31981568 = 3781239 := boundary boundary121 sealed121.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed122 : PLift (FullBlock 122 3781239 3810377) := ⟨by decide +kernel⟩

theorem boundary123 : Fc 15430 32243712 = 3810377 := boundary boundary122 sealed122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed123 : PLift (FullBlock 123 3810377 3839394) := ⟨by decide +kernel⟩

theorem boundary124 : Fc 15430 32505856 = 3839394 := boundary boundary123 sealed123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed124 : PLift (FullBlock 124 3839394 3868565) := ⟨by decide +kernel⟩

theorem boundary125 : Fc 15430 32768000 = 3868565 := boundary boundary124 sealed124.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed125 : PLift (FullBlock 125 3868565 3897708) := ⟨by decide +kernel⟩

theorem boundary126 : Fc 15430 33030144 = 3897708 := boundary boundary125 sealed125.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed126 : PLift (FullBlock 126 3897708 3926897) := ⟨by decide +kernel⟩

theorem boundary127 : Fc 15430 33292288 = 3926897 := boundary boundary126 sealed126.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed127 : PLift (FullBlock 127 3926897 3956008) := ⟨by decide +kernel⟩

theorem boundary128 : Fc 15430 33554432 = 3956008 := boundary boundary127 sealed127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed128 : PLift (FullBlock 128 3956008 3985141) := ⟨by decide +kernel⟩

theorem boundary129 : Fc 15430 33816576 = 3985141 := boundary boundary128 sealed128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed129 : PLift (FullBlock 129 3985141 4014242) := ⟨by decide +kernel⟩

theorem boundary130 : Fc 15430 34078720 = 4014242 := boundary boundary129 sealed129.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed130 : PLift (FullBlock 130 4014242 4043260) := ⟨by decide +kernel⟩

theorem boundary131 : Fc 15430 34340864 = 4043260 := boundary boundary130 sealed130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed131 : PLift (FullBlock 131 4043260 4072242) := ⟨by decide +kernel⟩

theorem boundary132 : Fc 15430 34603008 = 4072242 := boundary boundary131 sealed131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed132 : PLift (FullBlock 132 4072242 4101401) := ⟨by decide +kernel⟩

theorem boundary133 : Fc 15430 34865152 = 4101401 := boundary boundary132 sealed132.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed133 : PLift (FullBlock 133 4101401 4130357) := ⟨by decide +kernel⟩

theorem boundary134 : Fc 15430 35127296 = 4130357 := boundary boundary133 sealed133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed134 : PLift (FullBlock 134 4130357 4159347) := ⟨by decide +kernel⟩

theorem boundary135 : Fc 15430 35389440 = 4159347 := boundary boundary134 sealed134.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed135 : PLift (FullBlock 135 4159347 4188350) := ⟨by decide +kernel⟩

theorem boundary136 : Fc 15430 35651584 = 4188350 := boundary boundary135 sealed135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed136 : PLift (FullBlock 136 4188350 4217348) := ⟨by decide +kernel⟩

theorem boundary137 : Fc 15430 35913728 = 4217348 := boundary boundary136 sealed136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed137 : PLift (FullBlock 137 4217348 4246468) := ⟨by decide +kernel⟩

theorem boundary138 : Fc 15430 36175872 = 4246468 := boundary boundary137 sealed137.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed138 : PLift (FullBlock 138 4246468 4275385) := ⟨by decide +kernel⟩

theorem boundary139 : Fc 15430 36438016 = 4275385 := boundary boundary138 sealed138.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed139 : PLift (FullBlock 139 4275385 4304338) := ⟨by decide +kernel⟩

theorem boundary140 : Fc 15430 36700160 = 4304338 := boundary boundary139 sealed139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed140 : PLift (FullBlock 140 4304338 4333310) := ⟨by decide +kernel⟩

theorem boundary141 : Fc 15430 36962304 = 4333310 := boundary boundary140 sealed140.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed141 : PLift (FullBlock 141 4333310 4362143) := ⟨by decide +kernel⟩

theorem boundary142 : Fc 15430 37224448 = 4362143 := boundary boundary141 sealed141.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed142 : PLift (FullBlock 142 4362143 4391039) := ⟨by decide +kernel⟩

theorem boundary143 : Fc 15430 37486592 = 4391039 := boundary boundary142 sealed142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed143 : PLift (FullBlock 143 4391039 4420017) := ⟨by decide +kernel⟩

theorem boundary144 : Fc 15430 37748736 = 4420017 := boundary boundary143 sealed143.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed144 : PLift (FullBlock 144 4420017 4449021) := ⟨by decide +kernel⟩

theorem boundary145 : Fc 15430 38010880 = 4449021 := boundary boundary144 sealed144.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed145 : PLift (FullBlock 145 4449021 4477779) := ⟨by decide +kernel⟩

theorem boundary146 : Fc 15430 38273024 = 4477779 := boundary boundary145 sealed145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed146 : PLift (FullBlock 146 4477779 4506604) := ⟨by decide +kernel⟩

theorem boundary147 : Fc 15430 38535168 = 4506604 := boundary boundary146 sealed146.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed147 : PLift (FullBlock 147 4506604 4535475) := ⟨by decide +kernel⟩

theorem boundary148 : Fc 15430 38797312 = 4535475 := boundary boundary147 sealed147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed148 : PLift (FullBlock 148 4535475 4564306) := ⟨by decide +kernel⟩

theorem boundary149 : Fc 15430 39059456 = 4564306 := boundary boundary148 sealed148.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed149 : PLift (FullBlock 149 4564306 4593032) := ⟨by decide +kernel⟩

theorem boundary150 : Fc 15430 39321600 = 4593032 := boundary boundary149 sealed149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed150 : PLift (FullBlock 150 4593032 4621884) := ⟨by decide +kernel⟩

theorem boundary151 : Fc 15430 39583744 = 4621884 := boundary boundary150 sealed150.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed151 : PLift (FullBlock 151 4621884 4650687) := ⟨by decide +kernel⟩

theorem boundary152 : Fc 15430 39845888 = 4650687 := boundary boundary151 sealed151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed152 : PLift (FullBlock 152 4650687 4679393) := ⟨by decide +kernel⟩

theorem boundary153 : Fc 15430 40108032 = 4679393 := boundary boundary152 sealed152.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed153 : PLift (FullBlock 153 4679393 4708260) := ⟨by decide +kernel⟩

theorem boundary154 : Fc 15430 40370176 = 4708260 := boundary boundary153 sealed153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed154 : PLift (FullBlock 154 4708260 4737277) := ⟨by decide +kernel⟩

theorem boundary155 : Fc 15430 40632320 = 4737277 := boundary boundary154 sealed154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed155 : PLift (FullBlock 155 4737277 4766003) := ⟨by decide +kernel⟩

theorem boundary156 : Fc 15430 40894464 = 4766003 := boundary boundary155 sealed155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed156 : PLift (FullBlock 156 4766003 4794724) := ⟨by decide +kernel⟩

theorem boundary157 : Fc 15430 41156608 = 4794724 := boundary boundary156 sealed156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed157 : PLift (FullBlock 157 4794724 4823577) := ⟨by decide +kernel⟩

theorem boundary158 : Fc 15430 41418752 = 4823577 := boundary boundary157 sealed157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed158 : PLift (FullBlock 158 4823577 4852229) := ⟨by decide +kernel⟩

theorem boundary159 : Fc 15430 41680896 = 4852229 := boundary boundary158 sealed158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed159 : PLift (FullBlock 159 4852229 4881005) := ⟨by decide +kernel⟩

theorem boundary160 : Fc 15430 41943040 = 4881005 := boundary boundary159 sealed159.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed160 : PLift (FullBlock 160 4881005 4909668) := ⟨by decide +kernel⟩

theorem boundary161 : Fc 15430 42205184 = 4909668 := boundary boundary160 sealed160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed161 : PLift (FullBlock 161 4909668 4938314) := ⟨by decide +kernel⟩

theorem boundary162 : Fc 15430 42467328 = 4938314 := boundary boundary161 sealed161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed162 : PLift (FullBlock 162 4938314 4967062) := ⟨by decide +kernel⟩

theorem boundary163 : Fc 15430 42729472 = 4967062 := boundary boundary162 sealed162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed163 : PLift (FullBlock 163 4967062 4995763) := ⟨by decide +kernel⟩

theorem boundary164 : Fc 15430 42991616 = 4995763 := boundary boundary163 sealed163.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed164 : PLift (FullBlock 164 4995763 5024442) := ⟨by decide +kernel⟩

theorem boundary165 : Fc 15430 43253760 = 5024442 := boundary boundary164 sealed164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed165 : PLift (FullBlock 165 5024442 5053159) := ⟨by decide +kernel⟩

theorem boundary166 : Fc 15430 43515904 = 5053159 := boundary boundary165 sealed165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed166 : PLift (FullBlock 166 5053159 5081768) := ⟨by decide +kernel⟩

theorem boundary167 : Fc 15430 43778048 = 5081768 := boundary boundary166 sealed166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed167 : PLift (FullBlock 167 5081768 5110477) := ⟨by decide +kernel⟩

theorem boundary168 : Fc 15430 44040192 = 5110477 := boundary boundary167 sealed167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed168 : PLift (FullBlock 168 5110477 5139057) := ⟨by decide +kernel⟩

theorem boundary169 : Fc 15430 44302336 = 5139057 := boundary boundary168 sealed168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed169 : PLift (FullBlock 169 5139057 5167784) := ⟨by decide +kernel⟩

theorem boundary170 : Fc 15430 44564480 = 5167784 := boundary boundary169 sealed169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed170 : PLift (FullBlock 170 5167784 5196331) := ⟨by decide +kernel⟩

theorem boundary171 : Fc 15430 44826624 = 5196331 := boundary boundary170 sealed170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed171 : PLift (FullBlock 171 5196331 5224935) := ⟨by decide +kernel⟩

theorem boundary172 : Fc 15430 45088768 = 5224935 := boundary boundary171 sealed171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed172 : PLift (FullBlock 172 5224935 5253570) := ⟨by decide +kernel⟩

theorem boundary173 : Fc 15430 45350912 = 5253570 := boundary boundary172 sealed172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed173 : PLift (FullBlock 173 5253570 5282235) := ⟨by decide +kernel⟩

theorem boundary174 : Fc 15430 45613056 = 5282235 := boundary boundary173 sealed173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed174 : PLift (FullBlock 174 5282235 5310880) := ⟨by decide +kernel⟩

theorem boundary175 : Fc 15430 45875200 = 5310880 := boundary boundary174 sealed174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed175 : PLift (FullBlock 175 5310880 5339395) := ⟨by decide +kernel⟩

theorem boundary176 : Fc 15430 46137344 = 5339395 := boundary boundary175 sealed175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed176 : PLift (FullBlock 176 5339395 5367981) := ⟨by decide +kernel⟩

theorem boundary177 : Fc 15430 46399488 = 5367981 := boundary boundary176 sealed176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed177 : PLift (FullBlock 177 5367981 5396443) := ⟨by decide +kernel⟩

theorem boundary178 : Fc 15430 46661632 = 5396443 := boundary boundary177 sealed177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed178 : PLift (FullBlock 178 5396443 5424986) := ⟨by decide +kernel⟩

theorem boundary179 : Fc 15430 46923776 = 5424986 := boundary boundary178 sealed178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed179 : PLift (FullBlock 179 5424986 5453578) := ⟨by decide +kernel⟩

theorem boundary180 : Fc 15430 47185920 = 5453578 := boundary boundary179 sealed179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed180 : PLift (FullBlock 180 5453578 5482235) := ⟨by decide +kernel⟩

theorem boundary181 : Fc 15430 47448064 = 5482235 := boundary boundary180 sealed180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed181 : PLift (FullBlock 181 5482235 5510802) := ⟨by decide +kernel⟩

theorem boundary182 : Fc 15430 47710208 = 5510802 := boundary boundary181 sealed181.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed182 : PLift (FullBlock 182 5510802 5539352) := ⟨by decide +kernel⟩

theorem boundary183 : Fc 15430 47972352 = 5539352 := boundary boundary182 sealed182.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed183 : PLift (FullBlock 183 5539352 5567827) := ⟨by decide +kernel⟩

theorem boundary184 : Fc 15430 48234496 = 5567827 := boundary boundary183 sealed183.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed184 : PLift (FullBlock 184 5567827 5596380) := ⟨by decide +kernel⟩

theorem boundary185 : Fc 15430 48496640 = 5596380 := boundary boundary184 sealed184.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed185 : PLift (FullBlock 185 5596380 5624904) := ⟨by decide +kernel⟩

theorem boundary186 : Fc 15430 48758784 = 5624904 := boundary boundary185 sealed185.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed186 : PLift (FullBlock 186 5624904 5653419) := ⟨by decide +kernel⟩

theorem boundary187 : Fc 15430 49020928 = 5653419 := boundary boundary186 sealed186.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed187 : PLift (FullBlock 187 5653419 5681951) := ⟨by decide +kernel⟩

theorem boundary188 : Fc 15430 49283072 = 5681951 := boundary boundary187 sealed187.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed188 : PLift (FullBlock 188 5681951 5710324) := ⟨by decide +kernel⟩

theorem boundary189 : Fc 15430 49545216 = 5710324 := boundary boundary188 sealed188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed189 : PLift (FullBlock 189 5710324 5738749) := ⟨by decide +kernel⟩

theorem boundary190 : Fc 15430 49807360 = 5738749 := boundary boundary189 sealed189.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed190 : PLift (FullBlock 190 5738749 5767224) := ⟨by decide +kernel⟩

theorem boundary191 : Fc 15430 50069504 = 5767224 := boundary boundary190 sealed190.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed191 : PLift (FullBlock 191 5767224 5795605) := ⟨by decide +kernel⟩

theorem boundary192 : Fc 15430 50331648 = 5795605 := boundary boundary191 sealed191.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed192 : PLift (FullBlock 192 5795605 5824052) := ⟨by decide +kernel⟩

theorem boundary193 : Fc 15430 50593792 = 5824052 := boundary boundary192 sealed192.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed193 : PLift (FullBlock 193 5824052 5852507) := ⟨by decide +kernel⟩

theorem boundary194 : Fc 15430 50855936 = 5852507 := boundary boundary193 sealed193.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed194 : PLift (FullBlock 194 5852507 5881006) := ⟨by decide +kernel⟩

theorem boundary195 : Fc 15430 51118080 = 5881006 := boundary boundary194 sealed194.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed195 : PLift (FullBlock 195 5881006 5909549) := ⟨by decide +kernel⟩

theorem boundary196 : Fc 15430 51380224 = 5909549 := boundary boundary195 sealed195.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed196 : PLift (FullBlock 196 5909549 5937890) := ⟨by decide +kernel⟩

theorem boundary197 : Fc 15430 51642368 = 5937890 := boundary boundary196 sealed196.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed197 : PLift (FullBlock 197 5937890 5966292) := ⟨by decide +kernel⟩

theorem boundary198 : Fc 15430 51904512 = 5966292 := boundary boundary197 sealed197.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed198 : PLift (FullBlock 198 5966292 5994842) := ⟨by decide +kernel⟩

theorem boundary199 : Fc 15430 52166656 = 5994842 := boundary boundary198 sealed198.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed199 : PLift (FullBlock 199 5994842 6023208) := ⟨by decide +kernel⟩

theorem boundary200 : Fc 15430 52428800 = 6023208 := boundary boundary199 sealed199.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed200 : PLift (FullBlock 200 6023208 6051595) := ⟨by decide +kernel⟩

theorem boundary201 : Fc 15430 52690944 = 6051595 := boundary boundary200 sealed200.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed201 : PLift (FullBlock 201 6051595 6079928) := ⟨by decide +kernel⟩

theorem boundary202 : Fc 15430 52953088 = 6079928 := boundary boundary201 sealed201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed202 : PLift (FullBlock 202 6079928 6108231) := ⟨by decide +kernel⟩

theorem boundary203 : Fc 15430 53215232 = 6108231 := boundary boundary202 sealed202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed203 : PLift (FullBlock 203 6108231 6136558) := ⟨by decide +kernel⟩

theorem boundary204 : Fc 15430 53477376 = 6136558 := boundary boundary203 sealed203.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed204 : PLift (FullBlock 204 6136558 6165049) := ⟨by decide +kernel⟩

theorem boundary205 : Fc 15430 53739520 = 6165049 := boundary boundary204 sealed204.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed205 : PLift (FullBlock 205 6165049 6193345) := ⟨by decide +kernel⟩

theorem boundary206 : Fc 15430 54001664 = 6193345 := boundary boundary205 sealed205.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed206 : PLift (FullBlock 206 6193345 6221896) := ⟨by decide +kernel⟩

theorem boundary207 : Fc 15430 54263808 = 6221896 := boundary boundary206 sealed206.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed207 : PLift (FullBlock 207 6221896 6250182) := ⟨by decide +kernel⟩

theorem boundary208 : Fc 15430 54525952 = 6250182 := boundary boundary207 sealed207.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed208 : PLift (FullBlock 208 6250182 6278592) := ⟨by decide +kernel⟩

theorem boundary209 : Fc 15430 54788096 = 6278592 := boundary boundary208 sealed208.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed209 : PLift (FullBlock 209 6278592 6307034) := ⟨by decide +kernel⟩

theorem boundary210 : Fc 15430 55050240 = 6307034 := boundary boundary209 sealed209.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed210 : PLift (FullBlock 210 6307034 6335120) := ⟨by decide +kernel⟩

theorem boundary211 : Fc 15430 55312384 = 6335120 := boundary boundary210 sealed210.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed211 : PLift (FullBlock 211 6335120 6363436) := ⟨by decide +kernel⟩

theorem boundary212 : Fc 15430 55574528 = 6363436 := boundary boundary211 sealed211.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed212 : PLift (FullBlock 212 6363436 6391595) := ⟨by decide +kernel⟩

theorem boundary213 : Fc 15430 55836672 = 6391595 := boundary boundary212 sealed212.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed213 : PLift (FullBlock 213 6391595 6420068) := ⟨by decide +kernel⟩

theorem boundary214 : Fc 15430 56098816 = 6420068 := boundary boundary213 sealed213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed214 : PLift (FullBlock 214 6420068 6448253) := ⟨by decide +kernel⟩

theorem boundary215 : Fc 15430 56360960 = 6448253 := boundary boundary214 sealed214.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed215 : PLift (FullBlock 215 6448253 6476591) := ⟨by decide +kernel⟩

theorem boundary216 : Fc 15430 56623104 = 6476591 := boundary boundary215 sealed215.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed216 : PLift (FullBlock 216 6476591 6504726) := ⟨by decide +kernel⟩

theorem boundary217 : Fc 15430 56885248 = 6504726 := boundary boundary216 sealed216.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed217 : PLift (FullBlock 217 6504726 6532956) := ⟨by decide +kernel⟩

theorem boundary218 : Fc 15430 57147392 = 6532956 := boundary boundary217 sealed217.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed218 : PLift (FullBlock 218 6532956 6561110) := ⟨by decide +kernel⟩

theorem boundary219 : Fc 15430 57409536 = 6561110 := boundary boundary218 sealed218.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed219 : PLift (FullBlock 219 6561110 6589346) := ⟨by decide +kernel⟩

theorem boundary220 : Fc 15430 57671680 = 6589346 := boundary boundary219 sealed219.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed220 : PLift (FullBlock 220 6589346 6617550) := ⟨by decide +kernel⟩

theorem boundary221 : Fc 15430 57933824 = 6617550 := boundary boundary220 sealed220.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed221 : PLift (FullBlock 221 6617550 6645944) := ⟨by decide +kernel⟩

theorem boundary222 : Fc 15430 58195968 = 6645944 := boundary boundary221 sealed221.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed222 : PLift (FullBlock 222 6645944 6674112) := ⟨by decide +kernel⟩

theorem boundary223 : Fc 15430 58458112 = 6674112 := boundary boundary222 sealed222.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed223 : PLift (FullBlock 223 6674112 6702294) := ⟨by decide +kernel⟩

theorem boundary224 : Fc 15430 58720256 = 6702294 := boundary boundary223 sealed223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed224 : PLift (FullBlock 224 6702294 6730562) := ⟨by decide +kernel⟩

theorem boundary225 : Fc 15430 58982400 = 6730562 := boundary boundary224 sealed224.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed225 : PLift (FullBlock 225 6730562 6758754) := ⟨by decide +kernel⟩

theorem boundary226 : Fc 15430 59244544 = 6758754 := boundary boundary225 sealed225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed226 : PLift (FullBlock 226 6758754 6786832) := ⟨by decide +kernel⟩

theorem boundary227 : Fc 15430 59506688 = 6786832 := boundary boundary226 sealed226.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed227 : PLift (FullBlock 227 6786832 6814948) := ⟨by decide +kernel⟩

theorem boundary228 : Fc 15430 59768832 = 6814948 := boundary boundary227 sealed227.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed228 : PLift (FullBlock 228 6814948 6843239) := ⟨by decide +kernel⟩

theorem boundary229 : Fc 15430 60030976 = 6843239 := boundary boundary228 sealed228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed229 : PLift (FullBlock 229 6843239 6871301) := ⟨by decide +kernel⟩

theorem boundary230 : Fc 15430 60293120 = 6871301 := boundary boundary229 sealed229.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed230 : PLift (FullBlock 230 6871301 6899498) := ⟨by decide +kernel⟩

theorem boundary231 : Fc 15430 60555264 = 6899498 := boundary boundary230 sealed230.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed231 : PLift (FullBlock 231 6899498 6927626) := ⟨by decide +kernel⟩

theorem boundary232 : Fc 15430 60817408 = 6927626 := boundary boundary231 sealed231.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed232 : PLift (FullBlock 232 6927626 6955783) := ⟨by decide +kernel⟩

theorem boundary233 : Fc 15430 61079552 = 6955783 := boundary boundary232 sealed232.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed233 : PLift (FullBlock 233 6955783 6983822) := ⟨by decide +kernel⟩

theorem boundary234 : Fc 15430 61341696 = 6983822 := boundary boundary233 sealed233.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed234 : PLift (FullBlock 234 6983822 7012006) := ⟨by decide +kernel⟩

theorem boundary235 : Fc 15430 61603840 = 7012006 := boundary boundary234 sealed234.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed235 : PLift (FullBlock 235 7012006 7040222) := ⟨by decide +kernel⟩

theorem boundary236 : Fc 15430 61865984 = 7040222 := boundary boundary235 sealed235.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed236 : PLift (FullBlock 236 7040222 7068429) := ⟨by decide +kernel⟩

theorem boundary237 : Fc 15430 62128128 = 7068429 := boundary boundary236 sealed236.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed237 : PLift (FullBlock 237 7068429 7096575) := ⟨by decide +kernel⟩

theorem boundary238 : Fc 15430 62390272 = 7096575 := boundary boundary237 sealed237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed238 : PLift (FullBlock 238 7096575 7124693) := ⟨by decide +kernel⟩

theorem boundary239 : Fc 15430 62652416 = 7124693 := boundary boundary238 sealed238.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed239 : PLift (FullBlock 239 7124693 7152831) := ⟨by decide +kernel⟩

theorem boundary240 : Fc 15430 62914560 = 7152831 := boundary boundary239 sealed239.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed240 : PLift (FullBlock 240 7152831 7180982) := ⟨by decide +kernel⟩

theorem boundary241 : Fc 15430 63176704 = 7180982 := boundary boundary240 sealed240.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed241 : PLift (FullBlock 241 7180982 7209076) := ⟨by decide +kernel⟩

theorem boundary242 : Fc 15430 63438848 = 7209076 := boundary boundary241 sealed241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed242 : PLift (FullBlock 242 7209076 7237140) := ⟨by decide +kernel⟩

theorem boundary243 : Fc 15430 63700992 = 7237140 := boundary boundary242 sealed242.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed243 : PLift (FullBlock 243 7237140 7265207) := ⟨by decide +kernel⟩

theorem boundary244 : Fc 15430 63963136 = 7265207 := boundary boundary243 sealed243.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed244 : PLift (FullBlock 244 7265207 7293292) := ⟨by decide +kernel⟩

theorem boundary245 : Fc 15430 64225280 = 7293292 := boundary boundary244 sealed244.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed245 : PLift (FullBlock 245 7293292 7321547) := ⟨by decide +kernel⟩

theorem boundary246 : Fc 15430 64487424 = 7321547 := boundary boundary245 sealed245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed246 : PLift (FullBlock 246 7321547 7349675) := ⟨by decide +kernel⟩

theorem boundary247 : Fc 15430 64749568 = 7349675 := boundary boundary246 sealed246.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed247 : PLift (FullBlock 247 7349675 7377613) := ⟨by decide +kernel⟩

theorem boundary248 : Fc 15430 65011712 = 7377613 := boundary boundary247 sealed247.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed248 : PLift (FullBlock 248 7377613 7405567) := ⟨by decide +kernel⟩

theorem boundary249 : Fc 15430 65273856 = 7405567 := boundary boundary248 sealed248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed249 : PLift (FullBlock 249 7405567 7433796) := ⟨by decide +kernel⟩

theorem boundary250 : Fc 15430 65536000 = 7433796 := boundary boundary249 sealed249.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed250 : PLift (FullBlock 250 7433796 7461793) := ⟨by decide +kernel⟩

theorem boundary251 : Fc 15430 65798144 = 7461793 := boundary boundary250 sealed250.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed251 : PLift (FullBlock 251 7461793 7489781) := ⟨by decide +kernel⟩

theorem boundary252 : Fc 15430 66060288 = 7489781 := boundary boundary251 sealed251.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed252 : PLift (FullBlock 252 7489781 7517807) := ⟨by decide +kernel⟩

theorem boundary253 : Fc 15430 66322432 = 7517807 := boundary boundary252 sealed252.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed253 : PLift (FullBlock 253 7517807 7545897) := ⟨by decide +kernel⟩

theorem boundary254 : Fc 15430 66584576 = 7545897 := boundary boundary253 sealed253.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed254 : PLift (FullBlock 254 7545897 7573784) := ⟨by decide +kernel⟩

theorem boundary255 : Fc 15430 66846720 = 7573784 := boundary boundary254 sealed254.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed255 : PLift (FullBlock 255 7573784 7601752) := ⟨by decide +kernel⟩

theorem boundary256 : Fc 15430 67108864 = 7601752 := boundary boundary255 sealed255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed256 : PLift (FullBlock 256 7601752 7629826) := ⟨by decide +kernel⟩

theorem boundary257 : Fc 15430 67371008 = 7629826 := boundary boundary256 sealed256.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed257 : PLift (FullBlock 257 7629826 7657903) := ⟨by decide +kernel⟩

theorem boundary258 : Fc 15430 67633152 = 7657903 := boundary boundary257 sealed257.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed258 : PLift (FullBlock 258 7657903 7685773) := ⟨by decide +kernel⟩

theorem boundary259 : Fc 15430 67895296 = 7685773 := boundary boundary258 sealed258.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed259 : PLift (FullBlock 259 7685773 7713684) := ⟨by decide +kernel⟩

theorem boundary260 : Fc 15430 68157440 = 7713684 := boundary boundary259 sealed259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed260 : PLift (FullBlock 260 7713684 7741842) := ⟨by decide +kernel⟩

theorem boundary261 : Fc 15430 68419584 = 7741842 := boundary boundary260 sealed260.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed261 : PLift (FullBlock 261 7741842 7769766) := ⟨by decide +kernel⟩

theorem boundary262 : Fc 15430 68681728 = 7769766 := boundary boundary261 sealed261.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed262 : PLift (FullBlock 262 7769766 7797741) := ⟨by decide +kernel⟩

theorem boundary263 : Fc 15430 68943872 = 7797741 := boundary boundary262 sealed262.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed263 : PLift (FullBlock 263 7797741 7825615) := ⟨by decide +kernel⟩

theorem boundary264 : Fc 15430 69206016 = 7825615 := boundary boundary263 sealed263.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed264 : PLift (FullBlock 264 7825615 7853585) := ⟨by decide +kernel⟩

theorem boundary265 : Fc 15430 69468160 = 7853585 := boundary boundary264 sealed264.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed265 : PLift (FullBlock 265 7853585 7881572) := ⟨by decide +kernel⟩

theorem boundary266 : Fc 15430 69730304 = 7881572 := boundary boundary265 sealed265.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed266 : PLift (FullBlock 266 7881572 7909602) := ⟨by decide +kernel⟩

theorem boundary267 : Fc 15430 69992448 = 7909602 := boundary boundary266 sealed266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed267 : PLift (FullBlock 267 7909602 7937462) := ⟨by decide +kernel⟩

theorem boundary268 : Fc 15430 70254592 = 7937462 := boundary boundary267 sealed267.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed268 : PLift (FullBlock 268 7937462 7965283) := ⟨by decide +kernel⟩

theorem boundary269 : Fc 15430 70516736 = 7965283 := boundary boundary268 sealed268.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed269 : PLift (FullBlock 269 7965283 7993223) := ⟨by decide +kernel⟩

theorem boundary270 : Fc 15430 70778880 = 7993223 := boundary boundary269 sealed269.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed270 : PLift (FullBlock 270 7993223 8021249) := ⟨by decide +kernel⟩

theorem boundary271 : Fc 15430 71041024 = 8021249 := boundary boundary270 sealed270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed271 : PLift (FullBlock 271 8021249 8049232) := ⟨by decide +kernel⟩

theorem boundary272 : Fc 15430 71303168 = 8049232 := boundary boundary271 sealed271.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed272 : PLift (FullBlock 272 8049232 8077242) := ⟨by decide +kernel⟩

theorem boundary273 : Fc 15430 71565312 = 8077242 := boundary boundary272 sealed272.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed273 : PLift (FullBlock 273 8077242 8105212) := ⟨by decide +kernel⟩

theorem boundary274 : Fc 15430 71827456 = 8105212 := boundary boundary273 sealed273.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed274 : PLift (FullBlock 274 8105212 8133165) := ⟨by decide +kernel⟩

theorem boundary275 : Fc 15430 72089600 = 8133165 := boundary boundary274 sealed274.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed275 : PLift (FullBlock 275 8133165 8161133) := ⟨by decide +kernel⟩

theorem boundary276 : Fc 15430 72351744 = 8161133 := boundary boundary275 sealed275.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed276 : PLift (FullBlock 276 8161133 8188825) := ⟨by decide +kernel⟩

theorem boundary277 : Fc 15430 72613888 = 8188825 := boundary boundary276 sealed276.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed277 : PLift (FullBlock 277 8188825 8216798) := ⟨by decide +kernel⟩

theorem boundary278 : Fc 15430 72876032 = 8216798 := boundary boundary277 sealed277.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed278 : PLift (FullBlock 278 8216798 8244761) := ⟨by decide +kernel⟩

theorem boundary279 : Fc 15430 73138176 = 8244761 := boundary boundary278 sealed278.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed279 : PLift (FullBlock 279 8244761 8272627) := ⟨by decide +kernel⟩

theorem boundary280 : Fc 15430 73400320 = 8272627 := boundary boundary279 sealed279.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed280 : PLift (FullBlock 280 8272627 8300529) := ⟨by decide +kernel⟩

theorem boundary281 : Fc 15430 73662464 = 8300529 := boundary boundary280 sealed280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed281 : PLift (FullBlock 281 8300529 8328370) := ⟨by decide +kernel⟩

theorem boundary282 : Fc 15430 73924608 = 8328370 := boundary boundary281 sealed281.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed282 : PLift (FullBlock 282 8328370 8356239) := ⟨by decide +kernel⟩

theorem boundary283 : Fc 15430 74186752 = 8356239 := boundary boundary282 sealed282.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed283 : PLift (FullBlock 283 8356239 8384135) := ⟨by decide +kernel⟩

theorem boundary284 : Fc 15430 74448896 = 8384135 := boundary boundary283 sealed283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed284 : PLift (FullBlock 284 8384135 8411922) := ⟨by decide +kernel⟩

theorem boundary285 : Fc 15430 74711040 = 8411922 := boundary boundary284 sealed284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed285 : PLift (FullBlock 285 8411922 8439779) := ⟨by decide +kernel⟩

theorem boundary286 : Fc 15430 74973184 = 8439779 := boundary boundary285 sealed285.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed286 : PLift (FullBlock 286 8439779 8467566) := ⟨by decide +kernel⟩

theorem boundary287 : Fc 15430 75235328 = 8467566 := boundary boundary286 sealed286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed287 : PLift (FullBlock 287 8467566 8495320) := ⟨by decide +kernel⟩

theorem boundary288 : Fc 15430 75497472 = 8495320 := boundary boundary287 sealed287.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed288 : PLift (FullBlock 288 8495320 8523152) := ⟨by decide +kernel⟩

theorem boundary289 : Fc 15430 75759616 = 8523152 := boundary boundary288 sealed288.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed289 : PLift (FullBlock 289 8523152 8550934) := ⟨by decide +kernel⟩

theorem boundary290 : Fc 15430 76021760 = 8550934 := boundary boundary289 sealed289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed290 : PLift (FullBlock 290 8550934 8578607) := ⟨by decide +kernel⟩

theorem boundary291 : Fc 15430 76283904 = 8578607 := boundary boundary290 sealed290.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed291 : PLift (FullBlock 291 8578607 8606576) := ⟨by decide +kernel⟩

theorem boundary292 : Fc 15430 76546048 = 8606576 := boundary boundary291 sealed291.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed292 : PLift (FullBlock 292 8606576 8634360) := ⟨by decide +kernel⟩

theorem boundary293 : Fc 15430 76808192 = 8634360 := boundary boundary292 sealed292.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed293 : PLift (FullBlock 293 8634360 8662180) := ⟨by decide +kernel⟩

theorem boundary294 : Fc 15430 77070336 = 8662180 := boundary boundary293 sealed293.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed294 : PLift (FullBlock 294 8662180 8690057) := ⟨by decide +kernel⟩

theorem boundary295 : Fc 15430 77332480 = 8690057 := boundary boundary294 sealed294.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed295 : PLift (FullBlock 295 8690057 8717823) := ⟨by decide +kernel⟩

theorem boundary296 : Fc 15430 77594624 = 8717823 := boundary boundary295 sealed295.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed296 : PLift (FullBlock 296 8717823 8745645) := ⟨by decide +kernel⟩

theorem boundary297 : Fc 15430 77856768 = 8745645 := boundary boundary296 sealed296.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed297 : PLift (FullBlock 297 8745645 8773450) := ⟨by decide +kernel⟩

theorem boundary298 : Fc 15430 78118912 = 8773450 := boundary boundary297 sealed297.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed298 : PLift (FullBlock 298 8773450 8801268) := ⟨by decide +kernel⟩

theorem boundary299 : Fc 15430 78381056 = 8801268 := boundary boundary298 sealed298.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed299 : PLift (FullBlock 299 8801268 8829048) := ⟨by decide +kernel⟩

theorem boundary300 : Fc 15430 78643200 = 8829048 := boundary boundary299 sealed299.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed300 : PLift (FullBlock 300 8829048 8856791) := ⟨by decide +kernel⟩

theorem boundary301 : Fc 15430 78905344 = 8856791 := boundary boundary300 sealed300.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed301 : PLift (FullBlock 301 8856791 8884557) := ⟨by decide +kernel⟩

theorem boundary302 : Fc 15430 79167488 = 8884557 := boundary boundary301 sealed301.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed302 : PLift (FullBlock 302 8884557 8912165) := ⟨by decide +kernel⟩

theorem boundary303 : Fc 15430 79429632 = 8912165 := boundary boundary302 sealed302.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed303 : PLift (FullBlock 303 8912165 8939999) := ⟨by decide +kernel⟩

theorem boundary304 : Fc 15430 79691776 = 8939999 := boundary boundary303 sealed303.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed304 : PLift (FullBlock 304 8939999 8967769) := ⟨by decide +kernel⟩

theorem boundary305 : Fc 15430 79953920 = 8967769 := boundary boundary304 sealed304.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed305 : PLift (FullBlock 305 8967769 8995520) := ⟨by decide +kernel⟩

theorem boundary306 : Fc 15430 80216064 = 8995520 := boundary boundary305 sealed305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed306 : PLift (FullBlock 306 8995520 9023431) := ⟨by decide +kernel⟩

theorem boundary307 : Fc 15430 80478208 = 9023431 := boundary boundary306 sealed306.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed307 : PLift (FullBlock 307 9023431 9050999) := ⟨by decide +kernel⟩

theorem boundary308 : Fc 15430 80740352 = 9050999 := boundary boundary307 sealed307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed308 : PLift (FullBlock 308 9050999 9078693) := ⟨by decide +kernel⟩

theorem boundary309 : Fc 15430 81002496 = 9078693 := boundary boundary308 sealed308.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed309 : PLift (FullBlock 309 9078693 9106420) := ⟨by decide +kernel⟩

theorem boundary310 : Fc 15430 81264640 = 9106420 := boundary boundary309 sealed309.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed310 : PLift (FullBlock 310 9106420 9134172) := ⟨by decide +kernel⟩

theorem boundary311 : Fc 15430 81526784 = 9134172 := boundary boundary310 sealed310.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed311 : PLift (FullBlock 311 9134172 9162030) := ⟨by decide +kernel⟩

theorem boundary312 : Fc 15430 81788928 = 9162030 := boundary boundary311 sealed311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed312 : PLift (FullBlock 312 9162030 9189749) := ⟨by decide +kernel⟩

theorem boundary313 : Fc 15430 82051072 = 9189749 := boundary boundary312 sealed312.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed313 : PLift (FullBlock 313 9189749 9217470) := ⟨by decide +kernel⟩

theorem boundary314 : Fc 15430 82313216 = 9217470 := boundary boundary313 sealed313.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed314 : PLift (FullBlock 314 9217470 9245107) := ⟨by decide +kernel⟩

theorem boundary315 : Fc 15430 82575360 = 9245107 := boundary boundary314 sealed314.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed315 : PLift (FullBlock 315 9245107 9272655) := ⟨by decide +kernel⟩

theorem boundary316 : Fc 15430 82837504 = 9272655 := boundary boundary315 sealed315.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed316 : PLift (FullBlock 316 9272655 9300346) := ⟨by decide +kernel⟩

theorem boundary317 : Fc 15430 83099648 = 9300346 := boundary boundary316 sealed316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed317 : PLift (FullBlock 317 9300346 9328168) := ⟨by decide +kernel⟩

theorem boundary318 : Fc 15430 83361792 = 9328168 := boundary boundary317 sealed317.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed318 : PLift (FullBlock 318 9328168 9355886) := ⟨by decide +kernel⟩

theorem boundary319 : Fc 15430 83623936 = 9355886 := boundary boundary318 sealed318.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed319 : PLift (FullBlock 319 9355886 9383599) := ⟨by decide +kernel⟩

theorem boundary320 : Fc 15430 83886080 = 9383599 := boundary boundary319 sealed319.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed320 : PLift (FullBlock 320 9383599 9411264) := ⟨by decide +kernel⟩

theorem boundary321 : Fc 15430 84148224 = 9411264 := boundary boundary320 sealed320.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed321 : PLift (FullBlock 321 9411264 9438930) := ⟨by decide +kernel⟩

theorem boundary322 : Fc 15430 84410368 = 9438930 := boundary boundary321 sealed321.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed322 : PLift (FullBlock 322 9438930 9466651) := ⟨by decide +kernel⟩

theorem boundary323 : Fc 15430 84672512 = 9466651 := boundary boundary322 sealed322.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed323 : PLift (FullBlock 323 9466651 9494420) := ⟨by decide +kernel⟩

theorem boundary324 : Fc 15430 84934656 = 9494420 := boundary boundary323 sealed323.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed324 : PLift (FullBlock 324 9494420 9522131) := ⟨by decide +kernel⟩

theorem boundary325 : Fc 15430 85196800 = 9522131 := boundary boundary324 sealed324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed325 : PLift (FullBlock 325 9522131 9549691) := ⟨by decide +kernel⟩

theorem boundary326 : Fc 15430 85458944 = 9549691 := boundary boundary325 sealed325.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed326 : PLift (FullBlock 326 9549691 9577512) := ⟨by decide +kernel⟩

theorem boundary327 : Fc 15430 85721088 = 9577512 := boundary boundary326 sealed326.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed327 : PLift (FullBlock 327 9577512 9605142) := ⟨by decide +kernel⟩

theorem boundary328 : Fc 15430 85983232 = 9605142 := boundary boundary327 sealed327.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed328 : PLift (FullBlock 328 9605142 9632780) := ⟨by decide +kernel⟩

theorem boundary329 : Fc 15430 86245376 = 9632780 := boundary boundary328 sealed328.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed329 : PLift (FullBlock 329 9632780 9660402) := ⟨by decide +kernel⟩

theorem boundary330 : Fc 15430 86507520 = 9660402 := boundary boundary329 sealed329.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed330 : PLift (FullBlock 330 9660402 9688130) := ⟨by decide +kernel⟩

theorem boundary331 : Fc 15430 86769664 = 9688130 := boundary boundary330 sealed330.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed331 : PLift (FullBlock 331 9688130 9715772) := ⟨by decide +kernel⟩

theorem boundary332 : Fc 15430 87031808 = 9715772 := boundary boundary331 sealed331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed332 : PLift (FullBlock 332 9715772 9743325) := ⟨by decide +kernel⟩

theorem boundary333 : Fc 15430 87293952 = 9743325 := boundary boundary332 sealed332.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed333 : PLift (FullBlock 333 9743325 9770879) := ⟨by decide +kernel⟩

theorem boundary334 : Fc 15430 87556096 = 9770879 := boundary boundary333 sealed333.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed334 : PLift (FullBlock 334 9770879 9798615) := ⟨by decide +kernel⟩

theorem boundary335 : Fc 15430 87818240 = 9798615 := boundary boundary334 sealed334.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed335 : PLift (FullBlock 335 9798615 9826228) := ⟨by decide +kernel⟩

theorem boundary336 : Fc 15430 88080384 = 9826228 := boundary boundary335 sealed335.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed336 : PLift (FullBlock 336 9826228 9853798) := ⟨by decide +kernel⟩

theorem boundary337 : Fc 15430 88342528 = 9853798 := boundary boundary336 sealed336.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed337 : PLift (FullBlock 337 9853798 9881556) := ⟨by decide +kernel⟩

theorem boundary338 : Fc 15430 88604672 = 9881556 := boundary boundary337 sealed337.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed338 : PLift (FullBlock 338 9881556 9909116) := ⟨by decide +kernel⟩

theorem boundary339 : Fc 15430 88866816 = 9909116 := boundary boundary338 sealed338.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed339 : PLift (FullBlock 339 9909116 9936882) := ⟨by decide +kernel⟩

theorem boundary340 : Fc 15430 89128960 = 9936882 := boundary boundary339 sealed339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed340 : PLift (FullBlock 340 9936882 9964330) := ⟨by decide +kernel⟩

theorem boundary341 : Fc 15430 89391104 = 9964330 := boundary boundary340 sealed340.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed341 : PLift (FullBlock 341 9964330 9991935) := ⟨by decide +kernel⟩

theorem boundary342 : Fc 15430 89653248 = 9991935 := boundary boundary341 sealed341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed342 : PLift (FullBlock 342 9991935 10019714) := ⟨by decide +kernel⟩

theorem boundary343 : Fc 15430 89915392 = 10019714 := boundary boundary342 sealed342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed343 : PLift (FullBlock 343 10019714 10047236) := ⟨by decide +kernel⟩

theorem boundary344 : Fc 15430 90177536 = 10047236 := boundary boundary343 sealed343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed344 : PLift (FullBlock 344 10047236 10074683) := ⟨by decide +kernel⟩

theorem boundary345 : Fc 15430 90439680 = 10074683 := boundary boundary344 sealed344.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed345 : PLift (FullBlock 345 10074683 10102173) := ⟨by decide +kernel⟩

theorem boundary346 : Fc 15430 90701824 = 10102173 := boundary boundary345 sealed345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed346 : PLift (FullBlock 346 10102173 10129696) := ⟨by decide +kernel⟩

theorem boundary347 : Fc 15430 90963968 = 10129696 := boundary boundary346 sealed346.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed347 : PLift (FullBlock 347 10129696 10157141) := ⟨by decide +kernel⟩

theorem boundary348 : Fc 15430 91226112 = 10157141 := boundary boundary347 sealed347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed348 : PLift (FullBlock 348 10157141 10184574) := ⟨by decide +kernel⟩

theorem boundary349 : Fc 15430 91488256 = 10184574 := boundary boundary348 sealed348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed349 : PLift (FullBlock 349 10184574 10212138) := ⟨by decide +kernel⟩

theorem boundary350 : Fc 15430 91750400 = 10212138 := boundary boundary349 sealed349.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed350 : PLift (FullBlock 350 10212138 10239759) := ⟨by decide +kernel⟩

theorem boundary351 : Fc 15430 92012544 = 10239759 := boundary boundary350 sealed350.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed351 : PLift (FullBlock 351 10239759 10267410) := ⟨by decide +kernel⟩

theorem boundary352 : Fc 15430 92274688 = 10267410 := boundary boundary351 sealed351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed352 : PLift (FullBlock 352 10267410 10294992) := ⟨by decide +kernel⟩

theorem boundary353 : Fc 15430 92536832 = 10294992 := boundary boundary352 sealed352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed353 : PLift (FullBlock 353 10294992 10322621) := ⟨by decide +kernel⟩

theorem boundary354 : Fc 15430 92798976 = 10322621 := boundary boundary353 sealed353.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed354 : PLift (FullBlock 354 10322621 10350134) := ⟨by decide +kernel⟩

theorem boundary355 : Fc 15430 93061120 = 10350134 := boundary boundary354 sealed354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed355 : PLift (FullBlock 355 10350134 10377688) := ⟨by decide +kernel⟩

theorem boundary356 : Fc 15430 93323264 = 10377688 := boundary boundary355 sealed355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed356 : PLift (FullBlock 356 10377688 10405174) := ⟨by decide +kernel⟩

theorem boundary357 : Fc 15430 93585408 = 10405174 := boundary boundary356 sealed356.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed357 : PLift (FullBlock 357 10405174 10432713) := ⟨by decide +kernel⟩

theorem boundary358 : Fc 15430 93847552 = 10432713 := boundary boundary357 sealed357.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed358 : PLift (FullBlock 358 10432713 10460261) := ⟨by decide +kernel⟩

theorem boundary359 : Fc 15430 94109696 = 10460261 := boundary boundary358 sealed358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed359 : PLift (FullBlock 359 10460261 10487679) := ⟨by decide +kernel⟩

theorem boundary360 : Fc 15430 94371840 = 10487679 := boundary boundary359 sealed359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed360 : PLift (FullBlock 360 10487679 10515269) := ⟨by decide +kernel⟩

theorem boundary361 : Fc 15430 94633984 = 10515269 := boundary boundary360 sealed360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed361 : PLift (FullBlock 361 10515269 10542707) := ⟨by decide +kernel⟩

theorem boundary362 : Fc 15430 94896128 = 10542707 := boundary boundary361 sealed361.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed362 : PLift (FullBlock 362 10542707 10570290) := ⟨by decide +kernel⟩

theorem boundary363 : Fc 15430 95158272 = 10570290 := boundary boundary362 sealed362.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed363 : PLift (FullBlock 363 10570290 10597718) := ⟨by decide +kernel⟩

theorem boundary364 : Fc 15430 95420416 = 10597718 := boundary boundary363 sealed363.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed364 : PLift (FullBlock 364 10597718 10625108) := ⟨by decide +kernel⟩

theorem boundary365 : Fc 15430 95682560 = 10625108 := boundary boundary364 sealed364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed365 : PLift (FullBlock 365 10625108 10652429) := ⟨by decide +kernel⟩

theorem boundary366 : Fc 15430 95944704 = 10652429 := boundary boundary365 sealed365.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed366 : PLift (FullBlock 366 10652429 10679955) := ⟨by decide +kernel⟩

theorem boundary367 : Fc 15430 96206848 = 10679955 := boundary boundary366 sealed366.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed367 : PLift (FullBlock 367 10679955 10707474) := ⟨by decide +kernel⟩

theorem boundary368 : Fc 15430 96468992 = 10707474 := boundary boundary367 sealed367.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed368 : PLift (FullBlock 368 10707474 10734885) := ⟨by decide +kernel⟩

theorem boundary369 : Fc 15430 96731136 = 10734885 := boundary boundary368 sealed368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed369 : PLift (FullBlock 369 10734885 10762537) := ⟨by decide +kernel⟩

theorem boundary370 : Fc 15430 96993280 = 10762537 := boundary boundary369 sealed369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed370 : PLift (FullBlock 370 10762537 10790050) := ⟨by decide +kernel⟩

theorem boundary371 : Fc 15430 97255424 = 10790050 := boundary boundary370 sealed370.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed371 : PLift (FullBlock 371 10790050 10817625) := ⟨by decide +kernel⟩

theorem boundary372 : Fc 15430 97517568 = 10817625 := boundary boundary371 sealed371.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed372 : PLift (FullBlock 372 10817625 10845003) := ⟨by decide +kernel⟩

theorem boundary373 : Fc 15430 97779712 = 10845003 := boundary boundary372 sealed372.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed373 : PLift (FullBlock 373 10845003 10872485) := ⟨by decide +kernel⟩

theorem boundary374 : Fc 15430 98041856 = 10872485 := boundary boundary373 sealed373.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed374 : PLift (FullBlock 374 10872485 10899790) := ⟨by decide +kernel⟩

theorem boundary375 : Fc 15430 98304000 = 10899790 := boundary boundary374 sealed374.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed375 : PLift (FullBlock 375 10899790 10927200) := ⟨by decide +kernel⟩

theorem boundary376 : Fc 15430 98566144 = 10927200 := boundary boundary375 sealed375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed376 : PLift (FullBlock 376 10927200 10954546) := ⟨by decide +kernel⟩

theorem boundary377 : Fc 15430 98828288 = 10954546 := boundary boundary376 sealed376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed377 : PLift (FullBlock 377 10954546 10981834) := ⟨by decide +kernel⟩

theorem boundary378 : Fc 15430 99090432 = 10981834 := boundary boundary377 sealed377.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed378 : PLift (FullBlock 378 10981834 11009434) := ⟨by decide +kernel⟩

theorem boundary379 : Fc 15430 99352576 = 11009434 := boundary boundary378 sealed378.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed379 : PLift (FullBlock 379 11009434 11036754) := ⟨by decide +kernel⟩

theorem boundary380 : Fc 15430 99614720 = 11036754 := boundary boundary379 sealed379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed380 : PLift (FullBlock 380 11036754 11064206) := ⟨by decide +kernel⟩

theorem boundary381 : Fc 15430 99876864 = 11064206 := boundary boundary380 sealed380.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed381 : PLift (FullBlock 381 11064206 11091820) := ⟨by decide +kernel⟩

theorem boundary382 : Fc 15430 100139008 = 11091820 := boundary boundary381 sealed381.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed382 : PLift (FullBlock 382 11091820 11119164) := ⟨by decide +kernel⟩

theorem boundary383 : Fc 15430 100401152 = 11119164 := boundary boundary382 sealed382.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed383 : PLift (FullBlock 383 11119164 11146579) := ⟨by decide +kernel⟩

theorem boundary384 : Fc 15430 100663296 = 11146579 := boundary boundary383 sealed383.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed384 : PLift (FullBlock 384 11146579 11173991) := ⟨by decide +kernel⟩

theorem boundary385 : Fc 15430 100925440 = 11173991 := boundary boundary384 sealed384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed385 : PLift (FullBlock 385 11173991 11201432) := ⟨by decide +kernel⟩

theorem boundary386 : Fc 15430 101187584 = 11201432 := boundary boundary385 sealed385.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed386 : PLift (FullBlock 386 11201432 11228788) := ⟨by decide +kernel⟩

theorem boundary387 : Fc 15430 101449728 = 11228788 := boundary boundary386 sealed386.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed387 : PLift (FullBlock 387 11228788 11256254) := ⟨by decide +kernel⟩

theorem boundary388 : Fc 15430 101711872 = 11256254 := boundary boundary387 sealed387.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed388 : PLift (FullBlock 388 11256254 11283643) := ⟨by decide +kernel⟩

theorem boundary389 : Fc 15430 101974016 = 11283643 := boundary boundary388 sealed388.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed389 : PLift (FullBlock 389 11283643 11311015) := ⟨by decide +kernel⟩

theorem boundary390 : Fc 15430 102236160 = 11311015 := boundary boundary389 sealed389.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed390 : PLift (FullBlock 390 11311015 11338479) := ⟨by decide +kernel⟩

theorem boundary391 : Fc 15430 102498304 = 11338479 := boundary boundary390 sealed390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed391 : PLift (FullBlock 391 11338479 11365851) := ⟨by decide +kernel⟩

theorem boundary392 : Fc 15430 102760448 = 11365851 := boundary boundary391 sealed391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed392 : PLift (FullBlock 392 11365851 11393187) := ⟨by decide +kernel⟩

theorem boundary393 : Fc 15430 103022592 = 11393187 := boundary boundary392 sealed392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed393 : PLift (FullBlock 393 11393187 11420586) := ⟨by decide +kernel⟩

theorem boundary394 : Fc 15430 103284736 = 11420586 := boundary boundary393 sealed393.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed394 : PLift (FullBlock 394 11420586 11447988) := ⟨by decide +kernel⟩

theorem boundary395 : Fc 15430 103546880 = 11447988 := boundary boundary394 sealed394.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed395 : PLift (FullBlock 395 11447988 11475437) := ⟨by decide +kernel⟩

theorem boundary396 : Fc 15430 103809024 = 11475437 := boundary boundary395 sealed395.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed396 : PLift (FullBlock 396 11475437 11502793) := ⟨by decide +kernel⟩

theorem boundary397 : Fc 15430 104071168 = 11502793 := boundary boundary396 sealed396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed397 : PLift (FullBlock 397 11502793 11530086) := ⟨by decide +kernel⟩

theorem boundary398 : Fc 15430 104333312 = 11530086 := boundary boundary397 sealed397.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed398 : PLift (FullBlock 398 11530086 11557422) := ⟨by decide +kernel⟩

theorem boundary399 : Fc 15430 104595456 = 11557422 := boundary boundary398 sealed398.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed399 : PLift (FullBlock 399 11557422 11584957) := ⟨by decide +kernel⟩

theorem boundary400 : Fc 15430 104857600 = 11584957 := boundary boundary399 sealed399.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed400 : PLift (FullBlock 400 11584957 11612284) := ⟨by decide +kernel⟩

theorem boundary401 : Fc 15430 105119744 = 11612284 := boundary boundary400 sealed400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed401 : PLift (FullBlock 401 11612284 11639542) := ⟨by decide +kernel⟩

theorem boundary402 : Fc 15430 105381888 = 11639542 := boundary boundary401 sealed401.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed402 : PLift (FullBlock 402 11639542 11666904) := ⟨by decide +kernel⟩

theorem boundary403 : Fc 15430 105644032 = 11666904 := boundary boundary402 sealed402.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed403 : PLift (FullBlock 403 11666904 11694301) := ⟨by decide +kernel⟩

theorem boundary404 : Fc 15430 105906176 = 11694301 := boundary boundary403 sealed403.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed404 : PLift (FullBlock 404 11694301 11721605) := ⟨by decide +kernel⟩

theorem boundary405 : Fc 15430 106168320 = 11721605 := boundary boundary404 sealed404.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed405 : PLift (FullBlock 405 11721605 11748854) := ⟨by decide +kernel⟩

theorem boundary406 : Fc 15430 106430464 = 11748854 := boundary boundary405 sealed405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed406 : PLift (FullBlock 406 11748854 11776287) := ⟨by decide +kernel⟩

theorem boundary407 : Fc 15430 106692608 = 11776287 := boundary boundary406 sealed406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed407 : PLift (FullBlock 407 11776287 11803471) := ⟨by decide +kernel⟩

theorem boundary408 : Fc 15430 106954752 = 11803471 := boundary boundary407 sealed407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed408 : PLift (FullBlock 408 11803471 11830775) := ⟨by decide +kernel⟩

theorem boundary409 : Fc 15430 107216896 = 11830775 := boundary boundary408 sealed408.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed409 : PLift (FullBlock 409 11830775 11858282) := ⟨by decide +kernel⟩

theorem boundary410 : Fc 15430 107479040 = 11858282 := boundary boundary409 sealed409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed410 : PLift (FullBlock 410 11858282 11885642) := ⟨by decide +kernel⟩

theorem boundary411 : Fc 15430 107741184 = 11885642 := boundary boundary410 sealed410.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed411 : PLift (FullBlock 411 11885642 11912933) := ⟨by decide +kernel⟩

theorem boundary412 : Fc 15430 108003328 = 11912933 := boundary boundary411 sealed411.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed412 : PLift (FullBlock 412 11912933 11940276) := ⟨by decide +kernel⟩

theorem boundary413 : Fc 15430 108265472 = 11940276 := boundary boundary412 sealed412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed413 : PLift (FullBlock 413 11940276 11967465) := ⟨by decide +kernel⟩

theorem boundary414 : Fc 15430 108527616 = 11967465 := boundary boundary413 sealed413.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed414 : PLift (FullBlock 414 11967465 11994820) := ⟨by decide +kernel⟩

theorem boundary415 : Fc 15430 108789760 = 11994820 := boundary boundary414 sealed414.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed415 : PLift (FullBlock 415 11994820 12022089) := ⟨by decide +kernel⟩

theorem boundary416 : Fc 15430 109051904 = 12022089 := boundary boundary415 sealed415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed416 : PLift (FullBlock 416 12022089 12049350) := ⟨by decide +kernel⟩

theorem boundary417 : Fc 15430 109314048 = 12049350 := boundary boundary416 sealed416.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed417 : PLift (FullBlock 417 12049350 12076678) := ⟨by decide +kernel⟩

theorem boundary418 : Fc 15430 109576192 = 12076678 := boundary boundary417 sealed417.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed418 : PLift (FullBlock 418 12076678 12103958) := ⟨by decide +kernel⟩

theorem boundary419 : Fc 15430 109838336 = 12103958 := boundary boundary418 sealed418.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed419 : PLift (FullBlock 419 12103958 12131198) := ⟨by decide +kernel⟩

theorem boundary420 : Fc 15430 110100480 = 12131198 := boundary boundary419 sealed419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed420 : PLift (FullBlock 420 12131198 12158424) := ⟨by decide +kernel⟩

theorem boundary421 : Fc 15430 110362624 = 12158424 := boundary boundary420 sealed420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed421 : PLift (FullBlock 421 12158424 12185723) := ⟨by decide +kernel⟩

theorem boundary422 : Fc 15430 110624768 = 12185723 := boundary boundary421 sealed421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed422 : PLift (FullBlock 422 12185723 12212990) := ⟨by decide +kernel⟩

theorem boundary423 : Fc 15430 110886912 = 12212990 := boundary boundary422 sealed422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed423 : PLift (FullBlock 423 12212990 12240390) := ⟨by decide +kernel⟩

theorem boundary424 : Fc 15430 111149056 = 12240390 := boundary boundary423 sealed423.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed424 : PLift (FullBlock 424 12240390 12267636) := ⟨by decide +kernel⟩

theorem boundary425 : Fc 15430 111411200 = 12267636 := boundary boundary424 sealed424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed425 : PLift (FullBlock 425 12267636 12295030) := ⟨by decide +kernel⟩

theorem boundary426 : Fc 15430 111673344 = 12295030 := boundary boundary425 sealed425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed426 : PLift (FullBlock 426 12295030 12322329) := ⟨by decide +kernel⟩

theorem boundary427 : Fc 15430 111935488 = 12322329 := boundary boundary426 sealed426.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed427 : PLift (FullBlock 427 12322329 12349693) := ⟨by decide +kernel⟩

theorem boundary428 : Fc 15430 112197632 = 12349693 := boundary boundary427 sealed427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed428 : PLift (FullBlock 428 12349693 12376836) := ⟨by decide +kernel⟩

theorem boundary429 : Fc 15430 112459776 = 12376836 := boundary boundary428 sealed428.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed429 : PLift (FullBlock 429 12376836 12404042) := ⟨by decide +kernel⟩

theorem boundary430 : Fc 15430 112721920 = 12404042 := boundary boundary429 sealed429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed430 : PLift (FullBlock 430 12404042 12431290) := ⟨by decide +kernel⟩

theorem boundary431 : Fc 15430 112984064 = 12431290 := boundary boundary430 sealed430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed431 : PLift (FullBlock 431 12431290 12458576) := ⟨by decide +kernel⟩

theorem boundary432 : Fc 15430 113246208 = 12458576 := boundary boundary431 sealed431.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed432 : PLift (FullBlock 432 12458576 12485830) := ⟨by decide +kernel⟩

theorem boundary433 : Fc 15430 113508352 = 12485830 := boundary boundary432 sealed432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed433 : PLift (FullBlock 433 12485830 12513087) := ⟨by decide +kernel⟩

theorem boundary434 : Fc 15430 113770496 = 12513087 := boundary boundary433 sealed433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed434 : PLift (FullBlock 434 12513087 12540113) := ⟨by decide +kernel⟩

theorem boundary435 : Fc 15430 114032640 = 12540113 := boundary boundary434 sealed434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed435 : PLift (FullBlock 435 12540113 12567430) := ⟨by decide +kernel⟩

theorem boundary436 : Fc 15430 114294784 = 12567430 := boundary boundary435 sealed435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed436 : PLift (FullBlock 436 12567430 12594767) := ⟨by decide +kernel⟩

theorem boundary437 : Fc 15430 114556928 = 12594767 := boundary boundary436 sealed436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed437 : PLift (FullBlock 437 12594767 12621856) := ⟨by decide +kernel⟩

theorem boundary438 : Fc 15430 114819072 = 12621856 := boundary boundary437 sealed437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed438 : PLift (FullBlock 438 12621856 12649193) := ⟨by decide +kernel⟩

theorem boundary439 : Fc 15430 115081216 = 12649193 := boundary boundary438 sealed438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed439 : PLift (FullBlock 439 12649193 12676505) := ⟨by decide +kernel⟩

theorem boundary440 : Fc 15430 115343360 = 12676505 := boundary boundary439 sealed439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed440 : PLift (FullBlock 440 12676505 12703738) := ⟨by decide +kernel⟩

theorem boundary441 : Fc 15430 115605504 = 12703738 := boundary boundary440 sealed440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed441 : PLift (FullBlock 441 12703738 12731021) := ⟨by decide +kernel⟩

theorem boundary442 : Fc 15430 115867648 = 12731021 := boundary boundary441 sealed441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed442 : PLift (FullBlock 442 12731021 12758182) := ⟨by decide +kernel⟩

theorem boundary443 : Fc 15430 116129792 = 12758182 := boundary boundary442 sealed442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed443 : PLift (FullBlock 443 12758182 12785363) := ⟨by decide +kernel⟩

theorem boundary444 : Fc 15430 116391936 = 12785363 := boundary boundary443 sealed443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed444 : PLift (FullBlock 444 12785363 12812452) := ⟨by decide +kernel⟩

theorem boundary445 : Fc 15430 116654080 = 12812452 := boundary boundary444 sealed444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed445 : PLift (FullBlock 445 12812452 12839570) := ⟨by decide +kernel⟩

theorem boundary446 : Fc 15430 116916224 = 12839570 := boundary boundary445 sealed445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed446 : PLift (FullBlock 446 12839570 12866704) := ⟨by decide +kernel⟩

theorem boundary447 : Fc 15430 117178368 = 12866704 := boundary boundary446 sealed446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed447 : PLift (FullBlock 447 12866704 12894054) := ⟨by decide +kernel⟩

theorem boundary448 : Fc 15430 117440512 = 12894054 := boundary boundary447 sealed447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed448 : PLift (FullBlock 448 12894054 12921333) := ⟨by decide +kernel⟩

theorem boundary449 : Fc 15430 117702656 = 12921333 := boundary boundary448 sealed448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed449 : PLift (FullBlock 449 12921333 12948440) := ⟨by decide +kernel⟩

theorem boundary450 : Fc 15430 117964800 = 12948440 := boundary boundary449 sealed449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed450 : PLift (FullBlock 450 12948440 12975657) := ⟨by decide +kernel⟩

theorem boundary451 : Fc 15430 118226944 = 12975657 := boundary boundary450 sealed450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed451 : PLift (FullBlock 451 12975657 13002980) := ⟨by decide +kernel⟩

theorem boundary452 : Fc 15430 118489088 = 13002980 := boundary boundary451 sealed451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed452 : PLift (FullBlock 452 13002980 13030161) := ⟨by decide +kernel⟩

theorem boundary453 : Fc 15430 118751232 = 13030161 := boundary boundary452 sealed452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed453 : PLift (FullBlock 453 13030161 13057513) := ⟨by decide +kernel⟩

theorem boundary454 : Fc 15430 119013376 = 13057513 := boundary boundary453 sealed453.down

end W854.SingleRank18

namespace W854.LastRank19
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 24298 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (24299 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (24299-1) = 2700 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 24299 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 24299 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 24299 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 24299 ≤ arg := by decide) (upper : arg - 1 < 24299^2 := by decide)
    (count : f + 2700 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 24299 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 24299) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 24299 119013376 = 13056615 := by
  have old : Nat.primeCounting' 238026753 = 13059314 :=
    strictRank (k := 15430) (arg := 238026753) (r := 13057513) (n := 1802)
      (by decide) (by decide) (by decide) (by decide) W854.SingleRank18.boundary454 W854.SingleRank18.basePrimes
  have fresh : Nat.primeCounting' 238026753 = Fc 24299 119013376 + 2700 - 1 :=
    strictRank (k := 24299) (arg := 238026753) (r := Fc 24299 119013376) (n := 2700)
      (by decide) (by decide) (by decide) (by decide) rfl basePrimes
  omega

private abbrev FullBlock (i base total : ℕ) := Checked (119013376 + i * 262144) base [(262144,total)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed0 : PLift (FullBlock 0 13056615 13083829) := ⟨by decide +kernel⟩

theorem boundary1 : Fc 24299 119275520 = 13083829 := boundary boundary0 sealed0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed1 : PLift (FullBlock 1 13083829 13110952) := ⟨by decide +kernel⟩

theorem boundary2 : Fc 24299 119537664 = 13110952 := boundary boundary1 sealed1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed2 : PLift (FullBlock 2 13110952 13138139) := ⟨by decide +kernel⟩

theorem boundary3 : Fc 24299 119799808 = 13138139 := boundary boundary2 sealed2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed3 : PLift (FullBlock 3 13138139 13165316) := ⟨by decide +kernel⟩

theorem boundary4 : Fc 24299 120061952 = 13165316 := boundary boundary3 sealed3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed4 : PLift (FullBlock 4 13165316 13192619) := ⟨by decide +kernel⟩

theorem boundary5 : Fc 24299 120324096 = 13192619 := boundary boundary4 sealed4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed5 : PLift (FullBlock 5 13192619 13219802) := ⟨by decide +kernel⟩

theorem boundary6 : Fc 24299 120586240 = 13219802 := boundary boundary5 sealed5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed6 : PLift (FullBlock 6 13219802 13246881) := ⟨by decide +kernel⟩

theorem boundary7 : Fc 24299 120848384 = 13246881 := boundary boundary6 sealed6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed7 : PLift (FullBlock 7 13246881 13274019) := ⟨by decide +kernel⟩

theorem boundary8 : Fc 24299 121110528 = 13274019 := boundary boundary7 sealed7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed8 : PLift (FullBlock 8 13274019 13301009) := ⟨by decide +kernel⟩

theorem boundary9 : Fc 24299 121372672 = 13301009 := boundary boundary8 sealed8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed9 : PLift (FullBlock 9 13301009 13328218) := ⟨by decide +kernel⟩

theorem boundary10 : Fc 24299 121634816 = 13328218 := boundary boundary9 sealed9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed10 : PLift (FullBlock 10 13328218 13355270) := ⟨by decide +kernel⟩

theorem boundary11 : Fc 24299 121896960 = 13355270 := boundary boundary10 sealed10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed11 : PLift (FullBlock 11 13355270 13382387) := ⟨by decide +kernel⟩

theorem boundary12 : Fc 24299 122159104 = 13382387 := boundary boundary11 sealed11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed12 : PLift (FullBlock 12 13382387 13409776) := ⟨by decide +kernel⟩

theorem boundary13 : Fc 24299 122421248 = 13409776 := boundary boundary12 sealed12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed13 : PLift (FullBlock 13 13409776 13436984) := ⟨by decide +kernel⟩

theorem boundary14 : Fc 24299 122683392 = 13436984 := boundary boundary13 sealed13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed14 : PLift (FullBlock 14 13436984 13464093) := ⟨by decide +kernel⟩

theorem boundary15 : Fc 24299 122945536 = 13464093 := boundary boundary14 sealed14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed15 : PLift (FullBlock 15 13464093 13491086) := ⟨by decide +kernel⟩

theorem boundary16 : Fc 24299 123207680 = 13491086 := boundary boundary15 sealed15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed16 : PLift (FullBlock 16 13491086 13518277) := ⟨by decide +kernel⟩

theorem boundary17 : Fc 24299 123469824 = 13518277 := boundary boundary16 sealed16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed17 : PLift (FullBlock 17 13518277 13545382) := ⟨by decide +kernel⟩

theorem boundary18 : Fc 24299 123731968 = 13545382 := boundary boundary17 sealed17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed18 : PLift (FullBlock 18 13545382 13572447) := ⟨by decide +kernel⟩

theorem boundary19 : Fc 24299 123994112 = 13572447 := boundary boundary18 sealed18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed19 : PLift (FullBlock 19 13572447 13599667) := ⟨by decide +kernel⟩

theorem boundary20 : Fc 24299 124256256 = 13599667 := boundary boundary19 sealed19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed20 : PLift (FullBlock 20 13599667 13626772) := ⟨by decide +kernel⟩

theorem boundary21 : Fc 24299 124518400 = 13626772 := boundary boundary20 sealed20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed21 : PLift (FullBlock 21 13626772 13653946) := ⟨by decide +kernel⟩

theorem boundary22 : Fc 24299 124780544 = 13653946 := boundary boundary21 sealed21.down

def q22 : List (ℕ × ℕ) := [(203691,13675015),(262144,13680992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed22 : PLift (Checked 124780544 13653946 q22) := ⟨by decide +kernel⟩

theorem boundary23 : Fc 24299 125042688 = 13680992 := boundary boundary22 sealed22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed23 : PLift (FullBlock 23 13680992 13708152) := ⟨by decide +kernel⟩

theorem boundary24 : Fc 24299 125304832 = 13708152 := boundary boundary23 sealed23.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed24 : PLift (FullBlock 24 13708152 13735305) := ⟨by decide +kernel⟩

theorem boundary25 : Fc 24299 125566976 = 13735305 := boundary boundary24 sealed24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed25 : PLift (FullBlock 25 13735305 13762474) := ⟨by decide +kernel⟩

theorem boundary26 : Fc 24299 125829120 = 13762474 := boundary boundary25 sealed25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed26 : PLift (FullBlock 26 13762474 13789462) := ⟨by decide +kernel⟩

theorem boundary27 : Fc 24299 126091264 = 13789462 := boundary boundary26 sealed26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed27 : PLift (FullBlock 27 13789462 13816523) := ⟨by decide +kernel⟩

theorem boundary28 : Fc 24299 126353408 = 13816523 := boundary boundary27 sealed27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed28 : PLift (FullBlock 28 13816523 13843573) := ⟨by decide +kernel⟩

theorem boundary29 : Fc 24299 126615552 = 13843573 := boundary boundary28 sealed28.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed29 : PLift (FullBlock 29 13843573 13870672) := ⟨by decide +kernel⟩

theorem boundary30 : Fc 24299 126877696 = 13870672 := boundary boundary29 sealed29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed30 : PLift (FullBlock 30 13870672 13897803) := ⟨by decide +kernel⟩

theorem boundary31 : Fc 24299 127139840 = 13897803 := boundary boundary30 sealed30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed31 : PLift (FullBlock 31 13897803 13924953) := ⟨by decide +kernel⟩

theorem boundary32 : Fc 24299 127401984 = 13924953 := boundary boundary31 sealed31.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed32 : PLift (FullBlock 32 13924953 13951990) := ⟨by decide +kernel⟩

theorem boundary33 : Fc 24299 127664128 = 13951990 := boundary boundary32 sealed32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed33 : PLift (FullBlock 33 13951990 13979208) := ⟨by decide +kernel⟩

theorem boundary34 : Fc 24299 127926272 = 13979208 := boundary boundary33 sealed33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed34 : PLift (FullBlock 34 13979208 14006214) := ⟨by decide +kernel⟩

theorem boundary35 : Fc 24299 128188416 = 14006214 := boundary boundary34 sealed34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed35 : PLift (FullBlock 35 14006214 14033116) := ⟨by decide +kernel⟩

theorem boundary36 : Fc 24299 128450560 = 14033116 := boundary boundary35 sealed35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed36 : PLift (FullBlock 36 14033116 14060297) := ⟨by decide +kernel⟩

theorem boundary37 : Fc 24299 128712704 = 14060297 := boundary boundary36 sealed36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed37 : PLift (FullBlock 37 14060297 14087403) := ⟨by decide +kernel⟩

theorem boundary38 : Fc 24299 128974848 = 14087403 := boundary boundary37 sealed37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed38 : PLift (FullBlock 38 14087403 14114421) := ⟨by decide +kernel⟩

theorem boundary39 : Fc 24299 129236992 = 14114421 := boundary boundary38 sealed38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed39 : PLift (FullBlock 39 14114421 14141517) := ⟨by decide +kernel⟩

theorem boundary40 : Fc 24299 129499136 = 14141517 := boundary boundary39 sealed39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed40 : PLift (FullBlock 40 14141517 14168662) := ⟨by decide +kernel⟩

theorem boundary41 : Fc 24299 129761280 = 14168662 := boundary boundary40 sealed40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed41 : PLift (FullBlock 41 14168662 14195622) := ⟨by decide +kernel⟩

theorem boundary42 : Fc 24299 130023424 = 14195622 := boundary boundary41 sealed41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed42 : PLift (FullBlock 42 14195622 14222638) := ⟨by decide +kernel⟩

theorem boundary43 : Fc 24299 130285568 = 14222638 := boundary boundary42 sealed42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed43 : PLift (FullBlock 43 14222638 14249742) := ⟨by decide +kernel⟩

theorem boundary44 : Fc 24299 130547712 = 14249742 := boundary boundary43 sealed43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed44 : PLift (FullBlock 44 14249742 14276875) := ⟨by decide +kernel⟩

theorem boundary45 : Fc 24299 130809856 = 14276875 := boundary boundary44 sealed44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed45 : PLift (FullBlock 45 14276875 14303984) := ⟨by decide +kernel⟩

theorem boundary46 : Fc 24299 131072000 = 14303984 := boundary boundary45 sealed45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed46 : PLift (FullBlock 46 14303984 14331130) := ⟨by decide +kernel⟩

theorem boundary47 : Fc 24299 131334144 = 14331130 := boundary boundary46 sealed46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed47 : PLift (FullBlock 47 14331130 14358165) := ⟨by decide +kernel⟩

theorem boundary48 : Fc 24299 131596288 = 14358165 := boundary boundary47 sealed47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed48 : PLift (FullBlock 48 14358165 14384996) := ⟨by decide +kernel⟩

theorem boundary49 : Fc 24299 131858432 = 14384996 := boundary boundary48 sealed48.down

def q49 : List (ℕ × ℕ) := [(206182,14406131),(262144,14411969)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed49 : PLift (Checked 131858432 14384996 q49) := ⟨by decide +kernel⟩

theorem boundary50 : Fc 24299 132120576 = 14411969 := boundary boundary49 sealed49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed50 : PLift (FullBlock 50 14411969 14438943) := ⟨by decide +kernel⟩

theorem boundary51 : Fc 24299 132382720 = 14438943 := boundary boundary50 sealed50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed51 : PLift (FullBlock 51 14438943 14466055) := ⟨by decide +kernel⟩

theorem boundary52 : Fc 24299 132644864 = 14466055 := boundary boundary51 sealed51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed52 : PLift (FullBlock 52 14466055 14493299) := ⟨by decide +kernel⟩

theorem boundary53 : Fc 24299 132907008 = 14493299 := boundary boundary52 sealed52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed53 : PLift (FullBlock 53 14493299 14520299) := ⟨by decide +kernel⟩

theorem boundary54 : Fc 24299 133169152 = 14520299 := boundary boundary53 sealed53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed54 : PLift (FullBlock 54 14520299 14547098) := ⟨by decide +kernel⟩

theorem boundary55 : Fc 24299 133431296 = 14547098 := boundary boundary54 sealed54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed55 : PLift (FullBlock 55 14547098 14574111) := ⟨by decide +kernel⟩

theorem boundary56 : Fc 24299 133693440 = 14574111 := boundary boundary55 sealed55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed56 : PLift (FullBlock 56 14574111 14601167) := ⟨by decide +kernel⟩

theorem boundary57 : Fc 24299 133955584 = 14601167 := boundary boundary56 sealed56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed57 : PLift (FullBlock 57 14601167 14628144) := ⟨by decide +kernel⟩

theorem boundary58 : Fc 24299 134217728 = 14628144 := boundary boundary57 sealed57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed58 : PLift (FullBlock 58 14628144 14655245) := ⟨by decide +kernel⟩

theorem boundary59 : Fc 24299 134479872 = 14655245 := boundary boundary58 sealed58.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed59 : PLift (FullBlock 59 14655245 14682294) := ⟨by decide +kernel⟩

theorem boundary60 : Fc 24299 134742016 = 14682294 := boundary boundary59 sealed59.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed60 : PLift (FullBlock 60 14682294 14709128) := ⟨by decide +kernel⟩

theorem boundary61 : Fc 24299 135004160 = 14709128 := boundary boundary60 sealed60.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed61 : PLift (FullBlock 61 14709128 14736119) := ⟨by decide +kernel⟩

theorem boundary62 : Fc 24299 135266304 = 14736119 := boundary boundary61 sealed61.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed62 : PLift (FullBlock 62 14736119 14763027) := ⟨by decide +kernel⟩

theorem boundary63 : Fc 24299 135528448 = 14763027 := boundary boundary62 sealed62.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed63 : PLift (FullBlock 63 14763027 14789875) := ⟨by decide +kernel⟩

theorem boundary64 : Fc 24299 135790592 = 14789875 := boundary boundary63 sealed63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed64 : PLift (FullBlock 64 14789875 14816904) := ⟨by decide +kernel⟩

theorem boundary65 : Fc 24299 136052736 = 14816904 := boundary boundary64 sealed64.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed65 : PLift (FullBlock 65 14816904 14844065) := ⟨by decide +kernel⟩

theorem boundary66 : Fc 24299 136314880 = 14844065 := boundary boundary65 sealed65.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed66 : PLift (FullBlock 66 14844065 14870933) := ⟨by decide +kernel⟩

theorem boundary67 : Fc 24299 136577024 = 14870933 := boundary boundary66 sealed66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed67 : PLift (FullBlock 67 14870933 14897896) := ⟨by decide +kernel⟩

theorem boundary68 : Fc 24299 136839168 = 14897896 := boundary boundary67 sealed67.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed68 : PLift (FullBlock 68 14897896 14925007) := ⟨by decide +kernel⟩

theorem boundary69 : Fc 24299 137101312 = 14925007 := boundary boundary68 sealed68.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed69 : PLift (FullBlock 69 14925007 14952116) := ⟨by decide +kernel⟩

theorem boundary70 : Fc 24299 137363456 = 14952116 := boundary boundary69 sealed69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed70 : PLift (FullBlock 70 14952116 14979037) := ⟨by decide +kernel⟩

theorem boundary71 : Fc 24299 137625600 = 14979037 := boundary boundary70 sealed70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed71 : PLift (FullBlock 71 14979037 15006102) := ⟨by decide +kernel⟩

theorem boundary72 : Fc 24299 137887744 = 15006102 := boundary boundary71 sealed71.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed72 : PLift (FullBlock 72 15006102 15032991) := ⟨by decide +kernel⟩

theorem boundary73 : Fc 24299 138149888 = 15032991 := boundary boundary72 sealed72.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed73 : PLift (FullBlock 73 15032991 15060051) := ⟨by decide +kernel⟩

theorem boundary74 : Fc 24299 138412032 = 15060051 := boundary boundary73 sealed73.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed74 : PLift (FullBlock 74 15060051 15086968) := ⟨by decide +kernel⟩

theorem boundary75 : Fc 24299 138674176 = 15086968 := boundary boundary74 sealed74.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed75 : PLift (FullBlock 75 15086968 15114084) := ⟨by decide +kernel⟩

theorem boundary76 : Fc 24299 138936320 = 15114084 := boundary boundary75 sealed75.down

def q76 : List (ℕ × ℕ) := [(73896,15121619),(262144,15141005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed76 : PLift (Checked 138936320 15114084 q76) := ⟨by decide +kernel⟩

theorem boundary77 : Fc 24299 139198464 = 15141005 := boundary boundary76 sealed76.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed77 : PLift (FullBlock 77 15141005 15167796) := ⟨by decide +kernel⟩

theorem boundary78 : Fc 24299 139460608 = 15167796 := boundary boundary77 sealed77.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed78 : PLift (FullBlock 78 15167796 15194758) := ⟨by decide +kernel⟩

theorem boundary79 : Fc 24299 139722752 = 15194758 := boundary boundary78 sealed78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed79 : PLift (FullBlock 79 15194758 15221804) := ⟨by decide +kernel⟩

theorem boundary80 : Fc 24299 139984896 = 15221804 := boundary boundary79 sealed79.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed80 : PLift (FullBlock 80 15221804 15248801) := ⟨by decide +kernel⟩

theorem boundary81 : Fc 24299 140247040 = 15248801 := boundary boundary80 sealed80.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed81 : PLift (FullBlock 81 15248801 15275711) := ⟨by decide +kernel⟩

theorem boundary82 : Fc 24299 140509184 = 15275711 := boundary boundary81 sealed81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed82 : PLift (FullBlock 82 15275711 15302753) := ⟨by decide +kernel⟩

theorem boundary83 : Fc 24299 140771328 = 15302753 := boundary boundary82 sealed82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed83 : PLift (FullBlock 83 15302753 15329679) := ⟨by decide +kernel⟩

theorem boundary84 : Fc 24299 141033472 = 15329679 := boundary boundary83 sealed83.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed84 : PLift (FullBlock 84 15329679 15356626) := ⟨by decide +kernel⟩

theorem boundary85 : Fc 24299 141295616 = 15356626 := boundary boundary84 sealed84.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed85 : PLift (FullBlock 85 15356626 15383519) := ⟨by decide +kernel⟩

theorem boundary86 : Fc 24299 141557760 = 15383519 := boundary boundary85 sealed85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed86 : PLift (FullBlock 86 15383519 15410478) := ⟨by decide +kernel⟩

theorem boundary87 : Fc 24299 141819904 = 15410478 := boundary boundary86 sealed86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed87 : PLift (FullBlock 87 15410478 15437386) := ⟨by decide +kernel⟩

theorem boundary88 : Fc 24299 142082048 = 15437386 := boundary boundary87 sealed87.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed88 : PLift (FullBlock 88 15437386 15464200) := ⟨by decide +kernel⟩

theorem boundary89 : Fc 24299 142344192 = 15464200 := boundary boundary88 sealed88.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed89 : PLift (FullBlock 89 15464200 15490968) := ⟨by decide +kernel⟩

theorem boundary90 : Fc 24299 142606336 = 15490968 := boundary boundary89 sealed89.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed90 : PLift (FullBlock 90 15490968 15517959) := ⟨by decide +kernel⟩

theorem boundary91 : Fc 24299 142868480 = 15517959 := boundary boundary90 sealed90.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed91 : PLift (FullBlock 91 15517959 15544860) := ⟨by decide +kernel⟩

theorem boundary92 : Fc 24299 143130624 = 15544860 := boundary boundary91 sealed91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed92 : PLift (FullBlock 92 15544860 15571682) := ⟨by decide +kernel⟩

theorem boundary93 : Fc 24299 143392768 = 15571682 := boundary boundary92 sealed92.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed93 : PLift (FullBlock 93 15571682 15598749) := ⟨by decide +kernel⟩

theorem boundary94 : Fc 24299 143654912 = 15598749 := boundary boundary93 sealed93.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed94 : PLift (FullBlock 94 15598749 15625629) := ⟨by decide +kernel⟩

theorem boundary95 : Fc 24299 143917056 = 15625629 := boundary boundary94 sealed94.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed95 : PLift (FullBlock 95 15625629 15652479) := ⟨by decide +kernel⟩

theorem boundary96 : Fc 24299 144179200 = 15652479 := boundary boundary95 sealed95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed96 : PLift (FullBlock 96 15652479 15679546) := ⟨by decide +kernel⟩

theorem boundary97 : Fc 24299 144441344 = 15679546 := boundary boundary96 sealed96.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed97 : PLift (FullBlock 97 15679546 15706379) := ⟨by decide +kernel⟩

theorem boundary98 : Fc 24299 144703488 = 15706379 := boundary boundary97 sealed97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed98 : PLift (FullBlock 98 15706379 15733428) := ⟨by decide +kernel⟩

theorem boundary99 : Fc 24299 144965632 = 15733428 := boundary boundary98 sealed98.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed99 : PLift (FullBlock 99 15733428 15760173) := ⟨by decide +kernel⟩

theorem boundary100 : Fc 24299 145227776 = 15760173 := boundary boundary99 sealed99.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed100 : PLift (FullBlock 100 15760173 15787082) := ⟨by decide +kernel⟩

theorem boundary101 : Fc 24299 145489920 = 15787082 := boundary boundary100 sealed100.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed101 : PLift (FullBlock 101 15787082 15813981) := ⟨by decide +kernel⟩

theorem boundary102 : Fc 24299 145752064 = 15813981 := boundary boundary101 sealed101.down

def q102 : List (ℕ × ℕ) := [(55288,15819633),(262144,15840994)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed102 : PLift (Checked 145752064 15813981 q102) := ⟨by decide +kernel⟩

theorem boundary103 : Fc 24299 146014208 = 15840994 := boundary boundary102 sealed102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed103 : PLift (FullBlock 103 15840994 15867920) := ⟨by decide +kernel⟩

theorem boundary104 : Fc 24299 146276352 = 15867920 := boundary boundary103 sealed103.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed104 : PLift (FullBlock 104 15867920 15894808) := ⟨by decide +kernel⟩

theorem boundary105 : Fc 24299 146538496 = 15894808 := boundary boundary104 sealed104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed105 : PLift (FullBlock 105 15894808 15921639) := ⟨by decide +kernel⟩

theorem boundary106 : Fc 24299 146800640 = 15921639 := boundary boundary105 sealed105.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed106 : PLift (FullBlock 106 15921639 15948593) := ⟨by decide +kernel⟩

theorem boundary107 : Fc 24299 147062784 = 15948593 := boundary boundary106 sealed106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed107 : PLift (FullBlock 107 15948593 15975552) := ⟨by decide +kernel⟩

theorem boundary108 : Fc 24299 147324928 = 15975552 := boundary boundary107 sealed107.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed108 : PLift (FullBlock 108 15975552 16002324) := ⟨by decide +kernel⟩

theorem boundary109 : Fc 24299 147587072 = 16002324 := boundary boundary108 sealed108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed109 : PLift (FullBlock 109 16002324 16029171) := ⟨by decide +kernel⟩

theorem boundary110 : Fc 24299 147849216 = 16029171 := boundary boundary109 sealed109.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed110 : PLift (FullBlock 110 16029171 16056072) := ⟨by decide +kernel⟩

theorem boundary111 : Fc 24299 148111360 = 16056072 := boundary boundary110 sealed110.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed111 : PLift (FullBlock 111 16056072 16082984) := ⟨by decide +kernel⟩

theorem boundary112 : Fc 24299 148373504 = 16082984 := boundary boundary111 sealed111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed112 : PLift (FullBlock 112 16082984 16109873) := ⟨by decide +kernel⟩

theorem boundary113 : Fc 24299 148635648 = 16109873 := boundary boundary112 sealed112.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed113 : PLift (FullBlock 113 16109873 16136686) := ⟨by decide +kernel⟩

theorem boundary114 : Fc 24299 148897792 = 16136686 := boundary boundary113 sealed113.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed114 : PLift (FullBlock 114 16136686 16163559) := ⟨by decide +kernel⟩

theorem boundary115 : Fc 24299 149159936 = 16163559 := boundary boundary114 sealed114.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed115 : PLift (FullBlock 115 16163559 16190346) := ⟨by decide +kernel⟩

theorem boundary116 : Fc 24299 149422080 = 16190346 := boundary boundary115 sealed115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed116 : PLift (FullBlock 116 16190346 16217184) := ⟨by decide +kernel⟩

theorem boundary117 : Fc 24299 149684224 = 16217184 := boundary boundary116 sealed116.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed117 : PLift (FullBlock 117 16217184 16244147) := ⟨by decide +kernel⟩

theorem boundary118 : Fc 24299 149946368 = 16244147 := boundary boundary117 sealed117.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed118 : PLift (FullBlock 118 16244147 16271011) := ⟨by decide +kernel⟩

theorem boundary119 : Fc 24299 150208512 = 16271011 := boundary boundary118 sealed118.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed119 : PLift (FullBlock 119 16271011 16297965) := ⟨by decide +kernel⟩

theorem boundary120 : Fc 24299 150470656 = 16297965 := boundary boundary119 sealed119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed120 : PLift (FullBlock 120 16297965 16324833) := ⟨by decide +kernel⟩

theorem boundary121 : Fc 24299 150732800 = 16324833 := boundary boundary120 sealed120.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed121 : PLift (FullBlock 121 16324833 16351676) := ⟨by decide +kernel⟩

theorem boundary122 : Fc 24299 150994944 = 16351676 := boundary boundary121 sealed121.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed122 : PLift (FullBlock 122 16351676 16378467) := ⟨by decide +kernel⟩

theorem boundary123 : Fc 24299 151257088 = 16378467 := boundary boundary122 sealed122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed123 : PLift (FullBlock 123 16378467 16405266) := ⟨by decide +kernel⟩

theorem boundary124 : Fc 24299 151519232 = 16405266 := boundary boundary123 sealed123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed124 : PLift (FullBlock 124 16405266 16432099) := ⟨by decide +kernel⟩

theorem boundary125 : Fc 24299 151781376 = 16432099 := boundary boundary124 sealed124.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed125 : PLift (FullBlock 125 16432099 16458763) := ⟨by decide +kernel⟩

theorem boundary126 : Fc 24299 152043520 = 16458763 := boundary boundary125 sealed125.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed126 : PLift (FullBlock 126 16458763 16485733) := ⟨by decide +kernel⟩

theorem boundary127 : Fc 24299 152305664 = 16485733 := boundary boundary126 sealed126.down

def q127 : List (ℕ × ℕ) := [(132821,16499383),(262144,16512672)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed127 : PLift (Checked 152305664 16485733 q127) := ⟨by decide +kernel⟩

theorem boundary128 : Fc 24299 152567808 = 16512672 := boundary boundary127 sealed127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed128 : PLift (FullBlock 128 16512672 16539488) := ⟨by decide +kernel⟩

theorem boundary129 : Fc 24299 152829952 = 16539488 := boundary boundary128 sealed128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed129 : PLift (FullBlock 129 16539488 16566346) := ⟨by decide +kernel⟩

theorem boundary130 : Fc 24299 153092096 = 16566346 := boundary boundary129 sealed129.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed130 : PLift (FullBlock 130 16566346 16593149) := ⟨by decide +kernel⟩

theorem boundary131 : Fc 24299 153354240 = 16593149 := boundary boundary130 sealed130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed131 : PLift (FullBlock 131 16593149 16620056) := ⟨by decide +kernel⟩

theorem boundary132 : Fc 24299 153616384 = 16620056 := boundary boundary131 sealed131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed132 : PLift (FullBlock 132 16620056 16646827) := ⟨by decide +kernel⟩

theorem boundary133 : Fc 24299 153878528 = 16646827 := boundary boundary132 sealed132.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed133 : PLift (FullBlock 133 16646827 16673813) := ⟨by decide +kernel⟩

theorem boundary134 : Fc 24299 154140672 = 16673813 := boundary boundary133 sealed133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed134 : PLift (FullBlock 134 16673813 16700723) := ⟨by decide +kernel⟩

theorem boundary135 : Fc 24299 154402816 = 16700723 := boundary boundary134 sealed134.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed135 : PLift (FullBlock 135 16700723 16727524) := ⟨by decide +kernel⟩

theorem boundary136 : Fc 24299 154664960 = 16727524 := boundary boundary135 sealed135.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed136 : PLift (FullBlock 136 16727524 16754396) := ⟨by decide +kernel⟩

theorem boundary137 : Fc 24299 154927104 = 16754396 := boundary boundary136 sealed136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed137 : PLift (FullBlock 137 16754396 16781171) := ⟨by decide +kernel⟩

theorem boundary138 : Fc 24299 155189248 = 16781171 := boundary boundary137 sealed137.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed138 : PLift (FullBlock 138 16781171 16807906) := ⟨by decide +kernel⟩

theorem boundary139 : Fc 24299 155451392 = 16807906 := boundary boundary138 sealed138.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed139 : PLift (FullBlock 139 16807906 16834639) := ⟨by decide +kernel⟩

theorem boundary140 : Fc 24299 155713536 = 16834639 := boundary boundary139 sealed139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed140 : PLift (FullBlock 140 16834639 16861449) := ⟨by decide +kernel⟩

theorem boundary141 : Fc 24299 155975680 = 16861449 := boundary boundary140 sealed140.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed141 : PLift (FullBlock 141 16861449 16888347) := ⟨by decide +kernel⟩

theorem boundary142 : Fc 24299 156237824 = 16888347 := boundary boundary141 sealed141.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed142 : PLift (FullBlock 142 16888347 16915179) := ⟨by decide +kernel⟩

theorem boundary143 : Fc 24299 156499968 = 16915179 := boundary boundary142 sealed142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed143 : PLift (FullBlock 143 16915179 16941909) := ⟨by decide +kernel⟩

theorem boundary144 : Fc 24299 156762112 = 16941909 := boundary boundary143 sealed143.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed144 : PLift (FullBlock 144 16941909 16968758) := ⟨by decide +kernel⟩

theorem boundary145 : Fc 24299 157024256 = 16968758 := boundary boundary144 sealed144.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed145 : PLift (FullBlock 145 16968758 16995587) := ⟨by decide +kernel⟩

theorem boundary146 : Fc 24299 157286400 = 16995587 := boundary boundary145 sealed145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed146 : PLift (FullBlock 146 16995587 17022268) := ⟨by decide +kernel⟩

theorem boundary147 : Fc 24299 157548544 = 17022268 := boundary boundary146 sealed146.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed147 : PLift (FullBlock 147 17022268 17049090) := ⟨by decide +kernel⟩

theorem boundary148 : Fc 24299 157810688 = 17049090 := boundary boundary147 sealed147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed148 : PLift (FullBlock 148 17049090 17075838) := ⟨by decide +kernel⟩

theorem boundary149 : Fc 24299 158072832 = 17075838 := boundary boundary148 sealed148.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed149 : PLift (FullBlock 149 17075838 17102627) := ⟨by decide +kernel⟩

theorem boundary150 : Fc 24299 158334976 = 17102627 := boundary boundary149 sealed149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed150 : PLift (FullBlock 150 17102627 17129408) := ⟨by decide +kernel⟩

theorem boundary151 : Fc 24299 158597120 = 17129408 := boundary boundary150 sealed150.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed151 : PLift (FullBlock 151 17129408 17156188) := ⟨by decide +kernel⟩

theorem boundary152 : Fc 24299 158859264 = 17156188 := boundary boundary151 sealed151.down

def q152 : List (ℕ × ℕ) := [(36846,17159934),(262144,17183006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed152 : PLift (Checked 158859264 17156188 q152) := ⟨by decide +kernel⟩

theorem boundary153 : Fc 24299 159121408 = 17183006 := boundary boundary152 sealed152.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed153 : PLift (FullBlock 153 17183006 17209665) := ⟨by decide +kernel⟩

theorem boundary154 : Fc 24299 159383552 = 17209665 := boundary boundary153 sealed153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed154 : PLift (FullBlock 154 17209665 17236328) := ⟨by decide +kernel⟩

theorem boundary155 : Fc 24299 159645696 = 17236328 := boundary boundary154 sealed154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed155 : PLift (FullBlock 155 17236328 17263095) := ⟨by decide +kernel⟩

theorem boundary156 : Fc 24299 159907840 = 17263095 := boundary boundary155 sealed155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed156 : PLift (FullBlock 156 17263095 17289833) := ⟨by decide +kernel⟩

theorem boundary157 : Fc 24299 160169984 = 17289833 := boundary boundary156 sealed156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed157 : PLift (FullBlock 157 17289833 17316732) := ⟨by decide +kernel⟩

theorem boundary158 : Fc 24299 160432128 = 17316732 := boundary boundary157 sealed157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed158 : PLift (FullBlock 158 17316732 17343441) := ⟨by decide +kernel⟩

theorem boundary159 : Fc 24299 160694272 = 17343441 := boundary boundary158 sealed158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed159 : PLift (FullBlock 159 17343441 17370083) := ⟨by decide +kernel⟩

theorem boundary160 : Fc 24299 160956416 = 17370083 := boundary boundary159 sealed159.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed160 : PLift (FullBlock 160 17370083 17396841) := ⟨by decide +kernel⟩

theorem boundary161 : Fc 24299 161218560 = 17396841 := boundary boundary160 sealed160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed161 : PLift (FullBlock 161 17396841 17423613) := ⟨by decide +kernel⟩

theorem boundary162 : Fc 24299 161480704 = 17423613 := boundary boundary161 sealed161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed162 : PLift (FullBlock 162 17423613 17450335) := ⟨by decide +kernel⟩

theorem boundary163 : Fc 24299 161742848 = 17450335 := boundary boundary162 sealed162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed163 : PLift (FullBlock 163 17450335 17477232) := ⟨by decide +kernel⟩

theorem boundary164 : Fc 24299 162004992 = 17477232 := boundary boundary163 sealed163.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed164 : PLift (FullBlock 164 17477232 17503827) := ⟨by decide +kernel⟩

theorem boundary165 : Fc 24299 162267136 = 17503827 := boundary boundary164 sealed164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed165 : PLift (FullBlock 165 17503827 17530664) := ⟨by decide +kernel⟩

theorem boundary166 : Fc 24299 162529280 = 17530664 := boundary boundary165 sealed165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed166 : PLift (FullBlock 166 17530664 17557430) := ⟨by decide +kernel⟩

theorem boundary167 : Fc 24299 162791424 = 17557430 := boundary boundary166 sealed166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed167 : PLift (FullBlock 167 17557430 17584186) := ⟨by decide +kernel⟩

theorem boundary168 : Fc 24299 163053568 = 17584186 := boundary boundary167 sealed167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed168 : PLift (FullBlock 168 17584186 17611018) := ⟨by decide +kernel⟩

theorem boundary169 : Fc 24299 163315712 = 17611018 := boundary boundary168 sealed168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed169 : PLift (FullBlock 169 17611018 17637668) := ⟨by decide +kernel⟩

theorem boundary170 : Fc 24299 163577856 = 17637668 := boundary boundary169 sealed169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed170 : PLift (FullBlock 170 17637668 17664412) := ⟨by decide +kernel⟩

theorem boundary171 : Fc 24299 163840000 = 17664412 := boundary boundary170 sealed170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed171 : PLift (FullBlock 171 17664412 17691199) := ⟨by decide +kernel⟩

theorem boundary172 : Fc 24299 164102144 = 17691199 := boundary boundary171 sealed171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed172 : PLift (FullBlock 172 17691199 17717837) := ⟨by decide +kernel⟩

theorem boundary173 : Fc 24299 164364288 = 17717837 := boundary boundary172 sealed172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed173 : PLift (FullBlock 173 17717837 17744541) := ⟨by decide +kernel⟩

theorem boundary174 : Fc 24299 164626432 = 17744541 := boundary boundary173 sealed173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed174 : PLift (FullBlock 174 17744541 17771445) := ⟨by decide +kernel⟩

theorem boundary175 : Fc 24299 164888576 = 17771445 := boundary boundary174 sealed174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed175 : PLift (FullBlock 175 17771445 17797996) := ⟨by decide +kernel⟩

theorem boundary176 : Fc 24299 165150720 = 17797996 := boundary boundary175 sealed175.down

def q176 : List (ℕ × ℕ) := [(20624,17800064),(262144,17824650)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed176 : PLift (Checked 165150720 17797996 q176) := ⟨by decide +kernel⟩

theorem boundary177 : Fc 24299 165412864 = 17824650 := boundary boundary176 sealed176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed177 : PLift (FullBlock 177 17824650 17851423) := ⟨by decide +kernel⟩

theorem boundary178 : Fc 24299 165675008 = 17851423 := boundary boundary177 sealed177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed178 : PLift (FullBlock 178 17851423 17878117) := ⟨by decide +kernel⟩

theorem boundary179 : Fc 24299 165937152 = 17878117 := boundary boundary178 sealed178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed179 : PLift (FullBlock 179 17878117 17904748) := ⟨by decide +kernel⟩

theorem boundary180 : Fc 24299 166199296 = 17904748 := boundary boundary179 sealed179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed180 : PLift (FullBlock 180 17904748 17931666) := ⟨by decide +kernel⟩

theorem boundary181 : Fc 24299 166461440 = 17931666 := boundary boundary180 sealed180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed181 : PLift (FullBlock 181 17931666 17958262) := ⟨by decide +kernel⟩

theorem boundary182 : Fc 24299 166723584 = 17958262 := boundary boundary181 sealed181.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed182 : PLift (FullBlock 182 17958262 17984992) := ⟨by decide +kernel⟩

theorem boundary183 : Fc 24299 166985728 = 17984992 := boundary boundary182 sealed182.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed183 : PLift (FullBlock 183 17984992 18011657) := ⟨by decide +kernel⟩

theorem boundary184 : Fc 24299 167247872 = 18011657 := boundary boundary183 sealed183.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed184 : PLift (FullBlock 184 18011657 18038478) := ⟨by decide +kernel⟩

theorem boundary185 : Fc 24299 167510016 = 18038478 := boundary boundary184 sealed184.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed185 : PLift (FullBlock 185 18038478 18065229) := ⟨by decide +kernel⟩

theorem boundary186 : Fc 24299 167772160 = 18065229 := boundary boundary185 sealed185.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed186 : PLift (FullBlock 186 18065229 18091792) := ⟨by decide +kernel⟩

theorem boundary187 : Fc 24299 168034304 = 18091792 := boundary boundary186 sealed186.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed187 : PLift (FullBlock 187 18091792 18118527) := ⟨by decide +kernel⟩

theorem boundary188 : Fc 24299 168296448 = 18118527 := boundary boundary187 sealed187.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed188 : PLift (FullBlock 188 18118527 18145171) := ⟨by decide +kernel⟩

theorem boundary189 : Fc 24299 168558592 = 18145171 := boundary boundary188 sealed188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed189 : PLift (FullBlock 189 18145171 18171935) := ⟨by decide +kernel⟩

theorem boundary190 : Fc 24299 168820736 = 18171935 := boundary boundary189 sealed189.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed190 : PLift (FullBlock 190 18171935 18198524) := ⟨by decide +kernel⟩

theorem boundary191 : Fc 24299 169082880 = 18198524 := boundary boundary190 sealed190.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed191 : PLift (FullBlock 191 18198524 18225169) := ⟨by decide +kernel⟩

theorem boundary192 : Fc 24299 169345024 = 18225169 := boundary boundary191 sealed191.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed192 : PLift (FullBlock 192 18225169 18251992) := ⟨by decide +kernel⟩

theorem boundary193 : Fc 24299 169607168 = 18251992 := boundary boundary192 sealed192.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed193 : PLift (FullBlock 193 18251992 18278633) := ⟨by decide +kernel⟩

theorem boundary194 : Fc 24299 169869312 = 18278633 := boundary boundary193 sealed193.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed194 : PLift (FullBlock 194 18278633 18305400) := ⟨by decide +kernel⟩

theorem boundary195 : Fc 24299 170131456 = 18305400 := boundary boundary194 sealed194.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed195 : PLift (FullBlock 195 18305400 18332159) := ⟨by decide +kernel⟩

theorem boundary196 : Fc 24299 170393600 = 18332159 := boundary boundary195 sealed195.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed196 : PLift (FullBlock 196 18332159 18358781) := ⟨by decide +kernel⟩

theorem boundary197 : Fc 24299 170655744 = 18358781 := boundary boundary196 sealed196.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed197 : PLift (FullBlock 197 18358781 18385578) := ⟨by decide +kernel⟩

theorem boundary198 : Fc 24299 170917888 = 18385578 := boundary boundary197 sealed197.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed198 : PLift (FullBlock 198 18385578 18412272) := ⟨by decide +kernel⟩

theorem boundary199 : Fc 24299 171180032 = 18412272 := boundary boundary198 sealed198.down

def q199 : List (ℕ × ℕ) := [(72547,18419642),(262144,18438824)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed199 : PLift (Checked 171180032 18412272 q199) := ⟨by decide +kernel⟩

theorem boundary200 : Fc 24299 171442176 = 18438824 := boundary boundary199 sealed199.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed200 : PLift (FullBlock 200 18438824 18465508) := ⟨by decide +kernel⟩

theorem boundary201 : Fc 24299 171704320 = 18465508 := boundary boundary200 sealed200.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed201 : PLift (FullBlock 201 18465508 18492283) := ⟨by decide +kernel⟩

theorem boundary202 : Fc 24299 171966464 = 18492283 := boundary boundary201 sealed201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed202 : PLift (FullBlock 202 18492283 18519085) := ⟨by decide +kernel⟩

theorem boundary203 : Fc 24299 172228608 = 18519085 := boundary boundary202 sealed202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed203 : PLift (FullBlock 203 18519085 18545676) := ⟨by decide +kernel⟩

theorem boundary204 : Fc 24299 172490752 = 18545676 := boundary boundary203 sealed203.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed204 : PLift (FullBlock 204 18545676 18572239) := ⟨by decide +kernel⟩

theorem boundary205 : Fc 24299 172752896 = 18572239 := boundary boundary204 sealed204.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed205 : PLift (FullBlock 205 18572239 18598986) := ⟨by decide +kernel⟩

theorem boundary206 : Fc 24299 173015040 = 18598986 := boundary boundary205 sealed205.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed206 : PLift (FullBlock 206 18598986 18625682) := ⟨by decide +kernel⟩

theorem boundary207 : Fc 24299 173277184 = 18625682 := boundary boundary206 sealed206.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed207 : PLift (FullBlock 207 18625682 18652289) := ⟨by decide +kernel⟩

theorem boundary208 : Fc 24299 173539328 = 18652289 := boundary boundary207 sealed207.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed208 : PLift (FullBlock 208 18652289 18678884) := ⟨by decide +kernel⟩

theorem boundary209 : Fc 24299 173801472 = 18678884 := boundary boundary208 sealed208.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed209 : PLift (FullBlock 209 18678884 18705448) := ⟨by decide +kernel⟩

theorem boundary210 : Fc 24299 174063616 = 18705448 := boundary boundary209 sealed209.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed210 : PLift (FullBlock 210 18705448 18732002) := ⟨by decide +kernel⟩

theorem boundary211 : Fc 24299 174325760 = 18732002 := boundary boundary210 sealed210.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed211 : PLift (FullBlock 211 18732002 18758719) := ⟨by decide +kernel⟩

theorem boundary212 : Fc 24299 174587904 = 18758719 := boundary boundary211 sealed211.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed212 : PLift (FullBlock 212 18758719 18785478) := ⟨by decide +kernel⟩

theorem boundary213 : Fc 24299 174850048 = 18785478 := boundary boundary212 sealed212.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed213 : PLift (FullBlock 213 18785478 18812233) := ⟨by decide +kernel⟩

theorem boundary214 : Fc 24299 175112192 = 18812233 := boundary boundary213 sealed213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed214 : PLift (FullBlock 214 18812233 18838813) := ⟨by decide +kernel⟩

theorem boundary215 : Fc 24299 175374336 = 18838813 := boundary boundary214 sealed214.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed215 : PLift (FullBlock 215 18838813 18865519) := ⟨by decide +kernel⟩

theorem boundary216 : Fc 24299 175636480 = 18865519 := boundary boundary215 sealed215.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed216 : PLift (FullBlock 216 18865519 18892045) := ⟨by decide +kernel⟩

theorem boundary217 : Fc 24299 175898624 = 18892045 := boundary boundary216 sealed216.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed217 : PLift (FullBlock 217 18892045 18918608) := ⟨by decide +kernel⟩

theorem boundary218 : Fc 24299 176160768 = 18918608 := boundary boundary217 sealed217.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed218 : PLift (FullBlock 218 18918608 18945365) := ⟨by decide +kernel⟩

theorem boundary219 : Fc 24299 176422912 = 18945365 := boundary boundary218 sealed218.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed219 : PLift (FullBlock 219 18945365 18971999) := ⟨by decide +kernel⟩

theorem boundary220 : Fc 24299 176685056 = 18971999 := boundary boundary219 sealed219.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed220 : PLift (FullBlock 220 18971999 18998630) := ⟨by decide +kernel⟩

theorem boundary221 : Fc 24299 176947200 = 18998630 := boundary boundary220 sealed220.down

def q221 : List (ℕ × ℕ) := [(191370,19018123),(262144,19025325)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed221 : PLift (Checked 176947200 18998630 q221) := ⟨by decide +kernel⟩

theorem boundary222 : Fc 24299 177209344 = 19025325 := boundary boundary221 sealed221.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed222 : PLift (FullBlock 222 19025325 19051906) := ⟨by decide +kernel⟩

theorem boundary223 : Fc 24299 177471488 = 19051906 := boundary boundary222 sealed222.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed223 : PLift (FullBlock 223 19051906 19078586) := ⟨by decide +kernel⟩

theorem boundary224 : Fc 24299 177733632 = 19078586 := boundary boundary223 sealed223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed224 : PLift (FullBlock 224 19078586 19105180) := ⟨by decide +kernel⟩

theorem boundary225 : Fc 24299 177995776 = 19105180 := boundary boundary224 sealed224.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed225 : PLift (FullBlock 225 19105180 19131813) := ⟨by decide +kernel⟩

theorem boundary226 : Fc 24299 178257920 = 19131813 := boundary boundary225 sealed225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed226 : PLift (FullBlock 226 19131813 19158382) := ⟨by decide +kernel⟩

theorem boundary227 : Fc 24299 178520064 = 19158382 := boundary boundary226 sealed226.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed227 : PLift (FullBlock 227 19158382 19185006) := ⟨by decide +kernel⟩

theorem boundary228 : Fc 24299 178782208 = 19185006 := boundary boundary227 sealed227.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed228 : PLift (FullBlock 228 19185006 19211650) := ⟨by decide +kernel⟩

theorem boundary229 : Fc 24299 179044352 = 19211650 := boundary boundary228 sealed228.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed229 : PLift (FullBlock 229 19211650 19238188) := ⟨by decide +kernel⟩

theorem boundary230 : Fc 24299 179306496 = 19238188 := boundary boundary229 sealed229.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed230 : PLift (FullBlock 230 19238188 19264916) := ⟨by decide +kernel⟩

theorem boundary231 : Fc 24299 179568640 = 19264916 := boundary boundary230 sealed230.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed231 : PLift (FullBlock 231 19264916 19291424) := ⟨by decide +kernel⟩

theorem boundary232 : Fc 24299 179830784 = 19291424 := boundary boundary231 sealed231.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed232 : PLift (FullBlock 232 19291424 19317848) := ⟨by decide +kernel⟩

theorem boundary233 : Fc 24299 180092928 = 19317848 := boundary boundary232 sealed232.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed233 : PLift (FullBlock 233 19317848 19344376) := ⟨by decide +kernel⟩

theorem boundary234 : Fc 24299 180355072 = 19344376 := boundary boundary233 sealed233.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed234 : PLift (FullBlock 234 19344376 19371041) := ⟨by decide +kernel⟩

theorem boundary235 : Fc 24299 180617216 = 19371041 := boundary boundary234 sealed234.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed235 : PLift (FullBlock 235 19371041 19397742) := ⟨by decide +kernel⟩

theorem boundary236 : Fc 24299 180879360 = 19397742 := boundary boundary235 sealed235.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed236 : PLift (FullBlock 236 19397742 19424327) := ⟨by decide +kernel⟩

theorem boundary237 : Fc 24299 181141504 = 19424327 := boundary boundary236 sealed236.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed237 : PLift (FullBlock 237 19424327 19450835) := ⟨by decide +kernel⟩

theorem boundary238 : Fc 24299 181403648 = 19450835 := boundary boundary237 sealed237.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed238 : PLift (FullBlock 238 19450835 19477611) := ⟨by decide +kernel⟩

theorem boundary239 : Fc 24299 181665792 = 19477611 := boundary boundary238 sealed238.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed239 : PLift (FullBlock 239 19477611 19504184) := ⟨by decide +kernel⟩

theorem boundary240 : Fc 24299 181927936 = 19504184 := boundary boundary239 sealed239.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed240 : PLift (FullBlock 240 19504184 19530750) := ⟨by decide +kernel⟩

theorem boundary241 : Fc 24299 182190080 = 19530750 := boundary boundary240 sealed240.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed241 : PLift (FullBlock 241 19530750 19557222) := ⟨by decide +kernel⟩

theorem boundary242 : Fc 24299 182452224 = 19557222 := boundary boundary241 sealed241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed242 : PLift (FullBlock 242 19557222 19583953) := ⟨by decide +kernel⟩

theorem boundary243 : Fc 24299 182714368 = 19583953 := boundary boundary242 sealed242.down

def q243 : List (ℕ × ℕ) := [(109772,19595149),(262144,19610510)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed243 : PLift (Checked 182714368 19583953 q243) := ⟨by decide +kernel⟩

theorem boundary244 : Fc 24299 182976512 = 19610510 := boundary boundary243 sealed243.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed244 : PLift (FullBlock 244 19610510 19637224) := ⟨by decide +kernel⟩

theorem boundary245 : Fc 24299 183238656 = 19637224 := boundary boundary244 sealed244.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed245 : PLift (FullBlock 245 19637224 19663820) := ⟨by decide +kernel⟩

theorem boundary246 : Fc 24299 183500800 = 19663820 := boundary boundary245 sealed245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed246 : PLift (FullBlock 246 19663820 19690429) := ⟨by decide +kernel⟩

theorem boundary247 : Fc 24299 183762944 = 19690429 := boundary boundary246 sealed246.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed247 : PLift (FullBlock 247 19690429 19717026) := ⟨by decide +kernel⟩

theorem boundary248 : Fc 24299 184025088 = 19717026 := boundary boundary247 sealed247.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed248 : PLift (FullBlock 248 19717026 19743496) := ⟨by decide +kernel⟩

theorem boundary249 : Fc 24299 184287232 = 19743496 := boundary boundary248 sealed248.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed249 : PLift (FullBlock 249 19743496 19770047) := ⟨by decide +kernel⟩

theorem boundary250 : Fc 24299 184549376 = 19770047 := boundary boundary249 sealed249.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed250 : PLift (FullBlock 250 19770047 19796553) := ⟨by decide +kernel⟩

theorem boundary251 : Fc 24299 184811520 = 19796553 := boundary boundary250 sealed250.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed251 : PLift (FullBlock 251 19796553 19823119) := ⟨by decide +kernel⟩

theorem boundary252 : Fc 24299 185073664 = 19823119 := boundary boundary251 sealed251.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed252 : PLift (FullBlock 252 19823119 19849665) := ⟨by decide +kernel⟩

theorem boundary253 : Fc 24299 185335808 = 19849665 := boundary boundary252 sealed252.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed253 : PLift (FullBlock 253 19849665 19876138) := ⟨by decide +kernel⟩

theorem boundary254 : Fc 24299 185597952 = 19876138 := boundary boundary253 sealed253.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed254 : PLift (FullBlock 254 19876138 19902633) := ⟨by decide +kernel⟩

theorem boundary255 : Fc 24299 185860096 = 19902633 := boundary boundary254 sealed254.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed255 : PLift (FullBlock 255 19902633 19929314) := ⟨by decide +kernel⟩

theorem boundary256 : Fc 24299 186122240 = 19929314 := boundary boundary255 sealed255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed256 : PLift (FullBlock 256 19929314 19955787) := ⟨by decide +kernel⟩

theorem boundary257 : Fc 24299 186384384 = 19955787 := boundary boundary256 sealed256.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed257 : PLift (FullBlock 257 19955787 19982301) := ⟨by decide +kernel⟩

theorem boundary258 : Fc 24299 186646528 = 19982301 := boundary boundary257 sealed257.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed258 : PLift (FullBlock 258 19982301 20008984) := ⟨by decide +kernel⟩

theorem boundary259 : Fc 24299 186908672 = 20008984 := boundary boundary258 sealed258.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed259 : PLift (FullBlock 259 20008984 20035491) := ⟨by decide +kernel⟩

theorem boundary260 : Fc 24299 187170816 = 20035491 := boundary boundary259 sealed259.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed260 : PLift (FullBlock 260 20035491 20062206) := ⟨by decide +kernel⟩

theorem boundary261 : Fc 24299 187432960 = 20062206 := boundary boundary260 sealed260.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed261 : PLift (FullBlock 261 20062206 20088877) := ⟨by decide +kernel⟩

theorem boundary262 : Fc 24299 187695104 = 20088877 := boundary boundary261 sealed261.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed262 : PLift (FullBlock 262 20088877 20115456) := ⟨by decide +kernel⟩

theorem boundary263 : Fc 24299 187957248 = 20115456 := boundary boundary262 sealed262.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed263 : PLift (FullBlock 263 20115456 20142008) := ⟨by decide +kernel⟩

theorem boundary264 : Fc 24299 188219392 = 20142008 := boundary boundary263 sealed263.down

def q264 : List (ℕ × ℕ) := [(86495,20150826),(262144,20168673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed264 : PLift (Checked 188219392 20142008 q264) := ⟨by decide +kernel⟩

theorem boundary265 : Fc 24299 188481536 = 20168673 := boundary boundary264 sealed264.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed265 : PLift (FullBlock 265 20168673 20195204) := ⟨by decide +kernel⟩

theorem boundary266 : Fc 24299 188743680 = 20195204 := boundary boundary265 sealed265.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed266 : PLift (FullBlock 266 20195204 20221912) := ⟨by decide +kernel⟩

theorem boundary267 : Fc 24299 189005824 = 20221912 := boundary boundary266 sealed266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed267 : PLift (FullBlock 267 20221912 20248588) := ⟨by decide +kernel⟩

theorem boundary268 : Fc 24299 189267968 = 20248588 := boundary boundary267 sealed267.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed268 : PLift (FullBlock 268 20248588 20275092) := ⟨by decide +kernel⟩

theorem boundary269 : Fc 24299 189530112 = 20275092 := boundary boundary268 sealed268.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed269 : PLift (FullBlock 269 20275092 20301616) := ⟨by decide +kernel⟩

theorem boundary270 : Fc 24299 189792256 = 20301616 := boundary boundary269 sealed269.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed270 : PLift (FullBlock 270 20301616 20328207) := ⟨by decide +kernel⟩

theorem boundary271 : Fc 24299 190054400 = 20328207 := boundary boundary270 sealed270.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed271 : PLift (FullBlock 271 20328207 20354865) := ⟨by decide +kernel⟩

theorem boundary272 : Fc 24299 190316544 = 20354865 := boundary boundary271 sealed271.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed272 : PLift (FullBlock 272 20354865 20381432) := ⟨by decide +kernel⟩

theorem boundary273 : Fc 24299 190578688 = 20381432 := boundary boundary272 sealed272.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed273 : PLift (FullBlock 273 20381432 20407978) := ⟨by decide +kernel⟩

theorem boundary274 : Fc 24299 190840832 = 20407978 := boundary boundary273 sealed273.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed274 : PLift (FullBlock 274 20407978 20434415) := ⟨by decide +kernel⟩

theorem boundary275 : Fc 24299 191102976 = 20434415 := boundary boundary274 sealed274.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed275 : PLift (FullBlock 275 20434415 20461021) := ⟨by decide +kernel⟩

theorem boundary276 : Fc 24299 191365120 = 20461021 := boundary boundary275 sealed275.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed276 : PLift (FullBlock 276 20461021 20487570) := ⟨by decide +kernel⟩

theorem boundary277 : Fc 24299 191627264 = 20487570 := boundary boundary276 sealed276.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed277 : PLift (FullBlock 277 20487570 20514070) := ⟨by decide +kernel⟩

theorem boundary278 : Fc 24299 191889408 = 20514070 := boundary boundary277 sealed277.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed278 : PLift (FullBlock 278 20514070 20540582) := ⟨by decide +kernel⟩

theorem boundary279 : Fc 24299 192151552 = 20540582 := boundary boundary278 sealed278.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed279 : PLift (FullBlock 279 20540582 20567029) := ⟨by decide +kernel⟩

theorem boundary280 : Fc 24299 192413696 = 20567029 := boundary boundary279 sealed279.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed280 : PLift (FullBlock 280 20567029 20593526) := ⟨by decide +kernel⟩

theorem boundary281 : Fc 24299 192675840 = 20593526 := boundary boundary280 sealed280.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed281 : PLift (FullBlock 281 20593526 20619987) := ⟨by decide +kernel⟩

theorem boundary282 : Fc 24299 192937984 = 20619987 := boundary boundary281 sealed281.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed282 : PLift (FullBlock 282 20619987 20646421) := ⟨by decide +kernel⟩

theorem boundary283 : Fc 24299 193200128 = 20646421 := boundary boundary282 sealed282.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed283 : PLift (FullBlock 283 20646421 20672956) := ⟨by decide +kernel⟩

theorem boundary284 : Fc 24299 193462272 = 20672956 := boundary boundary283 sealed283.down

def q284 : List (ℕ × ℕ) := [(122546,20685390),(262144,20699560)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed284 : PLift (Checked 193462272 20672956 q284) := ⟨by decide +kernel⟩

theorem boundary285 : Fc 24299 193724416 = 20699560 := boundary boundary284 sealed284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed285 : PLift (FullBlock 285 20699560 20726104) := ⟨by decide +kernel⟩

theorem boundary286 : Fc 24299 193986560 = 20726104 := boundary boundary285 sealed285.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed286 : PLift (FullBlock 286 20726104 20752621) := ⟨by decide +kernel⟩

theorem boundary287 : Fc 24299 194248704 = 20752621 := boundary boundary286 sealed286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed287 : PLift (FullBlock 287 20752621 20779048) := ⟨by decide +kernel⟩

theorem boundary288 : Fc 24299 194510848 = 20779048 := boundary boundary287 sealed287.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed288 : PLift (FullBlock 288 20779048 20805608) := ⟨by decide +kernel⟩

theorem boundary289 : Fc 24299 194772992 = 20805608 := boundary boundary288 sealed288.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed289 : PLift (FullBlock 289 20805608 20832014) := ⟨by decide +kernel⟩

theorem boundary290 : Fc 24299 195035136 = 20832014 := boundary boundary289 sealed289.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed290 : PLift (FullBlock 290 20832014 20858397) := ⟨by decide +kernel⟩

theorem boundary291 : Fc 24299 195297280 = 20858397 := boundary boundary290 sealed290.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed291 : PLift (FullBlock 291 20858397 20884907) := ⟨by decide +kernel⟩

theorem boundary292 : Fc 24299 195559424 = 20884907 := boundary boundary291 sealed291.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed292 : PLift (FullBlock 292 20884907 20911423) := ⟨by decide +kernel⟩

theorem boundary293 : Fc 24299 195821568 = 20911423 := boundary boundary292 sealed292.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed293 : PLift (FullBlock 293 20911423 20938029) := ⟨by decide +kernel⟩

theorem boundary294 : Fc 24299 196083712 = 20938029 := boundary boundary293 sealed293.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed294 : PLift (FullBlock 294 20938029 20964606) := ⟨by decide +kernel⟩

theorem boundary295 : Fc 24299 196345856 = 20964606 := boundary boundary294 sealed294.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed295 : PLift (FullBlock 295 20964606 20990918) := ⟨by decide +kernel⟩

theorem boundary296 : Fc 24299 196608000 = 20990918 := boundary boundary295 sealed295.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed296 : PLift (FullBlock 296 20990918 21017369) := ⟨by decide +kernel⟩

theorem boundary297 : Fc 24299 196870144 = 21017369 := boundary boundary296 sealed296.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed297 : PLift (FullBlock 297 21017369 21043955) := ⟨by decide +kernel⟩

theorem boundary298 : Fc 24299 197132288 = 21043955 := boundary boundary297 sealed297.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed298 : PLift (FullBlock 298 21043955 21070317) := ⟨by decide +kernel⟩

theorem boundary299 : Fc 24299 197394432 = 21070317 := boundary boundary298 sealed298.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed299 : PLift (FullBlock 299 21070317 21097029) := ⟨by decide +kernel⟩

theorem boundary300 : Fc 24299 197656576 = 21097029 := boundary boundary299 sealed299.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed300 : PLift (FullBlock 300 21097029 21123399) := ⟨by decide +kernel⟩

theorem boundary301 : Fc 24299 197918720 = 21123399 := boundary boundary300 sealed300.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed301 : PLift (FullBlock 301 21123399 21149704) := ⟨by decide +kernel⟩

theorem boundary302 : Fc 24299 198180864 = 21149704 := boundary boundary301 sealed301.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed302 : PLift (FullBlock 302 21149704 21176196) := ⟨by decide +kernel⟩

theorem boundary303 : Fc 24299 198443008 = 21176196 := boundary boundary302 sealed302.down

def q303 : List (ℕ × ℕ) := [(220168,21198448),(262144,21202685)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed303 : PLift (Checked 198443008 21176196 q303) := ⟨by decide +kernel⟩

theorem boundary304 : Fc 24299 198705152 = 21202685 := boundary boundary303 sealed303.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed304 : PLift (FullBlock 304 21202685 21229275) := ⟨by decide +kernel⟩

theorem boundary305 : Fc 24299 198967296 = 21229275 := boundary boundary304 sealed304.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed305 : PLift (FullBlock 305 21229275 21255759) := ⟨by decide +kernel⟩

theorem boundary306 : Fc 24299 199229440 = 21255759 := boundary boundary305 sealed305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed306 : PLift (FullBlock 306 21255759 21282092) := ⟨by decide +kernel⟩

theorem boundary307 : Fc 24299 199491584 = 21282092 := boundary boundary306 sealed306.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed307 : PLift (FullBlock 307 21282092 21308551) := ⟨by decide +kernel⟩

theorem boundary308 : Fc 24299 199753728 = 21308551 := boundary boundary307 sealed307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed308 : PLift (FullBlock 308 21308551 21335228) := ⟨by decide +kernel⟩

theorem boundary309 : Fc 24299 200015872 = 21335228 := boundary boundary308 sealed308.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed309 : PLift (FullBlock 309 21335228 21361600) := ⟨by decide +kernel⟩

theorem boundary310 : Fc 24299 200278016 = 21361600 := boundary boundary309 sealed309.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed310 : PLift (FullBlock 310 21361600 21388050) := ⟨by decide +kernel⟩

theorem boundary311 : Fc 24299 200540160 = 21388050 := boundary boundary310 sealed310.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed311 : PLift (FullBlock 311 21388050 21414453) := ⟨by decide +kernel⟩

theorem boundary312 : Fc 24299 200802304 = 21414453 := boundary boundary311 sealed311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed312 : PLift (FullBlock 312 21414453 21441017) := ⟨by decide +kernel⟩

theorem boundary313 : Fc 24299 201064448 = 21441017 := boundary boundary312 sealed312.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed313 : PLift (FullBlock 313 21441017 21467426) := ⟨by decide +kernel⟩

theorem boundary314 : Fc 24299 201326592 = 21467426 := boundary boundary313 sealed313.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed314 : PLift (FullBlock 314 21467426 21493896) := ⟨by decide +kernel⟩

theorem boundary315 : Fc 24299 201588736 = 21493896 := boundary boundary314 sealed314.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed315 : PLift (FullBlock 315 21493896 21520424) := ⟨by decide +kernel⟩

theorem boundary316 : Fc 24299 201850880 = 21520424 := boundary boundary315 sealed315.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed316 : PLift (FullBlock 316 21520424 21546883) := ⟨by decide +kernel⟩

theorem boundary317 : Fc 24299 202113024 = 21546883 := boundary boundary316 sealed316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed317 : PLift (FullBlock 317 21546883 21573273) := ⟨by decide +kernel⟩

theorem boundary318 : Fc 24299 202375168 = 21573273 := boundary boundary317 sealed317.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed318 : PLift (FullBlock 318 21573273 21599774) := ⟨by decide +kernel⟩

theorem boundary319 : Fc 24299 202637312 = 21599774 := boundary boundary318 sealed318.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed319 : PLift (FullBlock 319 21599774 21626217) := ⟨by decide +kernel⟩

theorem boundary320 : Fc 24299 202899456 = 21626217 := boundary boundary319 sealed319.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed320 : PLift (FullBlock 320 21626217 21652823) := ⟨by decide +kernel⟩

theorem boundary321 : Fc 24299 203161600 = 21652823 := boundary boundary320 sealed320.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed321 : PLift (FullBlock 321 21652823 21679098) := ⟨by decide +kernel⟩

theorem boundary322 : Fc 24299 203423744 = 21679098 := boundary boundary321 sealed321.down

def q322 : List (ℕ × ℕ) := [(113483,21690651),(262144,21705628)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed322 : PLift (Checked 203423744 21679098 q322) := ⟨by decide +kernel⟩

theorem boundary323 : Fc 24299 203685888 = 21705628 := boundary boundary322 sealed322.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed323 : PLift (FullBlock 323 21705628 21732019) := ⟨by decide +kernel⟩

theorem boundary324 : Fc 24299 203948032 = 21732019 := boundary boundary323 sealed323.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed324 : PLift (FullBlock 324 21732019 21758413) := ⟨by decide +kernel⟩

theorem boundary325 : Fc 24299 204210176 = 21758413 := boundary boundary324 sealed324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed325 : PLift (FullBlock 325 21758413 21784865) := ⟨by decide +kernel⟩

theorem boundary326 : Fc 24299 204472320 = 21784865 := boundary boundary325 sealed325.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed326 : PLift (FullBlock 326 21784865 21811162) := ⟨by decide +kernel⟩

theorem boundary327 : Fc 24299 204734464 = 21811162 := boundary boundary326 sealed326.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed327 : PLift (FullBlock 327 21811162 21837682) := ⟨by decide +kernel⟩

theorem boundary328 : Fc 24299 204996608 = 21837682 := boundary boundary327 sealed327.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed328 : PLift (FullBlock 328 21837682 21864088) := ⟨by decide +kernel⟩

theorem boundary329 : Fc 24299 205258752 = 21864088 := boundary boundary328 sealed328.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed329 : PLift (FullBlock 329 21864088 21890594) := ⟨by decide +kernel⟩

theorem boundary330 : Fc 24299 205520896 = 21890594 := boundary boundary329 sealed329.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed330 : PLift (FullBlock 330 21890594 21917026) := ⟨by decide +kernel⟩

theorem boundary331 : Fc 24299 205783040 = 21917026 := boundary boundary330 sealed330.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed331 : PLift (FullBlock 331 21917026 21943453) := ⟨by decide +kernel⟩

theorem boundary332 : Fc 24299 206045184 = 21943453 := boundary boundary331 sealed331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed332 : PLift (FullBlock 332 21943453 21969802) := ⟨by decide +kernel⟩

theorem boundary333 : Fc 24299 206307328 = 21969802 := boundary boundary332 sealed332.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed333 : PLift (FullBlock 333 21969802 21996316) := ⟨by decide +kernel⟩

theorem boundary334 : Fc 24299 206569472 = 21996316 := boundary boundary333 sealed333.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed334 : PLift (FullBlock 334 21996316 22022713) := ⟨by decide +kernel⟩

theorem boundary335 : Fc 24299 206831616 = 22022713 := boundary boundary334 sealed334.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed335 : PLift (FullBlock 335 22022713 22049184) := ⟨by decide +kernel⟩

theorem boundary336 : Fc 24299 207093760 = 22049184 := boundary boundary335 sealed335.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed336 : PLift (FullBlock 336 22049184 22075631) := ⟨by decide +kernel⟩

theorem boundary337 : Fc 24299 207355904 = 22075631 := boundary boundary336 sealed336.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed337 : PLift (FullBlock 337 22075631 22102082) := ⟨by decide +kernel⟩

theorem boundary338 : Fc 24299 207618048 = 22102082 := boundary boundary337 sealed337.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed338 : PLift (FullBlock 338 22102082 22128429) := ⟨by decide +kernel⟩

theorem boundary339 : Fc 24299 207880192 = 22128429 := boundary boundary338 sealed338.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed339 : PLift (FullBlock 339 22128429 22154850) := ⟨by decide +kernel⟩

theorem boundary340 : Fc 24299 208142336 = 22154850 := boundary boundary339 sealed339.down

def q340 : List (ℕ × ℕ) := [(70820,22162010),(262144,22181336)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed340 : PLift (Checked 208142336 22154850 q340) := ⟨by decide +kernel⟩

theorem boundary341 : Fc 24299 208404480 = 22181336 := boundary boundary340 sealed340.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed341 : PLift (FullBlock 341 22181336 22207802) := ⟨by decide +kernel⟩

theorem boundary342 : Fc 24299 208666624 = 22207802 := boundary boundary341 sealed341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed342 : PLift (FullBlock 342 22207802 22234182) := ⟨by decide +kernel⟩

theorem boundary343 : Fc 24299 208928768 = 22234182 := boundary boundary342 sealed342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed343 : PLift (FullBlock 343 22234182 22260547) := ⟨by decide +kernel⟩

theorem boundary344 : Fc 24299 209190912 = 22260547 := boundary boundary343 sealed343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed344 : PLift (FullBlock 344 22260547 22286934) := ⟨by decide +kernel⟩

theorem boundary345 : Fc 24299 209453056 = 22286934 := boundary boundary344 sealed344.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed345 : PLift (FullBlock 345 22286934 22313219) := ⟨by decide +kernel⟩

theorem boundary346 : Fc 24299 209715200 = 22313219 := boundary boundary345 sealed345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed346 : PLift (FullBlock 346 22313219 22339562) := ⟨by decide +kernel⟩

theorem boundary347 : Fc 24299 209977344 = 22339562 := boundary boundary346 sealed346.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed347 : PLift (FullBlock 347 22339562 22365878) := ⟨by decide +kernel⟩

theorem boundary348 : Fc 24299 210239488 = 22365878 := boundary boundary347 sealed347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed348 : PLift (FullBlock 348 22365878 22392343) := ⟨by decide +kernel⟩

theorem boundary349 : Fc 24299 210501632 = 22392343 := boundary boundary348 sealed348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed349 : PLift (FullBlock 349 22392343 22418755) := ⟨by decide +kernel⟩

theorem boundary350 : Fc 24299 210763776 = 22418755 := boundary boundary349 sealed349.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed350 : PLift (FullBlock 350 22418755 22445265) := ⟨by decide +kernel⟩

theorem boundary351 : Fc 24299 211025920 = 22445265 := boundary boundary350 sealed350.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed351 : PLift (FullBlock 351 22445265 22471575) := ⟨by decide +kernel⟩

theorem boundary352 : Fc 24299 211288064 = 22471575 := boundary boundary351 sealed351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed352 : PLift (FullBlock 352 22471575 22497992) := ⟨by decide +kernel⟩

theorem boundary353 : Fc 24299 211550208 = 22497992 := boundary boundary352 sealed352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed353 : PLift (FullBlock 353 22497992 22524466) := ⟨by decide +kernel⟩

theorem boundary354 : Fc 24299 211812352 = 22524466 := boundary boundary353 sealed353.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed354 : PLift (FullBlock 354 22524466 22550755) := ⟨by decide +kernel⟩

theorem boundary355 : Fc 24299 212074496 = 22550755 := boundary boundary354 sealed354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed355 : PLift (FullBlock 355 22550755 22577374) := ⟨by decide +kernel⟩

theorem boundary356 : Fc 24299 212336640 = 22577374 := boundary boundary355 sealed355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed356 : PLift (FullBlock 356 22577374 22603762) := ⟨by decide +kernel⟩

theorem boundary357 : Fc 24299 212598784 = 22603762 := boundary boundary356 sealed356.down

def q357 : List (ℕ × ℕ) := [(92282,22613050),(262144,22630259)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed357 : PLift (Checked 212598784 22603762 q357) := ⟨by decide +kernel⟩

theorem boundary358 : Fc 24299 212860928 = 22630259 := boundary boundary357 sealed357.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed358 : PLift (FullBlock 358 22630259 22656631) := ⟨by decide +kernel⟩

theorem boundary359 : Fc 24299 213123072 = 22656631 := boundary boundary358 sealed358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed359 : PLift (FullBlock 359 22656631 22682941) := ⟨by decide +kernel⟩

theorem boundary360 : Fc 24299 213385216 = 22682941 := boundary boundary359 sealed359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed360 : PLift (FullBlock 360 22682941 22709218) := ⟨by decide +kernel⟩

theorem boundary361 : Fc 24299 213647360 = 22709218 := boundary boundary360 sealed360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed361 : PLift (FullBlock 361 22709218 22735639) := ⟨by decide +kernel⟩

theorem boundary362 : Fc 24299 213909504 = 22735639 := boundary boundary361 sealed361.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed362 : PLift (FullBlock 362 22735639 22762061) := ⟨by decide +kernel⟩

theorem boundary363 : Fc 24299 214171648 = 22762061 := boundary boundary362 sealed362.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed363 : PLift (FullBlock 363 22762061 22788451) := ⟨by decide +kernel⟩

theorem boundary364 : Fc 24299 214433792 = 22788451 := boundary boundary363 sealed363.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed364 : PLift (FullBlock 364 22788451 22814721) := ⟨by decide +kernel⟩

theorem boundary365 : Fc 24299 214695936 = 22814721 := boundary boundary364 sealed364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed365 : PLift (FullBlock 365 22814721 22841114) := ⟨by decide +kernel⟩

theorem boundary366 : Fc 24299 214958080 = 22841114 := boundary boundary365 sealed365.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed366 : PLift (FullBlock 366 22841114 22867487) := ⟨by decide +kernel⟩

theorem boundary367 : Fc 24299 215220224 = 22867487 := boundary boundary366 sealed366.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed367 : PLift (FullBlock 367 22867487 22893889) := ⟨by decide +kernel⟩

theorem boundary368 : Fc 24299 215482368 = 22893889 := boundary boundary367 sealed367.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed368 : PLift (FullBlock 368 22893889 22920203) := ⟨by decide +kernel⟩

theorem boundary369 : Fc 24299 215744512 = 22920203 := boundary boundary368 sealed368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed369 : PLift (FullBlock 369 22920203 22946554) := ⟨by decide +kernel⟩

theorem boundary370 : Fc 24299 216006656 = 22946554 := boundary boundary369 sealed369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed370 : PLift (FullBlock 370 22946554 22972863) := ⟨by decide +kernel⟩

theorem boundary371 : Fc 24299 216268800 = 22972863 := boundary boundary370 sealed370.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed371 : PLift (FullBlock 371 22972863 22999192) := ⟨by decide +kernel⟩

theorem boundary372 : Fc 24299 216530944 = 22999192 := boundary boundary371 sealed371.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed372 : PLift (FullBlock 372 22999192 23025416) := ⟨by decide +kernel⟩

theorem boundary373 : Fc 24299 216793088 = 23025416 := boundary boundary372 sealed372.down

def q373 : List (ℕ × ℕ) := [(182858,23043839),(262144,23051836)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed373 : PLift (Checked 216793088 23025416 q373) := ⟨by decide +kernel⟩

theorem boundary374 : Fc 24299 217055232 = 23051836 := boundary boundary373 sealed373.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed374 : PLift (FullBlock 374 23051836 23078404) := ⟨by decide +kernel⟩

theorem boundary375 : Fc 24299 217317376 = 23078404 := boundary boundary374 sealed374.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed375 : PLift (FullBlock 375 23078404 23104650) := ⟨by decide +kernel⟩

theorem boundary376 : Fc 24299 217579520 = 23104650 := boundary boundary375 sealed375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed376 : PLift (FullBlock 376 23104650 23130999) := ⟨by decide +kernel⟩

theorem boundary377 : Fc 24299 217841664 = 23130999 := boundary boundary376 sealed376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed377 : PLift (FullBlock 377 23130999 23157260) := ⟨by decide +kernel⟩

theorem boundary378 : Fc 24299 218103808 = 23157260 := boundary boundary377 sealed377.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed378 : PLift (FullBlock 378 23157260 23183695) := ⟨by decide +kernel⟩

theorem boundary379 : Fc 24299 218365952 = 23183695 := boundary boundary378 sealed378.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed379 : PLift (FullBlock 379 23183695 23209990) := ⟨by decide +kernel⟩

theorem boundary380 : Fc 24299 218628096 = 23209990 := boundary boundary379 sealed379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed380 : PLift (FullBlock 380 23209990 23236439) := ⟨by decide +kernel⟩

theorem boundary381 : Fc 24299 218890240 = 23236439 := boundary boundary380 sealed380.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed381 : PLift (FullBlock 381 23236439 23262688) := ⟨by decide +kernel⟩

theorem boundary382 : Fc 24299 219152384 = 23262688 := boundary boundary381 sealed381.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed382 : PLift (FullBlock 382 23262688 23289138) := ⟨by decide +kernel⟩

theorem boundary383 : Fc 24299 219414528 = 23289138 := boundary boundary382 sealed382.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed383 : PLift (FullBlock 383 23289138 23315418) := ⟨by decide +kernel⟩

theorem boundary384 : Fc 24299 219676672 = 23315418 := boundary boundary383 sealed383.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed384 : PLift (FullBlock 384 23315418 23341822) := ⟨by decide +kernel⟩

theorem boundary385 : Fc 24299 219938816 = 23341822 := boundary boundary384 sealed384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed385 : PLift (FullBlock 385 23341822 23368047) := ⟨by decide +kernel⟩

theorem boundary386 : Fc 24299 220200960 = 23368047 := boundary boundary385 sealed385.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed386 : PLift (FullBlock 386 23368047 23394555) := ⟨by decide +kernel⟩

theorem boundary387 : Fc 24299 220463104 = 23394555 := boundary boundary386 sealed386.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed387 : PLift (FullBlock 387 23394555 23420928) := ⟨by decide +kernel⟩

theorem boundary388 : Fc 24299 220725248 = 23420928 := boundary boundary387 sealed387.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed388 : PLift (FullBlock 388 23420928 23447230) := ⟨by decide +kernel⟩

theorem boundary389 : Fc 24299 220987392 = 23447230 := boundary boundary388 sealed388.down

def q389 : List (ℕ × ℕ) := [(81050,23455428),(262144,23473616)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed389 : PLift (Checked 220987392 23447230 q389) := ⟨by decide +kernel⟩

theorem boundary390 : Fc 24299 221249536 = 23473616 := boundary boundary389 sealed389.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed390 : PLift (FullBlock 390 23473616 23500102) := ⟨by decide +kernel⟩

theorem boundary391 : Fc 24299 221511680 = 23500102 := boundary boundary390 sealed390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed391 : PLift (FullBlock 391 23500102 23526522) := ⟨by decide +kernel⟩

theorem boundary392 : Fc 24299 221773824 = 23526522 := boundary boundary391 sealed391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed392 : PLift (FullBlock 392 23526522 23552702) := ⟨by decide +kernel⟩

theorem boundary393 : Fc 24299 222035968 = 23552702 := boundary boundary392 sealed392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed393 : PLift (FullBlock 393 23552702 23579070) := ⟨by decide +kernel⟩

theorem boundary394 : Fc 24299 222298112 = 23579070 := boundary boundary393 sealed393.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed394 : PLift (FullBlock 394 23579070 23605352) := ⟨by decide +kernel⟩

theorem boundary395 : Fc 24299 222560256 = 23605352 := boundary boundary394 sealed394.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed395 : PLift (FullBlock 395 23605352 23631609) := ⟨by decide +kernel⟩

theorem boundary396 : Fc 24299 222822400 = 23631609 := boundary boundary395 sealed395.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed396 : PLift (FullBlock 396 23631609 23657915) := ⟨by decide +kernel⟩

theorem boundary397 : Fc 24299 223084544 = 23657915 := boundary boundary396 sealed396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed397 : PLift (FullBlock 397 23657915 23684307) := ⟨by decide +kernel⟩

theorem boundary398 : Fc 24299 223346688 = 23684307 := boundary boundary397 sealed397.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed398 : PLift (FullBlock 398 23684307 23710525) := ⟨by decide +kernel⟩

theorem boundary399 : Fc 24299 223608832 = 23710525 := boundary boundary398 sealed398.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed399 : PLift (FullBlock 399 23710525 23737016) := ⟨by decide +kernel⟩

theorem boundary400 : Fc 24299 223870976 = 23737016 := boundary boundary399 sealed399.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed400 : PLift (FullBlock 400 23737016 23763327) := ⟨by decide +kernel⟩

theorem boundary401 : Fc 24299 224133120 = 23763327 := boundary boundary400 sealed400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed401 : PLift (FullBlock 401 23763327 23789557) := ⟨by decide +kernel⟩

theorem boundary402 : Fc 24299 224395264 = 23789557 := boundary boundary401 sealed401.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed402 : PLift (FullBlock 402 23789557 23815892) := ⟨by decide +kernel⟩

theorem boundary403 : Fc 24299 224657408 = 23815892 := boundary boundary402 sealed402.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed403 : PLift (FullBlock 403 23815892 23842272) := ⟨by decide +kernel⟩

theorem boundary404 : Fc 24299 224919552 = 23842272 := boundary boundary403 sealed403.down

def q404 : List (ℕ × ℕ) := [(58985,23848170),(262144,23868430)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed404 : PLift (Checked 224919552 23842272 q404) := ⟨by decide +kernel⟩

theorem boundary405 : Fc 24299 225181696 = 23868430 := boundary boundary404 sealed404.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed405 : PLift (FullBlock 405 23868430 23894761) := ⟨by decide +kernel⟩

theorem boundary406 : Fc 24299 225443840 = 23894761 := boundary boundary405 sealed405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed406 : PLift (FullBlock 406 23894761 23921162) := ⟨by decide +kernel⟩

theorem boundary407 : Fc 24299 225705984 = 23921162 := boundary boundary406 sealed406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed407 : PLift (FullBlock 407 23921162 23947457) := ⟨by decide +kernel⟩

theorem boundary408 : Fc 24299 225968128 = 23947457 := boundary boundary407 sealed407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed408 : PLift (FullBlock 408 23947457 23973741) := ⟨by decide +kernel⟩

theorem boundary409 : Fc 24299 226230272 = 23973741 := boundary boundary408 sealed408.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed409 : PLift (FullBlock 409 23973741 24000007) := ⟨by decide +kernel⟩

theorem boundary410 : Fc 24299 226492416 = 24000007 := boundary boundary409 sealed409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed410 : PLift (FullBlock 410 24000007 24026276) := ⟨by decide +kernel⟩

theorem boundary411 : Fc 24299 226754560 = 24026276 := boundary boundary410 sealed410.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed411 : PLift (FullBlock 411 24026276 24052695) := ⟨by decide +kernel⟩

theorem boundary412 : Fc 24299 227016704 = 24052695 := boundary boundary411 sealed411.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed412 : PLift (FullBlock 412 24052695 24078927) := ⟨by decide +kernel⟩

theorem boundary413 : Fc 24299 227278848 = 24078927 := boundary boundary412 sealed412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed413 : PLift (FullBlock 413 24078927 24105191) := ⟨by decide +kernel⟩

theorem boundary414 : Fc 24299 227540992 = 24105191 := boundary boundary413 sealed413.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed414 : PLift (FullBlock 414 24105191 24131580) := ⟨by decide +kernel⟩

theorem boundary415 : Fc 24299 227803136 = 24131580 := boundary boundary414 sealed414.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed415 : PLift (FullBlock 415 24131580 24157938) := ⟨by decide +kernel⟩

theorem boundary416 : Fc 24299 228065280 = 24157938 := boundary boundary415 sealed415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed416 : PLift (FullBlock 416 24157938 24184416) := ⟨by decide +kernel⟩

theorem boundary417 : Fc 24299 228327424 = 24184416 := boundary boundary416 sealed416.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed417 : PLift (FullBlock 417 24184416 24210584) := ⟨by decide +kernel⟩

theorem boundary418 : Fc 24299 228589568 = 24210584 := boundary boundary417 sealed417.down

def q418 : List (ℕ × ℕ) := [(120018,24222530),(262144,24236814)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed418 : PLift (Checked 228589568 24210584 q418) := ⟨by decide +kernel⟩

theorem boundary419 : Fc 24299 228851712 = 24236814 := boundary boundary418 sealed418.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed419 : PLift (FullBlock 419 24236814 24263064) := ⟨by decide +kernel⟩

theorem boundary420 : Fc 24299 229113856 = 24263064 := boundary boundary419 sealed419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed420 : PLift (FullBlock 420 24263064 24289322) := ⟨by decide +kernel⟩

theorem boundary421 : Fc 24299 229376000 = 24289322 := boundary boundary420 sealed420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed421 : PLift (FullBlock 421 24289322 24315613) := ⟨by decide +kernel⟩

theorem boundary422 : Fc 24299 229638144 = 24315613 := boundary boundary421 sealed421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed422 : PLift (FullBlock 422 24315613 24341876) := ⟨by decide +kernel⟩

theorem boundary423 : Fc 24299 229900288 = 24341876 := boundary boundary422 sealed422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed423 : PLift (FullBlock 423 24341876 24368111) := ⟨by decide +kernel⟩

theorem boundary424 : Fc 24299 230162432 = 24368111 := boundary boundary423 sealed423.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed424 : PLift (FullBlock 424 24368111 24394424) := ⟨by decide +kernel⟩

theorem boundary425 : Fc 24299 230424576 = 24394424 := boundary boundary424 sealed424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed425 : PLift (FullBlock 425 24394424 24420672) := ⟨by decide +kernel⟩

theorem boundary426 : Fc 24299 230686720 = 24420672 := boundary boundary425 sealed425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed426 : PLift (FullBlock 426 24420672 24446934) := ⟨by decide +kernel⟩

theorem boundary427 : Fc 24299 230948864 = 24446934 := boundary boundary426 sealed426.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed427 : PLift (FullBlock 427 24446934 24473182) := ⟨by decide +kernel⟩

theorem boundary428 : Fc 24299 231211008 = 24473182 := boundary boundary427 sealed427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed428 : PLift (FullBlock 428 24473182 24499588) := ⟨by decide +kernel⟩

theorem boundary429 : Fc 24299 231473152 = 24499588 := boundary boundary428 sealed428.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed429 : PLift (FullBlock 429 24499588 24525888) := ⟨by decide +kernel⟩

theorem boundary430 : Fc 24299 231735296 = 24525888 := boundary boundary429 sealed429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed430 : PLift (FullBlock 430 24525888 24552253) := ⟨by decide +kernel⟩

theorem boundary431 : Fc 24299 231997440 = 24552253 := boundary boundary430 sealed430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed431 : PLift (FullBlock 431 24552253 24578461) := ⟨by decide +kernel⟩

theorem boundary432 : Fc 24299 232259584 = 24578461 := boundary boundary431 sealed431.down

def q432 : List (ℕ × ℕ) := [(6422,24579085),(262144,24604715)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed432 : PLift (Checked 232259584 24578461 q432) := ⟨by decide +kernel⟩

theorem boundary433 : Fc 24299 232521728 = 24604715 := boundary boundary432 sealed432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed433 : PLift (FullBlock 433 24604715 24630940) := ⟨by decide +kernel⟩

theorem boundary434 : Fc 24299 232783872 = 24630940 := boundary boundary433 sealed433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed434 : PLift (FullBlock 434 24630940 24657283) := ⟨by decide +kernel⟩

theorem boundary435 : Fc 24299 233046016 = 24657283 := boundary boundary434 sealed434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed435 : PLift (FullBlock 435 24657283 24683598) := ⟨by decide +kernel⟩

theorem boundary436 : Fc 24299 233308160 = 24683598 := boundary boundary435 sealed435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed436 : PLift (FullBlock 436 24683598 24709838) := ⟨by decide +kernel⟩

theorem boundary437 : Fc 24299 233570304 = 24709838 := boundary boundary436 sealed436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed437 : PLift (FullBlock 437 24709838 24736182) := ⟨by decide +kernel⟩

theorem boundary438 : Fc 24299 233832448 = 24736182 := boundary boundary437 sealed437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed438 : PLift (FullBlock 438 24736182 24762461) := ⟨by decide +kernel⟩

theorem boundary439 : Fc 24299 234094592 = 24762461 := boundary boundary438 sealed438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed439 : PLift (FullBlock 439 24762461 24788739) := ⟨by decide +kernel⟩

theorem boundary440 : Fc 24299 234356736 = 24788739 := boundary boundary439 sealed439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed440 : PLift (FullBlock 440 24788739 24814889) := ⟨by decide +kernel⟩

theorem boundary441 : Fc 24299 234618880 = 24814889 := boundary boundary440 sealed440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed441 : PLift (FullBlock 441 24814889 24841112) := ⟨by decide +kernel⟩

theorem boundary442 : Fc 24299 234881024 = 24841112 := boundary boundary441 sealed441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed442 : PLift (FullBlock 442 24841112 24867430) := ⟨by decide +kernel⟩

theorem boundary443 : Fc 24299 235143168 = 24867430 := boundary boundary442 sealed442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed443 : PLift (FullBlock 443 24867430 24893691) := ⟨by decide +kernel⟩

theorem boundary444 : Fc 24299 235405312 = 24893691 := boundary boundary443 sealed443.down

def q444 : List (ℕ × ℕ) := [(247967,24918558),(262144,24919973)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed444 : PLift (Checked 235405312 24893691 q444) := ⟨by decide +kernel⟩

theorem boundary445 : Fc 24299 235667456 = 24919973 := boundary boundary444 sealed444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed445 : PLift (FullBlock 445 24919973 24946207) := ⟨by decide +kernel⟩

theorem boundary446 : Fc 24299 235929600 = 24946207 := boundary boundary445 sealed445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed446 : PLift (FullBlock 446 24946207 24972427) := ⟨by decide +kernel⟩

theorem boundary447 : Fc 24299 236191744 = 24972427 := boundary boundary446 sealed446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed447 : PLift (FullBlock 447 24972427 24998607) := ⟨by decide +kernel⟩

theorem boundary448 : Fc 24299 236453888 = 24998607 := boundary boundary447 sealed447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed448 : PLift (FullBlock 448 24998607 25024865) := ⟨by decide +kernel⟩

theorem boundary449 : Fc 24299 236716032 = 25024865 := boundary boundary448 sealed448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed449 : PLift (FullBlock 449 25024865 25050975) := ⟨by decide +kernel⟩

theorem boundary450 : Fc 24299 236978176 = 25050975 := boundary boundary449 sealed449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed450 : PLift (FullBlock 450 25050975 25077195) := ⟨by decide +kernel⟩

theorem boundary451 : Fc 24299 237240320 = 25077195 := boundary boundary450 sealed450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed451 : PLift (FullBlock 451 25077195 25103388) := ⟨by decide +kernel⟩

theorem boundary452 : Fc 24299 237502464 = 25103388 := boundary boundary451 sealed451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed452 : PLift (FullBlock 452 25103388 25129480) := ⟨by decide +kernel⟩

theorem boundary453 : Fc 24299 237764608 = 25129480 := boundary boundary452 sealed452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed453 : PLift (FullBlock 453 25129480 25155852) := ⟨by decide +kernel⟩

theorem boundary454 : Fc 24299 238026752 = 25155852 := boundary boundary453 sealed453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed454 : PLift (FullBlock 454 25155852 25182110) := ⟨by decide +kernel⟩

theorem boundary455 : Fc 24299 238288896 = 25182110 := boundary boundary454 sealed454.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed455 : PLift (FullBlock 455 25182110 25208377) := ⟨by decide +kernel⟩

theorem boundary456 : Fc 24299 238551040 = 25208377 := boundary boundary455 sealed455.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed456 : PLift (FullBlock 456 25208377 25234641) := ⟨by decide +kernel⟩

theorem boundary457 : Fc 24299 238813184 = 25234641 := boundary boundary456 sealed456.down

def q457 : List (ℕ × ℕ) := [(65088,25241231),(262144,25261034)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed457 : PLift (Checked 238813184 25234641 q457) := ⟨by decide +kernel⟩

theorem boundary458 : Fc 24299 239075328 = 25261034 := boundary boundary457 sealed457.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed458 : PLift (FullBlock 458 25261034 25287207) := ⟨by decide +kernel⟩

theorem boundary459 : Fc 24299 239337472 = 25287207 := boundary boundary458 sealed458.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed459 : PLift (FullBlock 459 25287207 25313551) := ⟨by decide +kernel⟩

theorem boundary460 : Fc 24299 239599616 = 25313551 := boundary boundary459 sealed459.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed460 : PLift (FullBlock 460 25313551 25339888) := ⟨by decide +kernel⟩

theorem boundary461 : Fc 24299 239861760 = 25339888 := boundary boundary460 sealed460.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed461 : PLift (FullBlock 461 25339888 25366188) := ⟨by decide +kernel⟩

theorem boundary462 : Fc 24299 240123904 = 25366188 := boundary boundary461 sealed461.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed462 : PLift (FullBlock 462 25366188 25392289) := ⟨by decide +kernel⟩

theorem boundary463 : Fc 24299 240386048 = 25392289 := boundary boundary462 sealed462.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed463 : PLift (FullBlock 463 25392289 25418569) := ⟨by decide +kernel⟩

theorem boundary464 : Fc 24299 240648192 = 25418569 := boundary boundary463 sealed463.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed464 : PLift (FullBlock 464 25418569 25444753) := ⟨by decide +kernel⟩

theorem boundary465 : Fc 24299 240910336 = 25444753 := boundary boundary464 sealed464.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed465 : PLift (FullBlock 465 25444753 25470942) := ⟨by decide +kernel⟩

theorem boundary466 : Fc 24299 241172480 = 25470942 := boundary boundary465 sealed465.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed466 : PLift (FullBlock 466 25470942 25497122) := ⟨by decide +kernel⟩

theorem boundary467 : Fc 24299 241434624 = 25497122 := boundary boundary466 sealed466.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed467 : PLift (FullBlock 467 25497122 25523388) := ⟨by decide +kernel⟩

theorem boundary468 : Fc 24299 241696768 = 25523388 := boundary boundary467 sealed467.down

def q468 : List (ℕ × ℕ) := [(246898,25548053),(262144,25549554)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed468 : PLift (Checked 241696768 25523388 q468) := ⟨by decide +kernel⟩

theorem boundary469 : Fc 24299 241958912 = 25549554 := boundary boundary468 sealed468.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed469 : PLift (FullBlock 469 25549554 25575869) := ⟨by decide +kernel⟩

theorem boundary470 : Fc 24299 242221056 = 25575869 := boundary boundary469 sealed469.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed470 : PLift (FullBlock 470 25575869 25602027) := ⟨by decide +kernel⟩

theorem boundary471 : Fc 24299 242483200 = 25602027 := boundary boundary470 sealed470.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed471 : PLift (FullBlock 471 25602027 25628262) := ⟨by decide +kernel⟩

theorem boundary472 : Fc 24299 242745344 = 25628262 := boundary boundary471 sealed471.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed472 : PLift (FullBlock 472 25628262 25654529) := ⟨by decide +kernel⟩

theorem boundary473 : Fc 24299 243007488 = 25654529 := boundary boundary472 sealed472.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed473 : PLift (FullBlock 473 25654529 25680729) := ⟨by decide +kernel⟩

theorem boundary474 : Fc 24299 243269632 = 25680729 := boundary boundary473 sealed473.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed474 : PLift (FullBlock 474 25680729 25706832) := ⟨by decide +kernel⟩

theorem boundary475 : Fc 24299 243531776 = 25706832 := boundary boundary474 sealed474.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed475 : PLift (FullBlock 475 25706832 25733064) := ⟨by decide +kernel⟩

theorem boundary476 : Fc 24299 243793920 = 25733064 := boundary boundary475 sealed475.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed476 : PLift (FullBlock 476 25733064 25759273) := ⟨by decide +kernel⟩

theorem boundary477 : Fc 24299 244056064 = 25759273 := boundary boundary476 sealed476.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed477 : PLift (FullBlock 477 25759273 25785419) := ⟨by decide +kernel⟩

theorem boundary478 : Fc 24299 244318208 = 25785419 := boundary boundary477 sealed477.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed478 : PLift (FullBlock 478 25785419 25811591) := ⟨by decide +kernel⟩

theorem boundary479 : Fc 24299 244580352 = 25811591 := boundary boundary478 sealed478.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed479 : PLift (FullBlock 479 25811591 25837816) := ⟨by decide +kernel⟩

theorem boundary480 : Fc 24299 244842496 = 25837816 := boundary boundary479 sealed479.down

def q480 : List (ℕ × ℕ) := [(15979,25839438),(262144,25864161)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed480 : PLift (Checked 244842496 25837816 q480) := ⟨by decide +kernel⟩

theorem boundary481 : Fc 24299 245104640 = 25864161 := boundary boundary480 sealed480.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed481 : PLift (FullBlock 481 25864161 25890298) := ⟨by decide +kernel⟩

theorem boundary482 : Fc 24299 245366784 = 25890298 := boundary boundary481 sealed481.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed482 : PLift (FullBlock 482 25890298 25916526) := ⟨by decide +kernel⟩

theorem boundary483 : Fc 24299 245628928 = 25916526 := boundary boundary482 sealed482.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed483 : PLift (FullBlock 483 25916526 25942675) := ⟨by decide +kernel⟩

theorem boundary484 : Fc 24299 245891072 = 25942675 := boundary boundary483 sealed483.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed484 : PLift (FullBlock 484 25942675 25968937) := ⟨by decide +kernel⟩

theorem boundary485 : Fc 24299 246153216 = 25968937 := boundary boundary484 sealed484.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed485 : PLift (FullBlock 485 25968937 25995054) := ⟨by decide +kernel⟩

theorem boundary486 : Fc 24299 246415360 = 25995054 := boundary boundary485 sealed485.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed486 : PLift (FullBlock 486 25995054 26021206) := ⟨by decide +kernel⟩

theorem boundary487 : Fc 24299 246677504 = 26021206 := boundary boundary486 sealed486.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed487 : PLift (FullBlock 487 26021206 26047447) := ⟨by decide +kernel⟩

theorem boundary488 : Fc 24299 246939648 = 26047447 := boundary boundary487 sealed487.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed488 : PLift (FullBlock 488 26047447 26073615) := ⟨by decide +kernel⟩

theorem boundary489 : Fc 24299 247201792 = 26073615 := boundary boundary488 sealed488.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed489 : PLift (FullBlock 489 26073615 26099798) := ⟨by decide +kernel⟩

theorem boundary490 : Fc 24299 247463936 = 26099798 := boundary boundary489 sealed489.down

def q490 : List (ℕ × ℕ) := [(162696,26116132),(262144,26126116)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed490 : PLift (Checked 247463936 26099798 q490) := ⟨by decide +kernel⟩

theorem boundary491 : Fc 24299 247726080 = 26126116 := boundary boundary490 sealed490.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed491 : PLift (FullBlock 491 26126116 26152354) := ⟨by decide +kernel⟩

theorem boundary492 : Fc 24299 247988224 = 26152354 := boundary boundary491 sealed491.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed492 : PLift (FullBlock 492 26152354 26178507) := ⟨by decide +kernel⟩

theorem boundary493 : Fc 24299 248250368 = 26178507 := boundary boundary492 sealed492.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed493 : PLift (FullBlock 493 26178507 26204695) := ⟨by decide +kernel⟩

theorem boundary494 : Fc 24299 248512512 = 26204695 := boundary boundary493 sealed493.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed494 : PLift (FullBlock 494 26204695 26230957) := ⟨by decide +kernel⟩

theorem boundary495 : Fc 24299 248774656 = 26230957 := boundary boundary494 sealed494.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed495 : PLift (FullBlock 495 26230957 26257037) := ⟨by decide +kernel⟩

theorem boundary496 : Fc 24299 249036800 = 26257037 := boundary boundary495 sealed495.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed496 : PLift (FullBlock 496 26257037 26283302) := ⟨by decide +kernel⟩

theorem boundary497 : Fc 24299 249298944 = 26283302 := boundary boundary496 sealed496.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed497 : PLift (FullBlock 497 26283302 26309352) := ⟨by decide +kernel⟩

theorem boundary498 : Fc 24299 249561088 = 26309352 := boundary boundary497 sealed497.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed498 : PLift (FullBlock 498 26309352 26335581) := ⟨by decide +kernel⟩

theorem boundary499 : Fc 24299 249823232 = 26335581 := boundary boundary498 sealed498.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed499 : PLift (FullBlock 499 26335581 26361602) := ⟨by decide +kernel⟩

theorem boundary500 : Fc 24299 250085376 = 26361602 := boundary boundary499 sealed499.down

def q500 : List (ℕ × ℕ) := [(169849,26378667),(262144,26387880)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed500 : PLift (Checked 250085376 26361602 q500) := ⟨by decide +kernel⟩

theorem boundary501 : Fc 24299 250347520 = 26387880 := boundary boundary500 sealed500.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed501 : PLift (FullBlock 501 26387880 26413971) := ⟨by decide +kernel⟩

theorem boundary502 : Fc 24299 250609664 = 26413971 := boundary boundary501 sealed501.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed502 : PLift (FullBlock 502 26413971 26439928) := ⟨by decide +kernel⟩

theorem boundary503 : Fc 24299 250871808 = 26439928 := boundary boundary502 sealed502.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed503 : PLift (FullBlock 503 26439928 26466117) := ⟨by decide +kernel⟩

theorem boundary504 : Fc 24299 251133952 = 26466117 := boundary boundary503 sealed503.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed504 : PLift (FullBlock 504 26466117 26492212) := ⟨by decide +kernel⟩

theorem boundary505 : Fc 24299 251396096 = 26492212 := boundary boundary504 sealed504.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed505 : PLift (FullBlock 505 26492212 26518322) := ⟨by decide +kernel⟩

theorem boundary506 : Fc 24299 251658240 = 26518322 := boundary boundary505 sealed505.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed506 : PLift (FullBlock 506 26518322 26544602) := ⟨by decide +kernel⟩

theorem boundary507 : Fc 24299 251920384 = 26544602 := boundary boundary506 sealed506.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed507 : PLift (FullBlock 507 26544602 26570684) := ⟨by decide +kernel⟩

theorem boundary508 : Fc 24299 252182528 = 26570684 := boundary boundary507 sealed507.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed508 : PLift (FullBlock 508 26570684 26596786) := ⟨by decide +kernel⟩

theorem boundary509 : Fc 24299 252444672 = 26596786 := boundary boundary508 sealed508.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed509 : PLift (FullBlock 509 26596786 26622803) := ⟨by decide +kernel⟩

theorem boundary510 : Fc 24299 252706816 = 26622803 := boundary boundary509 sealed509.down

def q510 : List (ℕ × ℕ) := [(42492,26627105),(262144,26648991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed510 : PLift (Checked 252706816 26622803 q510) := ⟨by decide +kernel⟩

theorem boundary511 : Fc 24299 252968960 = 26648991 := boundary boundary510 sealed510.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed511 : PLift (FullBlock 511 26648991 26675194) := ⟨by decide +kernel⟩

theorem boundary512 : Fc 24299 253231104 = 26675194 := boundary boundary511 sealed511.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed512 : PLift (FullBlock 512 26675194 26701385) := ⟨by decide +kernel⟩

theorem boundary513 : Fc 24299 253493248 = 26701385 := boundary boundary512 sealed512.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed513 : PLift (FullBlock 513 26701385 26727414) := ⟨by decide +kernel⟩

theorem boundary514 : Fc 24299 253755392 = 26727414 := boundary boundary513 sealed513.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed514 : PLift (FullBlock 514 26727414 26753589) := ⟨by decide +kernel⟩

theorem boundary515 : Fc 24299 254017536 = 26753589 := boundary boundary514 sealed514.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed515 : PLift (FullBlock 515 26753589 26779755) := ⟨by decide +kernel⟩

theorem boundary516 : Fc 24299 254279680 = 26779755 := boundary boundary515 sealed515.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed516 : PLift (FullBlock 516 26779755 26805908) := ⟨by decide +kernel⟩

theorem boundary517 : Fc 24299 254541824 = 26805908 := boundary boundary516 sealed516.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed517 : PLift (FullBlock 517 26805908 26832168) := ⟨by decide +kernel⟩

theorem boundary518 : Fc 24299 254803968 = 26832168 := boundary boundary517 sealed517.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed518 : PLift (FullBlock 518 26832168 26858140) := ⟨by decide +kernel⟩

theorem boundary519 : Fc 24299 255066112 = 26858140 := boundary boundary518 sealed518.down

def q519 : List (ℕ × ℕ) := [(43357,26862445),(262144,26884254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed519 : PLift (Checked 255066112 26858140 q519) := ⟨by decide +kernel⟩

theorem boundary520 : Fc 24299 255328256 = 26884254 := boundary boundary519 sealed519.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed520 : PLift (FullBlock 520 26884254 26910169) := ⟨by decide +kernel⟩

theorem boundary521 : Fc 24299 255590400 = 26910169 := boundary boundary520 sealed520.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed521 : PLift (FullBlock 521 26910169 26936285) := ⟨by decide +kernel⟩

theorem boundary522 : Fc 24299 255852544 = 26936285 := boundary boundary521 sealed521.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed522 : PLift (FullBlock 522 26936285 26962521) := ⟨by decide +kernel⟩

theorem boundary523 : Fc 24299 256114688 = 26962521 := boundary boundary522 sealed522.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed523 : PLift (FullBlock 523 26962521 26988715) := ⟨by decide +kernel⟩

theorem boundary524 : Fc 24299 256376832 = 26988715 := boundary boundary523 sealed523.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed524 : PLift (FullBlock 524 26988715 27014811) := ⟨by decide +kernel⟩

theorem boundary525 : Fc 24299 256638976 = 27014811 := boundary boundary524 sealed524.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed525 : PLift (FullBlock 525 27014811 27040931) := ⟨by decide +kernel⟩

theorem boundary526 : Fc 24299 256901120 = 27040931 := boundary boundary525 sealed525.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed526 : PLift (FullBlock 526 27040931 27066944) := ⟨by decide +kernel⟩

theorem boundary527 : Fc 24299 257163264 = 27066944 := boundary boundary526 sealed526.down

def q527 : List (ℕ × ℕ) := [(181935,27085051),(262144,27093048)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed527 : PLift (Checked 257163264 27066944 q527) := ⟨by decide +kernel⟩

theorem boundary528 : Fc 24299 257425408 = 27093048 := boundary boundary527 sealed527.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed528 : PLift (FullBlock 528 27093048 27119153) := ⟨by decide +kernel⟩

theorem boundary529 : Fc 24299 257687552 = 27119153 := boundary boundary528 sealed528.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed529 : PLift (FullBlock 529 27119153 27145251) := ⟨by decide +kernel⟩

theorem boundary530 : Fc 24299 257949696 = 27145251 := boundary boundary529 sealed529.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed530 : PLift (FullBlock 530 27145251 27171499) := ⟨by decide +kernel⟩

theorem boundary531 : Fc 24299 258211840 = 27171499 := boundary boundary530 sealed530.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed531 : PLift (FullBlock 531 27171499 27197726) := ⟨by decide +kernel⟩

theorem boundary532 : Fc 24299 258473984 = 27197726 := boundary boundary531 sealed531.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed532 : PLift (FullBlock 532 27197726 27223884) := ⟨by decide +kernel⟩

theorem boundary533 : Fc 24299 258736128 = 27223884 := boundary boundary532 sealed532.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed533 : PLift (FullBlock 533 27223884 27250104) := ⟨by decide +kernel⟩

theorem boundary534 : Fc 24299 258998272 = 27250104 := boundary boundary533 sealed533.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed534 : PLift (FullBlock 534 27250104 27276202) := ⟨by decide +kernel⟩

theorem boundary535 : Fc 24299 259260416 = 27276202 := boundary boundary534 sealed534.down

def q535 : List (ℕ × ℕ) := [(199540,27296079),(262144,27302348)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed535 : PLift (Checked 259260416 27276202 q535) := ⟨by decide +kernel⟩

theorem boundary536 : Fc 24299 259522560 = 27302348 := boundary boundary535 sealed535.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed536 : PLift (FullBlock 536 27302348 27328490) := ⟨by decide +kernel⟩

theorem boundary537 : Fc 24299 259784704 = 27328490 := boundary boundary536 sealed536.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed537 : PLift (FullBlock 537 27328490 27354660) := ⟨by decide +kernel⟩

theorem boundary538 : Fc 24299 260046848 = 27354660 := boundary boundary537 sealed537.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed538 : PLift (FullBlock 538 27354660 27380684) := ⟨by decide +kernel⟩

theorem boundary539 : Fc 24299 260308992 = 27380684 := boundary boundary538 sealed538.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed539 : PLift (FullBlock 539 27380684 27406721) := ⟨by decide +kernel⟩

theorem boundary540 : Fc 24299 260571136 = 27406721 := boundary boundary539 sealed539.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed540 : PLift (FullBlock 540 27406721 27432811) := ⟨by decide +kernel⟩

theorem boundary541 : Fc 24299 260833280 = 27432811 := boundary boundary540 sealed540.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed541 : PLift (FullBlock 541 27432811 27458939) := ⟨by decide +kernel⟩

theorem boundary542 : Fc 24299 261095424 = 27458939 := boundary boundary541 sealed541.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed542 : PLift (FullBlock 542 27458939 27485079) := ⟨by decide +kernel⟩

theorem boundary543 : Fc 24299 261357568 = 27485079 := boundary boundary542 sealed542.down

def q543 : List (ℕ × ℕ) := [(107154,27495772),(262144,27511288)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed543 : PLift (Checked 261357568 27485079 q543) := ⟨by decide +kernel⟩

theorem boundary544 : Fc 24299 261619712 = 27511288 := boundary boundary543 sealed543.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed544 : PLift (FullBlock 544 27511288 27537335) := ⟨by decide +kernel⟩

theorem boundary545 : Fc 24299 261881856 = 27537335 := boundary boundary544 sealed544.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed545 : PLift (FullBlock 545 27537335 27563447) := ⟨by decide +kernel⟩

theorem boundary546 : Fc 24299 262144000 = 27563447 := boundary boundary545 sealed545.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed546 : PLift (FullBlock 546 27563447 27589571) := ⟨by decide +kernel⟩

theorem boundary547 : Fc 24299 262406144 = 27589571 := boundary boundary546 sealed546.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed547 : PLift (FullBlock 547 27589571 27615716) := ⟨by decide +kernel⟩

theorem boundary548 : Fc 24299 262668288 = 27615716 := boundary boundary547 sealed547.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed548 : PLift (FullBlock 548 27615716 27641682) := ⟨by decide +kernel⟩

theorem boundary549 : Fc 24299 262930432 = 27641682 := boundary boundary548 sealed548.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed549 : PLift (FullBlock 549 27641682 27667820) := ⟨by decide +kernel⟩

theorem boundary550 : Fc 24299 263192576 = 27667820 := boundary boundary549 sealed549.down

def q550 : List (ℕ × ℕ) := [(169229,27684764),(262144,27694046)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed550 : PLift (Checked 263192576 27667820 q550) := ⟨by decide +kernel⟩

theorem boundary551 : Fc 24299 263454720 = 27694046 := boundary boundary550 sealed550.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed551 : PLift (FullBlock 551 27694046 27720146) := ⟨by decide +kernel⟩

theorem boundary552 : Fc 24299 263716864 = 27720146 := boundary boundary551 sealed551.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed552 : PLift (FullBlock 552 27720146 27746287) := ⟨by decide +kernel⟩

theorem boundary553 : Fc 24299 263979008 = 27746287 := boundary boundary552 sealed552.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed553 : PLift (FullBlock 553 27746287 27772459) := ⟨by decide +kernel⟩

theorem boundary554 : Fc 24299 264241152 = 27772459 := boundary boundary553 sealed553.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed554 : PLift (FullBlock 554 27772459 27798567) := ⟨by decide +kernel⟩

theorem boundary555 : Fc 24299 264503296 = 27798567 := boundary boundary554 sealed554.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed555 : PLift (FullBlock 555 27798567 27824598) := ⟨by decide +kernel⟩

theorem boundary556 : Fc 24299 264765440 = 27824598 := boundary boundary555 sealed555.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed556 : PLift (FullBlock 556 27824598 27850861) := ⟨by decide +kernel⟩

theorem boundary557 : Fc 24299 265027584 = 27850861 := boundary boundary556 sealed556.down

def q557 : List (ℕ × ℕ) := [(129645,27863723),(262144,27876901)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed557 : PLift (Checked 265027584 27850861 q557) := ⟨by decide +kernel⟩

theorem boundary558 : Fc 24299 265289728 = 27876901 := boundary boundary557 sealed557.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed558 : PLift (FullBlock 558 27876901 27902869) := ⟨by decide +kernel⟩

theorem boundary559 : Fc 24299 265551872 = 27902869 := boundary boundary558 sealed558.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed559 : PLift (FullBlock 559 27902869 27928973) := ⟨by decide +kernel⟩

theorem boundary560 : Fc 24299 265814016 = 27928973 := boundary boundary559 sealed559.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed560 : PLift (FullBlock 560 27928973 27955103) := ⟨by decide +kernel⟩

theorem boundary561 : Fc 24299 266076160 = 27955103 := boundary boundary560 sealed560.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed561 : PLift (FullBlock 561 27955103 27981150) := ⟨by decide +kernel⟩

theorem boundary562 : Fc 24299 266338304 = 27981150 := boundary boundary561 sealed561.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed562 : PLift (FullBlock 562 27981150 28007280) := ⟨by decide +kernel⟩

theorem boundary563 : Fc 24299 266600448 = 28007280 := boundary boundary562 sealed562.down

def q563 : List (ℕ × ℕ) := [(256892,28032802),(262144,28033300)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed563 : PLift (Checked 266600448 28007280 q563) := ⟨by decide +kernel⟩

theorem boundary564 : Fc 24299 266862592 = 28033300 := boundary boundary563 sealed563.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed564 : PLift (FullBlock 564 28033300 28059398) := ⟨by decide +kernel⟩

theorem boundary565 : Fc 24299 267124736 = 28059398 := boundary boundary564 sealed564.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed565 : PLift (FullBlock 565 28059398 28085502) := ⟨by decide +kernel⟩

theorem boundary566 : Fc 24299 267386880 = 28085502 := boundary boundary565 sealed565.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed566 : PLift (FullBlock 566 28085502 28111741) := ⟨by decide +kernel⟩

theorem boundary567 : Fc 24299 267649024 = 28111741 := boundary boundary566 sealed566.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed567 : PLift (FullBlock 567 28111741 28137771) := ⟨by decide +kernel⟩

theorem boundary568 : Fc 24299 267911168 = 28137771 := boundary boundary567 sealed567.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed568 : PLift (FullBlock 568 28137771 28163971) := ⟨by decide +kernel⟩

theorem boundary569 : Fc 24299 268173312 = 28163971 := boundary boundary568 sealed568.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed569 : PLift (FullBlock 569 28163971 28190051) := ⟨by decide +kernel⟩

theorem boundary570 : Fc 24299 268435456 = 28190051 := boundary boundary569 sealed569.down

def q570 : List (ℕ × ℕ) := [(28134,28192873),(262144,28216123)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed570 : PLift (Checked 268435456 28190051 q570) := ⟨by decide +kernel⟩

theorem boundary571 : Fc 24299 268697600 = 28216123 := boundary boundary570 sealed570.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed571 : PLift (FullBlock 571 28216123 28242262) := ⟨by decide +kernel⟩

theorem boundary572 : Fc 24299 268959744 = 28242262 := boundary boundary571 sealed571.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed572 : PLift (FullBlock 572 28242262 28268230) := ⟨by decide +kernel⟩

theorem boundary573 : Fc 24299 269221888 = 28268230 := boundary boundary572 sealed572.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed573 : PLift (FullBlock 573 28268230 28294287) := ⟨by decide +kernel⟩

theorem boundary574 : Fc 24299 269484032 = 28294287 := boundary boundary573 sealed573.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed574 : PLift (FullBlock 574 28294287 28320488) := ⟨by decide +kernel⟩

theorem boundary575 : Fc 24299 269746176 = 28320488 := boundary boundary574 sealed574.down

def q575 : List (ℕ × ℕ) := [(238089,28344140),(262144,28346480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed575 : PLift (Checked 269746176 28320488 q575) := ⟨by decide +kernel⟩

theorem boundary576 : Fc 24299 270008320 = 28346480 := boundary boundary575 sealed575.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed576 : PLift (FullBlock 576 28346480 28372560) := ⟨by decide +kernel⟩

theorem boundary577 : Fc 24299 270270464 = 28372560 := boundary boundary576 sealed576.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed577 : PLift (FullBlock 577 28372560 28398697) := ⟨by decide +kernel⟩

theorem boundary578 : Fc 24299 270532608 = 28398697 := boundary boundary577 sealed577.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed578 : PLift (FullBlock 578 28398697 28424702) := ⟨by decide +kernel⟩

theorem boundary579 : Fc 24299 270794752 = 28424702 := boundary boundary578 sealed578.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed579 : PLift (FullBlock 579 28424702 28450697) := ⟨by decide +kernel⟩

theorem boundary580 : Fc 24299 271056896 = 28450697 := boundary boundary579 sealed579.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed580 : PLift (FullBlock 580 28450697 28476711) := ⟨by decide +kernel⟩

theorem boundary581 : Fc 24299 271319040 = 28476711 := boundary boundary580 sealed580.down

def q581 : List (ℕ × ℕ) := [(102261,28486880),(262144,28502773)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed581 : PLift (Checked 271319040 28476711 q581) := ⟨by decide +kernel⟩

theorem boundary582 : Fc 24299 271581184 = 28502773 := boundary boundary581 sealed581.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed582 : PLift (FullBlock 582 28502773 28528756) := ⟨by decide +kernel⟩

theorem boundary583 : Fc 24299 271843328 = 28528756 := boundary boundary582 sealed582.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed583 : PLift (FullBlock 583 28528756 28554812) := ⟨by decide +kernel⟩

theorem boundary584 : Fc 24299 272105472 = 28554812 := boundary boundary583 sealed583.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed584 : PLift (FullBlock 584 28554812 28580766) := ⟨by decide +kernel⟩

theorem boundary585 : Fc 24299 272367616 = 28580766 := boundary boundary584 sealed584.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed585 : PLift (FullBlock 585 28580766 28606880) := ⟨by decide +kernel⟩

theorem boundary586 : Fc 24299 272629760 = 28606880 := boundary boundary585 sealed585.down

def q586 : List (ℕ × ℕ) := [(147571,28621503),(262144,28632992)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed586 : PLift (Checked 272629760 28606880 q586) := ⟨by decide +kernel⟩

theorem boundary587 : Fc 24299 272891904 = 28632992 := boundary boundary586 sealed586.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed587 : PLift (FullBlock 587 28632992 28658998) := ⟨by decide +kernel⟩

theorem boundary588 : Fc 24299 273154048 = 28658998 := boundary boundary587 sealed587.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed588 : PLift (FullBlock 588 28658998 28684945) := ⟨by decide +kernel⟩

theorem boundary589 : Fc 24299 273416192 = 28684945 := boundary boundary588 sealed588.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed589 : PLift (FullBlock 589 28684945 28711194) := ⟨by decide +kernel⟩

theorem boundary590 : Fc 24299 273678336 = 28711194 := boundary boundary589 sealed589.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed590 : PLift (FullBlock 590 28711194 28737254) := ⟨by decide +kernel⟩

theorem boundary591 : Fc 24299 273940480 = 28737254 := boundary boundary590 sealed590.down

def q591 : List (ℕ × ℕ) := [(115770,28748793),(262144,28763340)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed591 : PLift (Checked 273940480 28737254 q591) := ⟨by decide +kernel⟩

theorem boundary592 : Fc 24299 274202624 = 28763340 := boundary boundary591 sealed591.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed592 : PLift (FullBlock 592 28763340 28789393) := ⟨by decide +kernel⟩

theorem boundary593 : Fc 24299 274464768 = 28789393 := boundary boundary592 sealed592.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed593 : PLift (FullBlock 593 28789393 28815456) := ⟨by decide +kernel⟩

theorem boundary594 : Fc 24299 274726912 = 28815456 := boundary boundary593 sealed593.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed594 : PLift (FullBlock 594 28815456 28841572) := ⟨by decide +kernel⟩

theorem boundary595 : Fc 24299 274989056 = 28841572 := boundary boundary594 sealed594.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed595 : PLift (FullBlock 595 28841572 28867720) := ⟨by decide +kernel⟩

theorem boundary596 : Fc 24299 275251200 = 28867720 := boundary boundary595 sealed595.down

def q596 : List (ℕ × ℕ) := [(14305,28869152),(262144,28893859)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed596 : PLift (Checked 275251200 28867720 q596) := ⟨by decide +kernel⟩

theorem boundary597 : Fc 24299 275513344 = 28893859 := boundary boundary596 sealed596.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed597 : PLift (FullBlock 597 28893859 28919875) := ⟨by decide +kernel⟩

theorem boundary598 : Fc 24299 275775488 = 28919875 := boundary boundary597 sealed597.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed598 : PLift (FullBlock 598 28919875 28945992) := ⟨by decide +kernel⟩

theorem boundary599 : Fc 24299 276037632 = 28945992 := boundary boundary598 sealed598.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed599 : PLift (FullBlock 599 28945992 28972080) := ⟨by decide +kernel⟩

theorem boundary600 : Fc 24299 276299776 = 28972080 := boundary boundary599 sealed599.down

def q600 : List (ℕ × ℕ) := [(109139,28982951),(262144,28998242)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed600 : PLift (Checked 276299776 28972080 q600) := ⟨by decide +kernel⟩

theorem boundary601 : Fc 24299 276561920 = 28998242 := boundary boundary600 sealed600.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed601 : PLift (FullBlock 601 28998242 29024290) := ⟨by decide +kernel⟩

theorem boundary602 : Fc 24299 276824064 = 29024290 := boundary boundary601 sealed601.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed602 : PLift (FullBlock 602 29024290 29050328) := ⟨by decide +kernel⟩

theorem boundary603 : Fc 24299 277086208 = 29050328 := boundary boundary602 sealed602.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed603 : PLift (FullBlock 603 29050328 29076196) := ⟨by decide +kernel⟩

theorem boundary604 : Fc 24299 277348352 = 29076196 := boundary boundary603 sealed603.down

def q604 : List (ℕ × ℕ) := [(141654,29090274),(262144,29102364)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed604 : PLift (Checked 277348352 29076196 q604) := ⟨by decide +kernel⟩

theorem boundary605 : Fc 24299 277610496 = 29102364 := boundary boundary604 sealed604.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed605 : PLift (FullBlock 605 29102364 29128314) := ⟨by decide +kernel⟩

theorem boundary606 : Fc 24299 277872640 = 29128314 := boundary boundary605 sealed605.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed606 : PLift (FullBlock 606 29128314 29154328) := ⟨by decide +kernel⟩

theorem boundary607 : Fc 24299 278134784 = 29154328 := boundary boundary606 sealed606.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed607 : PLift (FullBlock 607 29154328 29180367) := ⟨by decide +kernel⟩

theorem boundary608 : Fc 24299 278396928 = 29180367 := boundary boundary607 sealed607.down

def q608 : List (ℕ × ℕ) := [(112646,29191500),(262144,29206428)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed608 : PLift (Checked 278396928 29180367 q608) := ⟨by decide +kernel⟩

theorem boundary609 : Fc 24299 278659072 = 29206428 := boundary boundary608 sealed608.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed609 : PLift (FullBlock 609 29206428 29232368) := ⟨by decide +kernel⟩

theorem boundary610 : Fc 24299 278921216 = 29232368 := boundary boundary609 sealed609.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed610 : PLift (FullBlock 610 29232368 29258483) := ⟨by decide +kernel⟩

theorem boundary611 : Fc 24299 279183360 = 29258483 := boundary boundary610 sealed610.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed611 : PLift (FullBlock 611 29258483 29284526) := ⟨by decide +kernel⟩

theorem boundary612 : Fc 24299 279445504 = 29284526 := boundary boundary611 sealed611.down

def q612 : List (ℕ × ℕ) := [(25717,29287090),(262144,29310462)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed612 : PLift (Checked 279445504 29284526 q612) := ⟨by decide +kernel⟩

theorem boundary613 : Fc 24299 279707648 = 29310462 := boundary boundary612 sealed612.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed613 : PLift (FullBlock 613 29310462 29336480) := ⟨by decide +kernel⟩

theorem boundary614 : Fc 24299 279969792 = 29336480 := boundary boundary613 sealed613.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed614 : PLift (FullBlock 614 29336480 29362519) := ⟨by decide +kernel⟩

theorem boundary615 : Fc 24299 280231936 = 29362519 := boundary boundary614 sealed614.down

def q615 : List (ℕ × ℕ) := [(147390,29377179),(262144,29388517)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed615 : PLift (Checked 280231936 29362519 q615) := ⟨by decide +kernel⟩

theorem boundary616 : Fc 24299 280494080 = 29388517 := boundary boundary615 sealed615.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed616 : PLift (FullBlock 616 29388517 29414419) := ⟨by decide +kernel⟩

theorem boundary617 : Fc 24299 280756224 = 29414419 := boundary boundary616 sealed616.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed617 : PLift (FullBlock 617 29414419 29440594) := ⟨by decide +kernel⟩

theorem boundary618 : Fc 24299 281018368 = 29440594 := boundary boundary617 sealed617.down

def q618 : List (ℕ × ℕ) := [(216804,29462189),(262144,29466708)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed618 : PLift (Checked 281018368 29440594 q618) := ⟨by decide +kernel⟩

theorem boundary619 : Fc 24299 281280512 = 29466708 := boundary boundary618 sealed618.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed619 : PLift (FullBlock 619 29466708 29492684) := ⟨by decide +kernel⟩

theorem boundary620 : Fc 24299 281542656 = 29492684 := boundary boundary619 sealed619.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed620 : PLift (FullBlock 620 29492684 29518640) := ⟨by decide +kernel⟩

theorem boundary621 : Fc 24299 281804800 = 29518640 := boundary boundary620 sealed620.down

def q621 : List (ℕ × ℕ) := [(237967,29542326),(262144,29544723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed621 : PLift (Checked 281804800 29518640 q621) := ⟨by decide +kernel⟩

theorem boundary622 : Fc 24299 282066944 = 29544723 := boundary boundary621 sealed621.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed622 : PLift (FullBlock 622 29544723 29570636) := ⟨by decide +kernel⟩

theorem boundary623 : Fc 24299 282329088 = 29570636 := boundary boundary622 sealed622.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed623 : PLift (FullBlock 623 29570636 29596712) := ⟨by decide +kernel⟩

theorem boundary624 : Fc 24299 282591232 = 29596712 := boundary boundary623 sealed623.down

def q624 : List (ℕ × ℕ) := [(212836,29617767),(262144,29622647)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed624 : PLift (Checked 282591232 29596712 q624) := ⟨by decide +kernel⟩

theorem boundary625 : Fc 24299 282853376 = 29622647 := boundary boundary624 sealed624.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed625 : PLift (FullBlock 625 29622647 29648694) := ⟨by decide +kernel⟩

theorem boundary626 : Fc 24299 283115520 = 29648694 := boundary boundary625 sealed625.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed626 : PLift (FullBlock 626 29648694 29674733) := ⟨by decide +kernel⟩

theorem boundary627 : Fc 24299 283377664 = 29674733 := boundary boundary626 sealed626.down

def q627 : List (ℕ × ℕ) := [(143094,29688920),(262144,29700675)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed627 : PLift (Checked 283377664 29674733 q627) := ⟨by decide +kernel⟩

theorem boundary628 : Fc 24299 283639808 = 29700675 := boundary boundary627 sealed627.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed628 : PLift (FullBlock 628 29700675 29726736) := ⟨by decide +kernel⟩

theorem boundary629 : Fc 24299 283901952 = 29726736 := boundary boundary628 sealed628.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed629 : PLift (FullBlock 629 29726736 29752806) := ⟨by decide +kernel⟩

theorem boundary630 : Fc 24299 284164096 = 29752806 := boundary boundary629 sealed629.down

def q630 : List (ℕ × ℕ) := [(32615,29755993),(262144,29778723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed630 : PLift (Checked 284164096 29752806 q630) := ⟨by decide +kernel⟩

theorem boundary631 : Fc 24299 284426240 = 29778723 := boundary boundary630 sealed630.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed631 : PLift (FullBlock 631 29778723 29804764) := ⟨by decide +kernel⟩

theorem boundary632 : Fc 24299 284688384 = 29804764 := boundary boundary631 sealed631.down

def q632 : List (ℕ × ℕ) := [(145521,29819218),(262144,29830682)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed632 : PLift (Checked 284688384 29804764 q632) := ⟨by decide +kernel⟩

theorem boundary633 : Fc 24299 284950528 = 29830682 := boundary boundary632 sealed632.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed633 : PLift (FullBlock 633 29830682 29856702) := ⟨by decide +kernel⟩

theorem boundary634 : Fc 24299 285212672 = 29856702 := boundary boundary633 sealed633.down

def q634 : List (ℕ × ℕ) := [(221870,29878629),(262144,29882651)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed634 : PLift (Checked 285212672 29856702 q634) := ⟨by decide +kernel⟩

theorem boundary635 : Fc 24299 285474816 = 29882651 := boundary boundary634 sealed634.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed635 : PLift (FullBlock 635 29882651 29908605) := ⟨by decide +kernel⟩

theorem boundary636 : Fc 24299 285736960 = 29908605 := boundary boundary635 sealed635.down

def q636 : List (ℕ × ℕ) := [(261987,29934603),(262144,29934614)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed636 : PLift (Checked 285736960 29908605 q636) := ⟨by decide +kernel⟩

theorem boundary637 : Fc 24299 285999104 = 29934614 := boundary boundary636 sealed636.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed637 : PLift (FullBlock 637 29934614 29960709) := ⟨by decide +kernel⟩

theorem boundary638 : Fc 24299 286261248 = 29960709 := boundary boundary637 sealed637.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed638 : PLift (FullBlock 638 29960709 29986734) := ⟨by decide +kernel⟩

theorem boundary639 : Fc 24299 286523392 = 29986734 := boundary boundary638 sealed638.down

def q639 : List (ℕ × ℕ) := [(7308,29987462),(262144,30012798)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed639 : PLift (Checked 286523392 29986734 q639) := ⟨by decide +kernel⟩

theorem boundary640 : Fc 24299 286785536 = 30012798 := boundary boundary639 sealed639.down

def q640 : List (ℕ × ℕ) := [(247324,30037296),(262144,30038743)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed640 : PLift (Checked 286785536 30012798 q640) := ⟨by decide +kernel⟩

theorem boundary641 : Fc 24299 287047680 = 30038743 := boundary boundary640 sealed640.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed641 : PLift (FullBlock 641 30038743 30064613) := ⟨by decide +kernel⟩

theorem boundary642 : Fc 24299 287309824 = 30064613 := boundary boundary641 sealed641.down

def q642 : List (ℕ × ℕ) := [(196459,30084238),(262144,30090709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed642 : PLift (Checked 287309824 30064613 q642) := ⟨by decide +kernel⟩

theorem boundary643 : Fc 24299 287571968 = 30090709 := boundary boundary642 sealed642.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed643 : PLift (FullBlock 643 30090709 30116681) := ⟨by decide +kernel⟩

theorem boundary644 : Fc 24299 287834112 = 30116681 := boundary boundary643 sealed643.down

def q644 : List (ℕ × ℕ) := [(118120,30128383),(262144,30142601)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed644 : PLift (Checked 287834112 30116681 q644) := ⟨by decide +kernel⟩

theorem boundary645 : Fc 24299 288096256 = 30142601 := boundary boundary644 sealed644.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed645 : PLift (FullBlock 645 30142601 30168701) := ⟨by decide +kernel⟩

theorem boundary646 : Fc 24299 288358400 = 30168701 := boundary boundary645 sealed645.down

def q646 : List (ℕ × ℕ) := [(13210,30170060),(262144,30194727)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed646 : PLift (Checked 288358400 30168701 q646) := ⟨by decide +kernel⟩

theorem boundary647 : Fc 24299 288620544 = 30194727 := boundary boundary646 sealed646.down

def q647 : List (ℕ × ℕ) := [(146997,30209289),(262144,30220718)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed647 : PLift (Checked 288620544 30194727 q647) := ⟨by decide +kernel⟩

theorem boundary648 : Fc 24299 288882688 = 30220718 := boundary boundary647 sealed647.down

def q648 : List (ℕ × ℕ) := [(257529,30246151),(262144,30246635)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed648 : PLift (Checked 288882688 30220718 q648) := ⟨by decide +kernel⟩

theorem boundary649 : Fc 24299 289144832 = 30246635 := boundary boundary648 sealed648.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed649 : PLift (FullBlock 649 30246635 30272568) := ⟨by decide +kernel⟩

theorem boundary650 : Fc 24299 289406976 = 30272568 := boundary boundary649 sealed649.down

def q650 : List (ℕ × ℕ) := [(83430,30280850),(262144,30298665)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed650 : PLift (Checked 289406976 30272568 q650) := ⟨by decide +kernel⟩

theorem boundary651 : Fc 24299 289669120 = 30298665 := boundary boundary650 sealed650.down

def q651 : List (ℕ × ℕ) := [(150926,30313651),(262144,30324645)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed651 : PLift (Checked 289669120 30298665 q651) := ⟨by decide +kernel⟩

theorem boundary652 : Fc 24299 289931264 = 30324645 := boundary boundary651 sealed651.down

def q652 : List (ℕ × ℕ) := [(200392,30344458),(262144,30350612)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed652 : PLift (Checked 289931264 30324645 q652) := ⟨by decide +kernel⟩

theorem boundary653 : Fc 24299 290193408 = 30350612 := boundary boundary652 sealed652.down

def q653 : List (ℕ × ℕ) := [(230914,30373577),(262144,30376631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed653 : PLift (Checked 290193408 30350612 q653) := ⟨by decide +kernel⟩

theorem boundary654 : Fc 24299 290455552 = 30376631 := boundary boundary653 sealed653.down

def q654 : List (ℕ × ℕ) := [(245401,30400808),(262144,30402498)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed654 : PLift (Checked 290455552 30376631 q654) := ⟨by decide +kernel⟩

theorem boundary655 : Fc 24299 290717696 = 30402498 := boundary boundary654 sealed654.down

def q655 : List (ℕ × ℕ) := [(241951,30426533),(262144,30428508)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed655 : PLift (Checked 290717696 30402498 q655) := ⟨by decide +kernel⟩

theorem boundary656 : Fc 24299 290979840 = 30428508 := boundary boundary655 sealed655.down

def q656 : List (ℕ × ℕ) := [(224195,30450764),(262144,30454533)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed656 : PLift (Checked 290979840 30428508 q656) := ⟨by decide +kernel⟩

theorem boundary657 : Fc 24299 291241984 = 30454533 := boundary boundary656 sealed656.down

def q657 : List (ℕ × ℕ) := [(192245,30473651),(262144,30480639)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed657 : PLift (Checked 291241984 30454533 q657) := ⟨by decide +kernel⟩

theorem boundary658 : Fc 24299 291504128 = 30480639 := boundary boundary657 sealed657.down

def q658 : List (ℕ × ℕ) := [(147528,30495204),(262144,30506711)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed658 : PLift (Checked 291504128 30480639 q658) := ⟨by decide +kernel⟩

theorem boundary659 : Fc 24299 291766272 = 30506711 := boundary boundary658 sealed658.down

def q659 : List (ℕ × ℕ) := [(90137,30515645),(262144,30532631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed659 : PLift (Checked 291766272 30506711 q659) := ⟨by decide +kernel⟩

theorem boundary660 : Fc 24299 292028416 = 30532631 := boundary boundary659 sealed659.down

def q660 : List (ℕ × ℕ) := [(22183,30534789),(204051,30552692),(262144,30558459)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed660 : PLift (Checked 292028416 30532631 q660) := ⟨by decide +kernel⟩

theorem boundary661 : Fc 24299 292290560 = 30558459 := boundary boundary660 sealed660.down

def q661 : List (ℕ × ℕ) := [(111985,30569641),(262144,30584422)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed661 : PLift (Checked 292290560 30558459 q661) := ⟨by decide +kernel⟩

theorem boundary662 : Fc 24299 292552704 = 30584422 := boundary boundary661 sealed661.down

def q662 : List (ℕ × ℕ) := [(10857,30585472),(161251,30600338),(262144,30610435)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed662 : PLift (Checked 292552704 30584422 q662) := ⟨by decide +kernel⟩

theorem boundary663 : Fc 24299 292814848 = 30610435 := boundary boundary662 sealed662.down

def q663 : List (ℕ × ℕ) := [(40334,30614459),(174484,30627635),(262144,30636199)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed663 : PLift (Checked 292814848 30610435 q663) := ⟨by decide +kernel⟩

theorem boundary664 : Fc 24299 293076992 = 30636199 := boundary boundary663 sealed663.down

def q664 : List (ℕ × ℕ) := [(37512,30639952),(154523,30651541),(262144,30662321)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed664 : PLift (Checked 293076992 30636199 q664) := ⟨by decide +kernel⟩

theorem boundary665 : Fc 24299 293339136 = 30662321 := boundary boundary664 sealed664.down

def q665 : List (ℕ × ℕ) := [(2475,30662563),(107184,30672916),(205537,30682621),(262144,30688210)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed665 : PLift (Checked 293339136 30662321 q665) := ⟨by decide +kernel⟩

theorem boundary666 : Fc 24299 293601280 = 30688210 := boundary boundary665 sealed665.down

def q666 : List (ℕ × ℕ) := [(35591,30691698),(121822,30700292),(203465,30708417),(262144,30714176)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed666 : PLift (Checked 293601280 30688210 q666) := ⟨by decide +kernel⟩

theorem boundary667 : Fc 24299 293863424 = 30714176 := boundary boundary666 sealed666.down

def q667 : List (ℕ × ℕ) := [(18509,30716000),(90547,30723159),(158558,30729790),(221552,30736042),(262144,30739969)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed667 : PLift (Checked 293863424 30714176 q667) := ⟨by decide +kernel⟩

theorem boundary668 : Fc 24299 294125568 = 30739969 := boundary boundary667 sealed667.down

def q668 : List (ℕ × ℕ) := [(18802,30741905),(74501,30747435),(127036,30752648),(176559,30757459),(222264,30761943),(262144,30765890)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed668 : PLift (Checked 294125568 30739969 q668) := ⟨by decide +kernel⟩

theorem boundary669 : Fc 24299 294387712 = 30765890 := boundary boundary668 sealed668.down

def q669 : List (ℕ × ℕ) := [(2718,30766158),(42760,30770146),(80646,30773949),(116775,30777576),(151231,30780985),(183617,30784213),(214283,30787306),(243666,30790232),(262144,30792023)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed669 : PLift (Checked 294387712 30765890 q669) := ⟨by decide +kernel⟩

theorem boundary670 : Fc 24299 294649856 = 30792023 := boundary boundary669 sealed669.down

def q670 : List (ℕ × ℕ) := [(9319,30792989),(35511,30795543),(59774,30797979),(82916,30800282),(104794,30802430),(125200,30804443),(144324,30806373),(162659,30808150),(179540,30809827),(195472,30811413),(210539,30812913),(224789,30814314),(238098,30815656),(250847,30816904),(262144,30818062)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed670 : PLift (Checked 294649856 30792023 q670) := ⟨by decide +kernel⟩

theorem boundary671 : Fc 24299 294912000 = 30818062 := boundary boundary670 sealed670.down

def q671 : List (ℕ × ℕ) := [(559,30818117),(12083,30819267),(23008,30820373),(33515,30821418),(43442,30822405),(52819,30823330),(61606,30824219),(70052,30825029),(77747,30825819),(85252,30826565),(92339,30827305),(99369,30827977),(105753,30828604),(111709,30829180),(117181,30829727),(122378,30830248),(127327,30830743),(132030,30831214),(136504,30831663),(140770,30832052),(144465,30832414),(147904,30832777),(151353,30833101),(154431,30833411),(157376,30833703),(160150,30833979),(162772,30834225),(165109,30834460),(167341,30834682),(169450,30834903),(171550,30835115),(173564,30835311),(175426,30835503),(177250,30835675),(178884,30835832),(180375,30835981),(181791,30836122),(183130,30836263),(184470,30836393),(185705,30836511),(186826,30836613),(187795,30836705),(188669,30836797),(189543,30836891),(190436,30836982),(191300,30837074),(192174,30837164),(193029,30837253),(193875,30837339),(194692,30837416),(195423,30837490),(196126,30837569),(196877,30837645),(197599,30837718),(198292,30837789),(198967,30837847),(199518,30837908),(200097,30837959),(200582,30838002),(200990,30838046),(201408,30838092),(201845,30838130),(202206,30838168),(202567,30838202),(202890,30838231),(203166,30838254),(203384,30838277),(203603,30838300),(203821,30838319),(204002,30838342),(204220,30838361),(204401,30838375),(204534,30838390),(204676,30838408),(204847,30838422),(204980,30838439),(205142,30838453),(205275,30838470),(205436,30838485),(205579,30838503),(205750,30838522),(205930,30838535),(206054,30838544),(206139,30838552),(206215,30838559),(206282,30838567),(206358,30838580),(206481,30838589),(206567,30838598),(206652,30838602),(206690,30838605),(206719,30838608),(206747,30838610),(206766,30838611),(262144,30844105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def sealed671 : PLift (Checked 294912000 30818062 q671) := ⟨by decide +kernel⟩

theorem boundary672 : Fc 24299 295174144 = 30844105 := boundary boundary671 sealed671.down

end W854.LastRank19


/-! A bound for prime-count growth from an interval whose length is at most its starting point. -/
open scoped BigOperators
namespace W854.OriginalCover

theorem interval_rank_budget {x y e : ℕ} (lower : x ≤ y) (upper : y ≤ x+x)
    (mass : 2^e ≤ x+1) :
    e * (Nat.primeCounting y - Nat.primeCounting x) ≤ y := by
  classical
  have sub : x.primesLE ⊆ y.primesLE := by
    intro p hp
    obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨small.trans lower,prime⟩
  let D := y.primesLE \ x.primesLE
  have card : D.card = Nat.primeCounting y - Nat.primeCounting x := by
    simpa only [D,Nat.primesLE_card_eq_primeCounting] using Finset.card_sdiff_of_subset sub
  have fact : (∏ p ∈ D, p) * primorial x = primorial y := by
    simpa only [D,primorial_eq_prod_primesLE] using Finset.prod_sdiff (f := fun p : ℕ => p) sub
  have prim := primorial_add_le (m := x) (n := y-x) (by omega)
  rw [show x+(y-x)=y by omega, ←fact, Nat.mul_comm (primorial x) _] at prim
  have small := Nat.le_of_mul_le_mul_right prim (primorial_pos x)
  have factors : (∏ _p ∈ D, 2^e) ≤ ∏ p ∈ D, p := by
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨large,out⟩ := Finset.mem_sdiff.mp hp
    have prime := (Nat.mem_primesLE.mp large).2
    have gt : x < p := by
      by_contra! bad
      exact out (Nat.mem_primesLE.mpr ⟨bad,prime⟩)
    exact mass.trans gt
  have power : 2^(e*D.card) ≤ 2^y := by
    rw [pow_mul]
    simpa only [Finset.prod_const] using factors.trans (small.trans (Nat.choose_le_two_pow y x))
  rw [←card]
  exact (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp power

theorem propagate_fifteen (base : ∀ n ≤ 2147483648, 15*Nat.primeCounting n ≤ n+1036012) :
    ∀ n : ℕ, 15*Nat.primeCounting n ≤ n+1036012 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n previous =>
    by_cases small : n ≤ 2147483648
    · exact base n small
    let x := (n+1)/2
    have lx : x ≤ n := by dsimp [x]; omega
    have below := previous x (by dsimp [x]; omega)
    have budget := interval_rank_budget (x := x) (y := n) (e := 30) lx
      (by dsimp [x]; omega) (by change 1073741824 ≤ (n+1)/2+1; omega)
    have ordered := Nat.monotone_primeCounting lx
    dsimp [x] at below budget ordered
    omega

end W854.OriginalCover



namespace W854.OriginalCover

private theorem gain {x y : ℕ} (hx : 0 < x) (xy : x ≤ y) (twice : y ≤ x+x) :
    Nat.primeCounting y ≤ Nat.primeCounting x + y/(x+1).log2 := by
  let e := (x+1).log2
  have he : 0 < e := by
    change 1 ≤ (x+1).log2
    exact (Nat.le_log2 (by omega : x+1 ≠ 0)).mpr (by omega)
  have exp : 2^e ≤ x+1 := Nat.log2_self_le (by omega)
  have budget := interval_rank_budget (e := e) xy twice exp
  have bound : Nat.primeCounting y - Nat.primeCounting x ≤ y/e :=
    (Nat.le_div_iff_mul_le he).mpr (by rwa [Nat.mul_comm])
  dsimp [e] at bound
  omega

def amplify (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | i+1 => let a := amplify p i
           (a.1+a.1,a.2+(a.1+a.1)/(a.1+1).log2)

private theorem amplify_sound (p : ℕ × ℕ) (positive : 0 < p.1)
    (initial : Nat.primeCounting p.1 ≤ p.2) (i : ℕ) :
    0 < (amplify p i).1 ∧ Nat.primeCounting (amplify p i).1 ≤ (amplify p i).2 := by
  induction i with
  | zero => exact ⟨positive,initial⟩
  | succ i ih =>
    let a := amplify p i
    change 0 < a.1+a.1 ∧ Nat.primeCounting (a.1+a.1) ≤ a.2+(a.1+a.1)/(a.1+1).log2
    change 0 < a.1 ∧ Nat.primeCounting a.1 ≤ a.2 at ih
    refine ⟨by omega, ?_⟩
    exact (gain ih.1 (Nat.le_add_right _ _) (le_refl _)).trans (Nat.add_le_add_right ih.2 _)

def capFrom (p : ℕ × ℕ) (steps y : ℕ) : ℕ :=
  let a := amplify p steps
  if y ≤ a.1 then a.2 else a.2+y/(a.1+1).log2

theorem capFrom_sound (seed : ℕ × ℕ) (steps y : ℕ) (positive : 0 < seed.1)
    (stored : Nat.primeCounting seed.1 ≤ seed.2)
    (within : y ≤ (amplify seed steps).1 + (amplify seed steps).1) :
    Nat.primeCounting y ≤ capFrom seed steps y := by
  obtain ⟨pos,upper⟩ := amplify_sound seed positive stored steps
  unfold capFrom
  dsimp only
  split
  · rename_i before
    exact (Nat.monotone_primeCounting before).trans upper
  · rename_i after
    exact (gain pos (by omega) within).trans (Nat.add_le_add_right upper _)

def backward15 (m : ℕ) : ℕ := min m (Nat.primeCounting (15*(m+1322164)-20868473))

private theorem backward15_mono : Monotone backward15 := by
  intro a b h
  exact min_le_min h (Nat.monotone_primeCounting
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 15 (Nat.add_le_add_right h 1322164)) 20868473))

theorem move_from_cap {a b x rank steps : ℕ} (source : Nat.primeCounting x = rank) (hx : 0 < x)
    (within : 15*(a+1322164)-20868473 ≤ (amplify (x,rank) steps).1+(amplify (x,rank) steps).1)
    (checked : capFrom (x,rank) steps (15*(a+1322164)-20868473) ≤ b) :
    backward15 a ≤ b :=
  (min_le_right _ _).trans ((capFrom_sound (x,rank) steps _ hx source.le within).trans checked)

theorem add_move {n a b : ℕ} (previous : (backward15^[n]) 1748116320731 ≤ a)
    (single : backward15 a ≤ b) : (backward15^[n+1]) 1748116320731 ≤ b := by
  rw [Function.iterate_succ_apply']
  exact (backward15_mono previous).trans single

theorem pad_zero {n : ℕ} (near : (backward15^[n]) 1748116320731 ≤ 0) (len : n ≤ 850) :
    (backward15^[850]) 1748116320731 ≤ 0 := by
  have fixed : ∀ j : ℕ, (backward15^[j]) 0 = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [show 850 = (850-n)+n by omega,Function.iterate_add_apply,show (backward15^[n]) 1748116320731 = 0 by omega, fixed]

end W854.OriginalCover



/-! The input ranks are the original W854 stock-accepted segmented sieve blocks. @tushargupta-hy developed the sieve, and @tharunekam proved these boundary instances for @Wrosoly's reduction of Khai-Hoan Nguyen-Dang's counterexample. -/
namespace W854.OriginalCover

private theorem rank_early1 : Nat.primeCounting 524288 = 43390 :=
  H2TargetRank.pi_from_fc (z := 524288) (k := 15430) (a := 262144)
    (b := 15429) (c := 41589) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary1 W854.SingleRank18.basePrimes

private theorem rank_early3 : Nat.primeCounting 1572864 = 119268 :=
  H2TargetRank.pi_from_fc (z := 1572864) (k := 15430) (a := 786432)
    (b := 15429) (c := 117467) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary3 W854.SingleRank18.basePrimes

private theorem rank_early4 : Nat.primeCounting 2097152 = 155611 :=
  H2TargetRank.pi_from_fc (z := 2097152) (k := 15430) (a := 1048576)
    (b := 15429) (c := 153810) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary4 W854.SingleRank18.basePrimes

private theorem rank_early5 : Nat.primeCounting 2621440 = 191308 :=
  H2TargetRank.pi_from_fc (z := 2621440) (k := 15430) (a := 1310720)
    (b := 15429) (c := 189507) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary5 W854.SingleRank18.basePrimes

private theorem rank_early6 : Nat.primeCounting 3145728 = 226549 :=
  H2TargetRank.pi_from_fc (z := 3145728) (k := 15430) (a := 1572864)
    (b := 15429) (c := 224748) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary6 W854.SingleRank18.basePrimes

private theorem rank_early7 : Nat.primeCounting 3670016 = 261378 :=
  H2TargetRank.pi_from_fc (z := 3670016) (k := 15430) (a := 1835008)
    (b := 15429) (c := 259577) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary7 W854.SingleRank18.basePrimes

private theorem rank_early8 : Nat.primeCounting 4194304 = 295947 :=
  H2TargetRank.pi_from_fc (z := 4194304) (k := 15430) (a := 2097152)
    (b := 15429) (c := 294146) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary8 W854.SingleRank18.basePrimes

private theorem rank_early9 : Nat.primeCounting 4718592 = 330177 :=
  H2TargetRank.pi_from_fc (z := 4718592) (k := 15430) (a := 2359296)
    (b := 15429) (c := 328376) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary9 W854.SingleRank18.basePrimes

private theorem rank_early10 : Nat.primeCounting 5242880 = 364195 :=
  H2TargetRank.pi_from_fc (z := 5242880) (k := 15430) (a := 2621440)
    (b := 15429) (c := 362394) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary10 W854.SingleRank18.basePrimes

private theorem rank_early11 : Nat.primeCounting 5767168 = 397906 :=
  H2TargetRank.pi_from_fc (z := 5767168) (k := 15430) (a := 2883584)
    (b := 15429) (c := 396105) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary11 W854.SingleRank18.basePrimes

private theorem rank_early12 : Nat.primeCounting 6291456 = 431502 :=
  H2TargetRank.pi_from_fc (z := 6291456) (k := 15430) (a := 3145728)
    (b := 15429) (c := 429701) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary12 W854.SingleRank18.basePrimes

private theorem rank_early13 : Nat.primeCounting 6815744 = 464881 :=
  H2TargetRank.pi_from_fc (z := 6815744) (k := 15430) (a := 3407872)
    (b := 15429) (c := 463080) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary13 W854.SingleRank18.basePrimes

private theorem rank_early14 : Nat.primeCounting 7340032 = 498177 :=
  H2TargetRank.pi_from_fc (z := 7340032) (k := 15430) (a := 3670016)
    (b := 15429) (c := 496376) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary14 W854.SingleRank18.basePrimes

private theorem rank_early15 : Nat.primeCounting 7864320 = 531252 :=
  H2TargetRank.pi_from_fc (z := 7864320) (k := 15430) (a := 3932160)
    (b := 15429) (c := 529451) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary15 W854.SingleRank18.basePrimes

private theorem rank_early16 : Nat.primeCounting 8388608 = 564163 :=
  H2TargetRank.pi_from_fc (z := 8388608) (k := 15430) (a := 4194304)
    (b := 15429) (c := 562362) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary16 W854.SingleRank18.basePrimes

private theorem rank_early17 : Nat.primeCounting 8912896 = 597016 :=
  H2TargetRank.pi_from_fc (z := 8912896) (k := 15430) (a := 4456448)
    (b := 15429) (c := 595215) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary17 W854.SingleRank18.basePrimes

private theorem rank_early19 : Nat.primeCounting 9961472 = 662226 :=
  H2TargetRank.pi_from_fc (z := 9961472) (k := 15430) (a := 4980736)
    (b := 15429) (c := 660425) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary19 W854.SingleRank18.basePrimes

private theorem rank_early21 : Nat.primeCounting 11010048 = 727128 :=
  H2TargetRank.pi_from_fc (z := 11010048) (k := 15430) (a := 5505024)
    (b := 15429) (c := 725327) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary21 W854.SingleRank18.basePrimes

private theorem rank_early23 : Nat.primeCounting 12058624 = 791652 :=
  H2TargetRank.pi_from_fc (z := 12058624) (k := 15430) (a := 6029312)
    (b := 15429) (c := 789851) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary23 W854.SingleRank18.basePrimes

private theorem rank_early25 : Nat.primeCounting 13107200 = 855732 :=
  H2TargetRank.pi_from_fc (z := 13107200) (k := 15430) (a := 6553600)
    (b := 15429) (c := 853931) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary25 W854.SingleRank18.basePrimes

private theorem rank_early27 : Nat.primeCounting 14155776 = 919552 :=
  H2TargetRank.pi_from_fc (z := 14155776) (k := 15430) (a := 7077888)
    (b := 15429) (c := 917751) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary27 W854.SingleRank18.basePrimes

private theorem rank_early29 : Nat.primeCounting 15204352 = 983029 :=
  H2TargetRank.pi_from_fc (z := 15204352) (k := 15430) (a := 7602176)
    (b := 15429) (c := 981228) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary29 W854.SingleRank18.basePrimes

private theorem rank_early32 : Nat.primeCounting 16777216 = 1077871 :=
  H2TargetRank.pi_from_fc (z := 16777216) (k := 15430) (a := 8388608)
    (b := 15429) (c := 1076070) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary32 W854.SingleRank18.basePrimes

private theorem rank_early35 : Nat.primeCounting 18350080 = 1172267 :=
  H2TargetRank.pi_from_fc (z := 18350080) (k := 15430) (a := 9175040)
    (b := 15429) (c := 1170466) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary35 W854.SingleRank18.basePrimes

private theorem rank_early38 : Nat.primeCounting 19922944 = 1266011 :=
  H2TargetRank.pi_from_fc (z := 19922944) (k := 15430) (a := 9961472)
    (b := 15429) (c := 1264210) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary38 W854.SingleRank18.basePrimes

private theorem rank_early42 : Nat.primeCounting 22020096 = 1390439 :=
  H2TargetRank.pi_from_fc (z := 22020096) (k := 15430) (a := 11010048)
    (b := 15429) (c := 1388638) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary42 W854.SingleRank18.basePrimes

private theorem rank_early46 : Nat.primeCounting 24117248 = 1514022 :=
  H2TargetRank.pi_from_fc (z := 24117248) (k := 15430) (a := 12058624)
    (b := 15429) (c := 1512221) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary46 W854.SingleRank18.basePrimes

private theorem rank_early51 : Nat.primeCounting 26738688 = 1667776 :=
  H2TargetRank.pi_from_fc (z := 26738688) (k := 15430) (a := 13369344)
    (b := 15429) (c := 1665975) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary51 W854.SingleRank18.basePrimes

private theorem rank_early57 : Nat.primeCounting 29884416 = 1851080 :=
  H2TargetRank.pi_from_fc (z := 29884416) (k := 15430) (a := 14942208)
    (b := 15429) (c := 1849279) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary57 W854.SingleRank18.basePrimes

private theorem rank_early63 : Nat.primeCounting 33030144 = 2033399 :=
  H2TargetRank.pi_from_fc (z := 33030144) (k := 15430) (a := 16515072)
    (b := 15429) (c := 2031598) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary63 W854.SingleRank18.basePrimes

private theorem rank_early70 : Nat.primeCounting 36700160 = 2244481 :=
  H2TargetRank.pi_from_fc (z := 36700160) (k := 15430) (a := 18350080)
    (b := 15429) (c := 2242680) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary70 W854.SingleRank18.basePrimes

private theorem rank_early79 : Nat.primeCounting 41418752 = 2514594 :=
  H2TargetRank.pi_from_fc (z := 41418752) (k := 15430) (a := 20709376)
    (b := 15429) (c := 2512793) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary79 W854.SingleRank18.basePrimes

private theorem rank_early89 : Nat.primeCounting 46661632 = 2812509 :=
  H2TargetRank.pi_from_fc (z := 46661632) (k := 15430) (a := 23330816)
    (b := 15429) (c := 2810708) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary89 W854.SingleRank18.basePrimes

private theorem rank_early101 : Nat.primeCounting 52953088 = 3167411 :=
  H2TargetRank.pi_from_fc (z := 52953088) (k := 15430) (a := 26476544)
    (b := 15429) (c := 3165610) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary101 W854.SingleRank18.basePrimes

private theorem rank_early115 : Nat.primeCounting 60293120 = 3578436 :=
  H2TargetRank.pi_from_fc (z := 60293120) (k := 15430) (a := 30146560)
    (b := 15429) (c := 3576635) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary115 W854.SingleRank18.basePrimes

private theorem rank_early132 : Nat.primeCounting 69206016 = 4074043 :=
  H2TargetRank.pi_from_fc (z := 69206016) (k := 15430) (a := 34603008)
    (b := 15429) (c := 4072242) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary132 W854.SingleRank18.basePrimes

private theorem rank_early153 : Nat.primeCounting 80216064 = 4681194 :=
  H2TargetRank.pi_from_fc (z := 80216064) (k := 15430) (a := 40108032)
    (b := 15429) (c := 4679393) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary153 W854.SingleRank18.basePrimes

private theorem rank_early178 : Nat.primeCounting 93323264 = 5398244 :=
  H2TargetRank.pi_from_fc (z := 93323264) (k := 15430) (a := 46661632)
    (b := 15429) (c := 5396443) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary178 W854.SingleRank18.basePrimes

private theorem rank_early209 : Nat.primeCounting 109576192 = 6280393 :=
  H2TargetRank.pi_from_fc (z := 109576192) (k := 15430) (a := 54788096)
    (b := 15429) (c := 6278592) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary209 W854.SingleRank18.basePrimes

private theorem rank_early247 : Nat.primeCounting 129499136 = 7351476 :=
  H2TargetRank.pi_from_fc (z := 129499136) (k := 15430) (a := 64749568)
    (b := 15429) (c := 7349675) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary247 W854.SingleRank18.basePrimes

private theorem rank_early295 : Nat.primeCounting 154664960 = 8691858 :=
  H2TargetRank.pi_from_fc (z := 154664960) (k := 15430) (a := 77332480)
    (b := 15429) (c := 8690057) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary295 W854.SingleRank18.basePrimes

private theorem rank_early356 : Nat.primeCounting 186646528 = 10379489 :=
  H2TargetRank.pi_from_fc (z := 186646528) (k := 15430) (a := 93323264)
    (b := 15429) (c := 10377688) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary356 W854.SingleRank18.basePrimes

private theorem rank_early433 : Nat.primeCounting 227016704 = 12487631 :=
  H2TargetRank.pi_from_fc (z := 227016704) (k := 15430) (a := 113508352)
    (b := 15429) (c := 12485830) (n := 1802) (by decide) (by decide)
    (by decide) (by decide) rfl W854.SingleRank18.boundary433 W854.SingleRank18.basePrimes

private theorem rank_late79 : Nat.primeCounting 279445504 = 15197457 :=
  H2TargetRank.pi_from_fc (z := 279445504) (k := 24299) (a := 139722752)
    (b := 24298) (c := 15194758) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary79 W854.LastRank19.basePrimes

private theorem rank_late116 : Nat.primeCounting 298844160 = 16193045 :=
  H2TargetRank.pi_from_fc (z := 298844160) (k := 24299) (a := 149422080)
    (b := 24298) (c := 16190346) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary116 W854.LastRank19.basePrimes

private theorem rank_late123 : Nat.primeCounting 302514176 = 16381166 :=
  H2TargetRank.pi_from_fc (z := 302514176) (k := 24299) (a := 151257088)
    (b := 24298) (c := 16378467) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary123 W854.LastRank19.basePrimes

private theorem rank_late130 : Nat.primeCounting 306184192 = 16569045 :=
  H2TargetRank.pi_from_fc (z := 306184192) (k := 24299) (a := 153092096)
    (b := 24298) (c := 16566346) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary130 W854.LastRank19.basePrimes

private theorem rank_late137 : Nat.primeCounting 309854208 = 16757095 :=
  H2TargetRank.pi_from_fc (z := 309854208) (k := 24299) (a := 154927104)
    (b := 24298) (c := 16754396) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary137 W854.LastRank19.basePrimes

private theorem rank_late144 : Nat.primeCounting 313524224 = 16944608 :=
  H2TargetRank.pi_from_fc (z := 313524224) (k := 24299) (a := 156762112)
    (b := 24298) (c := 16941909) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary144 W854.LastRank19.basePrimes

private theorem rank_late151 : Nat.primeCounting 317194240 = 17132107 :=
  H2TargetRank.pi_from_fc (z := 317194240) (k := 24299) (a := 158597120)
    (b := 24298) (c := 17129408) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary151 W854.LastRank19.basePrimes

private theorem rank_late159 : Nat.primeCounting 321388544 = 17346140 :=
  H2TargetRank.pi_from_fc (z := 321388544) (k := 24299) (a := 160694272)
    (b := 24298) (c := 17343441) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary159 W854.LastRank19.basePrimes

private theorem rank_late167 : Nat.primeCounting 325582848 = 17560129 :=
  H2TargetRank.pi_from_fc (z := 325582848) (k := 24299) (a := 162791424)
    (b := 24298) (c := 17557430) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary167 W854.LastRank19.basePrimes

private theorem rank_late175 : Nat.primeCounting 329777152 = 17774144 :=
  H2TargetRank.pi_from_fc (z := 329777152) (k := 24299) (a := 164888576)
    (b := 24298) (c := 17771445) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary175 W854.LastRank19.basePrimes

private theorem rank_late183 : Nat.primeCounting 333971456 = 17987691 :=
  H2TargetRank.pi_from_fc (z := 333971456) (k := 24299) (a := 166985728)
    (b := 24298) (c := 17984992) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary183 W854.LastRank19.basePrimes

private theorem rank_late191 : Nat.primeCounting 338165760 = 18201223 :=
  H2TargetRank.pi_from_fc (z := 338165760) (k := 24299) (a := 169082880)
    (b := 24298) (c := 18198524) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary191 W854.LastRank19.basePrimes

private theorem rank_late200 : Nat.primeCounting 342884352 = 18441523 :=
  H2TargetRank.pi_from_fc (z := 342884352) (k := 24299) (a := 171442176)
    (b := 24298) (c := 18438824) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary200 W854.LastRank19.basePrimes

private theorem rank_late209 : Nat.primeCounting 347602944 = 18681583 :=
  H2TargetRank.pi_from_fc (z := 347602944) (k := 24299) (a := 173801472)
    (b := 24298) (c := 18678884) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary209 W854.LastRank19.basePrimes

private theorem rank_late218 : Nat.primeCounting 352321536 = 18921307 :=
  H2TargetRank.pi_from_fc (z := 352321536) (k := 24299) (a := 176160768)
    (b := 24298) (c := 18918608) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary218 W854.LastRank19.basePrimes

private theorem rank_late227 : Nat.primeCounting 357040128 = 19161081 :=
  H2TargetRank.pi_from_fc (z := 357040128) (k := 24299) (a := 178520064)
    (b := 24298) (c := 19158382) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary227 W854.LastRank19.basePrimes

private theorem rank_late237 : Nat.primeCounting 362283008 = 19427026 :=
  H2TargetRank.pi_from_fc (z := 362283008) (k := 24299) (a := 181141504)
    (b := 24298) (c := 19424327) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary237 W854.LastRank19.basePrimes

private theorem rank_late247 : Nat.primeCounting 367525888 = 19693128 :=
  H2TargetRank.pi_from_fc (z := 367525888) (k := 24299) (a := 183762944)
    (b := 24298) (c := 19690429) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary247 W854.LastRank19.basePrimes

private theorem rank_late257 : Nat.primeCounting 372768768 = 19958486 :=
  H2TargetRank.pi_from_fc (z := 372768768) (k := 24299) (a := 186384384)
    (b := 24298) (c := 19955787) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary257 W854.LastRank19.basePrimes

private theorem rank_late267 : Nat.primeCounting 378011648 = 20224611 :=
  H2TargetRank.pi_from_fc (z := 378011648) (k := 24299) (a := 189005824)
    (b := 24298) (c := 20221912) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary267 W854.LastRank19.basePrimes

private theorem rank_late278 : Nat.primeCounting 383778816 = 20516769 :=
  H2TargetRank.pi_from_fc (z := 383778816) (k := 24299) (a := 191889408)
    (b := 24298) (c := 20514070) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary278 W854.LastRank19.basePrimes

private theorem rank_late289 : Nat.primeCounting 389545984 = 20808307 :=
  H2TargetRank.pi_from_fc (z := 389545984) (k := 24299) (a := 194772992)
    (b := 24298) (c := 20805608) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary289 W854.LastRank19.basePrimes

private theorem rank_late300 : Nat.primeCounting 395313152 = 21099728 :=
  H2TargetRank.pi_from_fc (z := 395313152) (k := 24299) (a := 197656576)
    (b := 24298) (c := 21097029) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary300 W854.LastRank19.basePrimes

private theorem rank_late311 : Nat.primeCounting 401080320 = 21390749 :=
  H2TargetRank.pi_from_fc (z := 401080320) (k := 24299) (a := 200540160)
    (b := 24298) (c := 21388050) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary311 W854.LastRank19.basePrimes

private theorem rank_late323 : Nat.primeCounting 407371776 = 21708327 :=
  H2TargetRank.pi_from_fc (z := 407371776) (k := 24299) (a := 203685888)
    (b := 24298) (c := 21705628) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary323 W854.LastRank19.basePrimes

private theorem rank_late335 : Nat.primeCounting 413663232 = 22025412 :=
  H2TargetRank.pi_from_fc (z := 413663232) (k := 24299) (a := 206831616)
    (b := 24298) (c := 22022713) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary335 W854.LastRank19.basePrimes

private theorem rank_late347 : Nat.primeCounting 419954688 = 22342261 :=
  H2TargetRank.pi_from_fc (z := 419954688) (k := 24299) (a := 209977344)
    (b := 24298) (c := 22339562) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary347 W854.LastRank19.basePrimes

private theorem rank_late360 : Nat.primeCounting 426770432 = 22685640 :=
  H2TargetRank.pi_from_fc (z := 426770432) (k := 24299) (a := 213385216)
    (b := 24298) (c := 22682941) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary360 W854.LastRank19.basePrimes

private theorem rank_late373 : Nat.primeCounting 433586176 = 23028115 :=
  H2TargetRank.pi_from_fc (z := 433586176) (k := 24299) (a := 216793088)
    (b := 24298) (c := 23025416) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary373 W854.LastRank19.basePrimes

private theorem rank_late386 : Nat.primeCounting 440401920 = 23370746 :=
  H2TargetRank.pi_from_fc (z := 440401920) (k := 24299) (a := 220200960)
    (b := 24298) (c := 23368047) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary386 W854.LastRank19.basePrimes

private theorem rank_late400 : Nat.primeCounting 447741952 = 23739715 :=
  H2TargetRank.pi_from_fc (z := 447741952) (k := 24299) (a := 223870976)
    (b := 24298) (c := 23737016) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary400 W854.LastRank19.basePrimes

private theorem rank_late414 : Nat.primeCounting 455081984 = 24107890 :=
  H2TargetRank.pi_from_fc (z := 455081984) (k := 24299) (a := 227540992)
    (b := 24298) (c := 24105191) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary414 W854.LastRank19.basePrimes

private theorem rank_late428 : Nat.primeCounting 462422016 = 24475881 :=
  H2TargetRank.pi_from_fc (z := 462422016) (k := 24299) (a := 231211008)
    (b := 24298) (c := 24473182) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary428 W854.LastRank19.basePrimes

private theorem rank_late443 : Nat.primeCounting 470286336 = 24870129 :=
  H2TargetRank.pi_from_fc (z := 470286336) (k := 24299) (a := 235143168)
    (b := 24298) (c := 24867430) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary443 W854.LastRank19.basePrimes

private theorem rank_late458 : Nat.primeCounting 478150656 = 25263733 :=
  H2TargetRank.pi_from_fc (z := 478150656) (k := 24299) (a := 239075328)
    (b := 24298) (c := 25261034) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary458 W854.LastRank19.basePrimes

private theorem rank_late474 : Nat.primeCounting 486539264 = 25683428 :=
  H2TargetRank.pi_from_fc (z := 486539264) (k := 24299) (a := 243269632)
    (b := 24298) (c := 25680729) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary474 W854.LastRank19.basePrimes

private theorem rank_late490 : Nat.primeCounting 494927872 = 26102497 :=
  H2TargetRank.pi_from_fc (z := 494927872) (k := 24299) (a := 247463936)
    (b := 24298) (c := 26099798) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary490 W854.LastRank19.basePrimes

private theorem rank_late507 : Nat.primeCounting 503840768 = 26547301 :=
  H2TargetRank.pi_from_fc (z := 503840768) (k := 24299) (a := 251920384)
    (b := 24298) (c := 26544602) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary507 W854.LastRank19.basePrimes

private theorem rank_late570 : Nat.primeCounting 536870912 = 28192750 :=
  H2TargetRank.pi_from_fc (z := 536870912) (k := 24299) (a := 268435456)
    (b := 24298) (c := 28190051) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary570 W854.LastRank19.basePrimes

private theorem rank_late610 : Nat.primeCounting 557842432 = 29235067 :=
  H2TargetRank.pi_from_fc (z := 557842432) (k := 24299) (a := 278921216)
    (b := 24298) (c := 29232368) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary610 W854.LastRank19.basePrimes

private theorem rank_late672 : Nat.primeCounting 590348288 = 30846804 :=
  H2TargetRank.pi_from_fc (z := 590348288) (k := 24299) (a := 295174144)
    (b := 24298) (c := 30844105) (n := 2700) (by decide) (by decide)
    (by decide) (by decide) rfl W854.LastRank19.boundary672 W854.LastRank19.basePrimes

private theorem at0 : (backward15^[0]) 1748116320731 ≤ 1748116320731 := le_refl _

private theorem at1 : (backward15^[1]) 1748116320731 ≤ 1251729980577 :=
  add_move at0 (move_from_cap (steps := 15) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at2 : (backward15^[2]) 1748116320731 ≤ 906559687222 :=
  add_move at1 (move_from_cap (steps := 18) rank_early70 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at3 : (backward15^[3]) 1748116320731 ≤ 667836259588 :=
  add_move at2 (move_from_cap (steps := 19) rank_early25 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at4 : (backward15^[4]) 1748116320731 ≤ 489673578854 :=
  add_move at3 (move_from_cap (steps := 14) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at5 : (backward15^[5]) 1748116320731 ≤ 369721846957 :=
  add_move at4 (move_from_cap (steps := 18) rank_early27 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at6 : (backward15^[6]) 1748116320731 ≤ 279509545813 :=
  add_move at5 (move_from_cap (steps := 13) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at7 : (backward15^[7]) 1748116320731 ≤ 215180271640 :=
  add_move at6 (move_from_cap (steps := 12) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at8 : (backward15^[8]) 1748116320731 ≤ 166033645473 :=
  add_move at7 (move_from_cap (steps := 12) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at9 : (backward15^[9]) 1748116320731 ≤ 128362532014 :=
  add_move at8 (move_from_cap (steps := 12) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at10 : (backward15^[10]) 1748116320731 ≤ 101504267641 :=
  add_move at9 (move_from_cap (steps := 11) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at11 : (backward15^[11]) 1748116320731 ≤ 80363998107 :=
  add_move at10 (move_from_cap (steps := 11) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at12 : (backward15^[12]) 1748116320731 ≤ 63625198914 :=
  add_move at11 (move_from_cap (steps := 10) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at13 : (backward15^[13]) 1748116320731 ≤ 51884626316 :=
  add_move at12 (move_from_cap (steps := 16) rank_early14 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at14 : (backward15^[14]) 1748116320731 ≤ 42341516286 :=
  add_move at13 (move_from_cap (steps := 10) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at15 : (backward15^[15]) 1748116320731 ≤ 34572847862 :=
  add_move at14 (move_from_cap (steps := 10) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at16 : (backward15^[16]) 1748116320731 ≤ 28932411014 :=
  add_move at15 (move_from_cap (steps := 9) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at17 : (backward15^[17]) 1748116320731 ≤ 24227692374 :=
  add_move at16 (move_from_cap (steps := 9) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at18 : (backward15^[18]) 1748116320731 ≤ 20278439991 :=
  add_move at17 (move_from_cap (steps := 9) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at19 : (backward15^[19]) 1748116320731 ≤ 16973194750 :=
  add_move at18 (move_from_cap (steps := 9) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at20 : (backward15^[20]) 1748116320731 ≤ 14661605425 :=
  add_move at19 (move_from_cap (steps := 8) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at21 : (backward15^[21]) 1748116320731 ≤ 12640364597 :=
  add_move at20 (move_from_cap (steps := 8) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at22 : (backward15^[22]) 1748116320731 ≤ 10882209101 :=
  add_move at21 (move_from_cap (steps := 8) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at23 : (backward15^[23]) 1748116320731 ≤ 9373306549 :=
  add_move at22 (move_from_cap (steps := 10) rank_early153 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at24 : (backward15^[24]) 1748116320731 ≤ 8080444858 :=
  add_move at23 (move_from_cap (steps := 10) rank_early132 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at25 : (backward15^[25]) 1748116320731 ≤ 7168251363 :=
  add_move at24 (move_from_cap (steps := 7) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at26 : (backward15^[26]) 1748116320731 ≤ 6363642012 :=
  add_move at25 (move_from_cap (steps := 10) rank_early101 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at27 : (backward15^[27]) 1748116320731 ≤ 5624409296 :=
  add_move at26 (move_from_cap (steps := 8) rank_early356 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at28 : (backward15^[28]) 1748116320731 ≤ 4966254763 :=
  add_move at27 (move_from_cap (steps := 7) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at29 : (backward15^[29]) 1748116320731 ≤ 4409696444 :=
  add_move at28 (move_from_cap (steps := 10) rank_early70 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at30 : (backward15^[30]) 1748116320731 ≤ 3964806846 :=
  add_move at29 (move_from_cap (steps := 6) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at31 : (backward15^[31]) 1748116320731 ≤ 3622973034 :=
  add_move at30 (move_from_cap (steps := 6) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at32 : (backward15^[32]) 1748116320731 ≤ 3298894593 :=
  add_move at31 (move_from_cap (steps := 6) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at33 : (backward15^[33]) 1748116320731 ≤ 3007691726 :=
  add_move at32 (move_from_cap (steps := 6) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at34 : (backward15^[34]) 1748116320731 ≤ 2749774273 :=
  add_move at33 (move_from_cap (steps := 6) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at35 : (backward15^[35]) 1748116320731 ≤ 2510710364 :=
  add_move at34 (move_from_cap (steps := 6) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at36 : (backward15^[36]) 1748116320731 ≤ 2277890484 :=
  add_move at35 (move_from_cap (steps := 5) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at37 : (backward15^[37]) 1748116320731 ≤ 2069307215 :=
  add_move at36 (move_from_cap (steps := 5) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at38 : (backward15^[38]) 1748116320731 ≤ 1935507996 :=
  add_move at37 (move_from_cap (steps := 5) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at39 : (backward15^[39]) 1748116320731 ≤ 1810446844 :=
  add_move at38 (move_from_cap (steps := 5) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at40 : (backward15^[40]) 1748116320731 ≤ 1695777608 :=
  add_move at39 (move_from_cap (steps := 5) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at41 : (backward15^[41]) 1748116320731 ≤ 1591181644 :=
  add_move at40 (move_from_cap (steps := 5) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at42 : (backward15^[42]) 1748116320731 ≤ 1491095885 :=
  add_move at41 (move_from_cap (steps := 6) rank_early356 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at43 : (backward15^[43]) 1748116320731 ≤ 1398539984 :=
  add_move at42 (move_from_cap (steps := 5) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at44 : (backward15^[44]) 1748116320731 ≤ 1310410042 :=
  add_move at43 (move_from_cap (steps := 5) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at45 : (backward15^[45]) 1748116320731 ≤ 1229644330 :=
  add_move at44 (move_from_cap (steps := 5) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at46 : (backward15^[46]) 1748116320731 ≤ 1156693519 :=
  add_move at45 (move_from_cap (steps := 4) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at47 : (backward15^[47]) 1748116320731 ≤ 1090704888 :=
  add_move at46 (move_from_cap (steps := 4) rank_late610 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at48 : (backward15^[48]) 1748116320731 ≤ 1039527460 :=
  add_move at47 (move_from_cap (steps := 4) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at49 : (backward15^[49]) 1748116320731 ≤ 1004393929 :=
  add_move at48 (move_from_cap (steps := 4) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at50 : (backward15^[50]) 1748116320731 ≤ 970440719 :=
  add_move at49 (move_from_cap (steps := 4) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at51 : (backward15^[51]) 1748116320731 ≤ 930481604 :=
  add_move at50 (move_from_cap (steps := 4) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at52 : (backward15^[52]) 1748116320731 ≤ 896448722 :=
  add_move at51 (move_from_cap (steps := 4) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at53 : (backward15^[53]) 1748116320731 ≤ 866286150 :=
  add_move at52 (move_from_cap (steps := 4) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at54 : (backward15^[54]) 1748116320731 ≤ 831923651 :=
  add_move at53 (move_from_cap (steps := 4) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at55 : (backward15^[55]) 1748116320731 ≤ 803243603 :=
  add_move at54 (move_from_cap (steps := 4) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at56 : (backward15^[56]) 1748116320731 ≤ 771758935 :=
  add_move at55 (move_from_cap (steps := 4) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at57 : (backward15^[57]) 1748116320731 ≤ 740597658 :=
  add_move at56 (move_from_cap (steps := 4) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at58 : (backward15^[58]) 1748116320731 ≤ 710680462 :=
  add_move at57 (move_from_cap (steps := 4) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at59 : (backward15^[59]) 1748116320731 ≤ 682438332 :=
  add_move at58 (move_from_cap (steps := 4) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at60 : (backward15^[60]) 1748116320731 ≤ 656074079 :=
  add_move at59 (move_from_cap (steps := 4) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at61 : (backward15^[61]) 1748116320731 ≤ 631682938 :=
  add_move at60 (move_from_cap (steps := 4) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at62 : (backward15^[62]) 1748116320731 ≤ 608761864 :=
  add_move at61 (move_from_cap (steps := 4) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at63 : (backward15^[63]) 1748116320731 ≤ 587946277 :=
  add_move at62 (move_from_cap (steps := 3) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at64 : (backward15^[64]) 1748116320731 ≤ 561612726 :=
  add_move at63 (move_from_cap (steps := 3) rank_late610 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at65 : (backward15^[65]) 1748116320731 ≤ 538572039 :=
  add_move at64 (move_from_cap (steps := 3) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at66 : (backward15^[66]) 1748116320731 ≤ 527771717 :=
  add_move at65 (move_from_cap (steps := 3) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at67 : (backward15^[67]) 1748116320731 ≤ 517041156 :=
  add_move at66 (move_from_cap (steps := 3) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at68 : (backward15^[68]) 1748116320731 ≤ 507436683 :=
  add_move at67 (move_from_cap (steps := 3) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at69 : (backward15^[69]) 1748116320731 ≤ 498376465 :=
  add_move at68 (move_from_cap (steps := 3) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at70 : (backward15^[70]) 1748116320731 ≤ 489855261 :=
  add_move at69 (move_from_cap (steps := 3) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at71 : (backward15^[71]) 1748116320731 ≤ 481594228 :=
  add_move at70 (move_from_cap (steps := 3) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at72 : (backward15^[72]) 1748116320731 ≤ 473734914 :=
  add_move at71 (move_from_cap (steps := 3) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at73 : (backward15^[73]) 1748116320731 ≤ 466069797 :=
  add_move at72 (move_from_cap (steps := 3) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at74 : (backward15^[74]) 1748116320731 ≤ 458497853 :=
  add_move at73 (move_from_cap (steps := 3) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at75 : (backward15^[75]) 1748116320731 ≤ 451246905 :=
  add_move at74 (move_from_cap (steps := 3) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at76 : (backward15^[76]) 1748116320731 ≤ 444151433 :=
  add_move at75 (move_from_cap (steps := 3) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at77 : (backward15^[77]) 1748116320731 ≤ 437130287 :=
  add_move at76 (move_from_cap (steps := 3) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at78 : (backward15^[78]) 1748116320731 ≤ 430421212 :=
  add_move at77 (move_from_cap (steps := 3) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at79 : (backward15^[79]) 1748116320731 ≤ 423862902 :=
  add_move at78 (move_from_cap (steps := 3) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at80 : (backward15^[80]) 1748116320731 ≤ 417377050 :=
  add_move at79 (move_from_cap (steps := 3) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at81 : (backward15^[81]) 1748116320731 ≤ 411202390 :=
  add_move at80 (move_from_cap (steps := 3) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at82 : (backward15^[82]) 1748116320731 ≤ 405177907 :=
  add_move at81 (move_from_cap (steps := 3) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at83 : (backward15^[83]) 1748116320731 ≤ 399225973 :=
  add_move at82 (move_from_cap (steps := 3) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at84 : (backward15^[84]) 1748116320731 ≤ 393308524 :=
  add_move at83 (move_from_cap (steps := 3) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at85 : (backward15^[85]) 1748116320731 ≤ 387683367 :=
  add_move at84 (move_from_cap (steps := 3) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at86 : (backward15^[86]) 1748116320731 ≤ 382200411 :=
  add_move at85 (move_from_cap (steps := 3) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at87 : (backward15^[87]) 1748116320731 ≤ 376785517 :=
  add_move at86 (move_from_cap (steps := 3) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at88 : (backward15^[88]) 1748116320731 ≤ 371403713 :=
  add_move at87 (move_from_cap (steps := 3) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at89 : (backward15^[89]) 1748116320731 ≤ 366313667 :=
  add_move at88 (move_from_cap (steps := 3) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at90 : (backward15^[90]) 1748116320731 ≤ 361364843 :=
  add_move at89 (move_from_cap (steps := 3) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at91 : (backward15^[91]) 1748116320731 ≤ 356484018 :=
  add_move at90 (move_from_cap (steps := 3) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at92 : (backward15^[92]) 1748116320731 ≤ 351635856 :=
  add_move at91 (move_from_cap (steps := 3) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at93 : (backward15^[93]) 1748116320731 ≤ 344869692 :=
  add_move at92 (move_from_cap (steps := 3) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at94 : (backward15^[94]) 1748116320731 ≤ 339385128 :=
  add_move at93 (move_from_cap (steps := 3) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at95 : (backward15^[95]) 1748116320731 ≤ 334520719 :=
  add_move at94 (move_from_cap (steps := 3) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at96 : (backward15^[96]) 1748116320731 ≤ 329956341 :=
  add_move at95 (move_from_cap (steps := 3) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at97 : (backward15^[97]) 1748116320731 ≤ 323878711 :=
  add_move at96 (move_from_cap (steps := 3) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at98 : (backward15^[98]) 1748116320731 ≤ 319002848 :=
  add_move at97 (move_from_cap (steps := 3) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at99 : (backward15^[99]) 1748116320731 ≤ 314708657 :=
  add_move at98 (move_from_cap (steps := 3) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at100 : (backward15^[100]) 1748116320731 ≤ 302518546 :=
  add_move at99 (move_from_cap (steps := 2) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at101 : (backward15^[101]) 1748116320731 ≤ 296620105 :=
  add_move at100 (move_from_cap (steps := 2) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at102 : (backward15^[102]) 1748116320731 ≤ 285578385 :=
  add_move at101 (move_from_cap (steps := 2) rank_late610 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at103 : (backward15^[103]) 1748116320731 ≤ 274950787 :=
  add_move at102 (move_from_cap (steps := 2) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at104 : (backward15^[104]) 1748116320731 ≤ 269808401 :=
  add_move at103 (move_from_cap (steps := 2) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at105 : (backward15^[105]) 1748116320731 ≤ 267320150 :=
  add_move at104 (move_from_cap (steps := 2) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at106 : (backward15^[106]) 1748116320731 ≤ 265656746 :=
  add_move at105 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at107 : (backward15^[107]) 1748116320731 ≤ 264825044 :=
  add_move at106 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at108 : (backward15^[108]) 1748116320731 ≤ 264409193 :=
  add_move at107 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at109 : (backward15^[109]) 1748116320731 ≤ 264201267 :=
  add_move at108 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at110 : (backward15^[110]) 1748116320731 ≤ 264097304 :=
  add_move at109 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at111 : (backward15^[111]) 1748116320731 ≤ 264045323 :=
  add_move at110 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at112 : (backward15^[112]) 1748116320731 ≤ 264019332 :=
  add_move at111 (move_from_cap (steps := 2) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at113 : (backward15^[113]) 1748116320731 ≤ 261695532 :=
  add_move at112 (move_from_cap (steps := 2) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at114 : (backward15^[114]) 1748116320731 ≤ 260533632 :=
  add_move at113 (move_from_cap (steps := 2) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at115 : (backward15^[115]) 1748116320731 ≤ 259952682 :=
  add_move at114 (move_from_cap (steps := 2) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at116 : (backward15^[116]) 1748116320731 ≤ 259662207 :=
  add_move at115 (move_from_cap (steps := 2) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at117 : (backward15^[117]) 1748116320731 ≤ 259516969 :=
  add_move at116 (move_from_cap (steps := 2) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at118 : (backward15^[118]) 1748116320731 ≤ 257269046 :=
  add_move at117 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at119 : (backward15^[119]) 1748116320731 ≤ 256145085 :=
  add_move at118 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at120 : (backward15^[120]) 1748116320731 ≤ 255583104 :=
  add_move at119 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at121 : (backward15^[121]) 1748116320731 ≤ 255302114 :=
  add_move at120 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at122 : (backward15^[122]) 1748116320731 ≤ 255161619 :=
  add_move at121 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at123 : (backward15^[123]) 1748116320731 ≤ 255091371 :=
  add_move at122 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at124 : (backward15^[124]) 1748116320731 ≤ 255056247 :=
  add_move at123 (move_from_cap (steps := 2) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at125 : (backward15^[125]) 1748116320731 ≤ 252862754 :=
  add_move at124 (move_from_cap (steps := 2) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at126 : (backward15^[126]) 1748116320731 ≤ 251766008 :=
  add_move at125 (move_from_cap (steps := 2) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at127 : (backward15^[127]) 1748116320731 ≤ 251217635 :=
  add_move at126 (move_from_cap (steps := 2) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at128 : (backward15^[128]) 1748116320731 ≤ 250943448 :=
  add_move at127 (move_from_cap (steps := 2) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at129 : (backward15^[129]) 1748116320731 ≤ 250806355 :=
  add_move at128 (move_from_cap (steps := 2) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at130 : (backward15^[130]) 1748116320731 ≤ 248697733 :=
  add_move at129 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at131 : (backward15^[131]) 1748116320731 ≤ 247643422 :=
  add_move at130 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at132 : (backward15^[132]) 1748116320731 ≤ 247116267 :=
  add_move at131 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at133 : (backward15^[133]) 1748116320731 ≤ 246852689 :=
  add_move at132 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at134 : (backward15^[134]) 1748116320731 ≤ 246720900 :=
  add_move at133 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at135 : (backward15^[135]) 1748116320731 ≤ 246655006 :=
  add_move at134 (move_from_cap (steps := 2) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at136 : (backward15^[136]) 1748116320731 ≤ 244581341 :=
  add_move at135 (move_from_cap (steps := 2) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at137 : (backward15^[137]) 1748116320731 ≤ 243544508 :=
  add_move at136 (move_from_cap (steps := 2) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at138 : (backward15^[138]) 1748116320731 ≤ 243026092 :=
  add_move at137 (move_from_cap (steps := 2) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at139 : (backward15^[139]) 1748116320731 ≤ 242766884 :=
  add_move at138 (move_from_cap (steps := 2) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at140 : (backward15^[140]) 1748116320731 ≤ 240732582 :=
  add_move at139 (move_from_cap (steps := 2) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at141 : (backward15^[141]) 1748116320731 ≤ 239715431 :=
  add_move at140 (move_from_cap (steps := 2) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at142 : (backward15^[142]) 1748116320731 ≤ 239206855 :=
  add_move at141 (move_from_cap (steps := 2) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at143 : (backward15^[143]) 1748116320731 ≤ 238952567 :=
  add_move at142 (move_from_cap (steps := 2) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at144 : (backward15^[144]) 1748116320731 ≤ 238825423 :=
  add_move at143 (move_from_cap (steps := 2) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at145 : (backward15^[145]) 1748116320731 ≤ 236856970 :=
  add_move at144 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at146 : (backward15^[146]) 1748116320731 ≤ 235872744 :=
  add_move at145 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at147 : (backward15^[147]) 1748116320731 ≤ 235380631 :=
  add_move at146 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at148 : (backward15^[148]) 1748116320731 ≤ 235134574 :=
  add_move at147 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at149 : (backward15^[149]) 1748116320731 ≤ 235011546 :=
  add_move at148 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at150 : (backward15^[150]) 1748116320731 ≤ 234950032 :=
  add_move at149 (move_from_cap (steps := 2) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at151 : (backward15^[151]) 1748116320731 ≤ 233013600 :=
  add_move at150 (move_from_cap (steps := 2) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at152 : (backward15^[152]) 1748116320731 ≤ 232045384 :=
  add_move at151 (move_from_cap (steps := 2) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at153 : (backward15^[153]) 1748116320731 ≤ 231561276 :=
  add_move at152 (move_from_cap (steps := 2) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at154 : (backward15^[154]) 1748116320731 ≤ 231319222 :=
  add_move at153 (move_from_cap (steps := 2) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at155 : (backward15^[155]) 1748116320731 ≤ 231198195 :=
  add_move at154 (move_from_cap (steps := 2) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at156 : (backward15^[156]) 1748116320731 ≤ 229368108 :=
  add_move at155 (move_from_cap (steps := 2) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at157 : (backward15^[157]) 1748116320731 ≤ 228453065 :=
  add_move at156 (move_from_cap (steps := 2) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at158 : (backward15^[158]) 1748116320731 ≤ 227995543 :=
  add_move at157 (move_from_cap (steps := 2) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at159 : (backward15^[159]) 1748116320731 ≤ 227766782 :=
  add_move at158 (move_from_cap (steps := 2) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at160 : (backward15^[160]) 1748116320731 ≤ 227652402 :=
  add_move at159 (move_from_cap (steps := 2) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at161 : (backward15^[161]) 1748116320731 ≤ 225825796 :=
  add_move at160 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at162 : (backward15^[162]) 1748116320731 ≤ 224912493 :=
  add_move at161 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at163 : (backward15^[163]) 1748116320731 ≤ 224455841 :=
  add_move at162 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at164 : (backward15^[164]) 1748116320731 ≤ 224227515 :=
  add_move at163 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at165 : (backward15^[165]) 1748116320731 ≤ 224113352 :=
  add_move at164 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at166 : (backward15^[166]) 1748116320731 ≤ 224056271 :=
  add_move at165 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at167 : (backward15^[167]) 1748116320731 ≤ 224027730 :=
  add_move at166 (move_from_cap (steps := 2) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at168 : (backward15^[168]) 1748116320731 ≤ 222243139 :=
  add_move at167 (move_from_cap (steps := 2) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at169 : (backward15^[169]) 1748116320731 ≤ 221350843 :=
  add_move at168 (move_from_cap (steps := 2) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at170 : (backward15^[170]) 1748116320731 ≤ 220904695 :=
  add_move at169 (move_from_cap (steps := 2) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at171 : (backward15^[171]) 1748116320731 ≤ 220681621 :=
  add_move at170 (move_from_cap (steps := 2) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at172 : (backward15^[172]) 1748116320731 ≤ 218936058 :=
  add_move at171 (move_from_cap (steps := 2) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at173 : (backward15^[173]) 1748116320731 ≤ 218063277 :=
  add_move at172 (move_from_cap (steps := 2) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at174 : (backward15^[174]) 1748116320731 ≤ 217626886 :=
  add_move at173 (move_from_cap (steps := 2) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at175 : (backward15^[175]) 1748116320731 ≤ 217408691 :=
  add_move at174 (move_from_cap (steps := 2) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at176 : (backward15^[176]) 1748116320731 ≤ 217299593 :=
  add_move at175 (move_from_cap (steps := 2) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at177 : (backward15^[177]) 1748116320731 ≤ 215610783 :=
  add_move at176 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at178 : (backward15^[178]) 1748116320731 ≤ 214766378 :=
  add_move at177 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at179 : (backward15^[179]) 1748116320731 ≤ 214344176 :=
  add_move at178 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at180 : (backward15^[180]) 1748116320731 ≤ 214133075 :=
  add_move at179 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at181 : (backward15^[181]) 1748116320731 ≤ 214027524 :=
  add_move at180 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at182 : (backward15^[182]) 1748116320731 ≤ 213974749 :=
  add_move at181 (move_from_cap (steps := 2) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at183 : (backward15^[183]) 1748116320731 ≤ 212313606 :=
  add_move at182 (move_from_cap (steps := 2) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at184 : (backward15^[184]) 1748116320731 ≤ 211483035 :=
  add_move at183 (move_from_cap (steps := 2) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at185 : (backward15^[185]) 1748116320731 ≤ 211067749 :=
  add_move at184 (move_from_cap (steps := 2) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at186 : (backward15^[186]) 1748116320731 ≤ 210860106 :=
  add_move at185 (move_from_cap (steps := 2) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at187 : (backward15^[187]) 1748116320731 ≤ 209257852 :=
  add_move at186 (move_from_cap (steps := 2) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at188 : (backward15^[188]) 1748116320731 ≤ 208456725 :=
  add_move at187 (move_from_cap (steps := 2) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at189 : (backward15^[189]) 1748116320731 ≤ 208056161 :=
  add_move at188 (move_from_cap (steps := 2) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at190 : (backward15^[190]) 1748116320731 ≤ 207855879 :=
  add_move at189 (move_from_cap (steps := 2) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at191 : (backward15^[191]) 1748116320731 ≤ 207755738 :=
  add_move at190 (move_from_cap (steps := 2) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at192 : (backward15^[192]) 1748116320731 ≤ 206206835 :=
  add_move at191 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at193 : (backward15^[193]) 1748116320731 ≤ 205432383 :=
  add_move at192 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at194 : (backward15^[194]) 1748116320731 ≤ 205045157 :=
  add_move at193 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at195 : (backward15^[195]) 1748116320731 ≤ 204851544 :=
  add_move at194 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at196 : (backward15^[196]) 1748116320731 ≤ 204754738 :=
  add_move at195 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at197 : (backward15^[197]) 1748116320731 ≤ 204706335 :=
  add_move at196 (move_from_cap (steps := 2) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at198 : (backward15^[198]) 1748116320731 ≤ 203183183 :=
  add_move at197 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at199 : (backward15^[199]) 1748116320731 ≤ 202421607 :=
  add_move at198 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at200 : (backward15^[200]) 1748116320731 ≤ 202040819 :=
  add_move at199 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at201 : (backward15^[201]) 1748116320731 ≤ 201850425 :=
  add_move at200 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at202 : (backward15^[202]) 1748116320731 ≤ 201755228 :=
  add_move at201 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at203 : (backward15^[203]) 1748116320731 ≤ 201707630 :=
  add_move at202 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at204 : (backward15^[204]) 1748116320731 ≤ 201683831 :=
  add_move at203 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at205 : (backward15^[205]) 1748116320731 ≤ 201671931 :=
  add_move at204 (move_from_cap (steps := 2) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at206 : (backward15^[206]) 1748116320731 ≤ 200166411 :=
  add_move at205 (move_from_cap (steps := 2) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at207 : (backward15^[207]) 1748116320731 ≤ 199413651 :=
  add_move at206 (move_from_cap (steps := 2) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at208 : (backward15^[208]) 1748116320731 ≤ 199037271 :=
  add_move at207 (move_from_cap (steps := 2) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at209 : (backward15^[209]) 1748116320731 ≤ 198849081 :=
  add_move at208 (move_from_cap (steps := 2) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at210 : (backward15^[210]) 1748116320731 ≤ 197391213 :=
  add_move at209 (move_from_cap (steps := 2) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at211 : (backward15^[211]) 1748116320731 ≤ 196662279 :=
  add_move at210 (move_from_cap (steps := 2) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at212 : (backward15^[212]) 1748116320731 ≤ 196297812 :=
  add_move at211 (move_from_cap (steps := 2) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at213 : (backward15^[213]) 1748116320731 ≤ 196115579 :=
  add_move at212 (move_from_cap (steps := 2) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at214 : (backward15^[214]) 1748116320731 ≤ 196024462 :=
  add_move at213 (move_from_cap (steps := 2) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at215 : (backward15^[215]) 1748116320731 ≤ 194615899 :=
  add_move at214 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at216 : (backward15^[216]) 1748116320731 ≤ 193911617 :=
  add_move at215 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at217 : (backward15^[217]) 1748116320731 ≤ 193559476 :=
  add_move at216 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at218 : (backward15^[218]) 1748116320731 ≤ 193383406 :=
  add_move at217 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at219 : (backward15^[219]) 1748116320731 ≤ 193295371 :=
  add_move at218 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at220 : (backward15^[220]) 1748116320731 ≤ 193251353 :=
  add_move at219 (move_from_cap (steps := 2) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at221 : (backward15^[221]) 1748116320731 ≤ 191865595 :=
  add_move at220 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at222 : (backward15^[222]) 1748116320731 ≤ 191172716 :=
  add_move at221 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at223 : (backward15^[223]) 1748116320731 ≤ 190826277 :=
  add_move at222 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at224 : (backward15^[224]) 1748116320731 ≤ 190653057 :=
  add_move at223 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at225 : (backward15^[225]) 1748116320731 ≤ 190566447 :=
  add_move at224 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at226 : (backward15^[226]) 1748116320731 ≤ 190523142 :=
  add_move at225 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at227 : (backward15^[227]) 1748116320731 ≤ 190501490 :=
  add_move at226 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at228 : (backward15^[228]) 1748116320731 ≤ 190490664 :=
  add_move at227 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at229 : (backward15^[229]) 1748116320731 ≤ 190485251 :=
  add_move at228 (move_from_cap (steps := 2) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at230 : (backward15^[230]) 1748116320731 ≤ 189118952 :=
  add_move at229 (move_from_cap (steps := 2) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at231 : (backward15^[231]) 1748116320731 ≤ 188435803 :=
  add_move at230 (move_from_cap (steps := 2) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at232 : (backward15^[232]) 1748116320731 ≤ 188094228 :=
  add_move at231 (move_from_cap (steps := 2) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at233 : (backward15^[233]) 1748116320731 ≤ 187923441 :=
  add_move at232 (move_from_cap (steps := 2) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at234 : (backward15^[234]) 1748116320731 ≤ 186610390 :=
  add_move at233 (move_from_cap (steps := 2) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at235 : (backward15^[235]) 1748116320731 ≤ 185953865 :=
  add_move at234 (move_from_cap (steps := 2) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at236 : (backward15^[236]) 1748116320731 ≤ 185625602 :=
  add_move at235 (move_from_cap (steps := 2) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at237 : (backward15^[237]) 1748116320731 ≤ 185461471 :=
  add_move at236 (move_from_cap (steps := 2) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at238 : (backward15^[238]) 1748116320731 ≤ 185379405 :=
  add_move at237 (move_from_cap (steps := 2) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at239 : (backward15^[239]) 1748116320731 ≤ 184110765 :=
  add_move at238 (move_from_cap (steps := 2) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at240 : (backward15^[240]) 1748116320731 ≤ 183476445 :=
  add_move at239 (move_from_cap (steps := 2) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at241 : (backward15^[241]) 1748116320731 ≤ 183159285 :=
  add_move at240 (move_from_cap (steps := 2) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at242 : (backward15^[242]) 1748116320731 ≤ 183000705 :=
  add_move at241 (move_from_cap (steps := 2) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at243 : (backward15^[243]) 1748116320731 ≤ 182921415 :=
  add_move at242 (move_from_cap (steps := 2) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at244 : (backward15^[244]) 1748116320731 ≤ 181653828 :=
  add_move at243 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at245 : (backward15^[245]) 1748116320731 ≤ 181020035 :=
  add_move at244 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at246 : (backward15^[246]) 1748116320731 ≤ 180703138 :=
  add_move at245 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at247 : (backward15^[247]) 1748116320731 ≤ 180544690 :=
  add_move at246 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at248 : (backward15^[248]) 1748116320731 ≤ 180465466 :=
  add_move at247 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at249 : (backward15^[249]) 1748116320731 ≤ 180425854 :=
  add_move at248 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at250 : (backward15^[250]) 1748116320731 ≤ 180406048 :=
  add_move at249 (move_from_cap (steps := 2) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at251 : (backward15^[251]) 1748116320731 ≤ 179167963 :=
  add_move at250 (move_from_cap (steps := 2) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at252 : (backward15^[252]) 1748116320731 ≤ 178548920 :=
  add_move at251 (move_from_cap (steps := 2) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at253 : (backward15^[253]) 1748116320731 ≤ 178239399 :=
  add_move at252 (move_from_cap (steps := 2) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at254 : (backward15^[254]) 1748116320731 ≤ 178084638 :=
  add_move at253 (move_from_cap (steps := 2) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at255 : (backward15^[255]) 1748116320731 ≤ 176915608 :=
  add_move at254 (move_from_cap (steps := 2) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at256 : (backward15^[256]) 1748116320731 ≤ 176331093 :=
  add_move at255 (move_from_cap (steps := 2) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at257 : (backward15^[257]) 1748116320731 ≤ 176038835 :=
  add_move at256 (move_from_cap (steps := 2) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at258 : (backward15^[258]) 1748116320731 ≤ 175892706 :=
  add_move at257 (move_from_cap (steps := 2) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at259 : (backward15^[259]) 1748116320731 ≤ 174727976 :=
  add_move at258 (move_from_cap (steps := 2) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at260 : (backward15^[260]) 1748116320731 ≤ 174145611 :=
  add_move at259 (move_from_cap (steps := 2) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at261 : (backward15^[261]) 1748116320731 ≤ 173854428 :=
  add_move at260 (move_from_cap (steps := 2) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at262 : (backward15^[262]) 1748116320731 ≤ 173708837 :=
  add_move at261 (move_from_cap (steps := 2) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at263 : (backward15^[263]) 1748116320731 ≤ 172543909 :=
  add_move at262 (move_from_cap (steps := 2) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at264 : (backward15^[264]) 1748116320731 ≤ 171961445 :=
  add_move at263 (move_from_cap (steps := 2) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at265 : (backward15^[265]) 1748116320731 ≤ 171670213 :=
  add_move at264 (move_from_cap (steps := 2) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at266 : (backward15^[266]) 1748116320731 ≤ 171524597 :=
  add_move at265 (move_from_cap (steps := 2) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at267 : (backward15^[267]) 1748116320731 ≤ 171451789 :=
  add_move at266 (move_from_cap (steps := 2) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at268 : (backward15^[268]) 1748116320731 ≤ 170323278 :=
  add_move at267 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at269 : (backward15^[269]) 1748116320731 ≤ 169759023 :=
  add_move at268 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at270 : (backward15^[270]) 1748116320731 ≤ 169476895 :=
  add_move at269 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at271 : (backward15^[271]) 1748116320731 ≤ 169335831 :=
  add_move at270 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at272 : (backward15^[272]) 1748116320731 ≤ 169265299 :=
  add_move at271 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at273 : (backward15^[273]) 1748116320731 ≤ 169230033 :=
  add_move at272 (move_from_cap (steps := 2) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at274 : (backward15^[274]) 1748116320731 ≤ 168120249 :=
  add_move at273 (move_from_cap (steps := 2) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at275 : (backward15^[275]) 1748116320731 ≤ 167565357 :=
  add_move at274 (move_from_cap (steps := 2) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at276 : (backward15^[276]) 1748116320731 ≤ 167287911 :=
  add_move at275 (move_from_cap (steps := 2) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at277 : (backward15^[277]) 1748116320731 ≤ 167149188 :=
  add_move at276 (move_from_cap (steps := 2) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at278 : (backward15^[278]) 1748116320731 ≤ 166123975 :=
  add_move at277 (move_from_cap (steps := 2) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at279 : (backward15^[279]) 1748116320731 ≤ 165611368 :=
  add_move at278 (move_from_cap (steps := 2) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at280 : (backward15^[280]) 1748116320731 ≤ 165355065 :=
  add_move at279 (move_from_cap (steps := 2) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at281 : (backward15^[281]) 1748116320731 ≤ 165226913 :=
  add_move at280 (move_from_cap (steps := 2) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at282 : (backward15^[282]) 1748116320731 ≤ 164206971 :=
  add_move at281 (move_from_cap (steps := 2) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at283 : (backward15^[283]) 1748116320731 ≤ 163697000 :=
  add_move at282 (move_from_cap (steps := 2) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at284 : (backward15^[284]) 1748116320731 ≤ 163442015 :=
  add_move at283 (move_from_cap (steps := 2) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at285 : (backward15^[285]) 1748116320731 ≤ 163314522 :=
  add_move at284 (move_from_cap (steps := 2) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at286 : (backward15^[286]) 1748116320731 ≤ 162294373 :=
  add_move at285 (move_from_cap (steps := 2) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at287 : (backward15^[287]) 1748116320731 ≤ 161784298 :=
  add_move at286 (move_from_cap (steps := 2) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at288 : (backward15^[288]) 1748116320731 ≤ 161529261 :=
  add_move at287 (move_from_cap (steps := 2) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at289 : (backward15^[289]) 1748116320731 ≤ 161401742 :=
  add_move at288 (move_from_cap (steps := 2) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at290 : (backward15^[290]) 1748116320731 ≤ 160381751 :=
  add_move at289 (move_from_cap (steps := 2) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at291 : (backward15^[291]) 1748116320731 ≤ 159871755 :=
  add_move at290 (move_from_cap (steps := 2) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at292 : (backward15^[292]) 1748116320731 ≤ 159616757 :=
  add_move at291 (move_from_cap (steps := 2) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at293 : (backward15^[293]) 1748116320731 ≤ 159489258 :=
  add_move at292 (move_from_cap (steps := 2) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at294 : (backward15^[294]) 1748116320731 ≤ 159425509 :=
  add_move at293 (move_from_cap (steps := 2) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at295 : (backward15^[295]) 1748116320731 ≤ 158437160 :=
  add_move at294 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at296 : (backward15^[296]) 1748116320731 ≤ 157942986 :=
  add_move at295 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at297 : (backward15^[297]) 1748116320731 ≤ 157695899 :=
  add_move at296 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at298 : (backward15^[298]) 1748116320731 ≤ 157572355 :=
  add_move at297 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at299 : (backward15^[299]) 1748116320731 ≤ 157510583 :=
  add_move at298 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at300 : (backward15^[300]) 1748116320731 ≤ 157479697 :=
  add_move at299 (move_from_cap (steps := 2) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at301 : (backward15^[301]) 1748116320731 ≤ 150265793 :=
  add_move at300 (move_from_cap (steps := 1) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at302 : (backward15^[302]) 1748116320731 ≤ 146658841 :=
  add_move at301 (move_from_cap (steps := 1) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at303 : (backward15^[303]) 1748116320731 ≤ 141001844 :=
  add_move at302 (move_from_cap (steps := 1) rank_late610 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at304 : (backward15^[304]) 1748116320731 ≤ 135684718 :=
  add_move at303 (move_from_cap (steps := 1) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at305 : (backward15^[305]) 1748116320731 ≤ 133026155 :=
  add_move at304 (move_from_cap (steps := 1) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at306 : (backward15^[306]) 1748116320731 ≤ 131306834 :=
  add_move at305 (move_from_cap (steps := 1) rank_late507 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at307 : (backward15^[307]) 1748116320731 ≤ 129336090 :=
  add_move at306 (move_from_cap (steps := 1) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at308 : (backward15^[308]) 1748116320731 ≤ 127298485 :=
  add_move at307 (move_from_cap (steps := 1) rank_late474 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at309 : (backward15^[309]) 1748116320731 ≤ 125225670 :=
  add_move at308 (move_from_cap (steps := 1) rank_late458 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at310 : (backward15^[310]) 1748116320731 ≤ 123198183 :=
  add_move at309 (move_from_cap (steps := 1) rank_late443 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at311 : (backward15^[311]) 1748116320731 ≤ 121193498 :=
  add_move at310 (move_from_cap (steps := 1) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at312 : (backward15^[312]) 1748116320731 ≤ 119264313 :=
  add_move at311 (move_from_cap (steps := 1) rank_late414 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at313 : (backward15^[313]) 1748116320731 ≤ 117373996 :=
  add_move at312 (move_from_cap (steps := 1) rank_late400 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at314 : (backward15^[314]) 1748116320731 ≤ 115502989 :=
  add_move at313 (move_from_cap (steps := 1) rank_late386 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at315 : (backward15^[315]) 1748116320731 ≤ 113705756 :=
  add_move at314 (move_from_cap (steps := 1) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at316 : (backward15^[316]) 1748116320731 ≤ 111946839 :=
  add_move at315 (move_from_cap (steps := 1) rank_late360 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at317 : (backward15^[317]) 1748116320731 ≤ 110206836 :=
  add_move at316 (move_from_cap (steps := 1) rank_late347 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at318 : (backward15^[318]) 1748116320731 ≤ 108540596 :=
  add_move at317 (move_from_cap (steps := 1) rank_late335 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at319 : (backward15^[319]) 1748116320731 ≤ 106912274 :=
  add_move at318 (move_from_cap (steps := 1) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at320 : (backward15^[320]) 1748116320731 ≤ 105303070 :=
  add_move at319 (move_from_cap (steps := 1) rank_late311 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at321 : (backward15^[321]) 1748116320731 ≤ 103767761 :=
  add_move at320 (move_from_cap (steps := 1) rank_late300 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at322 : (backward15^[322]) 1748116320731 ≤ 102270275 :=
  add_move at321 (move_from_cap (steps := 1) rank_late289 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at323 : (backward15^[323]) 1748116320731 ≤ 100792234 :=
  add_move at322 (move_from_cap (steps := 1) rank_late278 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at324 : (backward15^[324]) 1748116320731 ≤ 99323632 :=
  add_move at323 (move_from_cap (steps := 1) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at325 : (backward15^[325]) 1748116320731 ≤ 97923393 :=
  add_move at324 (move_from_cap (steps := 1) rank_late257 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at326 : (backward15^[326]) 1748116320731 ≤ 96559283 :=
  add_move at325 (move_from_cap (steps := 1) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at327 : (backward15^[327]) 1748116320731 ≤ 95213115 :=
  add_move at326 (move_from_cap (steps := 1) rank_late237 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at328 : (backward15^[328]) 1748116320731 ≤ 93876385 :=
  add_move at327 (move_from_cap (steps := 1) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at329 : (backward15^[329]) 1748116320731 ≤ 92608157 :=
  add_move at328 (move_from_cap (steps := 1) rank_late218 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at330 : (backward15^[330]) 1748116320731 ≤ 91375410 :=
  add_move at329 (move_from_cap (steps := 1) rank_late209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at331 : (backward15^[331]) 1748116320731 ≤ 90160680 :=
  add_move at330 (move_from_cap (steps := 1) rank_late200 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at332 : (backward15^[332]) 1748116320731 ≤ 88955029 :=
  add_move at331 (move_from_cap (steps := 1) rank_late191 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at333 : (backward15^[333]) 1748116320731 ≤ 87818292 :=
  add_move at332 (move_from_cap (steps := 1) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at334 : (backward15^[334]) 1748116320731 ≤ 86717183 :=
  add_move at333 (move_from_cap (steps := 1) rank_late175 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at335 : (backward15^[335]) 1748116320731 ≤ 85634036 :=
  add_move at334 (move_from_cap (steps := 1) rank_late167 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at336 : (backward15^[336]) 1748116320731 ≤ 84560206 :=
  add_move at335 (move_from_cap (steps := 1) rank_late159 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at337 : (backward15^[337]) 1748116320731 ≤ 83491151 :=
  add_move at336 (move_from_cap (steps := 1) rank_late151 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at338 : (backward15^[338]) 1748116320731 ≤ 82488548 :=
  add_move at337 (move_from_cap (steps := 1) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at339 : (backward15^[339]) 1748116320731 ≤ 81520303 :=
  add_move at338 (move_from_cap (steps := 1) rank_late137 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at340 : (backward15^[340]) 1748116320731 ≤ 80569293 :=
  add_move at339 (move_from_cap (steps := 1) rank_late130 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at341 : (backward15^[341]) 1748116320731 ≤ 79627368 :=
  add_move at340 (move_from_cap (steps := 1) rank_late123 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at342 : (backward15^[342]) 1748116320731 ≤ 78689901 :=
  add_move at341 (move_from_cap (steps := 1) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at343 : (backward15^[343]) 1748116320731 ≤ 71512752 :=
  add_move at342 (move_from_cap (steps := 0) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at344 : (backward15^[344]) 1748116320731 ≤ 65146379 :=
  add_move at343 (move_from_cap (steps := 0) rank_late570 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at345 : (backward15^[345]) 1748116320731 ≤ 60965342 :=
  add_move at344 (move_from_cap (steps := 0) rank_late490 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at346 : (backward15^[346]) 1748116320731 ≤ 57098885 :=
  add_move at345 (move_from_cap (steps := 0) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at347 : (backward15^[347]) 1748116320731 ≤ 53579802 :=
  add_move at346 (move_from_cap (steps := 0) rank_late373 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at348 : (backward15^[348]) 1748116320731 ≤ 50374791 :=
  add_move at347 (move_from_cap (steps := 0) rank_late323 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at349 : (backward15^[349]) 1748116320731 ≤ 47174105 :=
  add_move at348 (move_from_cap (steps := 0) rank_late267 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at350 : (backward15^[350]) 1748116320731 ≤ 44395922 :=
  add_move at349 (move_from_cap (steps := 0) rank_late227 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at351 : (backward15^[351]) 1748116320731 ≤ 41734220 :=
  add_move at350 (move_from_cap (steps := 0) rank_late183 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at352 : (backward15^[352]) 1748116320731 ≤ 39265225 :=
  add_move at351 (move_from_cap (steps := 0) rank_late144 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at353 : (backward15^[353]) 1748116320731 ≤ 30846804 :=
  add_move at352 (move_from_cap (steps := 0) rank_late672 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at354 : (backward15^[354]) 1748116320731 ≤ 24475881 :=
  add_move at353 (move_from_cap (steps := 0) rank_late428 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at355 : (backward15^[355]) 1748116320731 ≤ 19693128 :=
  add_move at354 (move_from_cap (steps := 0) rank_late247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at356 : (backward15^[356]) 1748116320731 ≤ 16193045 :=
  add_move at355 (move_from_cap (steps := 0) rank_late116 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at357 : (backward15^[357]) 1748116320731 ≤ 15197457 :=
  add_move at356 (move_from_cap (steps := 0) rank_late79 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at358 : (backward15^[358]) 1748116320731 ≤ 12487631 :=
  add_move at357 (move_from_cap (steps := 0) rank_early433 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at359 : (backward15^[359]) 1748116320731 ≤ 10379489 :=
  add_move at358 (move_from_cap (steps := 0) rank_early356 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at360 : (backward15^[360]) 1748116320731 ≤ 8691858 :=
  add_move at359 (move_from_cap (steps := 0) rank_early295 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at361 : (backward15^[361]) 1748116320731 ≤ 7351476 :=
  add_move at360 (move_from_cap (steps := 0) rank_early247 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at362 : (backward15^[362]) 1748116320731 ≤ 6280393 :=
  add_move at361 (move_from_cap (steps := 0) rank_early209 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at363 : (backward15^[363]) 1748116320731 ≤ 5398244 :=
  add_move at362 (move_from_cap (steps := 0) rank_early178 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at364 : (backward15^[364]) 1748116320731 ≤ 4681194 :=
  add_move at363 (move_from_cap (steps := 0) rank_early153 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at365 : (backward15^[365]) 1748116320731 ≤ 4074043 :=
  add_move at364 (move_from_cap (steps := 0) rank_early132 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at366 : (backward15^[366]) 1748116320731 ≤ 3578436 :=
  add_move at365 (move_from_cap (steps := 0) rank_early115 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at367 : (backward15^[367]) 1748116320731 ≤ 3167411 :=
  add_move at366 (move_from_cap (steps := 0) rank_early101 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at368 : (backward15^[368]) 1748116320731 ≤ 2812509 :=
  add_move at367 (move_from_cap (steps := 0) rank_early89 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at369 : (backward15^[369]) 1748116320731 ≤ 2514594 :=
  add_move at368 (move_from_cap (steps := 0) rank_early79 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at370 : (backward15^[370]) 1748116320731 ≤ 2244481 :=
  add_move at369 (move_from_cap (steps := 0) rank_early70 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at371 : (backward15^[371]) 1748116320731 ≤ 2033399 :=
  add_move at370 (move_from_cap (steps := 0) rank_early63 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at372 : (backward15^[372]) 1748116320731 ≤ 1851080 :=
  add_move at371 (move_from_cap (steps := 0) rank_early57 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at373 : (backward15^[373]) 1748116320731 ≤ 1667776 :=
  add_move at372 (move_from_cap (steps := 0) rank_early51 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at374 : (backward15^[374]) 1748116320731 ≤ 1514022 :=
  add_move at373 (move_from_cap (steps := 0) rank_early46 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at375 : (backward15^[375]) 1748116320731 ≤ 1390439 :=
  add_move at374 (move_from_cap (steps := 0) rank_early42 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at376 : (backward15^[376]) 1748116320731 ≤ 1266011 :=
  add_move at375 (move_from_cap (steps := 0) rank_early38 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at377 : (backward15^[377]) 1748116320731 ≤ 1172267 :=
  add_move at376 (move_from_cap (steps := 0) rank_early35 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at378 : (backward15^[378]) 1748116320731 ≤ 1077871 :=
  add_move at377 (move_from_cap (steps := 0) rank_early32 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at379 : (backward15^[379]) 1748116320731 ≤ 983029 :=
  add_move at378 (move_from_cap (steps := 0) rank_early29 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at380 : (backward15^[380]) 1748116320731 ≤ 919552 :=
  add_move at379 (move_from_cap (steps := 0) rank_early27 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at381 : (backward15^[381]) 1748116320731 ≤ 855732 :=
  add_move at380 (move_from_cap (steps := 0) rank_early25 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at382 : (backward15^[382]) 1748116320731 ≤ 791652 :=
  add_move at381 (move_from_cap (steps := 0) rank_early23 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at383 : (backward15^[383]) 1748116320731 ≤ 727128 :=
  add_move at382 (move_from_cap (steps := 0) rank_early21 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at384 : (backward15^[384]) 1748116320731 ≤ 662226 :=
  add_move at383 (move_from_cap (steps := 0) rank_early19 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at385 : (backward15^[385]) 1748116320731 ≤ 597016 :=
  add_move at384 (move_from_cap (steps := 0) rank_early17 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at386 : (backward15^[386]) 1748116320731 ≤ 564163 :=
  add_move at385 (move_from_cap (steps := 0) rank_early16 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at387 : (backward15^[387]) 1748116320731 ≤ 531252 :=
  add_move at386 (move_from_cap (steps := 0) rank_early15 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at388 : (backward15^[388]) 1748116320731 ≤ 498177 :=
  add_move at387 (move_from_cap (steps := 0) rank_early14 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at389 : (backward15^[389]) 1748116320731 ≤ 464881 :=
  add_move at388 (move_from_cap (steps := 0) rank_early13 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at390 : (backward15^[390]) 1748116320731 ≤ 431502 :=
  add_move at389 (move_from_cap (steps := 0) rank_early12 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at391 : (backward15^[391]) 1748116320731 ≤ 397906 :=
  add_move at390 (move_from_cap (steps := 0) rank_early11 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at392 : (backward15^[392]) 1748116320731 ≤ 364195 :=
  add_move at391 (move_from_cap (steps := 0) rank_early10 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at393 : (backward15^[393]) 1748116320731 ≤ 330177 :=
  add_move at392 (move_from_cap (steps := 0) rank_early9 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at394 : (backward15^[394]) 1748116320731 ≤ 295947 :=
  add_move at393 (move_from_cap (steps := 0) rank_early8 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at395 : (backward15^[395]) 1748116320731 ≤ 261378 :=
  add_move at394 (move_from_cap (steps := 0) rank_early7 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at396 : (backward15^[396]) 1748116320731 ≤ 226549 :=
  add_move at395 (move_from_cap (steps := 0) rank_early6 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at397 : (backward15^[397]) 1748116320731 ≤ 191308 :=
  add_move at396 (move_from_cap (steps := 0) rank_early5 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at398 : (backward15^[398]) 1748116320731 ≤ 155611 :=
  add_move at397 (move_from_cap (steps := 0) rank_early4 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at399 : (backward15^[399]) 1748116320731 ≤ 119268 :=
  add_move at398 (move_from_cap (steps := 0) rank_early3 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at400 : (backward15^[400]) 1748116320731 ≤ 83021 :=
  add_move at399 (move_from_cap (steps := 0) rank_early1 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at401 : (backward15^[401]) 1748116320731 ≤ 43390 :=
  add_move at400 (move_from_cap (steps := 0) rank_early1 (by decide) (by decide +kernel) (by decide +kernel))

private theorem at402 : (backward15^[402]) 1748116320731 ≤ 0 :=
  add_move at401 (by change min 43390 (Nat.primeCounting 0) ≤ 0; decide +kernel)

theorem backward_fifteen_at_850 :
    ((fun b : ℕ => min b (Nat.primeCounting (15*(b+1322164)-20868473)))^[850]) 1748116320731 ≤ 0 :=
  pad_zero at402 (by decide)

end W854.OriginalCover



#print axioms W854.OriginalCover.backward_fifteen_at_850
