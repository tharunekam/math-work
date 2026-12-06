import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Forward rank interval 3

The interval proof computes its boundary and every prime rank used by the
registered forward trajectories. The counterexample is due to Khai-Hoan
Nguyen-Dang, with the forward reduction by @Wrosoly and the segmented sieve
and modular bit count by @tushargupta-hy. Each successive interval uses the
physical boundary rank certified by its predecessor.
-/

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
open Finset
open H2Pop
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
open H2Pop
namespace H2Query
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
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
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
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
namespace H2Rank
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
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
open H2Blocks H2P2 H2Glue H2Pop H2Demo
open H2Primes H2Enum H2Masks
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
open H2WheelF H2Masks H2TargetOrd
namespace H2FL
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 31110 := by decide +kernel
theorem FLok : PrimeList 31110 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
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

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF


abbrev F := Fc 24301
abbrev Good (A : ℕ) (rows : List (ℕ × ℕ)) := ∀ p ∈ rows, F (A+p.1) = p.2
set_option maxRecDepth 250000 in
theorem seal (A S k c : ℕ) (rows : List (ℕ × ℕ))
    (bounds : 3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S (filt k H2FL.FL)) S 0 c rows = true) : Good A rows :=
  verify_correct (H2FL.okF (by omega) bounds.2.1) bounds.1 bounds.2.2.2
    bounds.2.2.1 rows start ok

set_option maxRecDepth 250000 in
theorem primeCut : Nat.primeCounting 24300 = 2700 :=
  (H2TargetRank.primeCount_list (H2FL.okF (k := 24301) (by decide) (by decide))).trans (by decide +kernel)
set_option maxRecDepth 250000 in
theorem read {n i c : ℕ} (h : F i = c) (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = i) :
    Nat.primeCounting' n = c+2700-1 :=
  prime_equation (by omega) (by decide) bounds.2.1 bounds.1 (bounds.2.2.symm ▸ h) primeCut

set_option maxRecDepth 250000 in
theorem initial : F 0 = 0 := by simp [F, Fc]

def r339 : List (ℕ × ℕ) := [(524286,19131748)]
set_option maxRecDepth 250000 in
theorem b339 (seed : F 177732954 = 19078511) : Good 177732954 r339 := seal 177732954 524286 20480 19078511 r339 (by decide) seed (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e339 (seed : F 177732954 = 19078511) : F 178257240 = 19131748 := b339 seed (524286,19131748) (by decide)

def r340 : List (ℕ × ℕ) := [(524286,19184945)]
set_option maxRecDepth 250000 in
theorem b340 (seed : F 177732954 = 19078511) : Good 178257240 r340 := seal 178257240 524286 20480 19131748 r340 (by decide) (e339 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e340 (seed : F 177732954 = 19078511) : F 178781526 = 19184945 := b340 seed (524286,19184945) (by decide)

def r341 : List (ℕ × ℕ) := [(524286,19238118)]
set_option maxRecDepth 250000 in
theorem b341 (seed : F 177732954 = 19078511) : Good 178781526 r341 := seal 178781526 524286 20480 19184945 r341 (by decide) (e340 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e341 (seed : F 177732954 = 19078511) : F 179305812 = 19238118 := b341 seed (524286,19238118) (by decide)

def r342 : List (ℕ × ℕ) := [(524286,19291357)]
set_option maxRecDepth 250000 in
theorem b342 (seed : F 177732954 = 19078511) : Good 179305812 r342 := seal 179305812 524286 20480 19238118 r342 (by decide) (e341 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e342 (seed : F 177732954 = 19078511) : F 179830098 = 19291357 := b342 seed (524286,19291357) (by decide)

def r343 : List (ℕ × ℕ) := [(524286,19344307)]
set_option maxRecDepth 250000 in
theorem b343 (seed : F 177732954 = 19078511) : Good 179830098 r343 := seal 179830098 524286 20480 19291357 r343 (by decide) (e342 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e343 (seed : F 177732954 = 19078511) : F 180354384 = 19344307 := b343 seed (524286,19344307) (by decide)

def r344 : List (ℕ × ℕ) := [(524286,19397667)]
set_option maxRecDepth 250000 in
theorem b344 (seed : F 177732954 = 19078511) : Good 180354384 r344 := seal 180354384 524286 20480 19344307 r344 (by decide) (e343 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e344 (seed : F 177732954 = 19078511) : F 180878670 = 19397667 := b344 seed (524286,19397667) (by decide)

def r345 : List (ℕ × ℕ) := [(524286,19450771)]
set_option maxRecDepth 250000 in
theorem b345 (seed : F 177732954 = 19078511) : Good 180878670 r345 := seal 180878670 524286 20480 19397667 r345 (by decide) (e344 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e345 (seed : F 177732954 = 19078511) : F 181402956 = 19450771 := b345 seed (524286,19450771) (by decide)

def r346 : List (ℕ × ℕ) := [(524286,19504113)]
set_option maxRecDepth 250000 in
theorem b346 (seed : F 177732954 = 19078511) : Good 181402956 r346 := seal 181402956 524286 20480 19450771 r346 (by decide) (e345 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e346 (seed : F 177732954 = 19078511) : F 181927242 = 19504113 := b346 seed (524286,19504113) (by decide)

def r347 : List (ℕ × ℕ) := [(524286,19557151)]
set_option maxRecDepth 250000 in
theorem b347 (seed : F 177732954 = 19078511) : Good 181927242 r347 := seal 181927242 524286 20480 19504113 r347 (by decide) (e346 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e347 (seed : F 177732954 = 19078511) : F 182451528 = 19557151 := b347 seed (524286,19557151) (by decide)

def r348 : List (ℕ × ℕ) := [(372612,19595149),(524286,19610435)]
set_option maxRecDepth 250000 in
theorem b348 (seed : F 177732954 = 19078511) : Good 182451528 r348 := seal 182451528 524286 20480 19557151 r348 (by decide) (e347 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e348 (seed : F 177732954 = 19078511) : F 182975814 = 19610435 := b348 seed (524286,19610435) (by decide)

def r349 : List (ℕ × ℕ) := [(524286,19663748)]
set_option maxRecDepth 250000 in
theorem b349 (seed : F 177732954 = 19078511) : Good 182975814 r349 := seal 182975814 524286 20480 19610435 r349 (by decide) (e348 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e349 (seed : F 177732954 = 19078511) : F 183500100 = 19663748 := b349 seed (524286,19663748) (by decide)

def r350 : List (ℕ × ℕ) := [(524286,19716957)]
set_option maxRecDepth 250000 in
theorem b350 (seed : F 177732954 = 19078511) : Good 183500100 r350 := seal 183500100 524286 20480 19663748 r350 (by decide) (e349 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e350 (seed : F 177732954 = 19078511) : F 184024386 = 19716957 := b350 seed (524286,19716957) (by decide)

def r351 : List (ℕ × ℕ) := [(524286,19769981)]
set_option maxRecDepth 250000 in
theorem b351 (seed : F 177732954 = 19078511) : Good 184024386 r351 := seal 184024386 524286 20480 19716957 r351 (by decide) (e350 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e351 (seed : F 177732954 = 19078511) : F 184548672 = 19769981 := b351 seed (524286,19769981) (by decide)

def r352 : List (ℕ × ℕ) := [(524286,19823045)]
set_option maxRecDepth 250000 in
theorem b352 (seed : F 177732954 = 19078511) : Good 184548672 r352 := seal 184548672 524286 20480 19769981 r352 (by decide) (e351 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e352 (seed : F 177732954 = 19078511) : F 185072958 = 19823045 := b352 seed (524286,19823045) (by decide)

def r353 : List (ℕ × ℕ) := [(524286,19876071)]
set_option maxRecDepth 250000 in
theorem b353 (seed : F 177732954 = 19078511) : Good 185072958 r353 := seal 185072958 524286 20480 19823045 r353 (by decide) (e352 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e353 (seed : F 177732954 = 19078511) : F 185597244 = 19876071 := b353 seed (524286,19876071) (by decide)

def r354 : List (ℕ × ℕ) := [(524286,19929245)]
set_option maxRecDepth 250000 in
theorem b354 (seed : F 177732954 = 19078511) : Good 185597244 r354 := seal 185597244 524286 20480 19876071 r354 (by decide) (e353 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e354 (seed : F 177732954 = 19078511) : F 186121530 = 19929245 := b354 seed (524286,19929245) (by decide)

def r355 : List (ℕ × ℕ) := [(524286,19982234)]
set_option maxRecDepth 250000 in
theorem b355 (seed : F 177732954 = 19078511) : Good 186121530 r355 := seal 186121530 524286 20480 19929245 r355 (by decide) (e354 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e355 (seed : F 177732954 = 19078511) : F 186645816 = 19982234 := b355 seed (524286,19982234) (by decide)

def r356 : List (ℕ × ℕ) := [(524286,20035415)]
set_option maxRecDepth 250000 in
theorem b356 (seed : F 177732954 = 19078511) : Good 186645816 r356 := seal 186645816 524286 20480 19982234 r356 (by decide) (e355 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e356 (seed : F 177732954 = 19078511) : F 187170102 = 20035415 := b356 seed (524286,20035415) (by decide)

def r357 : List (ℕ × ℕ) := [(524286,20088795)]
set_option maxRecDepth 250000 in
theorem b357 (seed : F 177732954 = 19078511) : Good 187170102 r357 := seal 187170102 524286 20480 20035415 r357 (by decide) (e356 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e357 (seed : F 177732954 = 19078511) : F 187694388 = 20088795 := b357 seed (524286,20088795) (by decide)

def r358 : List (ℕ × ℕ) := [(524286,20141932)]
set_option maxRecDepth 250000 in
theorem b358 (seed : F 177732954 = 19078511) : Good 187694388 r358 := seal 187694388 524286 20480 20088795 r358 (by decide) (e357 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e358 (seed : F 177732954 = 19078511) : F 188218674 = 20141932 := b358 seed (524286,20141932) (by decide)

def r359 : List (ℕ × ℕ) := [(87213,20150826),(524286,20195128)]
set_option maxRecDepth 250000 in
theorem b359 (seed : F 177732954 = 19078511) : Good 188218674 r359 := seal 188218674 524286 20480 20141932 r359 (by decide) (e358 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e359 (seed : F 177732954 = 19078511) : F 188742960 = 20195128 := b359 seed (524286,20195128) (by decide)

def r360 : List (ℕ × ℕ) := [(524286,20248518)]
set_option maxRecDepth 250000 in
theorem b360 (seed : F 177732954 = 19078511) : Good 188742960 r360 := seal 188742960 524286 20480 20195128 r360 (by decide) (e359 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e360 (seed : F 177732954 = 19078511) : F 189267246 = 20248518 := b360 seed (524286,20248518) (by decide)

def r361 : List (ℕ × ℕ) := [(524286,20301538)]
set_option maxRecDepth 250000 in
theorem b361 (seed : F 177732954 = 19078511) : Good 189267246 r361 := seal 189267246 524286 20480 20248518 r361 (by decide) (e360 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e361 (seed : F 177732954 = 19078511) : F 189791532 = 20301538 := b361 seed (524286,20301538) (by decide)

def r362 : List (ℕ × ℕ) := [(524286,20354787)]
set_option maxRecDepth 250000 in
theorem b362 (seed : F 177732954 = 19078511) : Good 189791532 r362 := seal 189791532 524286 20480 20301538 r362 (by decide) (e361 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e362 (seed : F 177732954 = 19078511) : F 190315818 = 20354787 := b362 seed (524286,20354787) (by decide)

def r363 : List (ℕ × ℕ) := [(524286,20407915)]
set_option maxRecDepth 250000 in
theorem b363 (seed : F 177732954 = 19078511) : Good 190315818 r363 := seal 190315818 524286 20480 20354787 r363 (by decide) (e362 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e363 (seed : F 177732954 = 19078511) : F 190840104 = 20407915 := b363 seed (524286,20407915) (by decide)

def r364 : List (ℕ × ℕ) := [(524286,20460961)]
set_option maxRecDepth 250000 in
theorem b364 (seed : F 177732954 = 19078511) : Good 190840104 r364 := seal 190840104 524286 20480 20407915 r364 (by decide) (e363 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e364 (seed : F 177732954 = 19078511) : F 191364390 = 20460961 := b364 seed (524286,20460961) (by decide)

def r365 : List (ℕ × ℕ) := [(524286,20514005)]
set_option maxRecDepth 250000 in
theorem b365 (seed : F 177732954 = 19078511) : Good 191364390 r365 := seal 191364390 524286 20480 20460961 r365 (by decide) (e364 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e365 (seed : F 177732954 = 19078511) : F 191888676 = 20514005 := b365 seed (524286,20514005) (by decide)

def r366 : List (ℕ × ℕ) := [(524286,20566952)]
set_option maxRecDepth 250000 in
theorem b366 (seed : F 177732954 = 19078511) : Good 191888676 r366 := seal 191888676 524286 20480 20514005 r366 (by decide) (e365 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e366 (seed : F 177732954 = 19078511) : F 192412962 = 20566952 := b366 seed (524286,20566952) (by decide)

def r367 : List (ℕ × ℕ) := [(524286,20619912)]
set_option maxRecDepth 250000 in
theorem b367 (seed : F 177732954 = 19078511) : Good 192412962 r367 := seal 192412962 524286 20480 20566952 r367 (by decide) (e366 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e367 (seed : F 177732954 = 19078511) : F 192937248 = 20619912 := b367 seed (524286,20619912) (by decide)

def r368 : List (ℕ × ℕ) := [(524286,20672881)]
set_option maxRecDepth 250000 in
theorem b368 (seed : F 177732954 = 19078511) : Good 192937248 r368 := seal 192937248 524286 20480 20619912 r368 (by decide) (e367 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e368 (seed : F 177732954 = 19078511) : F 193461534 = 20672881 := b368 seed (524286,20672881) (by decide)

def r369 : List (ℕ × ℕ) := [(123284,20685390),(524286,20726041)]
set_option maxRecDepth 250000 in
theorem b369 (seed : F 177732954 = 19078511) : Good 193461534 r369 := seal 193461534 524286 20480 20672881 r369 (by decide) (e368 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e369 (seed : F 177732954 = 19078511) : F 193985820 = 20726041 := b369 seed (524286,20726041) (by decide)

def r370 : List (ℕ × ℕ) := [(524286,20778973)]
set_option maxRecDepth 250000 in
theorem b370 (seed : F 177732954 = 19078511) : Good 193985820 r370 := seal 193985820 524286 20480 20726041 r370 (by decide) (e369 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e370 (seed : F 177732954 = 19078511) : F 194510106 = 20778973 := b370 seed (524286,20778973) (by decide)

def r371 : List (ℕ × ℕ) := [(524286,20831931)]
set_option maxRecDepth 250000 in
theorem b371 (seed : F 177732954 = 19078511) : Good 194510106 r371 := seal 194510106 524286 20480 20778973 r371 (by decide) (e370 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e371 (seed : F 177732954 = 19078511) : F 195034392 = 20831931 := b371 seed (524286,20831931) (by decide)

def r372 : List (ℕ × ℕ) := [(524286,20884819)]
set_option maxRecDepth 250000 in
theorem b372 (seed : F 177732954 = 19078511) : Good 195034392 r372 := seal 195034392 524286 20480 20831931 r372 (by decide) (e371 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e372 (seed : F 177732954 = 19078511) : F 195558678 = 20884819 := b372 seed (524286,20884819) (by decide)

def r373 : List (ℕ × ℕ) := [(524286,20937952)]
set_option maxRecDepth 250000 in
theorem b373 (seed : F 177732954 = 19078511) : Good 195558678 r373 := seal 195558678 524286 20480 20884819 r373 (by decide) (e372 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e373 (seed : F 177732954 = 19078511) : F 196082964 = 20937952 := b373 seed (524286,20937952) (by decide)

def r374 : List (ℕ × ℕ) := [(524286,20990849)]
set_option maxRecDepth 250000 in
theorem b374 (seed : F 177732954 = 19078511) : Good 196082964 r374 := seal 196082964 524286 20480 20937952 r374 (by decide) (e373 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e374 (seed : F 177732954 = 19078511) : F 196607250 = 20990849 := b374 seed (524286,20990849) (by decide)

def r375 : List (ℕ × ℕ) := [(524286,21043890)]
set_option maxRecDepth 250000 in
theorem b375 (seed : F 177732954 = 19078511) : Good 196607250 r375 := seal 196607250 524286 20480 20990849 r375 (by decide) (e374 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e375 (seed : F 177732954 = 19078511) : F 197131536 = 21043890 := b375 seed (524286,21043890) (by decide)

def r376 : List (ℕ × ℕ) := [(524286,21096945)]
set_option maxRecDepth 250000 in
theorem b376 (seed : F 177732954 = 19078511) : Good 197131536 r376 := seal 197131536 524286 20480 21043890 r376 (by decide) (e375 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e376 (seed : F 177732954 = 19078511) : F 197655822 = 21096945 := b376 seed (524286,21096945) (by decide)

def r377 : List (ℕ × ℕ) := [(524286,21149623)]
set_option maxRecDepth 250000 in
theorem b377 (seed : F 177732954 = 19078511) : Good 197655822 r377 := seal 197655822 524286 20480 21096945 r377 (by decide) (e376 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e377 (seed : F 177732954 = 19078511) : F 198180108 = 21149623 := b377 seed (524286,21149623) (by decide)

def r378 : List (ℕ × ℕ) := [(483068,21198448),(524286,21202608)]
set_option maxRecDepth 250000 in
theorem b378 (seed : F 177732954 = 19078511) : Good 198180108 r378 := seal 198180108 524286 20480 21149623 r378 (by decide) (e377 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e378 (seed : F 177732954 = 19078511) : F 198704394 = 21202608 := b378 seed (524286,21202608) (by decide)

def r379 : List (ℕ × ℕ) := [(524286,21255697)]
set_option maxRecDepth 250000 in
theorem b379 (seed : F 177732954 = 19078511) : Good 198704394 r379 := seal 198704394 524286 20480 21202608 r379 (by decide) (e378 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e379 (seed : F 177732954 = 19078511) : F 199228680 = 21255697 := b379 seed (524286,21255697) (by decide)

def r380 : List (ℕ × ℕ) := [(524286,21308476)]
set_option maxRecDepth 250000 in
theorem b380 (seed : F 177732954 = 19078511) : Good 199228680 r380 := seal 199228680 524286 20480 21255697 r380 (by decide) (e379 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e380 (seed : F 177732954 = 19078511) : F 199752966 = 21308476 := b380 seed (524286,21308476) (by decide)

def r381 : List (ℕ × ℕ) := [(524286,21361528)]
set_option maxRecDepth 250000 in
theorem b381 (seed : F 177732954 = 19078511) : Good 199752966 r381 := seal 199752966 524286 20480 21308476 r381 (by decide) (e380 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e381 (seed : F 177732954 = 19078511) : F 200277252 = 21361528 := b381 seed (524286,21361528) (by decide)

def r382 : List (ℕ × ℕ) := [(524286,21414389)]
set_option maxRecDepth 250000 in
theorem b382 (seed : F 177732954 = 19078511) : Good 200277252 r382 := seal 200277252 524286 20480 21361528 r382 (by decide) (e381 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e382 (seed : F 177732954 = 19078511) : F 200801538 = 21414389 := b382 seed (524286,21414389) (by decide)

def r383 : List (ℕ × ℕ) := [(524286,21467360)]
set_option maxRecDepth 250000 in
theorem b383 (seed : F 177732954 = 19078511) : Good 200801538 r383 := seal 200801538 524286 20480 21414389 r383 (by decide) (e382 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e383 (seed : F 177732954 = 19078511) : F 201325824 = 21467360 := b383 seed (524286,21467360) (by decide)

def r384 : List (ℕ × ℕ) := [(524286,21520354)]
set_option maxRecDepth 250000 in
theorem b384 (seed : F 177732954 = 19078511) : Good 201325824 r384 := seal 201325824 524286 20480 21467360 r384 (by decide) (e383 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e384 (seed : F 177732954 = 19078511) : F 201850110 = 21520354 := b384 seed (524286,21520354) (by decide)

def r385 : List (ℕ × ℕ) := [(524286,21573198)]
set_option maxRecDepth 250000 in
theorem b385 (seed : F 177732954 = 19078511) : Good 201850110 r385 := seal 201850110 524286 20480 21520354 r385 (by decide) (e384 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e385 (seed : F 177732954 = 19078511) : F 202374396 = 21573198 := b385 seed (524286,21573198) (by decide)

def r386 : List (ℕ × ℕ) := [(524286,21626140)]
set_option maxRecDepth 250000 in
theorem b386 (seed : F 177732954 = 19078511) : Good 202374396 r386 := seal 202374396 524286 20480 21573198 r386 (by decide) (e385 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e386 (seed : F 177732954 = 19078511) : F 202898682 = 21626140 := b386 seed (524286,21626140) (by decide)

def r387 : List (ℕ × ℕ) := [(524286,21679019)]
set_option maxRecDepth 250000 in
theorem b387 (seed : F 177732954 = 19078511) : Good 202898682 r387 := seal 202898682 524286 20480 21626140 r387 (by decide) (e386 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e387 (seed : F 177732954 = 19078511) : F 203422968 = 21679019 := b387 seed (524286,21679019) (by decide)

def r388 : List (ℕ × ℕ) := [(114259,21690651),(524286,21731937)]
set_option maxRecDepth 250000 in
theorem b388 (seed : F 177732954 = 19078511) : Good 203422968 r388 := seal 203422968 524286 20480 21679019 r388 (by decide) (e387 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e388 (seed : F 177732954 = 19078511) : F 203947254 = 21731937 := b388 seed (524286,21731937) (by decide)

def r389 : List (ℕ × ℕ) := [(524286,21784787)]
set_option maxRecDepth 250000 in
theorem b389 (seed : F 177732954 = 19078511) : Good 203947254 r389 := seal 203947254 524286 20480 21731937 r389 (by decide) (e388 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e389 (seed : F 177732954 = 19078511) : F 204471540 = 21784787 := b389 seed (524286,21784787) (by decide)

def r390 : List (ℕ × ℕ) := [(524286,21837597)]
set_option maxRecDepth 250000 in
theorem b390 (seed : F 177732954 = 19078511) : Good 204471540 r390 := seal 204471540 524286 20480 21784787 r390 (by decide) (e389 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e390 (seed : F 177732954 = 19078511) : F 204995826 = 21837597 := b390 seed (524286,21837597) (by decide)

def r391 : List (ℕ × ℕ) := [(524286,21890517)]
set_option maxRecDepth 250000 in
theorem b391 (seed : F 177732954 = 19078511) : Good 204995826 r391 := seal 204995826 524286 20480 21837597 r391 (by decide) (e390 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e391 (seed : F 177732954 = 19078511) : F 205520112 = 21890517 := b391 seed (524286,21890517) (by decide)

def r392 : List (ℕ × ℕ) := [(524286,21943374)]
set_option maxRecDepth 250000 in
theorem b392 (seed : F 177732954 = 19078511) : Good 205520112 r392 := seal 205520112 524286 20480 21890517 r392 (by decide) (e391 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e392 (seed : F 177732954 = 19078511) : F 206044398 = 21943374 := b392 seed (524286,21943374) (by decide)

def r393 : List (ℕ × ℕ) := [(524286,21996241)]
set_option maxRecDepth 250000 in
theorem b393 (seed : F 177732954 = 19078511) : Good 206044398 r393 := seal 206044398 524286 20480 21943374 r393 (by decide) (e392 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e393 (seed : F 177732954 = 19078511) : F 206568684 = 21996241 := b393 seed (524286,21996241) (by decide)

def r394 : List (ℕ × ℕ) := [(524286,22049107)]
set_option maxRecDepth 250000 in
theorem b394 (seed : F 177732954 = 19078511) : Good 206568684 r394 := seal 206568684 524286 20480 21996241 r394 (by decide) (e393 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e394 (seed : F 177732954 = 19078511) : F 207092970 = 22049107 := b394 seed (524286,22049107) (by decide)

def r395 : List (ℕ × ℕ) := [(524286,22101998)]
set_option maxRecDepth 250000 in
theorem b395 (seed : F 177732954 = 19078511) : Good 207092970 r395 := seal 207092970 524286 20480 22049107 r395 (by decide) (e394 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e395 (seed : F 177732954 = 19078511) : F 207617256 = 22101998 := b395 seed (524286,22101998) (by decide)

def r396 : List (ℕ × ℕ) := [(524286,22154769)]
set_option maxRecDepth 250000 in
theorem b396 (seed : F 177732954 = 19078511) : Good 207617256 r396 := seal 207617256 524286 20480 22101998 r396 (by decide) (e395 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e396 (seed : F 177732954 = 19078511) : F 208141542 = 22154769 := b396 seed (524286,22154769) (by decide)

def r397 : List (ℕ × ℕ) := [(71614,22162010),(524286,22207720)]
set_option maxRecDepth 250000 in
theorem b397 (seed : F 177732954 = 19078511) : Good 208141542 r397 := seal 208141542 524286 20480 22154769 r397 (by decide) (e396 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e397 (seed : F 177732954 = 19078511) : F 208665828 = 22207720 := b397 seed (524286,22207720) (by decide)

def r398 : List (ℕ × ℕ) := [(524286,22260465)]
set_option maxRecDepth 250000 in
theorem b398 (seed : F 177732954 = 19078511) : Good 208665828 r398 := seal 208665828 524286 20480 22207720 r398 (by decide) (e397 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e398 (seed : F 177732954 = 19078511) : F 209190114 = 22260465 := b398 seed (524286,22260465) (by decide)

def r399 : List (ℕ × ℕ) := [(524286,22313139)]
set_option maxRecDepth 250000 in
theorem b399 (seed : F 177732954 = 19078511) : Good 209190114 r399 := seal 209190114 524286 20480 22260465 r399 (by decide) (e398 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e399 (seed : F 177732954 = 19078511) : F 209714400 = 22313139 := b399 seed (524286,22313139) (by decide)

def r400 : List (ℕ × ℕ) := [(524286,22365788)]
set_option maxRecDepth 250000 in
theorem b400 (seed : F 177732954 = 19078511) : Good 209714400 r400 := seal 209714400 524286 24301 22313139 r400 (by decide) (e399 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e400 (seed : F 177732954 = 19078511) : F 210238686 = 22365788 := b400 seed (524286,22365788) (by decide)

def r401 : List (ℕ × ℕ) := [(524286,22418676)]
set_option maxRecDepth 250000 in
theorem b401 (seed : F 177732954 = 19078511) : Good 210238686 r401 := seal 210238686 524286 24301 22365788 r401 (by decide) (e400 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e401 (seed : F 177732954 = 19078511) : F 210762972 = 22418676 := b401 seed (524286,22418676) (by decide)

def r402 : List (ℕ × ℕ) := [(524286,22471494)]
set_option maxRecDepth 250000 in
theorem b402 (seed : F 177732954 = 19078511) : Good 210762972 r402 := seal 210762972 524286 24301 22418676 r402 (by decide) (e401 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e402 (seed : F 177732954 = 19078511) : F 211287258 = 22471494 := b402 seed (524286,22471494) (by decide)

def r403 : List (ℕ × ℕ) := [(524286,22524384)]
set_option maxRecDepth 250000 in
theorem b403 (seed : F 177732954 = 19078511) : Good 211287258 r403 := seal 211287258 524286 24301 22471494 r403 (by decide) (e402 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e403 (seed : F 177732954 = 19078511) : F 211811544 = 22524384 := b403 seed (524286,22524384) (by decide)

def r404 : List (ℕ × ℕ) := [(524286,22577288)]
set_option maxRecDepth 250000 in
theorem b404 (seed : F 177732954 = 19078511) : Good 211811544 r404 := seal 211811544 524286 24301 22524384 r404 (by decide) (e403 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e404 (seed : F 177732954 = 19078511) : F 212335830 = 22577288 := b404 seed (524286,22577288) (by decide)

def r405 : List (ℕ × ℕ) := [(355236,22613050),(524286,22630175)]
set_option maxRecDepth 250000 in
theorem b405 (seed : F 177732954 = 19078511) : Good 212335830 r405 := seal 212335830 524286 24301 22577288 r405 (by decide) (e404 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e405 (seed : F 177732954 = 19078511) : F 212860116 = 22630175 := b405 seed (524286,22630175) (by decide)

def r406 : List (ℕ × ℕ) := [(524286,22682867)]
set_option maxRecDepth 250000 in
theorem b406 (seed : F 177732954 = 19078511) : Good 212860116 r406 := seal 212860116 524286 24301 22630175 r406 (by decide) (e405 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e406 (seed : F 177732954 = 19078511) : F 213384402 = 22682867 := b406 seed (524286,22682867) (by decide)

def r407 : List (ℕ × ℕ) := [(524286,22735544)]
set_option maxRecDepth 250000 in
theorem b407 (seed : F 177732954 = 19078511) : Good 213384402 r407 := seal 213384402 524286 24301 22682867 r407 (by decide) (e406 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e407 (seed : F 177732954 = 19078511) : F 213908688 = 22735544 := b407 seed (524286,22735544) (by decide)

def r408 : List (ℕ × ℕ) := [(524286,22788393)]
set_option maxRecDepth 250000 in
theorem b408 (seed : F 177732954 = 19078511) : Good 213908688 r408 := seal 213908688 524286 24301 22735544 r408 (by decide) (e407 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e408 (seed : F 177732954 = 19078511) : F 214432974 = 22788393 := b408 seed (524286,22788393) (by decide)

def r409 : List (ℕ × ℕ) := [(524286,22841022)]
set_option maxRecDepth 250000 in
theorem b409 (seed : F 177732954 = 19078511) : Good 214432974 r409 := seal 214432974 524286 24301 22788393 r409 (by decide) (e408 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e409 (seed : F 177732954 = 19078511) : F 214957260 = 22841022 := b409 seed (524286,22841022) (by decide)

def r410 : List (ℕ × ℕ) := [(524286,22893811)]
set_option maxRecDepth 250000 in
theorem b410 (seed : F 177732954 = 19078511) : Good 214957260 r410 := seal 214957260 524286 24301 22841022 r410 (by decide) (e409 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e410 (seed : F 177732954 = 19078511) : F 215481546 = 22893811 := b410 seed (524286,22893811) (by decide)

def r411 : List (ℕ × ℕ) := [(524286,22946474)]
set_option maxRecDepth 250000 in
theorem b411 (seed : F 177732954 = 19078511) : Good 215481546 r411 := seal 215481546 524286 24301 22893811 r411 (by decide) (e410 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e411 (seed : F 177732954 = 19078511) : F 216005832 = 22946474 := b411 seed (524286,22946474) (by decide)

def r412 : List (ℕ × ℕ) := [(524286,22999118)]
set_option maxRecDepth 250000 in
theorem b412 (seed : F 177732954 = 19078511) : Good 216005832 r412 := seal 216005832 524286 24301 22946474 r412 (by decide) (e411 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e412 (seed : F 177732954 = 19078511) : F 216530118 = 22999118 := b412 seed (524286,22999118) (by decide)

def r413 : List (ℕ × ℕ) := [(445828,23043839),(524286,23051757)]
set_option maxRecDepth 250000 in
theorem b413 (seed : F 177732954 = 19078511) : Good 216530118 r413 := seal 216530118 524286 24301 22999118 r413 (by decide) (e412 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e413 (seed : F 177732954 = 19078511) : F 217054404 = 23051757 := b413 seed (524286,23051757) (by decide)

def r414 : List (ℕ × ℕ) := [(524286,23104580)]
set_option maxRecDepth 250000 in
theorem b414 (seed : F 177732954 = 19078511) : Good 217054404 r414 := seal 217054404 524286 24301 23051757 r414 (by decide) (e413 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e414 (seed : F 177732954 = 19078511) : F 217578690 = 23104580 := b414 seed (524286,23104580) (by decide)

def r415 : List (ℕ × ℕ) := [(524286,23157169)]
set_option maxRecDepth 250000 in
theorem b415 (seed : F 177732954 = 19078511) : Good 217578690 r415 := seal 217578690 524286 24301 23104580 r415 (by decide) (e414 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e415 (seed : F 177732954 = 19078511) : F 218102976 = 23157169 := b415 seed (524286,23157169) (by decide)

def r416 : List (ℕ × ℕ) := [(524286,23209911)]
set_option maxRecDepth 250000 in
theorem b416 (seed : F 177732954 = 19078511) : Good 218102976 r416 := seal 218102976 524286 24301 23157169 r416 (by decide) (e415 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e416 (seed : F 177732954 = 19078511) : F 218627262 = 23209911 := b416 seed (524286,23209911) (by decide)

def r417 : List (ℕ × ℕ) := [(524286,23262591)]
set_option maxRecDepth 250000 in
theorem b417 (seed : F 177732954 = 19078511) : Good 218627262 r417 := seal 218627262 524286 24301 23209911 r417 (by decide) (e416 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e417 (seed : F 177732954 = 19078511) : F 219151548 = 23262591 := b417 seed (524286,23262591) (by decide)

def r418 : List (ℕ × ℕ) := [(524286,23315343)]
set_option maxRecDepth 250000 in
theorem b418 (seed : F 177732954 = 19078511) : Good 219151548 r418 := seal 219151548 524286 24301 23262591 r418 (by decide) (e417 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e418 (seed : F 177732954 = 19078511) : F 219675834 = 23315343 := b418 seed (524286,23315343) (by decide)

def r419 : List (ℕ × ℕ) := [(524286,23367958)]
set_option maxRecDepth 250000 in
theorem b419 (seed : F 177732954 = 19078511) : Good 219675834 r419 := seal 219675834 524286 24301 23315343 r419 (by decide) (e418 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e419 (seed : F 177732954 = 19078511) : F 220200120 = 23367958 := b419 seed (524286,23367958) (by decide)

def r420 : List (ℕ × ℕ) := [(524286,23420839)]
set_option maxRecDepth 250000 in
theorem b420 (seed : F 177732954 = 19078511) : Good 220200120 r420 := seal 220200120 524286 24301 23367958 r420 (by decide) (e419 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e420 (seed : F 177732954 = 19078511) : F 220724406 = 23420839 := b420 seed (524286,23420839) (by decide)

def r421 : List (ℕ × ℕ) := [(344036,23455428),(524286,23473524)]
set_option maxRecDepth 250000 in
theorem b421 (seed : F 177732954 = 19078511) : Good 220724406 r421 := seal 220724406 524286 24301 23420839 r421 (by decide) (e420 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e421 (seed : F 177732954 = 19078511) : F 221248692 = 23473524 := b421 seed (524286,23473524) (by decide)

def r422 : List (ℕ × ℕ) := [(524286,23526455)]
set_option maxRecDepth 250000 in
theorem b422 (seed : F 177732954 = 19078511) : Good 221248692 r422 := seal 221248692 524286 24301 23473524 r422 (by decide) (e421 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e422 (seed : F 177732954 = 19078511) : F 221772978 = 23526455 := b422 seed (524286,23526455) (by decide)

def r423 : List (ℕ × ℕ) := [(524286,23578982)]
set_option maxRecDepth 250000 in
theorem b423 (seed : F 177732954 = 19078511) : Good 221772978 r423 := seal 221772978 524286 24301 23526455 r423 (by decide) (e422 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e423 (seed : F 177732954 = 19078511) : F 222297264 = 23578982 := b423 seed (524286,23578982) (by decide)

def r424 : List (ℕ × ℕ) := [(524286,23631516)]
set_option maxRecDepth 250000 in
theorem b424 (seed : F 177732954 = 19078511) : Good 222297264 r424 := seal 222297264 524286 24301 23578982 r424 (by decide) (e423 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e424 (seed : F 177732954 = 19078511) : F 222821550 = 23631516 := b424 seed (524286,23631516) (by decide)

def r425 : List (ℕ × ℕ) := [(524286,23684204)]
set_option maxRecDepth 250000 in
theorem b425 (seed : F 177732954 = 19078511) : Good 222821550 r425 := seal 222821550 524286 24301 23631516 r425 (by decide) (e424 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e425 (seed : F 177732954 = 19078511) : F 223345836 = 23684204 := b425 seed (524286,23684204) (by decide)

def r426 : List (ℕ × ℕ) := [(524286,23736931)]
set_option maxRecDepth 250000 in
theorem b426 (seed : F 177732954 = 19078511) : Good 223345836 r426 := seal 223345836 524286 24301 23684204 r426 (by decide) (e425 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e426 (seed : F 177732954 = 19078511) : F 223870122 = 23736931 := b426 seed (524286,23736931) (by decide)

def r427 : List (ℕ × ℕ) := [(524286,23789477)]
set_option maxRecDepth 250000 in
theorem b427 (seed : F 177732954 = 19078511) : Good 223870122 r427 := seal 223870122 524286 24301 23736931 r427 (by decide) (e426 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e427 (seed : F 177732954 = 19078511) : F 224394408 = 23789477 := b427 seed (524286,23789477) (by decide)

def r428 : List (ℕ × ℕ) := [(524286,23842196)]
set_option maxRecDepth 250000 in
theorem b428 (seed : F 177732954 = 19078511) : Good 224394408 r428 := seal 224394408 524286 24301 23789477 r428 (by decide) (e427 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e428 (seed : F 177732954 = 19078511) : F 224918694 = 23842196 := b428 seed (524286,23842196) (by decide)

def r429 : List (ℕ × ℕ) := [(59843,23848170),(524286,23894672)]
set_option maxRecDepth 250000 in
theorem b429 (seed : F 177732954 = 19078511) : Good 224918694 r429 := seal 224918694 524286 24301 23842196 r429 (by decide) (e428 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e429 (seed : F 177732954 = 19078511) : F 225442980 = 23894672 := b429 seed (524286,23894672) (by decide)

def r430 : List (ℕ × ℕ) := [(524286,23947370)]
set_option maxRecDepth 250000 in
theorem b430 (seed : F 177732954 = 19078511) : Good 225442980 r430 := seal 225442980 524286 24301 23894672 r430 (by decide) (e429 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e430 (seed : F 177732954 = 19078511) : F 225967266 = 23947370 := b430 seed (524286,23947370) (by decide)

def r431 : List (ℕ × ℕ) := [(524286,23999927)]
set_option maxRecDepth 250000 in
theorem b431 (seed : F 177732954 = 19078511) : Good 225967266 r431 := seal 225967266 524286 24301 23947370 r431 (by decide) (e430 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e431 (seed : F 177732954 = 19078511) : F 226491552 = 23999927 := b431 seed (524286,23999927) (by decide)

def r432 : List (ℕ × ℕ) := [(524286,24052598)]
set_option maxRecDepth 250000 in
theorem b432 (seed : F 177732954 = 19078511) : Good 226491552 r432 := seal 226491552 524286 24301 23999927 r432 (by decide) (e431 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e432 (seed : F 177732954 = 19078511) : F 227015838 = 24052598 := b432 seed (524286,24052598) (by decide)

def r433 : List (ℕ × ℕ) := [(524286,24105104)]
set_option maxRecDepth 250000 in
theorem b433 (seed : F 177732954 = 19078511) : Good 227015838 r433 := seal 227015838 524286 24301 24052598 r433 (by decide) (e432 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e433 (seed : F 177732954 = 19078511) : F 227540124 = 24105104 := b433 seed (524286,24105104) (by decide)

def r434 : List (ℕ × ℕ) := [(524286,24157844)]
set_option maxRecDepth 250000 in
theorem b434 (seed : F 177732954 = 19078511) : Good 227540124 r434 := seal 227540124 524286 24301 24105104 r434 (by decide) (e433 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e434 (seed : F 177732954 = 19078511) : F 228064410 = 24157844 := b434 seed (524286,24157844) (by decide)

def r435 : List (ℕ × ℕ) := [(524286,24210504)]
set_option maxRecDepth 250000 in
theorem b435 (seed : F 177732954 = 19078511) : Good 228064410 r435 := seal 228064410 524286 24301 24157844 r435 (by decide) (e434 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e435 (seed : F 177732954 = 19078511) : F 228588696 = 24210504 := b435 seed (524286,24210504) (by decide)

def r436 : List (ℕ × ℕ) := [(120890,24222530),(524286,24262978)]
set_option maxRecDepth 250000 in
theorem b436 (seed : F 177732954 = 19078511) : Good 228588696 r436 := seal 228588696 524286 24301 24210504 r436 (by decide) (e435 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e436 (seed : F 177732954 = 19078511) : F 229112982 = 24262978 := b436 seed (524286,24262978) (by decide)

def r437 : List (ℕ × ℕ) := [(524286,24315531)]
set_option maxRecDepth 250000 in
theorem b437 (seed : F 177732954 = 19078511) : Good 229112982 r437 := seal 229112982 524286 24301 24262978 r437 (by decide) (e436 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e437 (seed : F 177732954 = 19078511) : F 229637268 = 24315531 := b437 seed (524286,24315531) (by decide)

def r438 : List (ℕ × ℕ) := [(524286,24368031)]
set_option maxRecDepth 250000 in
theorem b438 (seed : F 177732954 = 19078511) : Good 229637268 r438 := seal 229637268 524286 24301 24315531 r438 (by decide) (e437 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e438 (seed : F 177732954 = 19078511) : F 230161554 = 24368031 := b438 seed (524286,24368031) (by decide)

def r439 : List (ℕ × ℕ) := [(524286,24420585)]
set_option maxRecDepth 250000 in
theorem b439 (seed : F 177732954 = 19078511) : Good 230161554 r439 := seal 230161554 524286 24301 24368031 r439 (by decide) (e438 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e439 (seed : F 177732954 = 19078511) : F 230685840 = 24420585 := b439 seed (524286,24420585) (by decide)

def r440 : List (ℕ × ℕ) := [(524286,24473081)]
set_option maxRecDepth 250000 in
theorem b440 (seed : F 177732954 = 19078511) : Good 230685840 r440 := seal 230685840 524286 24301 24420585 r440 (by decide) (e439 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e440 (seed : F 177732954 = 19078511) : F 231210126 = 24473081 := b440 seed (524286,24473081) (by decide)

def r441 : List (ℕ × ℕ) := [(524286,24525792)]
set_option maxRecDepth 250000 in
theorem b441 (seed : F 177732954 = 19078511) : Good 231210126 r441 := seal 231210126 524286 24301 24473081 r441 (by decide) (e440 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e441 (seed : F 177732954 = 19078511) : F 231734412 = 24525792 := b441 seed (524286,24525792) (by decide)

def r442 : List (ℕ × ℕ) := [(524286,24578379)]
set_option maxRecDepth 250000 in
theorem b442 (seed : F 177732954 = 19078511) : Good 231734412 r442 := seal 231734412 524286 24301 24525792 r442 (by decide) (e441 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e442 (seed : F 177732954 = 19078511) : F 232258698 = 24578379 := b442 seed (524286,24578379) (by decide)

def r443 : List (ℕ × ℕ) := [(7308,24579085),(524286,24630835)]
set_option maxRecDepth 250000 in
theorem b443 (seed : F 177732954 = 19078511) : Good 232258698 r443 := seal 232258698 524286 24301 24578379 r443 (by decide) (e442 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e443 (seed : F 177732954 = 19078511) : F 232782984 = 24630835 := b443 seed (524286,24630835) (by decide)

def r444 : List (ℕ × ℕ) := [(524286,24683507)]
set_option maxRecDepth 250000 in
theorem b444 (seed : F 177732954 = 19078511) : Good 232782984 r444 := seal 232782984 524286 24301 24630835 r444 (by decide) (e443 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e444 (seed : F 177732954 = 19078511) : F 233307270 = 24683507 := b444 seed (524286,24683507) (by decide)

def r445 : List (ℕ × ℕ) := [(524286,24736097)]
set_option maxRecDepth 250000 in
theorem b445 (seed : F 177732954 = 19078511) : Good 233307270 r445 := seal 233307270 524286 24301 24683507 r445 (by decide) (e444 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e445 (seed : F 177732954 = 19078511) : F 233831556 = 24736097 := b445 seed (524286,24736097) (by decide)

def r446 : List (ℕ × ℕ) := [(524286,24788656)]
set_option maxRecDepth 250000 in
theorem b446 (seed : F 177732954 = 19078511) : Good 233831556 r446 := seal 233831556 524286 24301 24736097 r446 (by decide) (e445 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e446 (seed : F 177732954 = 19078511) : F 234355842 = 24788656 := b446 seed (524286,24788656) (by decide)

def r447 : List (ℕ × ℕ) := [(524286,24841029)]
set_option maxRecDepth 250000 in
theorem b447 (seed : F 177732954 = 19078511) : Good 234355842 r447 := seal 234355842 524286 24301 24788656 r447 (by decide) (e446 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e447 (seed : F 177732954 = 19078511) : F 234880128 = 24841029 := b447 seed (524286,24841029) (by decide)

def r448 : List (ℕ × ℕ) := [(524286,24893597)]
set_option maxRecDepth 250000 in
theorem b448 (seed : F 177732954 = 19078511) : Good 234880128 r448 := seal 234880128 524286 24301 24841029 r448 (by decide) (e447 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e448 (seed : F 177732954 = 19078511) : F 235404414 = 24893597 := b448 seed (524286,24893597) (by decide)

def r449 : List (ℕ × ℕ) := [(248865,24918558),(524286,24946114)]
set_option maxRecDepth 250000 in
theorem b449 (seed : F 177732954 = 19078511) : Good 235404414 r449 := seal 235404414 524286 24301 24893597 r449 (by decide) (e448 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e449 (seed : F 177732954 = 19078511) : F 235928700 = 24946114 := b449 seed (524286,24946114) (by decide)

def r450 : List (ℕ × ℕ) := [(524286,24998512)]
set_option maxRecDepth 250000 in
theorem b450 (seed : F 177732954 = 19078511) : Good 235928700 r450 := seal 235928700 524286 24301 24946114 r450 (by decide) (e449 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e450 (seed : F 177732954 = 19078511) : F 236452986 = 24998512 := b450 seed (524286,24998512) (by decide)

def r451 : List (ℕ × ℕ) := [(524286,25050883)]
set_option maxRecDepth 250000 in
theorem b451 (seed : F 177732954 = 19078511) : Good 236452986 r451 := seal 236452986 524286 24301 24998512 r451 (by decide) (e450 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e451 (seed : F 177732954 = 19078511) : F 236977272 = 25050883 := b451 seed (524286,25050883) (by decide)

def r452 : List (ℕ × ℕ) := [(524286,25103296)]
set_option maxRecDepth 250000 in
theorem b452 (seed : F 177732954 = 19078511) : Good 236977272 r452 := seal 236977272 524286 24301 25050883 r452 (by decide) (e451 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e452 (seed : F 177732954 = 19078511) : F 237501558 = 25103296 := b452 seed (524286,25103296) (by decide)

def r453 : List (ℕ × ℕ) := [(524286,25155759)]
set_option maxRecDepth 250000 in
theorem b453 (seed : F 177732954 = 19078511) : Good 237501558 r453 := seal 237501558 524286 24301 25103296 r453 (by decide) (e452 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e453 (seed : F 177732954 = 19078511) : F 238025844 = 25155759 := b453 seed (524286,25155759) (by decide)

def r454 : List (ℕ × ℕ) := [(524286,25208282)]
set_option maxRecDepth 250000 in
theorem b454 (seed : F 177732954 = 19078511) : Good 238025844 r454 := seal 238025844 524286 24301 25155759 r454 (by decide) (e453 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e454 (seed : F 177732954 = 19078511) : F 238550130 = 25208282 := b454 seed (524286,25208282) (by decide)

def r455 : List (ℕ × ℕ) := [(328142,25241231),(524286,25260942)]
set_option maxRecDepth 250000 in
theorem b455 (seed : F 177732954 = 19078511) : Good 238550130 r455 := seal 238550130 524286 24301 25208282 r455 (by decide) (e454 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e455 (seed : F 177732954 = 19078511) : F 239074416 = 25260942 := b455 seed (524286,25260942) (by decide)

set_option maxRecDepth 250000 in
theorem q19_30 (seed : F 177732954 = 19078511) : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (b348 seed (372612,19595149) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_31 (seed : F 177732954 = 19078511) : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (b359 seed (87213,20150826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_32 (seed : F 177732954 = 19078511) : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (b369 seed (123284,20685390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_33 (seed : F 177732954 = 19078511) : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (b378 seed (483068,21198448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_34 (seed : F 177732954 = 19078511) : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (b388 seed (114259,21690651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_35 (seed : F 177732954 = 19078511) : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (b397 seed (71614,22162010) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_36 (seed : F 177732954 = 19078511) : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (b405 seed (355236,22613050) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_37 (seed : F 177732954 = 19078511) : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (b413 seed (445828,23043839) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_38 (seed : F 177732954 = 19078511) : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (b421 seed (344036,23455428) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_39 (seed : F 177732954 = 19078511) : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (b429 seed (59843,23848170) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_40 (seed : F 177732954 = 19078511) : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (b436 seed (120890,24222530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_41 (seed : F 177732954 = 19078511) : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (b443 seed (7308,24579085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_42 (seed : F 177732954 = 19078511) : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (b449 seed (248865,24918558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_43 (seed : F 177732954 = 19078511) : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (b455 seed (328142,25241231) (by decide)) (by decide)

theorem finishSeam (seed : F 177732954 = 19078511) : Nat.primeCounting' 478148832 = 25263641 :=
  read (n := 478148832) (e455 seed) (by decide)

end ForwardRanks854.Table

namespace W854.Interval
open W854.Forward ForwardRanks854.Table

theorem slope16 : 1868322 ≤ (step 16)^[0] 1868322 := le_rfl

theorem slope17 : 5439831 ≤ (step 17)^[0] 5439831 := le_rfl

theorem slope18 : 13035617 ≤ (step 18)^[0] 13035617 := le_rfl

def v19 : List ℕ := [19597849,20153526,20688090,21201148,21693351,22164710,22615750,23046539,23458128,23850870,24225230,24581785,24921258,25243931]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 (seed : F 177732954 = 19078511) : 25243931 ≤ (step 19)^[14] 19020823 := by
  have rows : AllRanks (requirements 19 19020823 v19) :=
    ⟨(q19_30 seed).ge, (q19_31 seed).ge, (q19_32 seed).ge, (q19_33 seed).ge, (q19_34 seed).ge, (q19_35 seed).ge, (q19_36 seed).ge, (q19_37 seed).ge, (q19_38 seed).ge, (q19_39 seed).ge, (q19_40 seed).ge, (q19_41 seed).ge, (q19_42 seed).ge, (q19_43 seed).ge, trivial⟩
  have good := fromRanks 19 v19 (a := 19020823) (by decide +kernel) (allRanks_sound rows)
  exact (show 25243931 ≤ lastFrom 19020823 v19 from by decide +kernel).trans
    (follow 19 v19 (a := 19020823) (start := 19020823) le_rfl good)

end W854.Interval

open ForwardRanks854.Table W854.Interval in
/-- The rank seam and the trajectories through this sieve interval. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H3 := by
  intro previous
  have seed : F 177732954 = 19078511 := by
    have rank := read (n := 355465908) (i := 177732954) (c := F 177732954) rfl (by decide)
    omega
  refine ⟨finishSeam seed, ?_⟩
  intro k lo hi
  interval_cases k
  · exact slope16
  · exact slope17
  · exact slope18
  · exact slope19 seed
