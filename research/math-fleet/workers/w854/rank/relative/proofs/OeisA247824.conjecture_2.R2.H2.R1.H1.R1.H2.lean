import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Forward rank interval 2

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

def r204 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351)]
set_option maxRecDepth 250000 in
theorem b204 (seed : F 106954344 = 11802524) : Good 106954344 r204 := seal 106954344 524286 16384 11802524 r204 (by decide) seed (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e204 (seed : F 106954344 = 11802524) : F 107478630 = 11857351 := b204 seed (524286,11857351) (by decide)

def r205 : List (ℕ × ℕ) := [(370389,11895976),(524286,11912001)]
set_option maxRecDepth 250000 in
theorem b205 (seed : F 106954344 = 11802524) : Good 107478630 r205 := seal 107478630 524286 16384 11857351 r205 (by decide) (e204 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e205 (seed : F 106954344 = 11802524) : F 108002916 = 11912001 := b205 seed (524286,11912001) (by decide)

def r206 : List (ℕ × ℕ) := [(524286,11966522)]
set_option maxRecDepth 250000 in
theorem b206 (seed : F 106954344 = 11802524) : Good 108002916 r206 := seal 108002916 524286 16384 11912001 r206 (by decide) (e205 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e206 (seed : F 106954344 = 11802524) : F 108527202 = 11966522 := b206 seed (524286,11966522) (by decide)

def r207 : List (ℕ × ℕ) := [(26121,11969229),(524286,12021153)]
set_option maxRecDepth 250000 in
theorem b207 (seed : F 106954344 = 11802524) : Good 108527202 r207 := seal 108527202 524286 16384 11966522 r207 (by decide) (e206 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e207 (seed : F 106954344 = 11802524) : F 109051488 = 12021153 := b207 seed (524286,12021153) (by decide)

def r208 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739)]
set_option maxRecDepth 250000 in
theorem b208 (seed : F 106954344 = 11802524) : Good 109051488 r208 := seal 109051488 524286 16384 12021153 r208 (by decide) (e207 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e208 (seed : F 106954344 = 11802524) : F 109575774 = 12075739 := b208 seed (524286,12075739) (by decide)

def r209 : List (ℕ × ℕ) := [(254973,12102240),(524286,12130252)]
set_option maxRecDepth 250000 in
theorem b209 (seed : F 106954344 = 11802524) : Good 109575774 r209 := seal 109575774 524286 16384 12075739 r209 (by decide) (e208 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e209 (seed : F 106954344 = 11802524) : F 110100060 = 12130252 := b209 seed (524286,12130252) (by decide)

def r210 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778)]
set_option maxRecDepth 250000 in
theorem b210 (seed : F 106954344 = 11802524) : Good 110100060 r210 := seal 110100060 524286 16384 12130252 r210 (by decide) (e209 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e210 (seed : F 106954344 = 11802524) : F 110624346 = 12184778 := b210 seed (524286,12184778) (by decide)

def r211 : List (ℕ × ℕ) := [(326262,12218713),(524286,12239455)]
set_option maxRecDepth 250000 in
theorem b211 (seed : F 106954344 = 11802524) : Good 110624346 r211 := seal 110624346 524286 16384 12184778 r211 (by decide) (e210 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e211 (seed : F 106954344 = 11802524) : F 111148632 = 12239455 := b211 seed (524286,12239455) (by decide)

def r212 : List (ℕ × ℕ) := [(309324,12271577),(524286,12294098)]
set_option maxRecDepth 250000 in
theorem b212 (seed : F 106954344 = 11802524) : Good 111148632 r212 := seal 111148632 524286 16384 12239455 r212 (by decide) (e211 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e212 (seed : F 106954344 = 11802524) : F 111672918 = 12294098 := b212 seed (524286,12294098) (by decide)

def r213 : List (ℕ × ℕ) := [(260814,12321251),(524286,12348746)]
set_option maxRecDepth 250000 in
theorem b213 (seed : F 106954344 = 11802524) : Good 111672918 r213 := seal 111672918 524286 16384 12294098 r213 (by decide) (e212 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e213 (seed : F 106954344 = 11802524) : F 112197204 = 12348746 := b213 seed (524286,12348746) (by decide)

def r214 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090)]
set_option maxRecDepth 250000 in
theorem b214 (seed : F 106954344 = 11802524) : Good 112197204 r214 := seal 112197204 524286 16384 12348746 r214 (by decide) (e213 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e214 (seed : F 106954344 = 11802524) : F 112721490 = 12403090 := b214 seed (524286,12403090) (by decide)

def r215 : List (ℕ × ℕ) := [(77826,12411160),(468489,12451815),(524286,12457634)]
set_option maxRecDepth 250000 in
theorem b215 (seed : F 106954344 = 11802524) : Good 112721490 r215 := seal 112721490 524286 16384 12403090 r215 (by decide) (e214 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e215 (seed : F 106954344 = 11802524) : F 113245776 = 12457634 := b215 seed (524286,12457634) (by decide)

def r216 : List (ℕ × ℕ) := [(310098,12489902),(524286,12512144)]
set_option maxRecDepth 250000 in
theorem b216 (seed : F 106954344 = 11802524) : Good 113245776 r216 := seal 113245776 524286 16384 12457634 r216 (by decide) (e215 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e216 (seed : F 106954344 = 11802524) : F 113770062 = 12512144 := b216 seed (524286,12512144) (by decide)

def r217 : List (ℕ × ℕ) := [(128595,12525394),(448023,12558576),(524286,12566488)]
set_option maxRecDepth 250000 in
theorem b217 (seed : F 106954344 = 11802524) : Good 113770062 r217 := seal 113770062 524286 16384 12512144 r217 (by decide) (e216 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e217 (seed : F 106954344 = 11802524) : F 114294348 = 12566488 := b217 seed (524286,12566488) (by decide)

def r218 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901)]
set_option maxRecDepth 250000 in
theorem b218 (seed : F 106954344 = 11802524) : Good 114294348 r218 := seal 114294348 524286 16384 12566488 r218 (by decide) (e217 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e218 (seed : F 106954344 = 11802524) : F 114818634 = 12620901 := b218 seed (524286,12620901) (by decide)

def r219 : List (ℕ × ℕ) := [(239268,12645916),(484149,12671346),(524286,12675567)]
set_option maxRecDepth 250000 in
theorem b219 (seed : F 106954344 = 11802524) : Good 114818634 r219 := seal 114818634 524286 16384 12620901 r219 (by decide) (e218 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e219 (seed : F 106954344 = 11802524) : F 115342920 = 12675567 := b219 seed (524286,12675567) (by decide)

def r220 : List (ℕ × ℕ) := [(188733,12695173),(403176,12717528),(524286,12730070)]
set_option maxRecDepth 250000 in
theorem b220 (seed : F 106954344 = 11802524) : Good 115342920 r220 := seal 115342920 524286 16384 12675567 r220 (by decide) (e219 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e220 (seed : F 106954344 = 11802524) : F 115867206 = 12730070 := b220 seed (524286,12730070) (by decide)

def r221 : List (ℕ × ℕ) := [(80085,12738372),(267681,12757818),(442695,12775908),(524286,12784420)]
set_option maxRecDepth 250000 in
theorem b221 (seed : F 106954344 = 11802524) : Good 115867206 r221 := seal 115867206 524286 16384 12730070 r221 (by decide) (e220 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e221 (seed : F 106954344 = 11802524) : F 116391492 = 12784420 := b221 seed (524286,12784420) (by decide)

def r222 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636)]
set_option maxRecDepth 250000 in
theorem b222 (seed : F 106954344 = 11802524) : Good 116391492 r222 := seal 116391492 524286 16384 12784420 r222 (by decide) (e221 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e222 (seed : F 106954344 = 11802524) : F 116915778 = 12838636 := b222 seed (524286,12838636) (by decide)

def r223 : List (ℕ × ℕ) := [(106311,12849594),(220107,12861441),(326730,12872459),(425892,12882748),(518493,12892531),(524286,12893111)]
set_option maxRecDepth 250000 in
theorem b223 (seed : F 106954344 = 11802524) : Good 116915778 r223 := seal 116915778 524286 16384 12838636 r223 (by decide) (e222 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e223 (seed : F 106954344 = 11802524) : F 117440064 = 12893111 := b223 seed (524286,12893111) (by decide)

def r224 : List (ℕ × ℕ) := [(82254,12901647),(164298,12910144),(240771,12918171),(313014,12925629),(351873,12929712),(380136,12932640),(443235,12939105),(501420,12945127),(524286,12947500)]
set_option maxRecDepth 250000 in
theorem b224 (seed : F 106954344 = 11802524) : Good 117440064 r224 := seal 117440064 524286 16384 12893111 r224 (by decide) (e223 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e224 (seed : F 106954344 = 11802524) : F 117964350 = 12947500 := b224 seed (524286,12947500) (by decide)

def r225 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029)]
set_option maxRecDepth 250000 in
theorem b225 (seed : F 106954344 = 11802524) : Good 117964350 r225 := seal 117964350 524286 16384 12947500 r225 (by decide) (e224 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e225 (seed : F 106954344 = 11802524) : F 118488636 = 13002029 := b225 seed (524286,13002029) (by decide)

def r226 : List (ℕ × ℕ) := [(1929,13002228),(20955,13004187),(38586,13006038),(55245,13007743),(70590,13009324),(84819,13010826),(98337,13012229),(110964,13013550),(122853,13014794),(134049,13015973),(144660,13017052),(154371,13018055),(163398,13018986),(171777,13019852),(179571,13020660),(186843,13021426),(193737,13022157),(200316,13022798),(206085,13023405),(211548,13023981),(216732,13024540),(221763,13025054),(226389,13025530),(230673,13025983),(234750,13026387),(238386,13026755),(241698,13027102),(244821,13027418),(247665,13027717),(250356,13027996),(252867,13028239),(255054,13028475),(257178,13028711),(259302,13028928),(261255,13029120),(262983,13029301),(264612,13029470),(266133,13029635),(267618,13029785),(268968,13029936),(270327,13030083),(271650,13030227),(272946,13030361),(274152,13030480),(275223,13030590),(276213,13030694),(277149,13030799),(278094,13030897),(278976,13030995),(279858,13031086),(280677,13031172),(281451,13031263),(282270,13031351),(283062,13031437),(283836,13031518),(284565,13031585),(285168,13031655),(285798,13031721),(286392,13031783),(286950,13031844),(287499,13031900),(288003,13031958),(288525,13032012),(289011,13032058),(289425,13032100),(289803,13032127),(290046,13032152),(290271,13032182),(290541,13032204),(290739,13032220),(290883,13032234),(291009,13032248),(291135,13032260),(291243,13032270),(291333,13032276),(291387,13032280),(291423,13032283),(291450,13032288),(291495,13032291),(291522,13032294),(291549,13032298),(291585,13032301),(291612,13032303),(291630,13032305),(291648,13032307),(291666,13032310),(291693,13032314),(291729,13032316),(291747,13032318),(291765,13032321),(291792,13032324),(291819,13032330),(291873,13032333),(291900,13032337),(291936,13032342),(291981,13032351),(292062,13032361),(292152,13032372),(292251,13032383),(292350,13032390),(292413,13032397),(292476,13032405),(292548,13032415),(292638,13032426),(292737,13032439),(292854,13032453),(292980,13032464),(293079,13032482),(293241,13032504),(293439,13032521),(293592,13032536),(293727,13032554),(293889,13032572),(294051,13032588),(294195,13032609),(294384,13032633),(294600,13032664),(294879,13032690),(295113,13032714),(295329,13032731),(295482,13032746),(295617,13032758),(295725,13032774),(295869,13032784),(295959,13032799),(296094,13032818),(296265,13032833),(296400,13032847),(296526,13032867),(296706,13032884),(296859,13032897),(296976,13032908),(297075,13032915),(297138,13032917),(524286,13056574)]
set_option maxRecDepth 250000 in
theorem b226 (seed : F 106954344 = 11802524) : Good 118488636 r226 := seal 118488636 524286 16384 13002029 r226 (by decide) (e225 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e226 (seed : F 106954344 = 11802524) : F 119012922 = 13056574 := b226 seed (524286,13056574) (by decide)

def r227 : List (ℕ × ℕ) := [(524286,13110911)]
set_option maxRecDepth 250000 in
theorem b227 (seed : F 106954344 = 11802524) : Good 119012922 r227 := seal 119012922 524286 16384 13056574 r227 (by decide) (e226 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e227 (seed : F 106954344 = 11802524) : F 119537208 = 13110911 := b227 seed (524286,13110911) (by decide)

def r228 : List (ℕ × ℕ) := [(524286,13165268)]
set_option maxRecDepth 250000 in
theorem b228 (seed : F 106954344 = 11802524) : Good 119537208 r228 := seal 119537208 524286 16384 13110911 r228 (by decide) (e227 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e228 (seed : F 106954344 = 11802524) : F 120061494 = 13165268 := b228 seed (524286,13165268) (by decide)

def r229 : List (ℕ × ℕ) := [(524286,13219757)]
set_option maxRecDepth 250000 in
theorem b229 (seed : F 106954344 = 11802524) : Good 120061494 r229 := seal 120061494 524286 16384 13165268 r229 (by decide) (e228 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e229 (seed : F 106954344 = 11802524) : F 120585780 = 13219757 := b229 seed (524286,13219757) (by decide)

def r230 : List (ℕ × ℕ) := [(524286,13273977)]
set_option maxRecDepth 250000 in
theorem b230 (seed : F 106954344 = 11802524) : Good 120585780 r230 := seal 120585780 524286 16384 13219757 r230 (by decide) (e229 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e230 (seed : F 106954344 = 11802524) : F 121110066 = 13273977 := b230 seed (524286,13273977) (by decide)

def r231 : List (ℕ × ℕ) := [(524286,13328169)]
set_option maxRecDepth 250000 in
theorem b231 (seed : F 106954344 = 11802524) : Good 121110066 r231 := seal 121110066 524286 16384 13273977 r231 (by decide) (e230 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e231 (seed : F 106954344 = 11802524) : F 121634352 = 13328169 := b231 seed (524286,13328169) (by decide)

def r232 : List (ℕ × ℕ) := [(524286,13382332)]
set_option maxRecDepth 250000 in
theorem b232 (seed : F 106954344 = 11802524) : Good 121634352 r232 := seal 121634352 524286 16384 13328169 r232 (by decide) (e231 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e232 (seed : F 106954344 = 11802524) : F 122158638 = 13382332 := b232 seed (524286,13382332) (by decide)

def r233 : List (ℕ × ℕ) := [(524286,13436926)]
set_option maxRecDepth 250000 in
theorem b233 (seed : F 106954344 = 11802524) : Good 122158638 r233 := seal 122158638 524286 16384 13382332 r233 (by decide) (e232 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e233 (seed : F 106954344 = 11802524) : F 122682924 = 13436926 := b233 seed (524286,13436926) (by decide)

def r234 : List (ℕ × ℕ) := [(524286,13491041)]
set_option maxRecDepth 250000 in
theorem b234 (seed : F 106954344 = 11802524) : Good 122682924 r234 := seal 122682924 524286 16384 13436926 r234 (by decide) (e233 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e234 (seed : F 106954344 = 11802524) : F 123207210 = 13491041 := b234 seed (524286,13491041) (by decide)

def r235 : List (ℕ × ℕ) := [(524286,13545325)]
set_option maxRecDepth 250000 in
theorem b235 (seed : F 106954344 = 11802524) : Good 123207210 r235 := seal 123207210 524286 16384 13491041 r235 (by decide) (e234 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e235 (seed : F 106954344 = 11802524) : F 123731496 = 13545325 := b235 seed (524286,13545325) (by decide)

def r236 : List (ℕ × ℕ) := [(524286,13599610)]
set_option maxRecDepth 250000 in
theorem b236 (seed : F 106954344 = 11802524) : Good 123731496 r236 := seal 123731496 524286 16384 13545325 r236 (by decide) (e235 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e236 (seed : F 106954344 = 11802524) : F 124255782 = 13599610 := b236 seed (524286,13599610) (by decide)

def r237 : List (ℕ × ℕ) := [(524286,13653892)]
set_option maxRecDepth 250000 in
theorem b237 (seed : F 106954344 = 11802524) : Good 124255782 r237 := seal 124255782 524286 16384 13599610 r237 (by decide) (e236 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e237 (seed : F 106954344 = 11802524) : F 124780068 = 13653892 := b237 seed (524286,13653892) (by decide)

def r238 : List (ℕ × ℕ) := [(204167,13675015),(524286,13708107)]
set_option maxRecDepth 250000 in
theorem b238 (seed : F 106954344 = 11802524) : Good 124780068 r238 := seal 124780068 524286 16384 13653892 r238 (by decide) (e237 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e238 (seed : F 106954344 = 11802524) : F 125304354 = 13708107 := b238 seed (524286,13708107) (by decide)

def r239 : List (ℕ × ℕ) := [(524286,13762424)]
set_option maxRecDepth 250000 in
theorem b239 (seed : F 106954344 = 11802524) : Good 125304354 r239 := seal 125304354 524286 16384 13708107 r239 (by decide) (e238 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e239 (seed : F 106954344 = 11802524) : F 125828640 = 13762424 := b239 seed (524286,13762424) (by decide)

def r240 : List (ℕ × ℕ) := [(524286,13816474)]
set_option maxRecDepth 250000 in
theorem b240 (seed : F 106954344 = 11802524) : Good 125828640 r240 := seal 125828640 524286 16384 13762424 r240 (by decide) (e239 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e240 (seed : F 106954344 = 11802524) : F 126352926 = 13816474 := b240 seed (524286,13816474) (by decide)

def r241 : List (ℕ × ℕ) := [(524286,13870616)]
set_option maxRecDepth 250000 in
theorem b241 (seed : F 106954344 = 11802524) : Good 126352926 r241 := seal 126352926 524286 16384 13816474 r241 (by decide) (e240 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e241 (seed : F 106954344 = 11802524) : F 126877212 = 13870616 := b241 seed (524286,13870616) (by decide)

def r242 : List (ℕ × ℕ) := [(524286,13924905)]
set_option maxRecDepth 250000 in
theorem b242 (seed : F 106954344 = 11802524) : Good 126877212 r242 := seal 126877212 524286 16384 13870616 r242 (by decide) (e241 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e242 (seed : F 106954344 = 11802524) : F 127401498 = 13924905 := b242 seed (524286,13924905) (by decide)

def r243 : List (ℕ × ℕ) := [(524286,13979156)]
set_option maxRecDepth 250000 in
theorem b243 (seed : F 106954344 = 11802524) : Good 127401498 r243 := seal 127401498 524286 16384 13924905 r243 (by decide) (e242 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e243 (seed : F 106954344 = 11802524) : F 127925784 = 13979156 := b243 seed (524286,13979156) (by decide)

def r244 : List (ℕ × ℕ) := [(524286,14033070)]
set_option maxRecDepth 250000 in
theorem b244 (seed : F 106954344 = 11802524) : Good 127925784 r244 := seal 127925784 524286 16384 13979156 r244 (by decide) (e243 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e244 (seed : F 106954344 = 11802524) : F 128450070 = 14033070 := b244 seed (524286,14033070) (by decide)

def r245 : List (ℕ × ℕ) := [(524286,14087354)]
set_option maxRecDepth 250000 in
theorem b245 (seed : F 106954344 = 11802524) : Good 128450070 r245 := seal 128450070 524286 16384 14033070 r245 (by decide) (e244 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e245 (seed : F 106954344 = 11802524) : F 128974356 = 14087354 := b245 seed (524286,14087354) (by decide)

def r246 : List (ℕ × ℕ) := [(524286,14141461)]
set_option maxRecDepth 250000 in
theorem b246 (seed : F 106954344 = 11802524) : Good 128974356 r246 := seal 128974356 524286 16384 14087354 r246 (by decide) (e245 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e246 (seed : F 106954344 = 11802524) : F 129498642 = 14141461 := b246 seed (524286,14141461) (by decide)

def r247 : List (ℕ × ℕ) := [(524286,14195567)]
set_option maxRecDepth 250000 in
theorem b247 (seed : F 106954344 = 11802524) : Good 129498642 r247 := seal 129498642 524286 16384 14141461 r247 (by decide) (e246 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e247 (seed : F 106954344 = 11802524) : F 130022928 = 14195567 := b247 seed (524286,14195567) (by decide)

def r248 : List (ℕ × ℕ) := [(524286,14249684)]
set_option maxRecDepth 250000 in
theorem b248 (seed : F 106954344 = 11802524) : Good 130022928 r248 := seal 130022928 524286 16384 14195567 r248 (by decide) (e247 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e248 (seed : F 106954344 = 11802524) : F 130547214 = 14249684 := b248 seed (524286,14249684) (by decide)

def r249 : List (ℕ × ℕ) := [(524286,14303925)]
set_option maxRecDepth 250000 in
theorem b249 (seed : F 106954344 = 11802524) : Good 130547214 r249 := seal 130547214 524286 16384 14249684 r249 (by decide) (e248 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e249 (seed : F 106954344 = 11802524) : F 131071500 = 14303925 := b249 seed (524286,14303925) (by decide)

def r250 : List (ℕ × ℕ) := [(524286,14358116)]
set_option maxRecDepth 250000 in
theorem b250 (seed : F 106954344 = 11802524) : Good 131071500 r250 := seal 131071500 524286 16384 14303925 r250 (by decide) (e249 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e250 (seed : F 106954344 = 11802524) : F 131595786 = 14358116 := b250 seed (524286,14358116) (by decide)

def r251 : List (ℕ × ℕ) := [(468828,14406131),(524286,14411908)]
set_option maxRecDepth 250000 in
theorem b251 (seed : F 106954344 = 11802524) : Good 131595786 r251 := seal 131595786 524286 16384 14358116 r251 (by decide) (e250 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e251 (seed : F 106954344 = 11802524) : F 132120072 = 14411908 := b251 seed (524286,14411908) (by decide)

def r252 : List (ℕ × ℕ) := [(524286,14465998)]
set_option maxRecDepth 250000 in
theorem b252 (seed : F 106954344 = 11802524) : Good 132120072 r252 := seal 132120072 524286 16384 14411908 r252 (by decide) (e251 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e252 (seed : F 106954344 = 11802524) : F 132644358 = 14465998 := b252 seed (524286,14465998) (by decide)

def r253 : List (ℕ × ℕ) := [(524286,14520238)]
set_option maxRecDepth 250000 in
theorem b253 (seed : F 106954344 = 11802524) : Good 132644358 r253 := seal 132644358 524286 16384 14465998 r253 (by decide) (e252 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e253 (seed : F 106954344 = 11802524) : F 133168644 = 14520238 := b253 seed (524286,14520238) (by decide)

def r254 : List (ℕ × ℕ) := [(524286,14574063)]
set_option maxRecDepth 250000 in
theorem b254 (seed : F 106954344 = 11802524) : Good 133168644 r254 := seal 133168644 524286 16384 14520238 r254 (by decide) (e253 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e254 (seed : F 106954344 = 11802524) : F 133692930 = 14574063 := b254 seed (524286,14574063) (by decide)

def r255 : List (ℕ × ℕ) := [(524286,14628086)]
set_option maxRecDepth 250000 in
theorem b255 (seed : F 106954344 = 11802524) : Good 133692930 r255 := seal 133692930 524286 16384 14574063 r255 (by decide) (e254 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e255 (seed : F 106954344 = 11802524) : F 134217216 = 14628086 := b255 seed (524286,14628086) (by decide)

def r256 : List (ℕ × ℕ) := [(524286,14682235)]
set_option maxRecDepth 250000 in
theorem b256 (seed : F 106954344 = 11802524) : Good 134217216 r256 := seal 134217216 524286 20480 14628086 r256 (by decide) (e255 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e256 (seed : F 106954344 = 11802524) : F 134741502 = 14682235 := b256 seed (524286,14682235) (by decide)

def r257 : List (ℕ × ℕ) := [(524286,14736062)]
set_option maxRecDepth 250000 in
theorem b257 (seed : F 106954344 = 11802524) : Good 134741502 r257 := seal 134741502 524286 20480 14682235 r257 (by decide) (e256 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e257 (seed : F 106954344 = 11802524) : F 135265788 = 14736062 := b257 seed (524286,14736062) (by decide)

def r258 : List (ℕ × ℕ) := [(524286,14789825)]
set_option maxRecDepth 250000 in
theorem b258 (seed : F 106954344 = 11802524) : Good 135265788 r258 := seal 135265788 524286 20480 14736062 r258 (by decide) (e257 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e258 (seed : F 106954344 = 11802524) : F 135790074 = 14789825 := b258 seed (524286,14789825) (by decide)

def r259 : List (ℕ × ℕ) := [(524286,14844003)]
set_option maxRecDepth 250000 in
theorem b259 (seed : F 106954344 = 11802524) : Good 135790074 r259 := seal 135790074 524286 20480 14789825 r259 (by decide) (e258 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e259 (seed : F 106954344 = 11802524) : F 136314360 = 14844003 := b259 seed (524286,14844003) (by decide)

def r260 : List (ℕ × ℕ) := [(524286,14897848)]
set_option maxRecDepth 250000 in
theorem b260 (seed : F 106954344 = 11802524) : Good 136314360 r260 := seal 136314360 524286 20480 14844003 r260 (by decide) (e259 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e260 (seed : F 106954344 = 11802524) : F 136838646 = 14897848 := b260 seed (524286,14897848) (by decide)

def r261 : List (ℕ × ℕ) := [(524286,14952060)]
set_option maxRecDepth 250000 in
theorem b261 (seed : F 106954344 = 11802524) : Good 136838646 r261 := seal 136838646 524286 20480 14897848 r261 (by decide) (e260 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e261 (seed : F 106954344 = 11802524) : F 137362932 = 14952060 := b261 seed (524286,14952060) (by decide)

def r262 : List (ℕ × ℕ) := [(524286,15006048)]
set_option maxRecDepth 250000 in
theorem b262 (seed : F 106954344 = 11802524) : Good 137362932 r262 := seal 137362932 524286 20480 14952060 r262 (by decide) (e261 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e262 (seed : F 106954344 = 11802524) : F 137887218 = 15006048 := b262 seed (524286,15006048) (by decide)

def r263 : List (ℕ × ℕ) := [(524286,15059997)]
set_option maxRecDepth 250000 in
theorem b263 (seed : F 106954344 = 11802524) : Good 137887218 r263 := seal 137887218 524286 20480 15006048 r263 (by decide) (e262 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e263 (seed : F 106954344 = 11802524) : F 138411504 = 15059997 := b263 seed (524286,15059997) (by decide)

def r264 : List (ℕ × ℕ) := [(524286,15114024)]
set_option maxRecDepth 250000 in
theorem b264 (seed : F 106954344 = 11802524) : Good 138411504 r264 := seal 138411504 524286 20480 15059997 r264 (by decide) (e263 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e264 (seed : F 106954344 = 11802524) : F 138935790 = 15114024 := b264 seed (524286,15114024) (by decide)

def r265 : List (ℕ × ℕ) := [(74426,15121619),(524286,15167737)]
set_option maxRecDepth 250000 in
theorem b265 (seed : F 106954344 = 11802524) : Good 138935790 r265 := seal 138935790 524286 20480 15114024 r265 (by decide) (e264 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e265 (seed : F 106954344 = 11802524) : F 139460076 = 15167737 := b265 seed (524286,15167737) (by decide)

def r266 : List (ℕ × ℕ) := [(524286,15221745)]
set_option maxRecDepth 250000 in
theorem b266 (seed : F 106954344 = 11802524) : Good 139460076 r266 := seal 139460076 524286 20480 15167737 r266 (by decide) (e265 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e266 (seed : F 106954344 = 11802524) : F 139984362 = 15221745 := b266 seed (524286,15221745) (by decide)

def r267 : List (ℕ × ℕ) := [(524286,15275666)]
set_option maxRecDepth 250000 in
theorem b267 (seed : F 106954344 = 11802524) : Good 139984362 r267 := seal 139984362 524286 20480 15221745 r267 (by decide) (e266 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e267 (seed : F 106954344 = 11802524) : F 140508648 = 15275666 := b267 seed (524286,15275666) (by decide)

def r268 : List (ℕ × ℕ) := [(524286,15329622)]
set_option maxRecDepth 250000 in
theorem b268 (seed : F 106954344 = 11802524) : Good 140508648 r268 := seal 140508648 524286 20480 15275666 r268 (by decide) (e267 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e268 (seed : F 106954344 = 11802524) : F 141032934 = 15329622 := b268 seed (524286,15329622) (by decide)

def r269 : List (ℕ × ℕ) := [(524286,15383462)]
set_option maxRecDepth 250000 in
theorem b269 (seed : F 106954344 = 11802524) : Good 141032934 r269 := seal 141032934 524286 20480 15329622 r269 (by decide) (e268 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e269 (seed : F 106954344 = 11802524) : F 141557220 = 15383462 := b269 seed (524286,15383462) (by decide)

def r270 : List (ℕ × ℕ) := [(524286,15437334)]
set_option maxRecDepth 250000 in
theorem b270 (seed : F 106954344 = 11802524) : Good 141557220 r270 := seal 141557220 524286 20480 15383462 r270 (by decide) (e269 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e270 (seed : F 106954344 = 11802524) : F 142081506 = 15437334 := b270 seed (524286,15437334) (by decide)

def r271 : List (ℕ × ℕ) := [(524286,15490911)]
set_option maxRecDepth 250000 in
theorem b271 (seed : F 106954344 = 11802524) : Good 142081506 r271 := seal 142081506 524286 20480 15437334 r271 (by decide) (e270 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e271 (seed : F 106954344 = 11802524) : F 142605792 = 15490911 := b271 seed (524286,15490911) (by decide)

def r272 : List (ℕ × ℕ) := [(524286,15544805)]
set_option maxRecDepth 250000 in
theorem b272 (seed : F 106954344 = 11802524) : Good 142605792 r272 := seal 142605792 524286 20480 15490911 r272 (by decide) (e271 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e272 (seed : F 106954344 = 11802524) : F 143130078 = 15544805 := b272 seed (524286,15544805) (by decide)

def r273 : List (ℕ × ℕ) := [(524286,15598698)]
set_option maxRecDepth 250000 in
theorem b273 (seed : F 106954344 = 11802524) : Good 143130078 r273 := seal 143130078 524286 20480 15544805 r273 (by decide) (e272 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e273 (seed : F 106954344 = 11802524) : F 143654364 = 15598698 := b273 seed (524286,15598698) (by decide)

def r274 : List (ℕ × ℕ) := [(524286,15652419)]
set_option maxRecDepth 250000 in
theorem b274 (seed : F 106954344 = 11802524) : Good 143654364 r274 := seal 143654364 524286 20480 15598698 r274 (by decide) (e273 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e274 (seed : F 106954344 = 11802524) : F 144178650 = 15652419 := b274 seed (524286,15652419) (by decide)

def r275 : List (ℕ × ℕ) := [(524286,15706324)]
set_option maxRecDepth 250000 in
theorem b275 (seed : F 106954344 = 11802524) : Good 144178650 r275 := seal 144178650 524286 20480 15652419 r275 (by decide) (e274 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e275 (seed : F 106954344 = 11802524) : F 144702936 = 15706324 := b275 seed (524286,15706324) (by decide)

def r276 : List (ℕ × ℕ) := [(524286,15760110)]
set_option maxRecDepth 250000 in
theorem b276 (seed : F 106954344 = 11802524) : Good 144702936 r276 := seal 144702936 524286 20480 15706324 r276 (by decide) (e275 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e276 (seed : F 106954344 = 11802524) : F 145227222 = 15760110 := b276 seed (524286,15760110) (by decide)

def r277 : List (ℕ × ℕ) := [(524286,15813927)]
set_option maxRecDepth 250000 in
theorem b277 (seed : F 106954344 = 11802524) : Good 145227222 r277 := seal 145227222 524286 20480 15760110 r277 (by decide) (e276 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e277 (seed : F 106954344 = 11802524) : F 145751508 = 15813927 := b277 seed (524286,15813927) (by decide)

def r278 : List (ℕ × ℕ) := [(55844,15819633),(524286,15867866)]
set_option maxRecDepth 250000 in
theorem b278 (seed : F 106954344 = 11802524) : Good 145751508 r278 := seal 145751508 524286 20480 15813927 r278 (by decide) (e277 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e278 (seed : F 106954344 = 11802524) : F 146275794 = 15867866 := b278 seed (524286,15867866) (by decide)

def r279 : List (ℕ × ℕ) := [(524286,15921588)]
set_option maxRecDepth 250000 in
theorem b279 (seed : F 106954344 = 11802524) : Good 146275794 r279 := seal 146275794 524286 20480 15867866 r279 (by decide) (e278 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e279 (seed : F 106954344 = 11802524) : F 146800080 = 15921588 := b279 seed (524286,15921588) (by decide)

def r280 : List (ℕ × ℕ) := [(524286,15975503)]
set_option maxRecDepth 250000 in
theorem b280 (seed : F 106954344 = 11802524) : Good 146800080 r280 := seal 146800080 524286 20480 15921588 r280 (by decide) (e279 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e280 (seed : F 106954344 = 11802524) : F 147324366 = 15975503 := b280 seed (524286,15975503) (by decide)

def r281 : List (ℕ × ℕ) := [(524286,16029116)]
set_option maxRecDepth 250000 in
theorem b281 (seed : F 106954344 = 11802524) : Good 147324366 r281 := seal 147324366 524286 20480 15975503 r281 (by decide) (e280 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e281 (seed : F 106954344 = 11802524) : F 147848652 = 16029116 := b281 seed (524286,16029116) (by decide)

def r282 : List (ℕ × ℕ) := [(524286,16082927)]
set_option maxRecDepth 250000 in
theorem b282 (seed : F 106954344 = 11802524) : Good 147848652 r282 := seal 147848652 524286 20480 16029116 r282 (by decide) (e281 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e282 (seed : F 106954344 = 11802524) : F 148372938 = 16082927 := b282 seed (524286,16082927) (by decide)

def r283 : List (ℕ × ℕ) := [(524286,16136629)]
set_option maxRecDepth 250000 in
theorem b283 (seed : F 106954344 = 11802524) : Good 148372938 r283 := seal 148372938 524286 20480 16082927 r283 (by decide) (e282 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e283 (seed : F 106954344 = 11802524) : F 148897224 = 16136629 := b283 seed (524286,16136629) (by decide)

def r284 : List (ℕ × ℕ) := [(524286,16190291)]
set_option maxRecDepth 250000 in
theorem b284 (seed : F 106954344 = 11802524) : Good 148897224 r284 := seal 148897224 524286 20480 16136629 r284 (by decide) (e283 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e284 (seed : F 106954344 = 11802524) : F 149421510 = 16190291 := b284 seed (524286,16190291) (by decide)

def r285 : List (ℕ × ℕ) := [(524286,16244085)]
set_option maxRecDepth 250000 in
theorem b285 (seed : F 106954344 = 11802524) : Good 149421510 r285 := seal 149421510 524286 20480 16190291 r285 (by decide) (e284 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e285 (seed : F 106954344 = 11802524) : F 149945796 = 16244085 := b285 seed (524286,16244085) (by decide)

def r286 : List (ℕ × ℕ) := [(524286,16297903)]
set_option maxRecDepth 250000 in
theorem b286 (seed : F 106954344 = 11802524) : Good 149945796 r286 := seal 149945796 524286 20480 16244085 r286 (by decide) (e285 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e286 (seed : F 106954344 = 11802524) : F 150470082 = 16297903 := b286 seed (524286,16297903) (by decide)

def r287 : List (ℕ × ℕ) := [(524286,16351617)]
set_option maxRecDepth 250000 in
theorem b287 (seed : F 106954344 = 11802524) : Good 150470082 r287 := seal 150470082 524286 20480 16297903 r287 (by decide) (e286 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e287 (seed : F 106954344 = 11802524) : F 150994368 = 16351617 := b287 seed (524286,16351617) (by decide)

def r288 : List (ℕ × ℕ) := [(524286,16405208)]
set_option maxRecDepth 250000 in
theorem b288 (seed : F 106954344 = 11802524) : Good 150994368 r288 := seal 150994368 524286 20480 16351617 r288 (by decide) (e287 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e288 (seed : F 106954344 = 11802524) : F 151518654 = 16405208 := b288 seed (524286,16405208) (by decide)

def r289 : List (ℕ × ℕ) := [(524286,16458703)]
set_option maxRecDepth 250000 in
theorem b289 (seed : F 106954344 = 11802524) : Good 151518654 r289 := seal 151518654 524286 20480 16405208 r289 (by decide) (e288 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e289 (seed : F 106954344 = 11802524) : F 152042940 = 16458703 := b289 seed (524286,16458703) (by decide)

def r290 : List (ℕ × ℕ) := [(395545,16499383),(524286,16512617)]
set_option maxRecDepth 250000 in
theorem b290 (seed : F 106954344 = 11802524) : Good 152042940 r290 := seal 152042940 524286 20480 16458703 r290 (by decide) (e289 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e290 (seed : F 106954344 = 11802524) : F 152567226 = 16512617 := b290 seed (524286,16512617) (by decide)

def r291 : List (ℕ × ℕ) := [(524286,16566281)]
set_option maxRecDepth 250000 in
theorem b291 (seed : F 106954344 = 11802524) : Good 152567226 r291 := seal 152567226 524286 20480 16512617 r291 (by decide) (e290 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e291 (seed : F 106954344 = 11802524) : F 153091512 = 16566281 := b291 seed (524286,16566281) (by decide)

def r292 : List (ℕ × ℕ) := [(524286,16619995)]
set_option maxRecDepth 250000 in
theorem b292 (seed : F 106954344 = 11802524) : Good 153091512 r292 := seal 153091512 524286 20480 16566281 r292 (by decide) (e291 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e292 (seed : F 106954344 = 11802524) : F 153615798 = 16619995 := b292 seed (524286,16619995) (by decide)

def r293 : List (ℕ × ℕ) := [(524286,16673752)]
set_option maxRecDepth 250000 in
theorem b293 (seed : F 106954344 = 11802524) : Good 153615798 r293 := seal 153615798 524286 20480 16619995 r293 (by decide) (e292 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e293 (seed : F 106954344 = 11802524) : F 154140084 = 16673752 := b293 seed (524286,16673752) (by decide)

def r294 : List (ℕ × ℕ) := [(524286,16727464)]
set_option maxRecDepth 250000 in
theorem b294 (seed : F 106954344 = 11802524) : Good 154140084 r294 := seal 154140084 524286 20480 16673752 r294 (by decide) (e293 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e294 (seed : F 106954344 = 11802524) : F 154664370 = 16727464 := b294 seed (524286,16727464) (by decide)

def r295 : List (ℕ × ℕ) := [(524286,16781111)]
set_option maxRecDepth 250000 in
theorem b295 (seed : F 106954344 = 11802524) : Good 154664370 r295 := seal 154664370 524286 20480 16727464 r295 (by decide) (e294 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e295 (seed : F 106954344 = 11802524) : F 155188656 = 16781111 := b295 seed (524286,16781111) (by decide)

def r296 : List (ℕ × ℕ) := [(524286,16834572)]
set_option maxRecDepth 250000 in
theorem b296 (seed : F 106954344 = 11802524) : Good 155188656 r296 := seal 155188656 524286 20480 16781111 r296 (by decide) (e295 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e296 (seed : F 106954344 = 11802524) : F 155712942 = 16834572 := b296 seed (524286,16834572) (by decide)

def r297 : List (ℕ × ℕ) := [(524286,16888286)]
set_option maxRecDepth 250000 in
theorem b297 (seed : F 106954344 = 11802524) : Good 155712942 r297 := seal 155712942 524286 20480 16834572 r297 (by decide) (e296 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e297 (seed : F 106954344 = 11802524) : F 156237228 = 16888286 := b297 seed (524286,16888286) (by decide)

def r298 : List (ℕ × ℕ) := [(524286,16941846)]
set_option maxRecDepth 250000 in
theorem b298 (seed : F 106954344 = 11802524) : Good 156237228 r298 := seal 156237228 524286 20480 16888286 r298 (by decide) (e297 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e298 (seed : F 106954344 = 11802524) : F 156761514 = 16941846 := b298 seed (524286,16941846) (by decide)

def r299 : List (ℕ × ℕ) := [(524286,16995507)]
set_option maxRecDepth 250000 in
theorem b299 (seed : F 106954344 = 11802524) : Good 156761514 r299 := seal 156761514 524286 20480 16941846 r299 (by decide) (e298 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e299 (seed : F 106954344 = 11802524) : F 157285800 = 16995507 := b299 seed (524286,16995507) (by decide)

def r300 : List (ℕ × ℕ) := [(524286,17049033)]
set_option maxRecDepth 250000 in
theorem b300 (seed : F 106954344 = 11802524) : Good 157285800 r300 := seal 157285800 524286 20480 16995507 r300 (by decide) (e299 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e300 (seed : F 106954344 = 11802524) : F 157810086 = 17049033 := b300 seed (524286,17049033) (by decide)

def r301 : List (ℕ × ℕ) := [(524286,17102565)]
set_option maxRecDepth 250000 in
theorem b301 (seed : F 106954344 = 11802524) : Good 157810086 r301 := seal 157810086 524286 20480 17049033 r301 (by decide) (e300 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e301 (seed : F 106954344 = 11802524) : F 158334372 = 17102565 := b301 seed (524286,17102565) (by decide)

def r302 : List (ℕ × ℕ) := [(524286,17156120)]
set_option maxRecDepth 250000 in
theorem b302 (seed : F 106954344 = 11802524) : Good 158334372 r302 := seal 158334372 524286 20480 17102565 r302 (by decide) (e301 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e302 (seed : F 106954344 = 11802524) : F 158858658 = 17156120 := b302 seed (524286,17156120) (by decide)

def r303 : List (ℕ × ℕ) := [(37452,17159934),(524286,17209600)]
set_option maxRecDepth 250000 in
theorem b303 (seed : F 106954344 = 11802524) : Good 158858658 r303 := seal 158858658 524286 20480 17156120 r303 (by decide) (e302 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e303 (seed : F 106954344 = 11802524) : F 159382944 = 17209600 := b303 seed (524286,17209600) (by decide)

def r304 : List (ℕ × ℕ) := [(524286,17263030)]
set_option maxRecDepth 250000 in
theorem b304 (seed : F 106954344 = 11802524) : Good 159382944 r304 := seal 159382944 524286 20480 17209600 r304 (by decide) (e303 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e304 (seed : F 106954344 = 11802524) : F 159907230 = 17263030 := b304 seed (524286,17263030) (by decide)

def r305 : List (ℕ × ℕ) := [(524286,17316669)]
set_option maxRecDepth 250000 in
theorem b305 (seed : F 106954344 = 11802524) : Good 159907230 r305 := seal 159907230 524286 20480 17263030 r305 (by decide) (e304 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e305 (seed : F 106954344 = 11802524) : F 160431516 = 17316669 := b305 seed (524286,17316669) (by decide)

def r306 : List (ℕ × ℕ) := [(524286,17370019)]
set_option maxRecDepth 250000 in
theorem b306 (seed : F 106954344 = 11802524) : Good 160431516 r306 := seal 160431516 524286 20480 17316669 r306 (by decide) (e305 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e306 (seed : F 106954344 = 11802524) : F 160955802 = 17370019 := b306 seed (524286,17370019) (by decide)

def r307 : List (ℕ × ℕ) := [(524286,17423546)]
set_option maxRecDepth 250000 in
theorem b307 (seed : F 106954344 = 11802524) : Good 160955802 r307 := seal 160955802 524286 20480 17370019 r307 (by decide) (e306 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e307 (seed : F 106954344 = 11802524) : F 161480088 = 17423546 := b307 seed (524286,17423546) (by decide)

def r308 : List (ℕ × ℕ) := [(524286,17477161)]
set_option maxRecDepth 250000 in
theorem b308 (seed : F 106954344 = 11802524) : Good 161480088 r308 := seal 161480088 524286 20480 17423546 r308 (by decide) (e307 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e308 (seed : F 106954344 = 11802524) : F 162004374 = 17477161 := b308 seed (524286,17477161) (by decide)

def r309 : List (ℕ × ℕ) := [(524286,17530598)]
set_option maxRecDepth 250000 in
theorem b309 (seed : F 106954344 = 11802524) : Good 162004374 r309 := seal 162004374 524286 20480 17477161 r309 (by decide) (e308 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e309 (seed : F 106954344 = 11802524) : F 162528660 = 17530598 := b309 seed (524286,17530598) (by decide)

def r310 : List (ℕ × ℕ) := [(524286,17584123)]
set_option maxRecDepth 250000 in
theorem b310 (seed : F 106954344 = 11802524) : Good 162528660 r310 := seal 162528660 524286 20480 17530598 r310 (by decide) (e309 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e310 (seed : F 106954344 = 11802524) : F 163052946 = 17584123 := b310 seed (524286,17584123) (by decide)

def r311 : List (ℕ × ℕ) := [(524286,17637602)]
set_option maxRecDepth 250000 in
theorem b311 (seed : F 106954344 = 11802524) : Good 163052946 r311 := seal 163052946 524286 20480 17584123 r311 (by decide) (e310 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e311 (seed : F 106954344 = 11802524) : F 163577232 = 17637602 := b311 seed (524286,17637602) (by decide)

def r312 : List (ℕ × ℕ) := [(524286,17691126)]
set_option maxRecDepth 250000 in
theorem b312 (seed : F 106954344 = 11802524) : Good 163577232 r312 := seal 163577232 524286 20480 17637602 r312 (by decide) (e311 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e312 (seed : F 106954344 = 11802524) : F 164101518 = 17691126 := b312 seed (524286,17691126) (by decide)

def r313 : List (ℕ × ℕ) := [(524286,17744487)]
set_option maxRecDepth 250000 in
theorem b313 (seed : F 106954344 = 11802524) : Good 164101518 r313 := seal 164101518 524286 20480 17691126 r313 (by decide) (e312 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e313 (seed : F 106954344 = 11802524) : F 164625804 = 17744487 := b313 seed (524286,17744487) (by decide)

def r314 : List (ℕ × ℕ) := [(524286,17797932)]
set_option maxRecDepth 250000 in
theorem b314 (seed : F 106954344 = 11802524) : Good 164625804 r314 := seal 164625804 524286 20480 17744487 r314 (by decide) (e313 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e314 (seed : F 106954344 = 11802524) : F 165150090 = 17797932 := b314 seed (524286,17797932) (by decide)

def r315 : List (ℕ × ℕ) := [(21254,17800064),(524286,17851365)]
set_option maxRecDepth 250000 in
theorem b315 (seed : F 106954344 = 11802524) : Good 165150090 r315 := seal 165150090 524286 20480 17797932 r315 (by decide) (e314 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e315 (seed : F 106954344 = 11802524) : F 165674376 = 17851365 := b315 seed (524286,17851365) (by decide)

def r316 : List (ℕ × ℕ) := [(524286,17904678)]
set_option maxRecDepth 250000 in
theorem b316 (seed : F 106954344 = 11802524) : Good 165674376 r316 := seal 165674376 524286 20480 17851365 r316 (by decide) (e315 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e316 (seed : F 106954344 = 11802524) : F 166198662 = 17904678 := b316 seed (524286,17904678) (by decide)

def r317 : List (ℕ × ℕ) := [(524286,17958207)]
set_option maxRecDepth 250000 in
theorem b317 (seed : F 106954344 = 11802524) : Good 166198662 r317 := seal 166198662 524286 20480 17904678 r317 (by decide) (e316 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e317 (seed : F 106954344 = 11802524) : F 166722948 = 17958207 := b317 seed (524286,17958207) (by decide)

def r318 : List (ℕ × ℕ) := [(524286,18011598)]
set_option maxRecDepth 250000 in
theorem b318 (seed : F 106954344 = 11802524) : Good 166722948 r318 := seal 166722948 524286 20480 17958207 r318 (by decide) (e317 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e318 (seed : F 106954344 = 11802524) : F 167247234 = 18011598 := b318 seed (524286,18011598) (by decide)

def r319 : List (ℕ × ℕ) := [(524286,18065167)]
set_option maxRecDepth 250000 in
theorem b319 (seed : F 106954344 = 11802524) : Good 167247234 r319 := seal 167247234 524286 20480 18011598 r319 (by decide) (e318 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e319 (seed : F 106954344 = 11802524) : F 167771520 = 18065167 := b319 seed (524286,18065167) (by decide)

def r320 : List (ℕ × ℕ) := [(524286,18118455)]
set_option maxRecDepth 250000 in
theorem b320 (seed : F 106954344 = 11802524) : Good 167771520 r320 := seal 167771520 524286 20480 18065167 r320 (by decide) (e319 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e320 (seed : F 106954344 = 11802524) : F 168295806 = 18118455 := b320 seed (524286,18118455) (by decide)

def r321 : List (ℕ × ℕ) := [(524286,18171867)]
set_option maxRecDepth 250000 in
theorem b321 (seed : F 106954344 = 11802524) : Good 168295806 r321 := seal 168295806 524286 20480 18118455 r321 (by decide) (e320 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e321 (seed : F 106954344 = 11802524) : F 168820092 = 18171867 := b321 seed (524286,18171867) (by decide)

def r322 : List (ℕ × ℕ) := [(524286,18225106)]
set_option maxRecDepth 250000 in
theorem b322 (seed : F 106954344 = 11802524) : Good 168820092 r322 := seal 168820092 524286 20480 18171867 r322 (by decide) (e321 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e322 (seed : F 106954344 = 11802524) : F 169344378 = 18225106 := b322 seed (524286,18225106) (by decide)

def r323 : List (ℕ × ℕ) := [(524286,18278572)]
set_option maxRecDepth 250000 in
theorem b323 (seed : F 106954344 = 11802524) : Good 169344378 r323 := seal 169344378 524286 20480 18225106 r323 (by decide) (e322 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e323 (seed : F 106954344 = 11802524) : F 169868664 = 18278572 := b323 seed (524286,18278572) (by decide)

def r324 : List (ℕ × ℕ) := [(524286,18332085)]
set_option maxRecDepth 250000 in
theorem b324 (seed : F 106954344 = 11802524) : Good 169868664 r324 := seal 169868664 524286 20480 18278572 r324 (by decide) (e323 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e324 (seed : F 106954344 = 11802524) : F 170392950 = 18332085 := b324 seed (524286,18332085) (by decide)

def r325 : List (ℕ × ℕ) := [(524286,18385503)]
set_option maxRecDepth 250000 in
theorem b325 (seed : F 106954344 = 11802524) : Good 170392950 r325 := seal 170392950 524286 20480 18332085 r325 (by decide) (e324 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e325 (seed : F 106954344 = 11802524) : F 170917236 = 18385503 := b325 seed (524286,18385503) (by decide)

def r326 : List (ℕ × ℕ) := [(335343,18419642),(524286,18438746)]
set_option maxRecDepth 250000 in
theorem b326 (seed : F 106954344 = 11802524) : Good 170917236 r326 := seal 170917236 524286 20480 18385503 r326 (by decide) (e325 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e326 (seed : F 106954344 = 11802524) : F 171441522 = 18438746 := b326 seed (524286,18438746) (by decide)

def r327 : List (ℕ × ℕ) := [(524286,18492221)]
set_option maxRecDepth 250000 in
theorem b327 (seed : F 106954344 = 11802524) : Good 171441522 r327 := seal 171441522 524286 20480 18438746 r327 (by decide) (e326 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e327 (seed : F 106954344 = 11802524) : F 171965808 = 18492221 := b327 seed (524286,18492221) (by decide)

def r328 : List (ℕ × ℕ) := [(524286,18545613)]
set_option maxRecDepth 250000 in
theorem b328 (seed : F 106954344 = 11802524) : Good 171965808 r328 := seal 171965808 524286 20480 18492221 r328 (by decide) (e327 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e328 (seed : F 106954344 = 11802524) : F 172490094 = 18545613 := b328 seed (524286,18545613) (by decide)

def r329 : List (ℕ × ℕ) := [(524286,18598916)]
set_option maxRecDepth 250000 in
theorem b329 (seed : F 106954344 = 11802524) : Good 172490094 r329 := seal 172490094 524286 20480 18545613 r329 (by decide) (e328 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e329 (seed : F 106954344 = 11802524) : F 173014380 = 18598916 := b329 seed (524286,18598916) (by decide)

def r330 : List (ℕ × ℕ) := [(524286,18652227)]
set_option maxRecDepth 250000 in
theorem b330 (seed : F 106954344 = 11802524) : Good 173014380 r330 := seal 173014380 524286 20480 18598916 r330 (by decide) (e329 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e330 (seed : F 106954344 = 11802524) : F 173538666 = 18652227 := b330 seed (524286,18652227) (by decide)

def r331 : List (ℕ × ℕ) := [(524286,18705392)]
set_option maxRecDepth 250000 in
theorem b331 (seed : F 106954344 = 11802524) : Good 173538666 r331 := seal 173538666 524286 20480 18652227 r331 (by decide) (e330 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e331 (seed : F 106954344 = 11802524) : F 174062952 = 18705392 := b331 seed (524286,18705392) (by decide)

def r332 : List (ℕ × ℕ) := [(524286,18758648)]
set_option maxRecDepth 250000 in
theorem b332 (seed : F 106954344 = 11802524) : Good 174062952 r332 := seal 174062952 524286 20480 18705392 r332 (by decide) (e331 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e332 (seed : F 106954344 = 11802524) : F 174587238 = 18758648 := b332 seed (524286,18758648) (by decide)

def r333 : List (ℕ × ℕ) := [(524286,18812168)]
set_option maxRecDepth 250000 in
theorem b333 (seed : F 106954344 = 11802524) : Good 174587238 r333 := seal 174587238 524286 20480 18758648 r333 (by decide) (e332 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e333 (seed : F 106954344 = 11802524) : F 175111524 = 18812168 := b333 seed (524286,18812168) (by decide)

def r334 : List (ℕ × ℕ) := [(524286,18865468)]
set_option maxRecDepth 250000 in
theorem b334 (seed : F 106954344 = 11802524) : Good 175111524 r334 := seal 175111524 524286 20480 18812168 r334 (by decide) (e333 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e334 (seed : F 106954344 = 11802524) : F 175635810 = 18865468 := b334 seed (524286,18865468) (by decide)

def r335 : List (ℕ × ℕ) := [(524286,18918545)]
set_option maxRecDepth 250000 in
theorem b335 (seed : F 106954344 = 11802524) : Good 175635810 r335 := seal 175635810 524286 20480 18865468 r335 (by decide) (e334 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e335 (seed : F 106954344 = 11802524) : F 176160096 = 18918545 := b335 seed (524286,18918545) (by decide)

def r336 : List (ℕ × ℕ) := [(524286,18971934)]
set_option maxRecDepth 250000 in
theorem b336 (seed : F 106954344 = 11802524) : Good 176160096 r336 := seal 176160096 524286 20480 18918545 r336 (by decide) (e335 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e336 (seed : F 106954344 = 11802524) : F 176684382 = 18971934 := b336 seed (524286,18971934) (by decide)

def r337 : List (ℕ × ℕ) := [(454188,19018123),(524286,19025249)]
set_option maxRecDepth 250000 in
theorem b337 (seed : F 106954344 = 11802524) : Good 176684382 r337 := seal 176684382 524286 20480 18971934 r337 (by decide) (e336 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e337 (seed : F 106954344 = 11802524) : F 177208668 = 19025249 := b337 seed (524286,19025249) (by decide)

def r338 : List (ℕ × ℕ) := [(524286,19078511)]
set_option maxRecDepth 250000 in
theorem b338 (seed : F 106954344 = 11802524) : Good 177208668 r338 := seal 177208668 524286 20480 19025249 r338 (by decide) (e337 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e338 (seed : F 106954344 = 11802524) : F 177732954 = 19078511 := b338 seed (524286,19078511) (by decide)

set_option maxRecDepth 250000 in
theorem q18_46 (seed : F 106954344 = 11802524) : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b204 seed (145452,11817720) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_47 (seed : F 106954344 = 11802524) : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b205 seed (370389,11895976) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_48 (seed : F 106954344 = 11802524) : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b207 seed (26121,11969229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_49 (seed : F 106954344 = 11802524) : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b208 seed (161112,12037912) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_50 (seed : F 106954344 = 11802524) : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b209 seed (254973,12102240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_51 (seed : F 106954344 = 11802524) : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b210 seed (309639,12162341) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_52 (seed : F 106954344 = 11802524) : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b211 seed (326262,12218713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_53 (seed : F 106954344 = 11802524) : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b212 seed (309324,12271577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_54 (seed : F 106954344 = 11802524) : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b213 seed (260814,12321251) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_55 (seed : F 106954344 = 11802524) : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b214 seed (183594,12367753) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_56 (seed : F 106954344 = 11802524) : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b215 seed (77826,12411160) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_57 (seed : F 106954344 = 11802524) : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b215 seed (468489,12451815) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_58 (seed : F 106954344 = 11802524) : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b216 seed (310098,12489902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_59 (seed : F 106954344 = 11802524) : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b217 seed (128595,12525394) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_60 (seed : F 106954344 = 11802524) : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b217 seed (448023,12558576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_61 (seed : F 106954344 = 11802524) : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b218 seed (222375,12589712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_62 (seed : F 106954344 = 11802524) : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b218 seed (502599,12618707) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_63 (seed : F 106954344 = 11802524) : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b219 seed (239268,12645916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_64 (seed : F 106954344 = 11802524) : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b219 seed (484149,12671346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_65 (seed : F 106954344 = 11802524) : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b220 seed (188733,12695173) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_66 (seed : F 106954344 = 11802524) : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b220 seed (403176,12717528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_67 (seed : F 106954344 = 11802524) : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b221 seed (80085,12738372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_68 (seed : F 106954344 = 11802524) : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b221 seed (267681,12757818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_69 (seed : F 106954344 = 11802524) : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b221 seed (442695,12775908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_70 (seed : F 106954344 = 11802524) : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b222 seed (81219,12792900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_71 (seed : F 106954344 = 11802524) : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b222 seed (234147,12808652) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_72 (seed : F 106954344 = 11802524) : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b222 seed (375915,12823288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_73 (seed : F 106954344 = 11802524) : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b222 seed (507639,12836950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_74 (seed : F 106954344 = 11802524) : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b223 seed (106311,12849594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_75 (seed : F 106954344 = 11802524) : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b223 seed (220107,12861441) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_76 (seed : F 106954344 = 11802524) : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b223 seed (326730,12872459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_77 (seed : F 106954344 = 11802524) : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b223 seed (425892,12882748) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_78 (seed : F 106954344 = 11802524) : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b223 seed (518493,12892531) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_79 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b224 seed (82254,12901647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_80 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b224 seed (164298,12910144) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_81 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b224 seed (240771,12918171) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_82 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b224 seed (313014,12925629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_83 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b224 seed (380136,12932640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_84 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b224 seed (443235,12939105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_85 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b224 seed (501420,12945127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_86 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b225 seed (31332,12950743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_87 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b225 seed (81876,12956017) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_88 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b225 seed (129342,12960997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_89 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b225 seed (174162,12965640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_90 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b225 seed (215949,12969986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_91 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b225 seed (255063,12974005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_92 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b225 seed (291234,12977712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_93 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b225 seed (324597,12981233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_94 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b225 seed (356286,12984525) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_95 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b225 seed (385914,12987561) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_96 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b225 seed (413238,12990385) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_97 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b225 seed (438654,12993045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_98 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b225 seed (462594,12995564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_99 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b225 seed (485265,12997910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_100 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b225 seed (506379,13000114) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_101 (seed : F 106954344 = 11802524) : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b226 seed (1929,13002228) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_102 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b226 seed (20955,13004187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_103 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b226 seed (38586,13006038) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_104 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b226 seed (55245,13007743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_105 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b226 seed (70590,13009324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_106 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b226 seed (84819,13010826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_107 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b226 seed (98337,13012229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_108 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b226 seed (110964,13013550) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_109 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b226 seed (122853,13014794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_110 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b226 seed (134049,13015973) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_111 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b226 seed (144660,13017052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_112 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b226 seed (154371,13018055) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_113 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b226 seed (163398,13018986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_114 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b226 seed (171777,13019852) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_115 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b226 seed (179571,13020660) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_116 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b226 seed (186843,13021426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_117 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b226 seed (193737,13022157) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_118 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b226 seed (200316,13022798) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_119 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b226 seed (206085,13023405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_120 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b226 seed (211548,13023981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_121 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b226 seed (216732,13024540) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_122 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b226 seed (221763,13025054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_123 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b226 seed (226389,13025530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_124 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b226 seed (230673,13025983) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_125 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b226 seed (234750,13026387) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_126 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b226 seed (238386,13026755) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_127 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b226 seed (241698,13027102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_128 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b226 seed (244821,13027418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_129 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b226 seed (247665,13027717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_130 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b226 seed (250356,13027996) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_131 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b226 seed (252867,13028239) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_132 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b226 seed (255054,13028475) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_133 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b226 seed (257178,13028711) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_134 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b226 seed (259302,13028928) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_135 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b226 seed (261255,13029120) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_136 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b226 seed (262983,13029301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_137 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b226 seed (264612,13029470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_138 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b226 seed (266133,13029635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_139 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b226 seed (267618,13029785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_140 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b226 seed (268968,13029936) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_141 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b226 seed (270327,13030083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_142 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b226 seed (271650,13030227) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_143 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b226 seed (272946,13030361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_144 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b226 seed (274152,13030480) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_145 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b226 seed (275223,13030590) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_146 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b226 seed (276213,13030694) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_147 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b226 seed (277149,13030799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_148 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b226 seed (278094,13030897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_149 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b226 seed (278976,13030995) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_150 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b226 seed (279858,13031086) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_151 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b226 seed (280677,13031172) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_152 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b226 seed (281451,13031263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_153 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b226 seed (282270,13031351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_154 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b226 seed (283062,13031437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_155 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b226 seed (283836,13031518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_156 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b226 seed (284565,13031585) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_157 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b226 seed (285168,13031655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_158 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b226 seed (285798,13031721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_159 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b226 seed (286392,13031783) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_160 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b226 seed (286950,13031844) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_161 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b226 seed (287499,13031900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_162 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b226 seed (288003,13031958) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_163 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b226 seed (288525,13032012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_164 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b226 seed (289011,13032058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_165 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b226 seed (289425,13032100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_166 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b226 seed (289803,13032127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_167 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b226 seed (290046,13032152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_168 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b226 seed (290271,13032182) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_169 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b226 seed (290541,13032204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_170 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b226 seed (290739,13032220) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_171 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b226 seed (290883,13032234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_172 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b226 seed (291009,13032248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_173 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b226 seed (291135,13032260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_174 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b226 seed (291243,13032270) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_175 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b226 seed (291333,13032276) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_176 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b226 seed (291387,13032280) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_177 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b226 seed (291423,13032283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_178 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b226 seed (291450,13032288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_179 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b226 seed (291495,13032291) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_180 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b226 seed (291522,13032294) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_181 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b226 seed (291549,13032298) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_182 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b226 seed (291585,13032301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_183 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b226 seed (291612,13032303) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_184 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b226 seed (291630,13032305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_185 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b226 seed (291648,13032307) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_186 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b226 seed (291666,13032310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_187 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b226 seed (291693,13032314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_188 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b226 seed (291729,13032316) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_189 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b226 seed (291747,13032318) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_190 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b226 seed (291765,13032321) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_191 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b226 seed (291792,13032324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_192 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b226 seed (291819,13032330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_193 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b226 seed (291873,13032333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_194 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b226 seed (291900,13032337) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_195 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b226 seed (291936,13032342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_196 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b226 seed (291981,13032351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_197 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b226 seed (292062,13032361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_198 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b226 seed (292152,13032372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_199 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b226 seed (292251,13032383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_200 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b226 seed (292350,13032390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_201 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b226 seed (292413,13032397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_202 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b226 seed (292476,13032405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_203 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b226 seed (292548,13032415) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_204 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b226 seed (292638,13032426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_205 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b226 seed (292737,13032439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_206 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b226 seed (292854,13032453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_207 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b226 seed (292980,13032464) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_208 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b226 seed (293079,13032482) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_209 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b226 seed (293241,13032504) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_210 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b226 seed (293439,13032521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_211 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b226 seed (293592,13032536) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_212 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b226 seed (293727,13032554) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_213 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b226 seed (293889,13032572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_214 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b226 seed (294051,13032588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_215 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b226 seed (294195,13032609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_216 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b226 seed (294384,13032633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_217 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b226 seed (294600,13032664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_218 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b226 seed (294879,13032690) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_219 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b226 seed (295113,13032714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_220 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b226 seed (295329,13032731) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_221 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b226 seed (295482,13032746) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_222 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b226 seed (295617,13032758) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_223 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b226 seed (295725,13032774) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_224 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b226 seed (295869,13032784) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_225 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b226 seed (295959,13032799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_226 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b226 seed (296094,13032818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_227 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b226 seed (296265,13032833) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_228 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b226 seed (296400,13032847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_229 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b226 seed (296526,13032867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_230 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b226 seed (296706,13032884) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_231 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b226 seed (296859,13032897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_232 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b226 seed (296976,13032908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_233 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b226 seed (297075,13032915) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_234 (seed : F 106954344 = 11802524) : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b226 seed (297138,13032917) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_19 (seed : F 106954344 = 11802524) : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b210 seed (407648,12172628) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_20 (seed : F 106954344 = 11802524) : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b224 seed (351873,12929712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_21 (seed : F 106954344 = 11802524) : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (b238 seed (204167,13675015) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_22 (seed : F 106954344 = 11802524) : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (b251 seed (468828,14406131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_23 (seed : F 106954344 = 11802524) : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (b265 seed (74426,15121619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_24 (seed : F 106954344 = 11802524) : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (b278 seed (55844,15819633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_25 (seed : F 106954344 = 11802524) : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (b290 seed (395545,16499383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_26 (seed : F 106954344 = 11802524) : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (b303 seed (37452,17159934) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_27 (seed : F 106954344 = 11802524) : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (b315 seed (21254,17800064) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_28 (seed : F 106954344 = 11802524) : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (b326 seed (335343,18419642) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_29 (seed : F 106954344 = 11802524) : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (b337 seed (454188,19018123) (by decide)) (by decide)

theorem finishSeam (seed : F 106954344 = 11802524) : Nat.primeCounting' 355465908 = 19081210 :=
  read (n := 355465908) (e338 seed) (by decide)

end ForwardRanks854.Table

namespace W854.Interval
open W854.Forward ForwardRanks854.Table

theorem slope16 : 1868322 ≤ (step 16)^[0] 1868322 := le_rfl

theorem slope17 : 5439831 ≤ (step 17)^[0] 5439831 := le_rfl

def v18 : List ℕ := [11820420,11898676,11971929,12040612,12104940,12165041,12221413,12274277,12323951,12370453,12413860,12454515,12492602,12528094,12561276,12592412,12621407,12648616,12674046,12697873,12720228,12741072,12760518,12778608,12795600,12811352,12825988,12839650,12852294,12864141,12875159,12885448,12895231,12904347,12912844,12920871,12928329,12935340,12941805,12947827,12953443,12958717,12963697,12968340,12972686,12976705,12980412,12983933,12987225,12990261,12993085,12995745,12998264,13000610,13002814,13004928,13006887,13008738,13010443,13012024,13013526,13014929,13016250,13017494,13018673,13019752,13020755,13021686,13022552,13023360,13024126,13024857,13025498,13026105,13026681,13027240,13027754,13028230,13028683,13029087,13029455,13029802,13030118,13030417,13030696,13030939,13031175,13031411,13031628,13031820,13032001,13032170,13032335,13032485,13032636,13032783,13032927,13033061,13033180,13033290,13033394,13033499,13033597,13033695,13033786,13033872,13033963,13034051,13034137,13034218,13034285,13034355,13034421,13034483,13034544,13034600,13034658,13034712,13034758,13034800,13034827,13034852,13034882,13034904,13034920,13034934,13034948,13034960,13034970,13034976,13034980,13034983,13034988,13034991,13034994,13034998,13035001,13035003,13035005,13035007,13035010,13035014,13035016,13035018,13035021,13035024,13035030,13035033,13035037,13035042,13035051,13035061,13035072,13035083,13035090,13035097,13035105,13035115,13035126,13035139,13035153,13035164,13035182,13035204,13035221,13035236,13035254,13035272,13035288,13035309,13035333,13035364,13035390,13035414,13035431,13035446,13035458,13035474,13035484,13035499,13035518,13035533,13035547,13035567,13035584,13035597,13035608,13035615,13035617]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope18 (seed : F 106954344 = 11802524) : 13035617 ≤ (step 18)^[189] 11737173 := by
  have rows : AllRanks (requirements 18 11737173 v18) :=
    ⟨(q18_46 seed).ge, (q18_47 seed).ge, (q18_48 seed).ge, (q18_49 seed).ge, (q18_50 seed).ge, (q18_51 seed).ge, (q18_52 seed).ge, (q18_53 seed).ge, (q18_54 seed).ge, (q18_55 seed).ge, (q18_56 seed).ge, (q18_57 seed).ge, (q18_58 seed).ge, (q18_59 seed).ge, (q18_60 seed).ge, (q18_61 seed).ge, (q18_62 seed).ge, (q18_63 seed).ge, (q18_64 seed).ge, (q18_65 seed).ge, (q18_66 seed).ge, (q18_67 seed).ge, (q18_68 seed).ge, (q18_69 seed).ge, (q18_70 seed).ge, (q18_71 seed).ge, (q18_72 seed).ge, (q18_73 seed).ge, (q18_74 seed).ge, (q18_75 seed).ge, (q18_76 seed).ge, (q18_77 seed).ge, (q18_78 seed).ge, (q18_79 seed).ge, (q18_80 seed).ge, (q18_81 seed).ge, (q18_82 seed).ge, (q18_83 seed).ge, (q18_84 seed).ge, (q18_85 seed).ge, (q18_86 seed).ge, (q18_87 seed).ge, (q18_88 seed).ge, (q18_89 seed).ge, (q18_90 seed).ge, (q18_91 seed).ge, (q18_92 seed).ge, (q18_93 seed).ge, (q18_94 seed).ge, (q18_95 seed).ge, (q18_96 seed).ge, (q18_97 seed).ge, (q18_98 seed).ge, (q18_99 seed).ge, (q18_100 seed).ge, (q18_101 seed).ge, (q18_102 seed).ge, (q18_103 seed).ge, (q18_104 seed).ge, (q18_105 seed).ge, (q18_106 seed).ge, (q18_107 seed).ge, (q18_108 seed).ge, (q18_109 seed).ge, (q18_110 seed).ge, (q18_111 seed).ge, (q18_112 seed).ge, (q18_113 seed).ge, (q18_114 seed).ge, (q18_115 seed).ge, (q18_116 seed).ge, (q18_117 seed).ge, (q18_118 seed).ge, (q18_119 seed).ge, (q18_120 seed).ge, (q18_121 seed).ge, (q18_122 seed).ge, (q18_123 seed).ge, (q18_124 seed).ge, (q18_125 seed).ge, (q18_126 seed).ge, (q18_127 seed).ge, (q18_128 seed).ge, (q18_129 seed).ge, (q18_130 seed).ge, (q18_131 seed).ge, (q18_132 seed).ge, (q18_133 seed).ge, (q18_134 seed).ge, (q18_135 seed).ge, (q18_136 seed).ge, (q18_137 seed).ge, (q18_138 seed).ge, (q18_139 seed).ge, (q18_140 seed).ge, (q18_141 seed).ge, (q18_142 seed).ge, (q18_143 seed).ge, (q18_144 seed).ge, (q18_145 seed).ge, (q18_146 seed).ge, (q18_147 seed).ge, (q18_148 seed).ge, (q18_149 seed).ge, (q18_150 seed).ge, (q18_151 seed).ge, (q18_152 seed).ge, (q18_153 seed).ge, (q18_154 seed).ge, (q18_155 seed).ge, (q18_156 seed).ge, (q18_157 seed).ge, (q18_158 seed).ge, (q18_159 seed).ge, (q18_160 seed).ge, (q18_161 seed).ge, (q18_162 seed).ge, (q18_163 seed).ge, (q18_164 seed).ge, (q18_165 seed).ge, (q18_166 seed).ge, (q18_167 seed).ge, (q18_168 seed).ge, (q18_169 seed).ge, (q18_170 seed).ge, (q18_171 seed).ge, (q18_172 seed).ge, (q18_173 seed).ge, (q18_174 seed).ge, (q18_175 seed).ge, (q18_176 seed).ge, (q18_177 seed).ge, (q18_178 seed).ge, (q18_179 seed).ge, (q18_180 seed).ge, (q18_181 seed).ge, (q18_182 seed).ge, (q18_183 seed).ge, (q18_184 seed).ge, (q18_185 seed).ge, (q18_186 seed).ge, (q18_187 seed).ge, (q18_188 seed).ge, (q18_189 seed).ge, (q18_190 seed).ge, (q18_191 seed).ge, (q18_192 seed).ge, (q18_193 seed).ge, (q18_194 seed).ge, (q18_195 seed).ge, (q18_196 seed).ge, (q18_197 seed).ge, (q18_198 seed).ge, (q18_199 seed).ge, (q18_200 seed).ge, (q18_201 seed).ge, (q18_202 seed).ge, (q18_203 seed).ge, (q18_204 seed).ge, (q18_205 seed).ge, (q18_206 seed).ge, (q18_207 seed).ge, (q18_208 seed).ge, (q18_209 seed).ge, (q18_210 seed).ge, (q18_211 seed).ge, (q18_212 seed).ge, (q18_213 seed).ge, (q18_214 seed).ge, (q18_215 seed).ge, (q18_216 seed).ge, (q18_217 seed).ge, (q18_218 seed).ge, (q18_219 seed).ge, (q18_220 seed).ge, (q18_221 seed).ge, (q18_222 seed).ge, (q18_223 seed).ge, (q18_224 seed).ge, (q18_225 seed).ge, (q18_226 seed).ge, (q18_227 seed).ge, (q18_228 seed).ge, (q18_229 seed).ge, (q18_230 seed).ge, (q18_231 seed).ge, (q18_232 seed).ge, (q18_233 seed).ge, (q18_234 seed).ge, trivial⟩
  have good := fromRanks 18 v18 (a := 11737173) (by decide +kernel) (allRanks_sound rows)
  exact (show 13035617 ≤ lastFrom 11737173 v18 from by decide +kernel).trans
    (follow 18 v18 (a := 11737173) (start := 11737173) le_rfl good)

def v19 : List ℕ := [12175328,12932412,13677715,14408831,15124319,15822333,16502083,17162634,17802764,18422342,19020823]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 (seed : F 106954344 = 11802524) : 19020823 ≤ (step 19)^[11] 11408567 := by
  have rows : AllRanks (requirements 19 11408567 v19) :=
    ⟨(q19_19 seed).ge, (q19_20 seed).ge, (q19_21 seed).ge, (q19_22 seed).ge, (q19_23 seed).ge, (q19_24 seed).ge, (q19_25 seed).ge, (q19_26 seed).ge, (q19_27 seed).ge, (q19_28 seed).ge, (q19_29 seed).ge, trivial⟩
  have good := fromRanks 19 v19 (a := 11408567) (by decide +kernel) (allRanks_sound rows)
  exact (show 19020823 ≤ lastFrom 11408567 v19 from by decide +kernel).trans
    (follow 19 v19 (a := 11408567) (start := 11408567) le_rfl good)

end W854.Interval

open ForwardRanks854.Table W854.Interval in
/-- The rank seam and the trajectories through this sieve interval. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H2 := by
  intro previous
  have seed : F 106954344 = 11802524 := by
    have rank := read (n := 213908688) (i := 106954344) (c := F 106954344) rfl (by decide)
    omega
  refine ⟨finishSeam seed, ?_⟩
  intro k lo hi
  interval_cases k
  · exact slope16
  · exact slope17
  · exact slope18 seed
  · exact slope19 seed
