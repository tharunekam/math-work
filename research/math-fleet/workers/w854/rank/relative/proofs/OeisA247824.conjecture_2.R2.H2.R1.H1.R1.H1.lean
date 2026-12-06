import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Forward rank interval 1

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

def r0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]
set_option maxRecDepth 250000 in
theorem b0 (seed : F 0 = 0) : Good 0 r0 := seal 0 524286 24301 0 r0 (by decide) seed (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e0 (seed : F 0 = 0) : F 524286 = 79325 := b0 seed (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
set_option maxRecDepth 250000 in
theorem b1 (seed : F 0 = 0) : Good 524286 r1 := seal 524286 524286 2048 79325 r1 (by decide) (e0 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e1 (seed : F 0 = 0) : F 1048572 = 152912 := b1 seed (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849)]
set_option maxRecDepth 250000 in
theorem b2 (seed : F 0 = 0) : Good 1048572 r2 := seal 1048572 524286 2048 152912 r2 (by decide) (e1 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e2 (seed : F 0 = 0) : F 1572858 = 223849 := b2 seed (524286,223849) (by decide)

def r3 : List (ℕ × ℕ) := [(266038,259214),(351857,270587),(524286,293247)]
set_option maxRecDepth 250000 in
theorem b3 (seed : F 0 = 0) : Good 1572858 r3 := seal 1572858 524286 2048 223849 r3 (by decide) (e2 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e3 (seed : F 0 = 0) : F 2097144 = 293247 := b3 seed (524286,293247) (by decide)

def r4 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495)]
set_option maxRecDepth 250000 in
theorem b4 (seed : F 0 = 0) : Good 2097144 r4 := seal 2097144 524286 4096 293247 r4 (by decide) (e3 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e4 (seed : F 0 = 0) : F 2621430 = 361495 := b4 seed (524286,361495) (by decide)

def r5 : List (ℕ × ℕ) := [(131621,378497),(408996,414051),(524286,428801)]
set_option maxRecDepth 250000 in
theorem b5 (seed : F 0 = 0) : Good 2621430 r5 := seal 2621430 524286 4096 361495 r5 (by decide) (e4 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e5 (seed : F 0 = 0) : F 3145716 = 428801 := b5 seed (524286,428801) (by decide)

def r6 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477)]
set_option maxRecDepth 250000 in
theorem b6 (seed : F 0 = 0) : Good 3145716 r6 := seal 3145716 524286 4096 428801 r6 (by decide) (e5 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e6 (seed : F 0 = 0) : F 3670002 = 495477 := b6 seed (524286,495477) (by decide)

def r7 : List (ℕ × ℕ) := [(431153,549761),(524286,561461)]
set_option maxRecDepth 250000 in
theorem b7 (seed : F 0 = 0) : Good 3670002 r7 := seal 3670002 524286 4096 495477 r7 (by decide) (e6 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e7 (seed : F 0 = 0) : F 4194288 = 561461 := b7 seed (524286,561461) (by decide)

def r8 : List (ℕ × ℕ) := [(152253,580583),(368475,607542),(524286,626984)]
set_option maxRecDepth 250000 in
theorem b8 (seed : F 0 = 0) : Good 4194288 r8 := seal 4194288 524286 4096 561461 r8 (by decide) (e7 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e8 (seed : F 0 = 0) : F 4718574 = 626984 := b8 seed (524286,626984) (by decide)

def r9 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014)]
set_option maxRecDepth 250000 in
theorem b9 (seed : F 0 = 0) : Good 4718574 r9 := seal 4718574 524286 4096 626984 r9 (by decide) (e8 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e9 (seed : F 0 = 0) : F 5242860 = 692014 := b9 seed (524286,692014) (by decide)

def r10 : List (ℕ × ℕ) := [(241911,721957),(368418,737558),(519203,756056),(524286,756700)]
set_option maxRecDepth 250000 in
theorem b10 (seed : F 0 = 0) : Good 5242860 r10 := seal 5242860 524286 4096 692014 r10 (by decide) (e9 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e10 (seed : F 0 = 0) : F 5767146 = 756700 := b10 seed (524286,756700) (by decide)

def r11 : List (ℕ × ℕ) := [(173185,778032),(524286,821049)]
set_option maxRecDepth 250000 in
theorem b11 (seed : F 0 = 0) : Good 5767146 r11 := seal 5767146 524286 4096 756700 r11 (by decide) (e10 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e11 (seed : F 0 = 0) : F 6291432 = 821049 := b11 seed (524286,821049) (by decide)

def r12 : List (ℕ × ℕ) := [(97499,833041),(524286,884941)]
set_option maxRecDepth 250000 in
theorem b12 (seed : F 0 = 0) : Good 6291432 r12 := seal 6291432 524286 4096 821049 r12 (by decide) (e11 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e12 (seed : F 0 = 0) : F 6815718 = 884941 := b12 seed (524286,884941) (by decide)

def r13 : List (ℕ × ℕ) := [(13285,886567),(437865,938197),(441493,938634),(524286,948650)]
set_option maxRecDepth 250000 in
theorem b13 (seed : F 0 = 0) : Good 6815718 r13 := seal 6815718 524286 4096 884941 r13 (by decide) (e12 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e13 (seed : F 0 = 0) : F 7340004 = 948650 := b13 seed (524286,948650) (by decide)

def r14 : List (ℕ × ℕ) := [(333743,989022),(524286,1012032)]
set_option maxRecDepth 250000 in
theorem b14 (seed : F 0 = 0) : Good 7340004 r14 := seal 7340004 524286 4096 948650 r14 (by decide) (e13 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e14 (seed : F 0 = 0) : F 7864290 = 1012032 := b14 seed (524286,1012032) (by decide)

def r15 : List (ℕ × ℕ) := [(212561,1037655),(263271,1043763),(524286,1075168)]
set_option maxRecDepth 250000 in
theorem b15 (seed : F 0 = 0) : Good 7864290 r15 := seal 7864290 524286 4096 1012032 r15 (by decide) (e14 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e15 (seed : F 0 = 0) : F 8388576 = 1075168 := b15 seed (524286,1075168) (by decide)

def r16 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175)]
set_option maxRecDepth 250000 in
theorem b16 (seed : F 0 = 0) : Good 8388576 r16 := seal 8388576 524286 8192 1075168 r16 (by decide) (e15 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e16 (seed : F 0 = 0) : F 8912862 = 1138175 := b16 seed (524286,1138175) (by decide)

def r17 : List (ℕ × ℕ) := [(287749,1172591),(524286,1200863)]
set_option maxRecDepth 250000 in
theorem b17 (seed : F 0 = 0) : Good 8912862 r17 := seal 8912862 524286 8192 1138175 r17 (by decide) (e16 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e17 (seed : F 0 = 0) : F 9437148 = 1200863 := b17 seed (524286,1200863) (by decide)

def r18 : List (ℕ × ℕ) := [(108255,1213752),(437543,1252941),(524286,1263309)]
set_option maxRecDepth 250000 in
theorem b18 (seed : F 0 = 0) : Good 9437148 r18 := seal 9437148 524286 8192 1200863 r18 (by decide) (e17 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e18 (seed : F 0 = 0) : F 9961434 = 1263309 := b18 seed (524286,1263309) (by decide)

def r19 : List (ℕ × ℕ) := [(226769,1290264),(427349,1314108),(524286,1325528)]
set_option maxRecDepth 250000 in
theorem b19 (seed : F 0 = 0) : Good 9961434 r19 := seal 9961434 524286 8192 1263309 r19 (by decide) (e18 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e19 (seed : F 0 = 0) : F 10485720 = 1325528 := b19 seed (524286,1325528) (by decide)

def r20 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735)]
set_option maxRecDepth 250000 in
theorem b20 (seed : F 0 = 0) : Good 10485720 r20 := seal 10485720 524286 8192 1325528 r20 (by decide) (e19 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e20 (seed : F 0 = 0) : F 11010006 = 1387735 := b20 seed (524286,1387735) (by decide)

def r21 : List (ℕ × ℕ) := [(28589,1391148),(283853,1421189),(524181,1449598),(524286,1449611)]
set_option maxRecDepth 250000 in
theorem b21 (seed : F 0 = 0) : Good 11010006 r21 := seal 11010006 524286 8192 1387735 r21 (by decide) (e20 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e21 (seed : F 0 = 0) : F 11534292 = 1449611 := b21 seed (524286,1449611) (by decide)

def r22 : List (ℕ × ℕ) := [(227167,1476358),(441247,1501549),(462733,1504069),(524286,1511319)]
set_option maxRecDepth 250000 in
theorem b22 (seed : F 0 = 0) : Good 11534292 r22 := seal 11534292 524286 8192 1449611 r22 (by decide) (e21 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e22 (seed : F 0 = 0) : F 12058578 = 1511319 := b22 seed (524286,1511319) (by decide)

def r23 : List (ℕ × ℕ) := [(118489,1525314),(308609,1547708),(332018,1550468),(487761,1568682),(524286,1572957)]
set_option maxRecDepth 250000 in
theorem b23 (seed : F 0 = 0) : Good 12058578 r23 := seal 12058578 524286 8192 1511319 r23 (by decide) (e22 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e23 (seed : F 0 = 0) : F 12582864 = 1572957 := b23 seed (524286,1572957) (by decide)

def r24 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
set_option maxRecDepth 250000 in
theorem b24 (seed : F 0 = 0) : Good 12582864 r24 := seal 12582864 524286 8192 1572957 r24 (by decide) (e23 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e24 (seed : F 0 = 0) : F 13107150 = 1634349 := b24 seed (524286,1634349) (by decide)

def r25 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715)]
set_option maxRecDepth 250000 in
theorem b25 (seed : F 0 = 0) : Good 13107150 r25 := seal 13107150 524286 8192 1634349 r25 (by decide) (e24 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e25 (seed : F 0 = 0) : F 13631436 = 1695715 := b25 seed (524286,1695715) (by decide)

def r26 : List (ℕ × ℕ) := [(93623,1706648),(186423,1717509),(212529,1720515),(273311,1727637),(354335,1737100),(430039,1745897),(500415,1754116),(524286,1756945)]
set_option maxRecDepth 250000 in
theorem b26 (seed : F 0 = 0) : Good 13631436 r26 := seal 13631436 524286 8192 1695715 r26 (by decide) (e25 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e26 (seed : F 0 = 0) : F 14155722 = 1756945 := b26 seed (524286,1756945) (by decide)

def r27 : List (ℕ × ℕ) := [(41881,1761794),(103305,1768975),(160753,1775674),(214345,1781902),(264169,1787641),(310081,1793021),(353121,1798005),(392993,1802624),(429945,1806890),(464073,1810823),(495537,1814541),(524286,1817940)]
set_option maxRecDepth 250000 in
theorem b27 (seed : F 0 = 0) : Good 14155722 r27 := seal 14155722 524286 8192 1756945 r27 (by decide) (e26 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e27 (seed : F 0 = 0) : F 14680008 = 1817940 := b27 seed (524286,1817940) (by decide)

def r28 : List (ℕ × ℕ) := [(995,1818058),(29131,1821287),(54963,1824240),(78587,1826994),(100619,1829558),(121131,1831957),(140323,1834178),(158091,1836260),(174747,1838208),(190331,1840060),(205147,1841709),(218339,1843230),(230507,1844631),(241715,1845937),(252163,1847196),(262235,1848384),(271739,1849502),(280683,1850535),(288947,1851509),(296739,1852452),(304283,1853313),(311171,1854111),(317555,1854874),(323659,1855594),(329419,1856283),(334931,1856921),(340035,1857512),(344763,1858065),(349187,1858572),(353243,1859051),(357075,1859495),(360627,1859923),(364051,1860346),(367435,1860734),(370539,1861084),(373339,1861397),(375843,1861685),(378147,1861938),(380171,1862192),(382203,1862413),(383971,1862629),(385699,1862841),(387395,1863044),(389019,1863233),(390531,1863400),(391867,1863575),(393267,1863745),(394627,1863910),(395947,1864054),(397099,1864183),(398131,1864299),(399059,1864418),(400011,1864521),(400835,1864607),(401523,1864683),(402131,1864750),(402667,1864806),(403115,1864854),(403499,1864901),(403875,1864946),(404235,1864985),(404547,1865012),(404763,1865044),(405019,1865077),(405283,1865108),(405531,1865135),(405747,1865162),(405963,1865187),(406163,1865215),(406387,1865245),(406627,1865262),(406763,1865277),(406883,1865295),(407027,1865315),(407187,1865334),(407339,1865353),(407491,1865367),(407603,1865380),(407707,1865392),(407803,1865400),(407867,1865408),(407931,1865416),(407995,1865425),(408067,1865436),(408155,1865443),(408211,1865453),(408291,1865465),(408387,1865477),(408483,1865484),(408539,1865491),(408595,1865496),(408635,1865502),(408683,1865506),(408715,1865510),(408747,1865518),(408811,1865528),(408891,1865537),(408963,1865545),(409027,1865553),(409091,1865556),(409115,1865558),(409131,1865560),(409147,1865562),(409163,1865564),(409179,1865566),(409195,1865568),(409211,1865571),(409235,1865576),(409275,1865581),(409315,1865586),(409355,1865592),(409403,1865599),(409459,1865605),(409507,1865609),(409539,1865611),(409555,1865613),(409571,1865616),(409595,1865619),(409619,1865620),(409627,1865621),(409635,1865622),(524286,1879012)]
set_option maxRecDepth 250000 in
theorem b28 (seed : F 0 = 0) : Good 14680008 r28 := seal 14680008 524286 8192 1817940 r28 (by decide) (e27 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e28 (seed : F 0 = 0) : F 15204294 = 1879012 := b28 seed (524286,1879012) (by decide)

def r29 : List (ℕ × ℕ) := [(16926,1880891),(524286,1939679)]
set_option maxRecDepth 250000 in
theorem b29 (seed : F 0 = 0) : Good 15204294 r29 := seal 15204294 524286 8192 1879012 r29 (by decide) (e28 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e29 (seed : F 0 = 0) : F 15728580 = 1939679 := b29 seed (524286,1939679) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,2000385)]
set_option maxRecDepth 250000 in
theorem b30 (seed : F 0 = 0) : Good 15728580 r30 := seal 15728580 524286 8192 1939679 r30 (by decide) (e29 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e30 (seed : F 0 = 0) : F 16252866 = 2000385 := b30 seed (524286,2000385) (by decide)

def r31 : List (ℕ × ℕ) := [(524286,2060984)]
set_option maxRecDepth 250000 in
theorem b31 (seed : F 0 = 0) : Good 16252866 r31 := seal 16252866 524286 8192 2000385 r31 (by decide) (e30 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e31 (seed : F 0 = 0) : F 16777152 = 2060984 := b31 seed (524286,2060984) (by decide)

def r32 : List (ℕ × ℕ) := [(37529,2065290),(104265,2073026),(197022,2083732),(524286,2121262)]
set_option maxRecDepth 250000 in
theorem b32 (seed : F 0 = 0) : Good 16777152 r32 := seal 16777152 524286 8192 2060984 r32 (by decide) (e31 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e32 (seed : F 0 = 0) : F 17301438 = 2121262 := b32 seed (524286,2121262) (by decide)

def r33 : List (ℕ × ℕ) := [(524286,2181545)]
set_option maxRecDepth 250000 in
theorem b33 (seed : F 0 = 0) : Good 17301438 r33 := seal 17301438 524286 8192 2121262 r33 (by decide) (e32 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e33 (seed : F 0 = 0) : F 17825724 = 2181545 := b33 seed (524286,2181545) (by decide)

def r34 : List (ℕ × ℕ) := [(524286,2241774)]
set_option maxRecDepth 250000 in
theorem b34 (seed : F 0 = 0) : Good 17825724 r34 := seal 17825724 524286 8192 2181545 r34 (by decide) (e33 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e34 (seed : F 0 = 0) : F 18350010 = 2241774 := b34 seed (524286,2241774) (by decide)

def r35 : List (ℕ × ℕ) := [(32062,2245457),(524286,2301947)]
set_option maxRecDepth 250000 in
theorem b35 (seed : F 0 = 0) : Good 18350010 r35 := seal 18350010 524286 8192 2241774 r35 (by decide) (e34 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e35 (seed : F 0 = 0) : F 18874296 = 2301947 := b35 seed (524286,2301947) (by decide)

def r36 : List (ℕ × ℕ) := [(524286,2362082)]
set_option maxRecDepth 250000 in
theorem b36 (seed : F 0 = 0) : Good 18874296 r36 := seal 18874296 524286 8192 2301947 r36 (by decide) (e35 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e36 (seed : F 0 = 0) : F 19398582 = 2362082 := b36 seed (524286,2362082) (by decide)

def r37 : List (ℕ × ℕ) := [(514910,2421123),(524286,2422195)]
set_option maxRecDepth 250000 in
theorem b37 (seed : F 0 = 0) : Good 19398582 r37 := seal 19398582 524286 8192 2362082 r37 (by decide) (e36 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e37 (seed : F 0 = 0) : F 19922868 = 2422195 := b37 seed (524286,2422195) (by decide)

def r38 : List (ℕ × ℕ) := [(320259,2458763),(524286,2482062)]
set_option maxRecDepth 250000 in
theorem b38 (seed : F 0 = 0) : Good 19922868 r38 := seal 19922868 524286 8192 2422195 r38 (by decide) (e37 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e38 (seed : F 0 = 0) : F 20447154 = 2482062 := b38 seed (524286,2482062) (by decide)

def r39 : List (ℕ × ℕ) := [(524286,2541694)]
set_option maxRecDepth 250000 in
theorem b39 (seed : F 0 = 0) : Good 20447154 r39 := seal 20447154 524286 8192 2482062 r39 (by decide) (e38 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e39 (seed : F 0 = 0) : F 20971440 = 2541694 := b39 seed (524286,2541694) (by decide)

def r40 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343)]
set_option maxRecDepth 250000 in
theorem b40 (seed : F 0 = 0) : Good 20971440 r40 := seal 20971440 524286 8192 2541694 r40 (by decide) (e39 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e40 (seed : F 0 = 0) : F 21495726 = 2601343 := b40 seed (524286,2601343) (by decide)

def r41 : List (ℕ × ℕ) := [(349992,2641125),(524286,2660947)]
set_option maxRecDepth 250000 in
theorem b41 (seed : F 0 = 0) : Good 21495726 r41 := seal 21495726 524286 8192 2601343 r41 (by decide) (e40 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e41 (seed : F 0 = 0) : F 22020012 = 2660947 := b41 seed (524286,2660947) (by decide)

def r42 : List (ℕ × ℕ) := [(524286,2720557)]
set_option maxRecDepth 250000 in
theorem b42 (seed : F 0 = 0) : Good 22020012 r42 := seal 22020012 524286 8192 2660947 r42 (by decide) (e41 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e42 (seed : F 0 = 0) : F 22544298 = 2720557 := b42 seed (524286,2720557) (by decide)

def r43 : List (ℕ × ℕ) := [(308944,2755710),(524286,2780095)]
set_option maxRecDepth 250000 in
theorem b43 (seed : F 0 = 0) : Good 22544298 r43 := seal 22544298 524286 8192 2720557 r43 (by decide) (e42 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e43 (seed : F 0 = 0) : F 23068584 = 2780095 := b43 seed (524286,2780095) (by decide)

def r44 : List (ℕ × ℕ) := [(524286,2839484)]
set_option maxRecDepth 250000 in
theorem b44 (seed : F 0 = 0) : Good 23068584 r44 := seal 23068584 524286 8192 2780095 r44 (by decide) (e43 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e44 (seed : F 0 = 0) : F 23592870 = 2839484 := b44 seed (524286,2839484) (by decide)

def r45 : List (ℕ × ℕ) := [(25536,2842361),(524286,2898602)]
set_option maxRecDepth 250000 in
theorem b45 (seed : F 0 = 0) : Good 23592870 r45 := seal 23592870 524286 8192 2839484 r45 (by decide) (e44 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e45 (seed : F 0 = 0) : F 24117156 = 2898602 := b45 seed (524286,2898602) (by decide)

def r46 : List (ℕ × ℕ) := [(133486,2913717),(524286,2957829)]
set_option maxRecDepth 250000 in
theorem b46 (seed : F 0 = 0) : Good 24117156 r46 := seal 24117156 524286 8192 2898602 r46 (by decide) (e45 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e46 (seed : F 0 = 0) : F 24641442 = 2957829 := b46 seed (524286,2957829) (by decide)

def r47 : List (ℕ × ℕ) := [(524286,3017109)]
set_option maxRecDepth 250000 in
theorem b47 (seed : F 0 = 0) : Good 24641442 r47 := seal 24641442 524286 8192 2957829 r47 (by decide) (e46 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e47 (seed : F 0 = 0) : F 25165728 = 3017109 := b47 seed (524286,3017109) (by decide)

def r48 : List (ℕ × ℕ) := [(427974,3065309),(524286,3076191)]
set_option maxRecDepth 250000 in
theorem b48 (seed : F 0 = 0) : Good 25165728 r48 := seal 25165728 524286 8192 3017109 r48 (by decide) (e47 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e48 (seed : F 0 = 0) : F 25690014 = 3076191 := b48 seed (524286,3076191) (by decide)

def r49 : List (ℕ × ℕ) := [(524286,3135202)]
set_option maxRecDepth 250000 in
theorem b49 (seed : F 0 = 0) : Good 25690014 r49 := seal 25690014 524286 8192 3076191 r49 (by decide) (e48 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e49 (seed : F 0 = 0) : F 26214300 = 3135202 := b49 seed (524286,3135202) (by decide)

def r50 : List (ℕ × ℕ) := [(524286,3194166)]
set_option maxRecDepth 250000 in
theorem b50 (seed : F 0 = 0) : Good 26214300 r50 := seal 26214300 524286 8192 3135202 r50 (by decide) (e49 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e50 (seed : F 0 = 0) : F 26738586 = 3194166 := b50 seed (524286,3194166) (by decide)

def r51 : List (ℕ × ℕ) := [(143648,3210262),(332202,3231448),(504073,3250630),(524286,3252896)]
set_option maxRecDepth 250000 in
theorem b51 (seed : F 0 = 0) : Good 26738586 r51 := seal 26738586 524286 8192 3194166 r51 (by decide) (e50 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e51 (seed : F 0 = 0) : F 27262872 = 3252896 := b51 seed (524286,3252896) (by decide)

def r52 : List (ℕ × ℕ) := [(524286,3311699)]
set_option maxRecDepth 250000 in
theorem b52 (seed : F 0 = 0) : Good 27262872 r52 := seal 27262872 524286 8192 3252896 r52 (by decide) (e51 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e52 (seed : F 0 = 0) : F 27787158 = 3311699 := b52 seed (524286,3311699) (by decide)

def r53 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533)]
set_option maxRecDepth 250000 in
theorem b53 (seed : F 0 = 0) : Good 27787158 r53 := seal 27787158 524286 8192 3311699 r53 (by decide) (e52 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e53 (seed : F 0 = 0) : F 28311444 = 3370533 := b53 seed (524286,3370533) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,3429368)]
set_option maxRecDepth 250000 in
theorem b54 (seed : F 0 = 0) : Good 28311444 r54 := seal 28311444 524286 8192 3370533 r54 (by decide) (e53 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e54 (seed : F 0 = 0) : F 28835730 = 3429368 := b54 seed (524286,3429368) (by decide)

def r55 : List (ℕ × ℕ) := [(454010,3480088),(524286,3487941)]
set_option maxRecDepth 250000 in
theorem b55 (seed : F 0 = 0) : Good 28835730 r55 := seal 28835730 524286 8192 3429368 r55 (by decide) (e54 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e55 (seed : F 0 = 0) : F 29360016 = 3487941 := b55 seed (524286,3487941) (by decide)

def r56 : List (ℕ × ℕ) := [(524286,3546473)]
set_option maxRecDepth 250000 in
theorem b56 (seed : F 0 = 0) : Good 29360016 r56 := seal 29360016 524286 8192 3487941 r56 (by decide) (e55 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e56 (seed : F 0 = 0) : F 29884302 = 3546473 := b56 seed (524286,3546473) (by decide)

def r57 : List (ℕ × ℕ) := [(523553,3604998),(524286,3605076)]
set_option maxRecDepth 250000 in
theorem b57 (seed : F 0 = 0) : Good 29884302 r57 := seal 29884302 524286 8192 3546473 r57 (by decide) (e56 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e57 (seed : F 0 = 0) : F 30408588 = 3605076 := b57 seed (524286,3605076) (by decide)

def r58 : List (ℕ × ℕ) := [(163983,3623389),(524286,3663427)]
set_option maxRecDepth 250000 in
theorem b58 (seed : F 0 = 0) : Good 30408588 r58 := seal 30408588 524286 8192 3605076 r58 (by decide) (e57 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e58 (seed : F 0 = 0) : F 30932874 = 3663427 := b58 seed (524286,3663427) (by decide)

def r59 : List (ℕ × ℕ) := [(524286,3721869)]
set_option maxRecDepth 250000 in
theorem b59 (seed : F 0 = 0) : Good 30932874 r59 := seal 30932874 524286 8192 3663427 r59 (by decide) (e58 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e59 (seed : F 0 = 0) : F 31457160 = 3721869 := b59 seed (524286,3721869) (by decide)

def r60 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329)]
set_option maxRecDepth 250000 in
theorem b60 (seed : F 0 = 0) : Good 31457160 r60 := seal 31457160 524286 8192 3721869 r60 (by decide) (e59 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e60 (seed : F 0 = 0) : F 31981446 = 3780329 := b60 seed (524286,3780329) (by decide)

def r61 : List (ℕ × ℕ) := [(493150,3835033),(524286,3838484)]
set_option maxRecDepth 250000 in
theorem b61 (seed : F 0 = 0) : Good 31981446 r61 := seal 31981446 524286 8192 3780329 r61 (by decide) (e60 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e61 (seed : F 0 = 0) : F 32505732 = 3838484 := b61 seed (524286,3838484) (by decide)

def r62 : List (ℕ × ℕ) := [(524286,3896796)]
set_option maxRecDepth 250000 in
theorem b62 (seed : F 0 = 0) : Good 32505732 r62 := seal 32505732 524286 8192 3838484 r62 (by decide) (e61 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e62 (seed : F 0 = 0) : F 33030018 = 3896796 := b62 seed (524286,3896796) (by decide)

def r63 : List (ℕ × ℕ) := [(2938,3897142),(394870,3940713),(524286,3955092)]
set_option maxRecDepth 250000 in
theorem b63 (seed : F 0 = 0) : Good 33030018 r63 := seal 33030018 524286 8192 3896796 r63 (by decide) (e62 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e63 (seed : F 0 = 0) : F 33554304 = 3955092 := b63 seed (524286,3955092) (by decide)

def r64 : List (ℕ × ℕ) := [(524286,4013328)]
set_option maxRecDepth 250000 in
theorem b64 (seed : F 0 = 0) : Good 33554304 r64 := seal 33554304 524286 12288 3955092 r64 (by decide) (e63 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e64 (seed : F 0 = 0) : F 34078590 = 4013328 := b64 seed (524286,4013328) (by decide)

def r65 : List (ℕ × ℕ) := [(21450,4015700),(244578,4040390),(524286,4071329)]
set_option maxRecDepth 250000 in
theorem b65 (seed : F 0 = 0) : Good 34078590 r65 := seal 34078590 524286 12288 4013328 r65 (by decide) (e64 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e65 (seed : F 0 = 0) : F 34602876 = 4071329 := b65 seed (524286,4071329) (by decide)

def r66 : List (ℕ × ℕ) := [(524286,4129445)]
set_option maxRecDepth 250000 in
theorem b66 (seed : F 0 = 0) : Good 34602876 r66 := seal 34602876 524286 12288 4071329 r66 (by decide) (e65 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e66 (seed : F 0 = 0) : F 35127162 = 4129445 := b66 seed (524286,4129445) (by decide)

def r67 : List (ℕ × ℕ) := [(43260,4134242),(524286,4187438)]
set_option maxRecDepth 250000 in
theorem b67 (seed : F 0 = 0) : Good 35127162 r67 := seal 35127162 524286 12288 4129445 r67 (by decide) (e66 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e67 (seed : F 0 = 0) : F 35651448 = 4187438 := b67 seed (524286,4187438) (by decide)

def r68 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556)]
set_option maxRecDepth 250000 in
theorem b68 (seed : F 0 = 0) : Good 35651448 r68 := seal 35651448 524286 12288 4187438 r68 (by decide) (e67 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e68 (seed : F 0 = 0) : F 36175734 = 4245556 := b68 seed (524286,4245556) (by decide)

def r69 : List (ℕ × ℕ) := [(524286,4303427)]
set_option maxRecDepth 250000 in
theorem b69 (seed : F 0 = 0) : Good 36175734 r69 := seal 36175734 524286 12288 4245556 r69 (by decide) (e68 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e69 (seed : F 0 = 0) : F 36700020 = 4303427 := b69 seed (524286,4303427) (by decide)

def r70 : List (ℕ × ℕ) := [(18303,4305404),(524286,4361229)]
set_option maxRecDepth 250000 in
theorem b70 (seed : F 0 = 0) : Good 36700020 r70 := seal 36700020 524286 12288 4303427 r70 (by decide) (e69 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e70 (seed : F 0 = 0) : F 37224306 = 4361229 := b70 seed (524286,4361229) (by decide)

def r71 : List (ℕ × ℕ) := [(198735,4383125),(406533,4406072),(524286,4419102)]
set_option maxRecDepth 250000 in
theorem b71 (seed : F 0 = 0) : Good 37224306 r71 := seal 37224306 524286 12288 4361229 r71 (by decide) (e70 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e71 (seed : F 0 = 0) : F 37748592 = 4419102 := b71 seed (524286,4419102) (by decide)

def r72 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865)]
set_option maxRecDepth 250000 in
theorem b72 (seed : F 0 = 0) : Good 37748592 r72 := seal 37748592 524286 12288 4419102 r72 (by decide) (e71 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e72 (seed : F 0 = 0) : F 38272878 = 4476865 := b72 seed (524286,4476865) (by decide)

def r73 : List (ℕ × ℕ) := [(431173,4524314),(524286,4534562)]
set_option maxRecDepth 250000 in
theorem b73 (seed : F 0 = 0) : Good 38272878 r73 := seal 38272878 524286 12288 4476865 r73 (by decide) (e72 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e73 (seed : F 0 = 0) : F 38797164 = 4534562 := b73 seed (524286,4534562) (by decide)

def r74 : List (ℕ × ℕ) := [(377656,4576011),(486612,4587988),(524286,4592117)]
set_option maxRecDepth 250000 in
theorem b74 (seed : F 0 = 0) : Good 38797164 r74 := seal 38797164 524286 12288 4534562 r74 (by decide) (e73 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e74 (seed : F 0 = 0) : F 39321450 = 4592117 := b74 seed (524286,4592117) (by decide)

def r75 : List (ℕ × ℕ) := [(503555,4647520),(524286,4649771)]
set_option maxRecDepth 250000 in
theorem b75 (seed : F 0 = 0) : Good 39321450 r75 := seal 39321450 524286 12288 4592117 r75 (by decide) (e74 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e75 (seed : F 0 = 0) : F 39845736 = 4649771 := b75 seed (524286,4649771) (by decide)

def r76 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349)]
set_option maxRecDepth 250000 in
theorem b76 (seed : F 0 = 0) : Good 39845736 r76 := seal 39845736 524286 12288 4649771 r76 (by decide) (e75 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e76 (seed : F 0 = 0) : F 40370022 = 4707349 := b76 seed (524286,4707349) (by decide)

def r77 : List (ℕ × ℕ) := [(433265,4755110),(524286,4765088)]
set_option maxRecDepth 250000 in
theorem b77 (seed : F 0 = 0) : Good 40370022 r77 := seal 40370022 524286 12288 4707349 r77 (by decide) (e76 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e77 (seed : F 0 = 0) : F 40894308 = 4765088 := b77 seed (524286,4765088) (by decide)

def r78 : List (ℕ × ℕ) := [(249879,4792474),(351234,4803602),(524286,4822660)]
set_option maxRecDepth 250000 in
theorem b78 (seed : F 0 = 0) : Good 40894308 r78 := seal 40894308 524286 12288 4765088 r78 (by decide) (e77 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e78 (seed : F 0 = 0) : F 41418594 = 4822660 := b78 seed (524286,4822660) (by decide)

def r79 : List (ℕ × ℕ) := [(239130,4848793),(524286,4880089)]
set_option maxRecDepth 250000 in
theorem b79 (seed : F 0 = 0) : Good 41418594 r79 := seal 41418594 524286 12288 4822660 r79 (by decide) (e78 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e79 (seed : F 0 = 0) : F 41942880 = 4880089 := b79 seed (524286,4880089) (by decide)

def r80 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
set_option maxRecDepth 250000 in
theorem b80 (seed : F 0 = 0) : Good 41942880 r80 := seal 41942880 524286 12288 4880089 r80 (by decide) (e79 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e80 (seed : F 0 = 0) : F 42467166 = 4937398 := b80 seed (524286,4937398) (by decide)

def r81 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851)]
set_option maxRecDepth 250000 in
theorem b81 (seed : F 0 = 0) : Good 42467166 r81 := seal 42467166 524286 12288 4937398 r81 (by decide) (e80 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e81 (seed : F 0 = 0) : F 42991452 = 4994851 := b81 seed (524286,4994851) (by decide)

def r82 : List (ℕ × ℕ) := [(51713,5000558),(340398,5032102),(524286,5052244)]
set_option maxRecDepth 250000 in
theorem b82 (seed : F 0 = 0) : Good 42991452 r82 := seal 42991452 524286 12288 4994851 r82 (by decide) (e81 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e82 (seed : F 0 = 0) : F 43515738 = 5052244 := b82 seed (524286,5052244) (by decide)

def r83 : List (ℕ × ℕ) := [(84236,5061419),(333431,5088618),(524286,5109559)]
set_option maxRecDepth 250000 in
theorem b83 (seed : F 0 = 0) : Good 43515738 r83 := seal 43515738 524286 12288 5052244 r83 (by decide) (e82 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e83 (seed : F 0 = 0) : F 44040024 = 5109559 := b83 seed (524286,5109559) (by decide)

def r84 : List (ℕ × ℕ) := [(40336,5113938),(255556,5137403),(455009,5159323),(524286,5166863)]
set_option maxRecDepth 250000 in
theorem b84 (seed : F 0 = 0) : Good 44040024 r84 := seal 44040024 524286 12288 5109559 r84 (by decide) (e83 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e84 (seed : F 0 = 0) : F 44564310 = 5166863 := b84 seed (524286,5166863) (by decide)

def r85 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021)]
set_option maxRecDepth 250000 in
theorem b85 (seed : F 0 = 0) : Good 44564310 r85 := seal 44564310 524286 12288 5166863 r85 (by decide) (e84 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e85 (seed : F 0 = 0) : F 45088596 = 5224021 := b85 seed (524286,5224021) (by decide)

def r86 : List (ℕ × ℕ) := [(72743,5231992),(210443,5247020),(338181,5260950),(456586,5273893),(524286,5281322)]
set_option maxRecDepth 250000 in
theorem b86 (seed : F 0 = 0) : Good 45088596 r86 := seal 45088596 524286 12288 5224021 r86 (by decide) (e85 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e86 (seed : F 0 = 0) : F 45612882 = 5281322 := b86 seed (524286,5281322) (by decide)

def r87 : List (ℕ × ℕ) := [(11194,5282543),(42316,5286005),(145268,5297154),(240034,5307546),(328366,5317100),(409575,5325971),(484979,5334206),(524286,5338482)]
set_option maxRecDepth 250000 in
theorem b87 (seed : F 0 = 0) : Good 45612882 r87 := seal 45612882 524286 12288 5281322 r87 (by decide) (e86 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e87 (seed : F 0 = 0) : F 46137168 = 5338482 := b87 seed (524286,5338482) (by decide)

def r88 : List (ℕ × ℕ) := [(30690,5341800),(95239,5348845),(155122,5355368),(210567,5361437),(262154,5367061),(309958,5372301),(354498,5377109),(395366,5381494),(432638,5385526),(466910,5389323),(499185,5392820),(524286,5395526)]
set_option maxRecDepth 250000 in
theorem b88 (seed : F 0 = 0) : Good 46137168 r88 := seal 46137168 524286 12288 5338482 r88 (by decide) (e87 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e88 (seed : F 0 = 0) : F 46661454 = 5395526 := b88 seed (524286,5395526) (by decide)

def r89 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
set_option maxRecDepth 250000 in
theorem b89 (seed : F 0 = 0) : Good 46661454 r89 := seal 46661454 524286 12288 5395526 r89 (by decide) (e88 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e89 (seed : F 0 = 0) : F 47185740 = 5452661 := b89 seed (524286,5452661) (by decide)

def r90 : List (ℕ × ℕ) := [(524286,5509882)]
set_option maxRecDepth 250000 in
theorem b90 (seed : F 0 = 0) : Good 47185740 r90 := seal 47185740 524286 12288 5452661 r90 (by decide) (e89 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e90 (seed : F 0 = 0) : F 47710026 = 5509882 := b90 seed (524286,5509882) (by decide)

def r91 : List (ℕ × ℕ) := [(338259,5546699),(524286,5566912)]
set_option maxRecDepth 250000 in
theorem b91 (seed : F 0 = 0) : Good 47710026 r91 := seal 47710026 524286 12288 5509882 r91 (by decide) (e90 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e91 (seed : F 0 = 0) : F 48234312 = 5566912 := b91 seed (524286,5566912) (by decide)

def r92 : List (ℕ × ℕ) := [(524286,5623986)]
set_option maxRecDepth 250000 in
theorem b92 (seed : F 0 = 0) : Good 48234312 r92 := seal 48234312 524286 12288 5566912 r92 (by decide) (e91 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e92 (seed : F 0 = 0) : F 48758598 = 5623986 := b92 seed (524286,5623986) (by decide)

def r93 : List (ℕ × ℕ) := [(524286,5681030)]
set_option maxRecDepth 250000 in
theorem b93 (seed : F 0 = 0) : Good 48758598 r93 := seal 48758598 524286 12288 5623986 r93 (by decide) (e92 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e93 (seed : F 0 = 0) : F 49282884 = 5681030 := b93 seed (524286,5681030) (by decide)

def r94 : List (ℕ × ℕ) := [(524286,5737830)]
set_option maxRecDepth 250000 in
theorem b94 (seed : F 0 = 0) : Good 49282884 r94 := seal 49282884 524286 12288 5681030 r94 (by decide) (e93 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e94 (seed : F 0 = 0) : F 49807170 = 5737830 := b94 seed (524286,5737830) (by decide)

def r95 : List (ℕ × ℕ) := [(524286,5794685)]
set_option maxRecDepth 250000 in
theorem b95 (seed : F 0 = 0) : Good 49807170 r95 := seal 49807170 524286 12288 5737830 r95 (by decide) (e94 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e95 (seed : F 0 = 0) : F 50331456 = 5794685 := b95 seed (524286,5794685) (by decide)

def r96 : List (ℕ × ℕ) := [(524286,5851586)]
set_option maxRecDepth 250000 in
theorem b96 (seed : F 0 = 0) : Good 50331456 r96 := seal 50331456 524286 12288 5794685 r96 (by decide) (e95 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e96 (seed : F 0 = 0) : F 50855742 = 5851586 := b96 seed (524286,5851586) (by decide)

def r97 : List (ℕ × ℕ) := [(524286,5908635)]
set_option maxRecDepth 250000 in
theorem b97 (seed : F 0 = 0) : Good 50855742 r97 := seal 50855742 524286 12288 5851586 r97 (by decide) (e96 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e97 (seed : F 0 = 0) : F 51380028 = 5908635 := b97 seed (524286,5908635) (by decide)

def r98 : List (ℕ × ℕ) := [(29802,5911813),(524286,5965377)]
set_option maxRecDepth 250000 in
theorem b98 (seed : F 0 = 0) : Good 51380028 r98 := seal 51380028 524286 12288 5908635 r98 (by decide) (e97 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e98 (seed : F 0 = 0) : F 51904314 = 5965377 := b98 seed (524286,5965377) (by decide)

def r99 : List (ℕ × ℕ) := [(431816,6012268),(524286,6022289)]
set_option maxRecDepth 250000 in
theorem b99 (seed : F 0 = 0) : Good 51904314 r99 := seal 51904314 524286 12288 5965377 r99 (by decide) (e98 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e99 (seed : F 0 = 0) : F 52428600 = 6022289 := b99 seed (524286,6022289) (by decide)

def r100 : List (ℕ × ℕ) := [(524286,6079010)]
set_option maxRecDepth 250000 in
theorem b100 (seed : F 0 = 0) : Good 52428600 r100 := seal 52428600 524286 12288 6022289 r100 (by decide) (e99 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e100 (seed : F 0 = 0) : F 52952886 = 6079010 := b100 seed (524286,6079010) (by decide)

def r101 : List (ℕ × ℕ) := [(524286,6135637)]
set_option maxRecDepth 250000 in
theorem b101 (seed : F 0 = 0) : Good 52952886 r101 := seal 52952886 524286 12288 6079010 r101 (by decide) (e100 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e101 (seed : F 0 = 0) : F 53477172 = 6135637 := b101 seed (524286,6135637) (by decide)

def r102 : List (ℕ × ℕ) := [(524286,6192425)]
set_option maxRecDepth 250000 in
theorem b102 (seed : F 0 = 0) : Good 53477172 r102 := seal 53477172 524286 12288 6135637 r102 (by decide) (e101 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e102 (seed : F 0 = 0) : F 54001458 = 6192425 := b102 seed (524286,6192425) (by decide)

def r103 : List (ℕ × ℕ) := [(524286,6249261)]
set_option maxRecDepth 250000 in
theorem b103 (seed : F 0 = 0) : Good 54001458 r103 := seal 54001458 524286 12288 6192425 r103 (by decide) (e102 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e103 (seed : F 0 = 0) : F 54525744 = 6249261 := b103 seed (524286,6249261) (by decide)

def r104 : List (ℕ × ℕ) := [(170112,6267631),(524286,6306116)]
set_option maxRecDepth 250000 in
theorem b104 (seed : F 0 = 0) : Good 54525744 r104 := seal 54525744 524286 12288 6249261 r104 (by decide) (e103 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e104 (seed : F 0 = 0) : F 55050030 = 6306116 := b104 seed (524286,6306116) (by decide)

def r105 : List (ℕ × ℕ) := [(524286,6362519)]
set_option maxRecDepth 250000 in
theorem b105 (seed : F 0 = 0) : Good 55050030 r105 := seal 55050030 524286 12288 6306116 r105 (by decide) (e104 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e105 (seed : F 0 = 0) : F 55574316 = 6362519 := b105 seed (524286,6362519) (by decide)

def r106 : List (ℕ × ℕ) := [(524286,6419141)]
set_option maxRecDepth 250000 in
theorem b106 (seed : F 0 = 0) : Good 55574316 r106 := seal 55574316 524286 12288 6362519 r106 (by decide) (e105 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e106 (seed : F 0 = 0) : F 56098602 = 6419141 := b106 seed (524286,6419141) (by decide)

def r107 : List (ℕ × ℕ) := [(524286,6475671)]
set_option maxRecDepth 250000 in
theorem b107 (seed : F 0 = 0) : Good 56098602 r107 := seal 56098602 524286 12288 6419141 r107 (by decide) (e106 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e107 (seed : F 0 = 0) : F 56622888 = 6475671 := b107 seed (524286,6475671) (by decide)

def r108 : List (ℕ × ℕ) := [(524286,6532038)]
set_option maxRecDepth 250000 in
theorem b108 (seed : F 0 = 0) : Good 56622888 r108 := seal 56622888 524286 12288 6475671 r108 (by decide) (e107 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e108 (seed : F 0 = 0) : F 57147174 = 6532038 := b108 seed (524286,6532038) (by decide)

def r109 : List (ℕ × ℕ) := [(524286,6588424)]
set_option maxRecDepth 250000 in
theorem b109 (seed : F 0 = 0) : Good 57147174 r109 := seal 57147174 524286 12288 6532038 r109 (by decide) (e108 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e109 (seed : F 0 = 0) : F 57671460 = 6588424 := b109 seed (524286,6588424) (by decide)

def r110 : List (ℕ × ℕ) := [(226758,6612841),(524286,6645017)]
set_option maxRecDepth 250000 in
theorem b110 (seed : F 0 = 0) : Good 57671460 r110 := seal 57671460 524286 12288 6588424 r110 (by decide) (e109 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e110 (seed : F 0 = 0) : F 58195746 = 6645017 := b110 seed (524286,6645017) (by decide)

def r111 : List (ℕ × ℕ) := [(524286,6701370)]
set_option maxRecDepth 250000 in
theorem b111 (seed : F 0 = 0) : Good 58195746 r111 := seal 58195746 524286 12288 6645017 r111 (by decide) (e110 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e111 (seed : F 0 = 0) : F 58720032 = 6701370 := b111 seed (524286,6701370) (by decide)

def r112 : List (ℕ × ℕ) := [(524286,6757832)]
set_option maxRecDepth 250000 in
theorem b112 (seed : F 0 = 0) : Good 58720032 r112 := seal 58720032 524286 12288 6701370 r112 (by decide) (e111 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e112 (seed : F 0 = 0) : F 59244318 = 6757832 := b112 seed (524286,6757832) (by decide)

def r113 : List (ℕ × ℕ) := [(24199,6760431),(524286,6814027)]
set_option maxRecDepth 250000 in
theorem b113 (seed : F 0 = 0) : Good 59244318 r113 := seal 59244318 524286 12288 6757832 r113 (by decide) (e112 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e113 (seed : F 0 = 0) : F 59768604 = 6814027 := b113 seed (524286,6814027) (by decide)

def r114 : List (ℕ × ℕ) := [(524286,6870381)]
set_option maxRecDepth 250000 in
theorem b114 (seed : F 0 = 0) : Good 59768604 r114 := seal 59768604 524286 12288 6814027 r114 (by decide) (e113 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e114 (seed : F 0 = 0) : F 60292890 = 6870381 := b114 seed (524286,6870381) (by decide)

def r115 : List (ℕ × ℕ) := [(524286,6926703)]
set_option maxRecDepth 250000 in
theorem b115 (seed : F 0 = 0) : Good 60292890 r115 := seal 60292890 524286 12288 6870381 r115 (by decide) (e114 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e115 (seed : F 0 = 0) : F 60817176 = 6926703 := b115 seed (524286,6926703) (by decide)

def r116 : List (ℕ × ℕ) := [(187932,6946893),(524286,6982901)]
set_option maxRecDepth 250000 in
theorem b116 (seed : F 0 = 0) : Good 60817176 r116 := seal 60817176 524286 12288 6926703 r116 (by decide) (e115 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e116 (seed : F 0 = 0) : F 61341462 = 6982901 := b116 seed (524286,6982901) (by decide)

def r117 : List (ℕ × ℕ) := [(524286,7039293)]
set_option maxRecDepth 250000 in
theorem b117 (seed : F 0 = 0) : Good 61341462 r117 := seal 61341462 524286 12288 6982901 r117 (by decide) (e116 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e117 (seed : F 0 = 0) : F 61865748 = 7039293 := b117 seed (524286,7039293) (by decide)

def r118 : List (ℕ × ℕ) := [(524286,7095649)]
set_option maxRecDepth 250000 in
theorem b118 (seed : F 0 = 0) : Good 61865748 r118 := seal 61865748 524286 12288 7039293 r118 (by decide) (e117 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e118 (seed : F 0 = 0) : F 62390034 = 7095649 := b118 seed (524286,7095649) (by decide)

def r119 : List (ℕ × ℕ) := [(524286,7151904)]
set_option maxRecDepth 250000 in
theorem b119 (seed : F 0 = 0) : Good 62390034 r119 := seal 62390034 524286 12288 7095649 r119 (by decide) (e118 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e119 (seed : F 0 = 0) : F 62914320 = 7151904 := b119 seed (524286,7151904) (by decide)

def r120 : List (ℕ × ℕ) := [(524286,7208153)]
set_option maxRecDepth 250000 in
theorem b120 (seed : F 0 = 0) : Good 62914320 r120 := seal 62914320 524286 12288 7151904 r120 (by decide) (e119 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e120 (seed : F 0 = 0) : F 63438606 = 7208153 := b120 seed (524286,7208153) (by decide)

def r121 : List (ℕ × ℕ) := [(524286,7264276)]
set_option maxRecDepth 250000 in
theorem b121 (seed : F 0 = 0) : Good 63438606 r121 := seal 63438606 524286 12288 7208153 r121 (by decide) (e120 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e121 (seed : F 0 = 0) : F 63962892 = 7264276 := b121 seed (524286,7264276) (by decide)

def r122 : List (ℕ × ℕ) := [(48684,7269584),(524286,7320623)]
set_option maxRecDepth 250000 in
theorem b122 (seed : F 0 = 0) : Good 63962892 r122 := seal 63962892 524286 12288 7264276 r122 (by decide) (e121 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e122 (seed : F 0 = 0) : F 64487178 = 7320623 := b122 seed (524286,7320623) (by decide)

def r123 : List (ℕ × ℕ) := [(524286,7376681)]
set_option maxRecDepth 250000 in
theorem b123 (seed : F 0 = 0) : Good 64487178 r123 := seal 64487178 524286 12288 7320623 r123 (by decide) (e122 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e123 (seed : F 0 = 0) : F 65011464 = 7376681 := b123 seed (524286,7376681) (by decide)

def r124 : List (ℕ × ℕ) := [(524286,7432876)]
set_option maxRecDepth 250000 in
theorem b124 (seed : F 0 = 0) : Good 65011464 r124 := seal 65011464 524286 12288 7376681 r124 (by decide) (e123 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e124 (seed : F 0 = 0) : F 65535750 = 7432876 := b124 seed (524286,7432876) (by decide)

def r125 : List (ℕ × ℕ) := [(524286,7488859)]
set_option maxRecDepth 250000 in
theorem b125 (seed : F 0 = 0) : Good 65535750 r125 := seal 65535750 524286 12288 7432876 r125 (by decide) (e124 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e125 (seed : F 0 = 0) : F 66060036 = 7488859 := b125 seed (524286,7488859) (by decide)

def r126 : List (ℕ × ℕ) := [(316030,7522641),(524286,7544974)]
set_option maxRecDepth 250000 in
theorem b126 (seed : F 0 = 0) : Good 66060036 r126 := seal 66060036 524286 12288 7488859 r126 (by decide) (e125 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e126 (seed : F 0 = 0) : F 66584322 = 7544974 := b126 seed (524286,7544974) (by decide)

def r127 : List (ℕ × ℕ) := [(331473,7580265),(524286,7600828)]
set_option maxRecDepth 250000 in
theorem b127 (seed : F 0 = 0) : Good 66584322 r127 := seal 66584322 524286 12288 7544974 r127 (by decide) (e126 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e127 (seed : F 0 = 0) : F 67108608 = 7600828 := b127 seed (524286,7600828) (by decide)

def r128 : List (ℕ × ℕ) := [(524286,7656979)]
set_option maxRecDepth 250000 in
theorem b128 (seed : F 0 = 0) : Good 67108608 r128 := seal 67108608 524286 12288 7600828 r128 (by decide) (e127 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e128 (seed : F 0 = 0) : F 67632894 = 7656979 := b128 seed (524286,7656979) (by decide)

def r129 : List (ℕ × ℕ) := [(524286,7712763)]
set_option maxRecDepth 250000 in
theorem b129 (seed : F 0 = 0) : Good 67632894 r129 := seal 67632894 524286 12288 7656979 r129 (by decide) (e128 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e129 (seed : F 0 = 0) : F 68157180 = 7712763 := b129 seed (524286,7712763) (by decide)

def r130 : List (ℕ × ℕ) := [(524286,7768837)]
set_option maxRecDepth 250000 in
theorem b130 (seed : F 0 = 0) : Good 68157180 r130 := seal 68157180 524286 12288 7712763 r130 (by decide) (e129 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e130 (seed : F 0 = 0) : F 68681466 = 7768837 := b130 seed (524286,7768837) (by decide)

def r131 : List (ℕ × ℕ) := [(524286,7824689)]
set_option maxRecDepth 250000 in
theorem b131 (seed : F 0 = 0) : Good 68681466 r131 := seal 68681466 524286 12288 7768837 r131 (by decide) (e130 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e131 (seed : F 0 = 0) : F 69205752 = 7824689 := b131 seed (524286,7824689) (by decide)

def r132 : List (ℕ × ℕ) := [(506172,7878721),(524286,7880642)]
set_option maxRecDepth 250000 in
theorem b132 (seed : F 0 = 0) : Good 69205752 r132 := seal 69205752 524286 12288 7824689 r132 (by decide) (e131 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e132 (seed : F 0 = 0) : F 69730038 = 7880642 := b132 seed (524286,7880642) (by decide)

def r133 : List (ℕ × ℕ) := [(524286,7936534)]
set_option maxRecDepth 250000 in
theorem b133 (seed : F 0 = 0) : Good 69730038 r133 := seal 69730038 524286 12288 7880642 r133 (by decide) (e132 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e133 (seed : F 0 = 0) : F 70254324 = 7936534 := b133 seed (524286,7936534) (by decide)

def r134 : List (ℕ × ℕ) := [(524286,7992299)]
set_option maxRecDepth 250000 in
theorem b134 (seed : F 0 = 0) : Good 70254324 r134 := seal 70254324 524286 12288 7936534 r134 (by decide) (e133 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e134 (seed : F 0 = 0) : F 70778610 = 7992299 := b134 seed (524286,7992299) (by decide)

def r135 : List (ℕ × ℕ) := [(524286,8048308)]
set_option maxRecDepth 250000 in
theorem b135 (seed : F 0 = 0) : Good 70778610 r135 := seal 70778610 524286 12288 7992299 r135 (by decide) (e134 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e135 (seed : F 0 = 0) : F 71302896 = 8048308 := b135 seed (524286,8048308) (by decide)

def r136 : List (ℕ × ℕ) := [(524286,8104287)]
set_option maxRecDepth 250000 in
theorem b136 (seed : F 0 = 0) : Good 71302896 r136 := seal 71302896 524286 12288 8048308 r136 (by decide) (e135 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e136 (seed : F 0 = 0) : F 71827182 = 8104287 := b136 seed (524286,8104287) (by decide)

def r137 : List (ℕ × ℕ) := [(524286,8160198)]
set_option maxRecDepth 250000 in
theorem b137 (seed : F 0 = 0) : Good 71827182 r137 := seal 71827182 524286 12288 8104287 r137 (by decide) (e136 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e137 (seed : F 0 = 0) : F 72351468 = 8160198 := b137 seed (524286,8160198) (by decide)

def r138 : List (ℕ × ℕ) := [(46560,8165104),(524286,8215860)]
set_option maxRecDepth 250000 in
theorem b138 (seed : F 0 = 0) : Good 72351468 r138 := seal 72351468 524286 12288 8160198 r138 (by decide) (e137 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e138 (seed : F 0 = 0) : F 72875754 = 8215860 := b138 seed (524286,8215860) (by decide)

def r139 : List (ℕ × ℕ) := [(524286,8271700)]
set_option maxRecDepth 250000 in
theorem b139 (seed : F 0 = 0) : Good 72875754 r139 := seal 72875754 524286 12288 8215860 r139 (by decide) (e138 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e139 (seed : F 0 = 0) : F 73400040 = 8271700 := b139 seed (524286,8271700) (by decide)

def r140 : List (ℕ × ℕ) := [(217021,8294860),(524286,8327438)]
set_option maxRecDepth 250000 in
theorem b140 (seed : F 0 = 0) : Good 73400040 r140 := seal 73400040 524286 12288 8271700 r140 (by decide) (e139 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e140 (seed : F 0 = 0) : F 73924326 = 8327438 := b140 seed (524286,8327438) (by decide)

def r141 : List (ℕ × ℕ) := [(524286,8383211)]
set_option maxRecDepth 250000 in
theorem b141 (seed : F 0 = 0) : Good 73924326 r141 := seal 73924326 524286 12288 8327438 r141 (by decide) (e140 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e141 (seed : F 0 = 0) : F 74448612 = 8383211 := b141 seed (524286,8383211) (by decide)

def r142 : List (ℕ × ℕ) := [(524286,8438857)]
set_option maxRecDepth 250000 in
theorem b142 (seed : F 0 = 0) : Good 74448612 r142 := seal 74448612 524286 12288 8383211 r142 (by decide) (e141 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e142 (seed : F 0 = 0) : F 74972898 = 8438857 := b142 seed (524286,8438857) (by decide)

def r143 : List (ℕ × ℕ) := [(2577,8439145),(524286,8494397)]
set_option maxRecDepth 250000 in
theorem b143 (seed : F 0 = 0) : Good 74972898 r143 := seal 74972898 524286 12288 8438857 r143 (by decide) (e142 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e143 (seed : F 0 = 0) : F 75497184 = 8494397 := b143 seed (524286,8494397) (by decide)

def r144 : List (ℕ × ℕ) := [(524286,8550012)]
set_option maxRecDepth 250000 in
theorem b144 (seed : F 0 = 0) : Good 75497184 r144 := seal 75497184 524286 16384 8494397 r144 (by decide) (e143 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e144 (seed : F 0 = 0) : F 76021470 = 8550012 := b144 seed (524286,8550012) (by decide)

def r145 : List (ℕ × ℕ) := [(524286,8605646)]
set_option maxRecDepth 250000 in
theorem b145 (seed : F 0 = 0) : Good 76021470 r145 := seal 76021470 524286 16384 8550012 r145 (by decide) (e144 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e145 (seed : F 0 = 0) : F 76545756 = 8605646 := b145 seed (524286,8605646) (by decide)

def r146 : List (ℕ × ℕ) := [(524286,8661253)]
set_option maxRecDepth 250000 in
theorem b146 (seed : F 0 = 0) : Good 76545756 r146 := seal 76545756 524286 16384 8605646 r146 (by decide) (e145 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e146 (seed : F 0 = 0) : F 77070042 = 8661253 := b146 seed (524286,8661253) (by decide)

def r147 : List (ℕ × ℕ) := [(371802,8700695),(524286,8716891)]
set_option maxRecDepth 250000 in
theorem b147 (seed : F 0 = 0) : Good 77070042 r147 := seal 77070042 524286 16384 8661253 r147 (by decide) (e146 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e147 (seed : F 0 = 0) : F 77594328 = 8716891 := b147 seed (524286,8716891) (by decide)

def r148 : List (ℕ × ℕ) := [(524286,8772516)]
set_option maxRecDepth 250000 in
theorem b148 (seed : F 0 = 0) : Good 77594328 r148 := seal 77594328 524286 16384 8716891 r148 (by decide) (e147 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e148 (seed : F 0 = 0) : F 78118614 = 8772516 := b148 seed (524286,8772516) (by decide)

def r149 : List (ℕ × ℕ) := [(524286,8828116)]
set_option maxRecDepth 250000 in
theorem b149 (seed : F 0 = 0) : Good 78118614 r149 := seal 78118614 524286 16384 8772516 r149 (by decide) (e148 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e149 (seed : F 0 = 0) : F 78642900 = 8828116 := b149 seed (524286,8828116) (by decide)

def r150 : List (ℕ × ℕ) := [(524286,8883626)]
set_option maxRecDepth 250000 in
theorem b150 (seed : F 0 = 0) : Good 78642900 r150 := seal 78642900 524286 16384 8828116 r150 (by decide) (e149 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e150 (seed : F 0 = 0) : F 79167186 = 8883626 := b150 seed (524286,8883626) (by decide)

def r151 : List (ℕ × ℕ) := [(524286,8939071)]
set_option maxRecDepth 250000 in
theorem b151 (seed : F 0 = 0) : Good 79167186 r151 := seal 79167186 524286 16384 8883626 r151 (by decide) (e150 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e151 (seed : F 0 = 0) : F 79691472 = 8939071 := b151 seed (524286,8939071) (by decide)

def r152 : List (ℕ × ℕ) := [(104322,8950090),(524286,8994588)]
set_option maxRecDepth 250000 in
theorem b152 (seed : F 0 = 0) : Good 79691472 r152 := seal 79691472 524286 16384 8939071 r152 (by decide) (e151 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e152 (seed : F 0 = 0) : F 80215758 = 8994588 := b152 seed (524286,8994588) (by decide)

def r153 : List (ℕ × ℕ) := [(524286,9050065)]
set_option maxRecDepth 250000 in
theorem b153 (seed : F 0 = 0) : Good 80215758 r153 := seal 80215758 524286 16384 8994588 r153 (by decide) (e152 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e153 (seed : F 0 = 0) : F 80740044 = 9050065 := b153 seed (524286,9050065) (by decide)

def r154 : List (ℕ × ℕ) := [(213097,9072581),(524286,9105494)]
set_option maxRecDepth 250000 in
theorem b154 (seed : F 0 = 0) : Good 80740044 r154 := seal 80740044 524286 16384 9050065 r154 (by decide) (e153 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e154 (seed : F 0 = 0) : F 81264330 = 9105494 := b154 seed (524286,9105494) (by decide)

def r155 : List (ℕ × ℕ) := [(524286,9161089)]
set_option maxRecDepth 250000 in
theorem b155 (seed : F 0 = 0) : Good 81264330 r155 := seal 81264330 524286 16384 9105494 r155 (by decide) (e154 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e155 (seed : F 0 = 0) : F 81788616 = 9161089 := b155 seed (524286,9161089) (by decide)

def r156 : List (ℕ × ℕ) := [(251733,9187710),(524286,9216537)]
set_option maxRecDepth 250000 in
theorem b156 (seed : F 0 = 0) : Good 81788616 r156 := seal 81788616 524286 16384 9161089 r156 (by decide) (e155 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e156 (seed : F 0 = 0) : F 82312902 = 9216537 := b156 seed (524286,9216537) (by decide)

def r157 : List (ℕ × ℕ) := [(524286,9271724)]
set_option maxRecDepth 250000 in
theorem b157 (seed : F 0 = 0) : Good 82312902 r157 := seal 82312902 524286 16384 9216537 r157 (by decide) (e156 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e157 (seed : F 0 = 0) : F 82837188 = 9271724 := b157 seed (524286,9271724) (by decide)

def r158 : List (ℕ × ℕ) := [(524286,9327234)]
set_option maxRecDepth 250000 in
theorem b158 (seed : F 0 = 0) : Good 82837188 r158 := seal 82837188 524286 16384 9271724 r158 (by decide) (e157 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e158 (seed : F 0 = 0) : F 83361474 = 9327234 := b158 seed (524286,9327234) (by decide)

def r159 : List (ℕ × ℕ) := [(524286,9382664)]
set_option maxRecDepth 250000 in
theorem b159 (seed : F 0 = 0) : Good 83361474 r159 := seal 83361474 524286 16384 9327234 r159 (by decide) (e158 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e159 (seed : F 0 = 0) : F 83885760 = 9382664 := b159 seed (524286,9382664) (by decide)

def r160 : List (ℕ × ℕ) := [(293169,9413625),(524286,9438001)]
set_option maxRecDepth 250000 in
theorem b160 (seed : F 0 = 0) : Good 83885760 r160 := seal 83885760 524286 16384 9382664 r160 (by decide) (e159 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e160 (seed : F 0 = 0) : F 84410046 = 9438001 := b160 seed (524286,9438001) (by decide)

def r161 : List (ℕ × ℕ) := [(524286,9493486)]
set_option maxRecDepth 250000 in
theorem b161 (seed : F 0 = 0) : Good 84410046 r161 := seal 84410046 524286 16384 9438001 r161 (by decide) (e160 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e161 (seed : F 0 = 0) : F 84934332 = 9493486 := b161 seed (524286,9493486) (by decide)

def r162 : List (ℕ × ℕ) := [(524286,9548763)]
set_option maxRecDepth 250000 in
theorem b162 (seed : F 0 = 0) : Good 84934332 r162 := seal 84934332 524286 16384 9493486 r162 (by decide) (e161 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e162 (seed : F 0 = 0) : F 85458618 = 9548763 := b162 seed (524286,9548763) (by decide)

def r163 : List (ℕ × ℕ) := [(524286,9604212)]
set_option maxRecDepth 250000 in
theorem b163 (seed : F 0 = 0) : Good 85458618 r163 := seal 85458618 524286 16384 9548763 r163 (by decide) (e162 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e163 (seed : F 0 = 0) : F 85982904 = 9604212 := b163 seed (524286,9604212) (by decide)

def r164 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461)]
set_option maxRecDepth 250000 in
theorem b164 (seed : F 0 = 0) : Good 85982904 r164 := seal 85982904 524286 16384 9604212 r164 (by decide) (e163 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e164 (seed : F 0 = 0) : F 86507190 = 9659461 := b164 seed (524286,9659461) (by decide)

def r165 : List (ℕ × ℕ) := [(524286,9714833)]
set_option maxRecDepth 250000 in
theorem b165 (seed : F 0 = 0) : Good 86507190 r165 := seal 86507190 524286 16384 9659461 r165 (by decide) (e164 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e165 (seed : F 0 = 0) : F 87031476 = 9714833 := b165 seed (524286,9714833) (by decide)

def r166 : List (ℕ × ℕ) := [(524286,9769949)]
set_option maxRecDepth 250000 in
theorem b166 (seed : F 0 = 0) : Good 87031476 r166 := seal 87031476 524286 16384 9714833 r166 (by decide) (e165 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e166 (seed : F 0 = 0) : F 87555762 = 9769949 := b166 seed (524286,9769949) (by decide)

def r167 : List (ℕ × ℕ) := [(524286,9825296)]
set_option maxRecDepth 250000 in
theorem b167 (seed : F 0 = 0) : Good 87555762 r167 := seal 87555762 524286 16384 9769949 r167 (by decide) (e166 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e167 (seed : F 0 = 0) : F 88080048 = 9825296 := b167 seed (524286,9825296) (by decide)

def r168 : List (ℕ × ℕ) := [(64902,9832119),(261443,9852785),(524286,9880625)]
set_option maxRecDepth 250000 in
theorem b168 (seed : F 0 = 0) : Good 88080048 r168 := seal 88080048 524286 16384 9825296 r168 (by decide) (e167 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e168 (seed : F 0 = 0) : F 88604334 = 9880625 := b168 seed (524286,9880625) (by decide)

def r169 : List (ℕ × ℕ) := [(524286,9935956)]
set_option maxRecDepth 250000 in
theorem b169 (seed : F 0 = 0) : Good 88604334 r169 := seal 88604334 524286 16384 9880625 r169 (by decide) (e168 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e169 (seed : F 0 = 0) : F 89128620 = 9935956 := b169 seed (524286,9935956) (by decide)

def r170 : List (ℕ × ℕ) := [(524286,9991005)]
set_option maxRecDepth 250000 in
theorem b170 (seed : F 0 = 0) : Good 89128620 r170 := seal 89128620 524286 16384 9935956 r170 (by decide) (e169 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e170 (seed : F 0 = 0) : F 89652906 = 9991005 := b170 seed (524286,9991005) (by decide)

def r171 : List (ℕ × ℕ) := [(325704,10025401),(524286,10046297)]
set_option maxRecDepth 250000 in
theorem b171 (seed : F 0 = 0) : Good 89652906 r171 := seal 89652906 524286 16384 9991005 r171 (by decide) (e170 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e171 (seed : F 0 = 0) : F 90177192 = 10046297 := b171 seed (524286,10046297) (by decide)

def r172 : List (ℕ × ℕ) := [(524286,10101240)]
set_option maxRecDepth 250000 in
theorem b172 (seed : F 0 = 0) : Good 90177192 r172 := seal 90177192 524286 16384 10046297 r172 (by decide) (e171 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e172 (seed : F 0 = 0) : F 90701478 = 10101240 := b172 seed (524286,10101240) (by decide)

def r173 : List (ℕ × ℕ) := [(524286,10156206)]
set_option maxRecDepth 250000 in
theorem b173 (seed : F 0 = 0) : Good 90701478 r173 := seal 90701478 524286 16384 10101240 r173 (by decide) (e172 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e173 (seed : F 0 = 0) : F 91225764 = 10156206 := b173 seed (524286,10156206) (by decide)

def r174 : List (ℕ × ℕ) := [(492384,10207845),(524286,10211199)]
set_option maxRecDepth 250000 in
theorem b174 (seed : F 0 = 0) : Good 91225764 r174 := seal 91225764 524286 16384 10156206 r174 (by decide) (e173 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e174 (seed : F 0 = 0) : F 91750050 = 10211199 := b174 seed (524286,10211199) (by decide)

def r175 : List (ℕ × ℕ) := [(524286,10266474)]
set_option maxRecDepth 250000 in
theorem b175 (seed : F 0 = 0) : Good 91750050 r175 := seal 91750050 524286 16384 10211199 r175 (by decide) (e174 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e175 (seed : F 0 = 0) : F 92274336 = 10266474 := b175 seed (524286,10266474) (by decide)

def r176 : List (ℕ × ℕ) := [(524286,10321691)]
set_option maxRecDepth 250000 in
theorem b176 (seed : F 0 = 0) : Good 92274336 r176 := seal 92274336 524286 16384 10266474 r176 (by decide) (e175 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e176 (seed : F 0 = 0) : F 92798622 = 10321691 := b176 seed (524286,10321691) (by decide)

def r177 : List (ℕ × ℕ) := [(524286,10376752)]
set_option maxRecDepth 250000 in
theorem b177 (seed : F 0 = 0) : Good 92798622 r177 := seal 92798622 524286 16384 10321691 r177 (by decide) (e176 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e177 (seed : F 0 = 0) : F 93322908 = 10376752 := b177 seed (524286,10376752) (by decide)

def r178 : List (ℕ × ℕ) := [(37236,10380687),(524286,10431776)]
set_option maxRecDepth 250000 in
theorem b178 (seed : F 0 = 0) : Good 93322908 r178 := seal 93322908 524286 16384 10376752 r178 (by decide) (e177 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e178 (seed : F 0 = 0) : F 93847194 = 10431776 := b178 seed (524286,10431776) (by decide)

def r179 : List (ℕ × ℕ) := [(524286,10486745)]
set_option maxRecDepth 250000 in
theorem b179 (seed : F 0 = 0) : Good 93847194 r179 := seal 93847194 524286 16384 10431776 r179 (by decide) (e178 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e179 (seed : F 0 = 0) : F 94371480 = 10486745 := b179 seed (524286,10486745) (by decide)

def r180 : List (ℕ × ℕ) := [(524286,10541774)]
set_option maxRecDepth 250000 in
theorem b180 (seed : F 0 = 0) : Good 94371480 r180 := seal 94371480 524286 16384 10486745 r180 (by decide) (e179 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e180 (seed : F 0 = 0) : F 94895766 = 10541774 := b180 seed (524286,10541774) (by decide)

def r181 : List (ℕ × ℕ) := [(19956,10543867),(524286,10596785)]
set_option maxRecDepth 250000 in
theorem b181 (seed : F 0 = 0) : Good 94895766 r181 := seal 94895766 524286 16384 10541774 r181 (by decide) (e180 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e181 (seed : F 0 = 0) : F 95420052 = 10596785 := b181 seed (524286,10596785) (by decide)

def r182 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494)]
set_option maxRecDepth 250000 in
theorem b182 (seed : F 0 = 0) : Good 95420052 r182 := seal 95420052 524286 16384 10596785 r182 (by decide) (e181 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e182 (seed : F 0 = 0) : F 95944338 = 10651494 := b182 seed (524286,10651494) (by decide)

def r183 : List (ℕ × ℕ) := [(440004,10697708),(524286,10706542)]
set_option maxRecDepth 250000 in
theorem b183 (seed : F 0 = 0) : Good 95944338 r183 := seal 95944338 524286 16384 10651494 r183 (by decide) (e182 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e183 (seed : F 0 = 0) : F 96468624 = 10706542 := b183 seed (524286,10706542) (by decide)

def r184 : List (ℕ × ℕ) := [(524286,10761605)]
set_option maxRecDepth 250000 in
theorem b184 (seed : F 0 = 0) : Good 96468624 r184 := seal 96468624 524286 16384 10706542 r184 (by decide) (e183 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e184 (seed : F 0 = 0) : F 96992910 = 10761605 := b184 seed (524286,10761605) (by decide)

def r185 : List (ℕ × ℕ) := [(524286,10816683)]
set_option maxRecDepth 250000 in
theorem b185 (seed : F 0 = 0) : Good 96992910 r185 := seal 96992910 524286 16384 10761605 r185 (by decide) (e184 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e185 (seed : F 0 = 0) : F 97517196 = 10816683 := b185 seed (524286,10816683) (by decide)

def r186 : List (ℕ × ℕ) := [(251715,10842942),(524286,10871545)]
set_option maxRecDepth 250000 in
theorem b186 (seed : F 0 = 0) : Good 97517196 r186 := seal 97517196 524286 16384 10816683 r186 (by decide) (e185 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e186 (seed : F 0 = 0) : F 98041482 = 10871545 := b186 seed (524286,10871545) (by decide)

def r187 : List (ℕ × ℕ) := [(524286,10926258)]
set_option maxRecDepth 250000 in
theorem b187 (seed : F 0 = 0) : Good 98041482 r187 := seal 98041482 524286 16384 10871545 r187 (by decide) (e186 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e187 (seed : F 0 = 0) : F 98565768 = 10926258 := b187 seed (524286,10926258) (by decide)

def r188 : List (ℕ × ℕ) := [(510249,10979465),(524286,10980895)]
set_option maxRecDepth 250000 in
theorem b188 (seed : F 0 = 0) : Good 98565768 r188 := seal 98565768 524286 16384 10926258 r188 (by decide) (e187 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e188 (seed : F 0 = 0) : F 99090054 = 10980895 := b188 seed (524286,10980895) (by decide)

def r189 : List (ℕ × ℕ) := [(524286,11035806)]
set_option maxRecDepth 250000 in
theorem b189 (seed : F 0 = 0) : Good 99090054 r189 := seal 99090054 524286 16384 10980895 r189 (by decide) (e188 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e189 (seed : F 0 = 0) : F 99614340 = 11035806 := b189 seed (524286,11035806) (by decide)

def r190 : List (ℕ × ℕ) := [(524286,11090891)]
set_option maxRecDepth 250000 in
theorem b190 (seed : F 0 = 0) : Good 99614340 r190 := seal 99614340 524286 16384 11035806 r190 (by decide) (e189 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e190 (seed : F 0 = 0) : F 100138626 = 11090891 := b190 seed (524286,11090891) (by decide)

def r191 : List (ℕ × ℕ) := [(166098,11108192),(524286,11145640)]
set_option maxRecDepth 250000 in
theorem b191 (seed : F 0 = 0) : Good 100138626 r191 := seal 100138626 524286 16384 11090891 r191 (by decide) (e190 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e191 (seed : F 0 = 0) : F 100662912 = 11145640 := b191 seed (524286,11145640) (by decide)

def r192 : List (ℕ × ℕ) := [(524286,11200488)]
set_option maxRecDepth 250000 in
theorem b192 (seed : F 0 = 0) : Good 100662912 r192 := seal 100662912 524286 16384 11145640 r192 (by decide) (e191 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e192 (seed : F 0 = 0) : F 101187198 = 11200488 := b192 seed (524286,11200488) (by decide)

def r193 : List (ℕ × ℕ) := [(276069,11229265),(524286,11255319)]
set_option maxRecDepth 250000 in
theorem b193 (seed : F 0 = 0) : Good 101187198 r193 := seal 101187198 524286 16384 11200488 r193 (by decide) (e192 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e193 (seed : F 0 = 0) : F 101711484 = 11255319 := b193 seed (524286,11255319) (by decide)

def r194 : List (ℕ × ℕ) := [(524286,11310080)]
set_option maxRecDepth 250000 in
theorem b194 (seed : F 0 = 0) : Good 101711484 r194 := seal 101711484 524286 16384 11255319 r194 (by decide) (e193 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e194 (seed : F 0 = 0) : F 102235770 = 11310080 := b194 seed (524286,11310080) (by decide)

def r195 : List (ℕ × ℕ) := [(317154,11343268),(524286,11364911)]
set_option maxRecDepth 250000 in
theorem b195 (seed : F 0 = 0) : Good 102235770 r195 := seal 102235770 524286 16384 11310080 r195 (by decide) (e194 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e195 (seed : F 0 = 0) : F 102760056 = 11364911 := b195 seed (524286,11364911) (by decide)

def r196 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643)]
set_option maxRecDepth 250000 in
theorem b196 (seed : F 0 = 0) : Good 102760056 r196 := seal 102760056 524286 16384 11364911 r196 (by decide) (e195 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e196 (seed : F 0 = 0) : F 103284342 = 11419643 := b196 seed (524286,11419643) (by decide)

def r197 : List (ℕ × ℕ) := [(294609,11450429),(524286,11474493)]
set_option maxRecDepth 250000 in
theorem b197 (seed : F 0 = 0) : Good 103284342 r197 := seal 103284342 524286 16384 11419643 r197 (by decide) (e196 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e197 (seed : F 0 = 0) : F 103808628 = 11474493 := b197 seed (524286,11474493) (by decide)

def r198 : List (ℕ × ℕ) := [(524286,11529141)]
set_option maxRecDepth 250000 in
theorem b198 (seed : F 0 = 0) : Good 103808628 r198 := seal 103808628 524286 16384 11474493 r198 (by decide) (e197 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e198 (seed : F 0 = 0) : F 104332914 = 11529141 := b198 seed (524286,11529141) (by decide)

def r199 : List (ℕ × ℕ) := [(210486,11551059),(524286,11584003)]
set_option maxRecDepth 250000 in
theorem b199 (seed : F 0 = 0) : Good 104332914 r199 := seal 104332914 524286 16384 11529141 r199 (by decide) (e198 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e199 (seed : F 0 = 0) : F 104857200 = 11584003 := b199 seed (524286,11584003) (by decide)

def r200 : List (ℕ × ℕ) := [(524286,11638597)]
set_option maxRecDepth 250000 in
theorem b200 (seed : F 0 = 0) : Good 104857200 r200 := seal 104857200 524286 16384 11584003 r200 (by decide) (e199 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e200 (seed : F 0 = 0) : F 105381486 = 11638597 := b200 seed (524286,11638597) (by decide)

def r201 : List (ℕ × ℕ) := [(67584,11645656),(524286,11693363)]
set_option maxRecDepth 250000 in
theorem b201 (seed : F 0 = 0) : Good 105381486 r201 := seal 105381486 524286 16384 11638597 r201 (by decide) (e200 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e201 (seed : F 0 = 0) : F 105905772 = 11693363 := b201 seed (524286,11693363) (by decide)

def r202 : List (ℕ × ℕ) := [(394671,11734473),(524286,11747921)]
set_option maxRecDepth 250000 in
theorem b202 (seed : F 0 = 0) : Good 105905772 r202 := seal 105905772 524286 16384 11693363 r202 (by decide) (e201 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e202 (seed : F 0 = 0) : F 106430058 = 11747921 := b202 seed (524286,11747921) (by decide)

def r203 : List (ℕ × ℕ) := [(524286,11802524)]
set_option maxRecDepth 250000 in
theorem b203 (seed : F 0 = 0) : Good 106430058 r203 := seal 106430058 524286 16384 11747921 r203 (by decide) (e202 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e203 (seed : F 0 = 0) : F 106954344 = 11802524 := b203 seed (524286,11802524) (by decide)

set_option maxRecDepth 250000 in
theorem q16_1 (seed : F 0 = 0) : Nat.primeCounting' 286167 = 24931 :=
  read (n := 286167) (b0 seed (143083,22232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_2 (seed : F 0 = 0) : Nat.primeCounting' 685063 = 55438 :=
  read (n := 685063) (b0 seed (342531,52739) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_3 (seed : F 0 = 0) : Nat.primeCounting' 1173175 = 90991 :=
  read (n := 1173175) (b1 seed (62301,88292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_4 (seed : F 0 = 0) : Nat.primeCounting' 1742023 = 131039 :=
  read (n := 1742023) (b1 seed (346725,128340) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_5 (seed : F 0 = 0) : Nat.primeCounting' 2382791 = 175121 :=
  read (n := 2382791) (b2 seed (142823,172422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_6 (seed : F 0 = 0) : Nat.primeCounting' 3088103 = 222704 :=
  read (n := 3088103) (b2 seed (495479,220005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_7 (seed : F 0 = 0) : Nat.primeCounting' 3849431 = 273286 :=
  read (n := 3849431) (b3 seed (351857,270587) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_8 (seed : F 0 = 0) : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b4 seed (232227,323547) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_9 (seed : F 0 = 0) : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b5 seed (131621,378497) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_10 (seed : F 0 = 0) : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b6 seed (46935,434779) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_11 (seed : F 0 = 0) : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b6 seed (497191,492060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_12 (seed : F 0 = 0) : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b7 seed (431153,549761) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_13 (seed : F 0 = 0) : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b8 seed (368475,607542) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_14 (seed : F 0 = 0) : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b9 seed (306437,665012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_15 (seed : F 0 = 0) : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b10 seed (241911,721957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_16 (seed : F 0 = 0) : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b11 seed (173185,778032) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_17 (seed : F 0 = 0) : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b12 seed (97499,833041) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_18 (seed : F 0 = 0) : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b13 seed (13285,886567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_19 (seed : F 0 = 0) : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b13 seed (441493,938634) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_20 (seed : F 0 = 0) : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b14 seed (333743,989022) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_21 (seed : F 0 = 0) : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b15 seed (212561,1037655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_22 (seed : F 0 = 0) : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b16 seed (77339,1084455) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_23 (seed : F 0 = 0) : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b16 seed (451739,1129492) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_24 (seed : F 0 = 0) : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b17 seed (287749,1172591) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_25 (seed : F 0 = 0) : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b18 seed (108255,1213752) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_26 (seed : F 0 = 0) : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b18 seed (437543,1252941) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_27 (seed : F 0 = 0) : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b19 seed (226769,1290264) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_28 (seed : F 0 = 0) : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b20 seed (1067,1325659) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_29 (seed : F 0 = 0) : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b20 seed (284227,1359240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_30 (seed : F 0 = 0) : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b21 seed (28589,1391148) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_31 (seed : F 0 = 0) : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b21 seed (283853,1421189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_32 (seed : F 0 = 0) : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b21 seed (524181,1449598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_33 (seed : F 0 = 0) : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b22 seed (227167,1476358) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_34 (seed : F 0 = 0) : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b22 seed (441247,1501549) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_35 (seed : F 0 = 0) : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b23 seed (118489,1525314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_36 (seed : F 0 = 0) : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b23 seed (308609,1547708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_37 (seed : F 0 = 0) : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b23 seed (487761,1568682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_38 (seed : F 0 = 0) : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b24 seed (131267,1588241) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_39 (seed : F 0 = 0) : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b24 seed (287739,1606610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_40 (seed : F 0 = 0) : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b24 seed (434691,1623869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_41 (seed : F 0 = 0) : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b25 seed (48477,1640000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_42 (seed : F 0 = 0) : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b25 seed (177525,1655191) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_43 (seed : F 0 = 0) : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b25 seed (299053,1669347) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_44 (seed : F 0 = 0) : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b25 seed (412301,1682622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_45 (seed : F 0 = 0) : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b25 seed (518501,1695048) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_46 (seed : F 0 = 0) : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b26 seed (93623,1706648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_47 (seed : F 0 = 0) : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b26 seed (186423,1717509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_48 (seed : F 0 = 0) : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b26 seed (273311,1727637) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_49 (seed : F 0 = 0) : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b26 seed (354335,1737100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_50 (seed : F 0 = 0) : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b26 seed (430039,1745897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_51 (seed : F 0 = 0) : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b26 seed (500415,1754116) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_52 (seed : F 0 = 0) : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b27 seed (41881,1761794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_53 (seed : F 0 = 0) : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b27 seed (103305,1768975) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_54 (seed : F 0 = 0) : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b27 seed (160753,1775674) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_55 (seed : F 0 = 0) : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b27 seed (214345,1781902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_56 (seed : F 0 = 0) : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b27 seed (264169,1787641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_57 (seed : F 0 = 0) : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b27 seed (310081,1793021) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_58 (seed : F 0 = 0) : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b27 seed (353121,1798005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_59 (seed : F 0 = 0) : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b27 seed (392993,1802624) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_60 (seed : F 0 = 0) : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b27 seed (429945,1806890) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_61 (seed : F 0 = 0) : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b27 seed (464073,1810823) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_62 (seed : F 0 = 0) : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b27 seed (495537,1814541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_63 (seed : F 0 = 0) : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b28 seed (995,1818058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_64 (seed : F 0 = 0) : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b28 seed (29131,1821287) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_65 (seed : F 0 = 0) : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b28 seed (54963,1824240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_66 (seed : F 0 = 0) : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b28 seed (78587,1826994) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_67 (seed : F 0 = 0) : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b28 seed (100619,1829558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_68 (seed : F 0 = 0) : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b28 seed (121131,1831957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_69 (seed : F 0 = 0) : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b28 seed (140323,1834178) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_70 (seed : F 0 = 0) : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b28 seed (158091,1836260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_71 (seed : F 0 = 0) : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b28 seed (174747,1838208) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_72 (seed : F 0 = 0) : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b28 seed (190331,1840060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_73 (seed : F 0 = 0) : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b28 seed (205147,1841709) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_74 (seed : F 0 = 0) : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b28 seed (218339,1843230) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_75 (seed : F 0 = 0) : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b28 seed (230507,1844631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_76 (seed : F 0 = 0) : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b28 seed (241715,1845937) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_77 (seed : F 0 = 0) : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b28 seed (252163,1847196) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_78 (seed : F 0 = 0) : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b28 seed (262235,1848384) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_79 (seed : F 0 = 0) : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b28 seed (271739,1849502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_80 (seed : F 0 = 0) : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b28 seed (280683,1850535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_81 (seed : F 0 = 0) : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b28 seed (288947,1851509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_82 (seed : F 0 = 0) : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b28 seed (296739,1852452) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_83 (seed : F 0 = 0) : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b28 seed (304283,1853313) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_84 (seed : F 0 = 0) : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b28 seed (311171,1854111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_85 (seed : F 0 = 0) : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b28 seed (317555,1854874) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_86 (seed : F 0 = 0) : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b28 seed (323659,1855594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_87 (seed : F 0 = 0) : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b28 seed (329419,1856283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_88 (seed : F 0 = 0) : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b28 seed (334931,1856921) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_89 (seed : F 0 = 0) : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b28 seed (340035,1857512) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_90 (seed : F 0 = 0) : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b28 seed (344763,1858065) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_91 (seed : F 0 = 0) : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b28 seed (349187,1858572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_92 (seed : F 0 = 0) : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b28 seed (353243,1859051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_93 (seed : F 0 = 0) : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b28 seed (357075,1859495) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_94 (seed : F 0 = 0) : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b28 seed (360627,1859923) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_95 (seed : F 0 = 0) : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b28 seed (364051,1860346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_96 (seed : F 0 = 0) : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b28 seed (367435,1860734) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_97 (seed : F 0 = 0) : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b28 seed (370539,1861084) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_98 (seed : F 0 = 0) : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b28 seed (373339,1861397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_99 (seed : F 0 = 0) : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b28 seed (375843,1861685) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_100 (seed : F 0 = 0) : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b28 seed (378147,1861938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_101 (seed : F 0 = 0) : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b28 seed (380171,1862192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_102 (seed : F 0 = 0) : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b28 seed (382203,1862413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_103 (seed : F 0 = 0) : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b28 seed (383971,1862629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_104 (seed : F 0 = 0) : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b28 seed (385699,1862841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_105 (seed : F 0 = 0) : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b28 seed (387395,1863044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_106 (seed : F 0 = 0) : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b28 seed (389019,1863233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_107 (seed : F 0 = 0) : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b28 seed (390531,1863400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_108 (seed : F 0 = 0) : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b28 seed (391867,1863575) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_109 (seed : F 0 = 0) : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b28 seed (393267,1863745) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_110 (seed : F 0 = 0) : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b28 seed (394627,1863910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_111 (seed : F 0 = 0) : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b28 seed (395947,1864054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_112 (seed : F 0 = 0) : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b28 seed (397099,1864183) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_113 (seed : F 0 = 0) : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b28 seed (398131,1864299) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_114 (seed : F 0 = 0) : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b28 seed (399059,1864418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_115 (seed : F 0 = 0) : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b28 seed (400011,1864521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_116 (seed : F 0 = 0) : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b28 seed (400835,1864607) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_117 (seed : F 0 = 0) : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b28 seed (401523,1864683) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_118 (seed : F 0 = 0) : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b28 seed (402131,1864750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_119 (seed : F 0 = 0) : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b28 seed (402667,1864806) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_120 (seed : F 0 = 0) : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b28 seed (403115,1864854) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_121 (seed : F 0 = 0) : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b28 seed (403499,1864901) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_122 (seed : F 0 = 0) : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b28 seed (403875,1864946) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_123 (seed : F 0 = 0) : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b28 seed (404235,1864985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_124 (seed : F 0 = 0) : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b28 seed (404547,1865012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_125 (seed : F 0 = 0) : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b28 seed (404763,1865044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_126 (seed : F 0 = 0) : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b28 seed (405019,1865077) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_127 (seed : F 0 = 0) : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b28 seed (405283,1865108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_128 (seed : F 0 = 0) : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b28 seed (405531,1865135) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_129 (seed : F 0 = 0) : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b28 seed (405747,1865162) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_130 (seed : F 0 = 0) : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b28 seed (405963,1865187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_131 (seed : F 0 = 0) : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b28 seed (406163,1865215) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_132 (seed : F 0 = 0) : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b28 seed (406387,1865245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_133 (seed : F 0 = 0) : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b28 seed (406627,1865262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_134 (seed : F 0 = 0) : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b28 seed (406763,1865277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_135 (seed : F 0 = 0) : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b28 seed (406883,1865295) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_136 (seed : F 0 = 0) : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b28 seed (407027,1865315) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_137 (seed : F 0 = 0) : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b28 seed (407187,1865334) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_138 (seed : F 0 = 0) : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b28 seed (407339,1865353) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_139 (seed : F 0 = 0) : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b28 seed (407491,1865367) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_140 (seed : F 0 = 0) : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b28 seed (407603,1865380) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_141 (seed : F 0 = 0) : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b28 seed (407707,1865392) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_142 (seed : F 0 = 0) : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b28 seed (407803,1865400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_143 (seed : F 0 = 0) : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b28 seed (407867,1865408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_144 (seed : F 0 = 0) : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b28 seed (407931,1865416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_145 (seed : F 0 = 0) : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b28 seed (407995,1865425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_146 (seed : F 0 = 0) : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b28 seed (408067,1865436) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_147 (seed : F 0 = 0) : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b28 seed (408155,1865443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_148 (seed : F 0 = 0) : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b28 seed (408211,1865453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_149 (seed : F 0 = 0) : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b28 seed (408291,1865465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_150 (seed : F 0 = 0) : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b28 seed (408387,1865477) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_151 (seed : F 0 = 0) : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b28 seed (408483,1865484) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_152 (seed : F 0 = 0) : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b28 seed (408539,1865491) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_153 (seed : F 0 = 0) : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b28 seed (408595,1865496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_154 (seed : F 0 = 0) : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b28 seed (408635,1865502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_155 (seed : F 0 = 0) : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b28 seed (408683,1865506) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_156 (seed : F 0 = 0) : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b28 seed (408715,1865510) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_157 (seed : F 0 = 0) : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b28 seed (408747,1865518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_158 (seed : F 0 = 0) : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b28 seed (408811,1865528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_159 (seed : F 0 = 0) : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b28 seed (408891,1865537) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_160 (seed : F 0 = 0) : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b28 seed (408963,1865545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_161 (seed : F 0 = 0) : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b28 seed (409027,1865553) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_162 (seed : F 0 = 0) : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b28 seed (409091,1865556) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_163 (seed : F 0 = 0) : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b28 seed (409115,1865558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_164 (seed : F 0 = 0) : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b28 seed (409131,1865560) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_165 (seed : F 0 = 0) : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b28 seed (409147,1865562) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_166 (seed : F 0 = 0) : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b28 seed (409163,1865564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_167 (seed : F 0 = 0) : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b28 seed (409179,1865566) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_168 (seed : F 0 = 0) : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b28 seed (409195,1865568) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_169 (seed : F 0 = 0) : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b28 seed (409211,1865571) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_170 (seed : F 0 = 0) : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b28 seed (409235,1865576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_171 (seed : F 0 = 0) : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b28 seed (409275,1865581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_172 (seed : F 0 = 0) : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b28 seed (409315,1865586) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_173 (seed : F 0 = 0) : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b28 seed (409355,1865592) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_174 (seed : F 0 = 0) : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b28 seed (409403,1865599) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_175 (seed : F 0 = 0) : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b28 seed (409459,1865605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_176 (seed : F 0 = 0) : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b28 seed (409507,1865609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_177 (seed : F 0 = 0) : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b28 seed (409539,1865611) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_178 (seed : F 0 = 0) : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b28 seed (409555,1865613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_179 (seed : F 0 = 0) : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b28 seed (409571,1865616) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_180 (seed : F 0 = 0) : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b28 seed (409595,1865619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_181 (seed : F 0 = 0) : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b28 seed (409619,1865620) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_182 (seed : F 0 = 0) : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b28 seed (409627,1865621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_183 (seed : F 0 = 0) : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b28 seed (409635,1865622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_1 (seed : F 0 = 0) : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 seed (279880,119034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_2 (seed : F 0 = 0) : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b3 seed (266038,259214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_3 (seed : F 0 = 0) : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b5 seed (408996,414051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_4 (seed : F 0 = 0) : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b8 seed (152253,580583) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_5 (seed : F 0 = 0) : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b10 seed (519203,756056) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_6 (seed : F 0 = 0) : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b13 seed (437865,938197) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_7 (seed : F 0 = 0) : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b16 seed (413206,1124903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_8 (seed : F 0 = 0) : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b19 seed (427349,1314108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_9 (seed : F 0 = 0) : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b22 seed (462733,1504069) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_10 (seed : F 0 = 0) : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b25 seed (504544,1693425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_11 (seed : F 0 = 0) : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b29 seed (16926,1880891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_12 (seed : F 0 = 0) : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (b32 seed (37529,2065290) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_13 (seed : F 0 = 0) : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (b35 seed (32062,2245457) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_14 (seed : F 0 = 0) : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (b37 seed (514910,2421123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_15 (seed : F 0 = 0) : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b40 seed (435213,2591310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_16 (seed : F 0 = 0) : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b43 seed (308944,2755710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_17 (seed : F 0 = 0) : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b46 seed (133486,2913717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_18 (seed : F 0 = 0) : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (b48 seed (427974,3065309) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_19 (seed : F 0 = 0) : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b51 seed (143648,3210262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_20 (seed : F 0 = 0) : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b53 seed (327176,3348545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_21 (seed : F 0 = 0) : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b55 seed (454010,3480088) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_22 (seed : F 0 = 0) : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b57 seed (523553,3604998) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_23 (seed : F 0 = 0) : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b60 seed (12430,3723234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_24 (seed : F 0 = 0) : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b61 seed (493150,3835033) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_25 (seed : F 0 = 0) : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b63 seed (394870,3940713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_26 (seed : F 0 = 0) : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b65 seed (244578,4040390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_27 (seed : F 0 = 0) : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b67 seed (43260,4134242) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_28 (seed : F 0 = 0) : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b68 seed (316716,4222496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_29 (seed : F 0 = 0) : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b70 seed (18303,4305404) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_30 (seed : F 0 = 0) : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b71 seed (198735,4383125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_31 (seed : F 0 = 0) : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b72 seed (335078,4456111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_32 (seed : F 0 = 0) : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b73 seed (431173,4524314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_33 (seed : F 0 = 0) : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b74 seed (486612,4587988) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_34 (seed : F 0 = 0) : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b75 seed (503555,4647520) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_35 (seed : F 0 = 0) : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b76 seed (485291,4703080) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_36 (seed : F 0 = 0) : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b77 seed (433265,4755110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_37 (seed : F 0 = 0) : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b78 seed (351234,4803602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_38 (seed : F 0 = 0) : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b79 seed (239130,4848793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_39 (seed : F 0 = 0) : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b80 seed (98968,4890949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_40 (seed : F 0 = 0) : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b80 seed (457294,4930147) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_41 (seed : F 0 = 0) : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b81 seed (266191,4966595) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_42 (seed : F 0 = 0) : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b82 seed (51713,5000558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_43 (seed : F 0 = 0) : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b82 seed (340398,5032102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_44 (seed : F 0 = 0) : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b83 seed (84236,5061419) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_45 (seed : F 0 = 0) : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b83 seed (333431,5088618) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_46 (seed : F 0 = 0) : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b84 seed (40336,5113938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_47 (seed : F 0 = 0) : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b84 seed (255556,5137403) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_48 (seed : F 0 = 0) : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b84 seed (455009,5159323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_49 (seed : F 0 = 0) : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b85 seed (117043,5179684) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_50 (seed : F 0 = 0) : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b85 seed (290111,5198433) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_51 (seed : F 0 = 0) : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b85 seed (449478,5215792) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_52 (seed : F 0 = 0) : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b86 seed (72743,5231992) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_53 (seed : F 0 = 0) : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b86 seed (210443,5247020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_54 (seed : F 0 = 0) : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b86 seed (338181,5260950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_55 (seed : F 0 = 0) : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b86 seed (456586,5273893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_56 (seed : F 0 = 0) : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b87 seed (42316,5286005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_57 (seed : F 0 = 0) : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b87 seed (145268,5297154) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_58 (seed : F 0 = 0) : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b87 seed (240034,5307546) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_59 (seed : F 0 = 0) : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b87 seed (328366,5317100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_60 (seed : F 0 = 0) : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b87 seed (409575,5325971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_61 (seed : F 0 = 0) : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b87 seed (484979,5334206) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_62 (seed : F 0 = 0) : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b88 seed (30690,5341800) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_63 (seed : F 0 = 0) : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b88 seed (95239,5348845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_64 (seed : F 0 = 0) : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b88 seed (155122,5355368) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_65 (seed : F 0 = 0) : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b88 seed (210567,5361437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_66 (seed : F 0 = 0) : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b88 seed (262154,5367061) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_67 (seed : F 0 = 0) : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b88 seed (309958,5372301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_68 (seed : F 0 = 0) : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b88 seed (354498,5377109) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_69 (seed : F 0 = 0) : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b88 seed (395366,5381494) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_70 (seed : F 0 = 0) : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b88 seed (432638,5385526) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_71 (seed : F 0 = 0) : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b88 seed (466910,5389323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_72 (seed : F 0 = 0) : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b88 seed (499185,5392820) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_73 (seed : F 0 = 0) : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b89 seed (4623,5396054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_74 (seed : F 0 = 0) : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b89 seed (32112,5399087) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_75 (seed : F 0 = 0) : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b89 seed (57893,5401860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_76 (seed : F 0 = 0) : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b89 seed (81463,5404474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_77 (seed : F 0 = 0) : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b89 seed (103682,5406883) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_78 (seed : F 0 = 0) : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b89 seed (124159,5409098) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_79 (seed : F 0 = 0) : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b89 seed (142986,5411117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_80 (seed : F 0 = 0) : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b89 seed (160148,5413001) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_81 (seed : F 0 = 0) : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b89 seed (176162,5414740) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_82 (seed : F 0 = 0) : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b89 seed (190943,5416312) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_83 (seed : F 0 = 0) : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b89 seed (204305,5417771) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_84 (seed : F 0 = 0) : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b89 seed (216707,5419133) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_85 (seed : F 0 = 0) : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b89 seed (228284,5420373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_86 (seed : F 0 = 0) : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b89 seed (238824,5421493) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_87 (seed : F 0 = 0) : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b89 seed (248344,5422577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_88 (seed : F 0 = 0) : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b89 seed (257558,5423570) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_89 (seed : F 0 = 0) : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b89 seed (265998,5424487) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_90 (seed : F 0 = 0) : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b89 seed (273793,5425333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_91 (seed : F 0 = 0) : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b89 seed (280984,5426131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_92 (seed : F 0 = 0) : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b89 seed (287767,5426889) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_93 (seed : F 0 = 0) : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b89 seed (294210,5427596) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_94 (seed : F 0 = 0) : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b89 seed (300219,5428267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_95 (seed : F 0 = 0) : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b89 seed (305923,5428894) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_96 (seed : F 0 = 0) : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b89 seed (311252,5429459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_97 (seed : F 0 = 0) : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b89 seed (316055,5429963) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_98 (seed : F 0 = 0) : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b89 seed (320339,5430453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_99 (seed : F 0 = 0) : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b89 seed (324504,5430896) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_100 (seed : F 0 = 0) : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b89 seed (328269,5431301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_101 (seed : F 0 = 0) : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b89 seed (331712,5431668) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_102 (seed : F 0 = 0) : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b89 seed (334831,5432013) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_103 (seed : F 0 = 0) : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b89 seed (337764,5432322) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_104 (seed : F 0 = 0) : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b89 seed (340390,5432622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_105 (seed : F 0 = 0) : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b89 seed (342940,5432898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_106 (seed : F 0 = 0) : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b89 seed (345286,5433138) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_107 (seed : F 0 = 0) : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b89 seed (347326,5433369) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_108 (seed : F 0 = 0) : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b89 seed (349290,5433588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_109 (seed : F 0 = 0) : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b89 seed (351151,5433819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_110 (seed : F 0 = 0) : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b89 seed (353115,5434045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_111 (seed : F 0 = 0) : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b89 seed (355036,5434256) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_112 (seed : F 0 = 0) : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b89 seed (356829,5434460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_113 (seed : F 0 = 0) : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b89 seed (358563,5434647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_114 (seed : F 0 = 0) : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b89 seed (360153,5434813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_115 (seed : F 0 = 0) : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b89 seed (361564,5434965) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_116 (seed : F 0 = 0) : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b89 seed (362856,5435111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_117 (seed : F 0 = 0) : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b89 seed (364097,5435232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_118 (seed : F 0 = 0) : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b89 seed (365125,5435352) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_119 (seed : F 0 = 0) : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b89 seed (366145,5435466) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_120 (seed : F 0 = 0) : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b89 seed (367114,5435576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_121 (seed : F 0 = 0) : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b89 seed (368049,5435680) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_122 (seed : F 0 = 0) : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b89 seed (368933,5435789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_123 (seed : F 0 = 0) : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b89 seed (369860,5435898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_124 (seed : F 0 = 0) : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b89 seed (370786,5435997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_125 (seed : F 0 = 0) : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b89 seed (371628,5436083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_126 (seed : F 0 = 0) : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b89 seed (372359,5436164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_127 (seed : F 0 = 0) : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b89 seed (373047,5436245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_128 (seed : F 0 = 0) : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b89 seed (373736,5436326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_129 (seed : F 0 = 0) : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b89 seed (374424,5436398) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_130 (seed : F 0 = 0) : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b89 seed (375036,5436456) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_131 (seed : F 0 = 0) : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b89 seed (375529,5436518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_132 (seed : F 0 = 0) : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b89 seed (376056,5436577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_133 (seed : F 0 = 0) : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b89 seed (376558,5436622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_134 (seed : F 0 = 0) : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b89 seed (376940,5436664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_135 (seed : F 0 = 0) : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b89 seed (377297,5436713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_136 (seed : F 0 = 0) : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b89 seed (377714,5436762) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_137 (seed : F 0 = 0) : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b89 seed (378130,5436803) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_138 (seed : F 0 = 0) : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b89 seed (378479,5436837) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_139 (seed : F 0 = 0) : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b89 seed (378768,5436869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_140 (seed : F 0 = 0) : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b89 seed (379040,5436906) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_141 (seed : F 0 = 0) : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b89 seed (379354,5436943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_142 (seed : F 0 = 0) : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b89 seed (379669,5436972) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_143 (seed : F 0 = 0) : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b89 seed (379915,5436997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_144 (seed : F 0 = 0) : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b89 seed (380128,5437020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_145 (seed : F 0 = 0) : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b89 seed (380323,5437034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_146 (seed : F 0 = 0) : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b89 seed (380442,5437047) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_147 (seed : F 0 = 0) : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b89 seed (380553,5437058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_148 (seed : F 0 = 0) : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b89 seed (380646,5437067) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_149 (seed : F 0 = 0) : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b89 seed (380723,5437078) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_150 (seed : F 0 = 0) : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b89 seed (380816,5437085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_151 (seed : F 0 = 0) : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b89 seed (380876,5437089) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_152 (seed : F 0 = 0) : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b89 seed (380910,5437092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_153 (seed : F 0 = 0) : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b89 seed (380935,5437094) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_154 (seed : F 0 = 0) : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b89 seed (380952,5437096) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_155 (seed : F 0 = 0) : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b89 seed (380969,5437097) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_156 (seed : F 0 = 0) : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b89 seed (380978,5437099) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_157 (seed : F 0 = 0) : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b89 seed (380995,5437102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_158 (seed : F 0 = 0) : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b89 seed (381020,5437106) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_159 (seed : F 0 = 0) : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b89 seed (381054,5437108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_160 (seed : F 0 = 0) : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b89 seed (381071,5437110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_161 (seed : F 0 = 0) : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b89 seed (381088,5437115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_162 (seed : F 0 = 0) : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b89 seed (381131,5437119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_163 (seed : F 0 = 0) : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b89 seed (381165,5437122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_164 (seed : F 0 = 0) : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b89 seed (381190,5437123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_165 (seed : F 0 = 0) : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b89 seed (381199,5437125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_166 (seed : F 0 = 0) : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b89 seed (381216,5437128) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_167 (seed : F 0 = 0) : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b89 seed (381241,5437129) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_168 (seed : F 0 = 0) : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b89 seed (381250,5437130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_169 (seed : F 0 = 0) : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b89 seed (381258,5437131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 (seed : F 0 = 0) : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 seed (416676,209459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_2 (seed : F 0 = 0) : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b6 seed (228954,457971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_3 (seed : F 0 = 0) : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b10 seed (368418,737558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_4 (seed : F 0 = 0) : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b15 seed (263271,1043763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_5 (seed : F 0 = 0) : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b20 seed (397686,1372714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_6 (seed : F 0 = 0) : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b26 seed (212529,1720515) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_7 (seed : F 0 = 0) : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b32 seed (197022,2083732) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_8 (seed : F 0 = 0) : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b38 seed (320259,2458763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_9 (seed : F 0 = 0) : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b45 seed (25536,2842361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_10 (seed : F 0 = 0) : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b51 seed (332202,3231448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_11 (seed : F 0 = 0) : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b58 seed (163983,3623389) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_12 (seed : F 0 = 0) : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b65 seed (21450,4015700) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_13 (seed : F 0 = 0) : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b71 seed (406533,4406072) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_14 (seed : F 0 = 0) : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b78 seed (249879,4792474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_15 (seed : F 0 = 0) : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b85 seed (57495,5173194) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_16 (seed : F 0 = 0) : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b91 seed (338259,5546699) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_17 (seed : F 0 = 0) : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (b98 seed (29802,5911813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_18 (seed : F 0 = 0) : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (b104 seed (170112,6267631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_19 (seed : F 0 = 0) : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (b110 seed (226758,6612841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_20 (seed : F 0 = 0) : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (b116 seed (187932,6946893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_21 (seed : F 0 = 0) : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (b122 seed (48684,7269584) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_22 (seed : F 0 = 0) : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b127 seed (331473,7580265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_23 (seed : F 0 = 0) : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (b132 seed (506172,7878721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_24 (seed : F 0 = 0) : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (b138 seed (46560,8165104) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_25 (seed : F 0 = 0) : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (b143 seed (2577,8439145) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_26 (seed : F 0 = 0) : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (b147 seed (371802,8700695) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_27 (seed : F 0 = 0) : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (b152 seed (104322,8950090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_28 (seed : F 0 = 0) : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b156 seed (251733,9187710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_29 (seed : F 0 = 0) : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (b160 seed (293169,9413625) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_30 (seed : F 0 = 0) : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (b164 seed (229260,9628379) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_31 (seed : F 0 = 0) : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (b168 seed (64902,9832119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_32 (seed : F 0 = 0) : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (b171 seed (325704,10025401) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_33 (seed : F 0 = 0) : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (b174 seed (492384,10207845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_34 (seed : F 0 = 0) : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (b178 seed (37236,10380687) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_35 (seed : F 0 = 0) : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (b181 seed (19956,10543867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_36 (seed : F 0 = 0) : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b183 seed (440004,10697708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_37 (seed : F 0 = 0) : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (b186 seed (251715,10842942) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_38 (seed : F 0 = 0) : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (b188 seed (510249,10979465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_39 (seed : F 0 = 0) : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b191 seed (166098,11108192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_40 (seed : F 0 = 0) : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b193 seed (276069,11229265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_41 (seed : F 0 = 0) : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b195 seed (317154,11343268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_42 (seed : F 0 = 0) : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b197 seed (294609,11450429) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_43 (seed : F 0 = 0) : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b199 seed (210486,11551059) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_44 (seed : F 0 = 0) : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b201 seed (67584,11645656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_45 (seed : F 0 = 0) : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b202 seed (394671,11734473) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_1 (seed : F 0 = 0) : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b4 seed (29187,297063) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_2 (seed : F 0 = 0) : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b9 seed (255496,658710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_3 (seed : F 0 = 0) : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b16 seed (21140,1077750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_4 (seed : F 0 = 0) : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b23 seed (332018,1550468) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_5 (seed : F 0 = 0) : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b32 seed (104265,2073026) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_6 (seed : F 0 = 0) : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b41 seed (349992,2641125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_7 (seed : F 0 = 0) : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b51 seed (504073,3250630) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_8 (seed : F 0 = 0) : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b63 seed (2938,3897142) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_9 (seed : F 0 = 0) : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b74 seed (377656,4576011) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_10 (seed : F 0 = 0) : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b87 seed (11194,5282543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_11 (seed : F 0 = 0) : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b99 seed (431816,6012268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_12 (seed : F 0 = 0) : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (b113 seed (24199,6760431) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_13 (seed : F 0 = 0) : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (b126 seed (316030,7522641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_14 (seed : F 0 = 0) : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b140 seed (217021,8294860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_15 (seed : F 0 = 0) : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b154 seed (213097,9072581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_16 (seed : F 0 = 0) : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b168 seed (261443,9852785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_17 (seed : F 0 = 0) : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b182 seed (333377,10631614) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_18 (seed : F 0 = 0) : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b196 seed (392248,11405867) (by decide)) (by decide)

theorem finishSeam (seed : F 0 = 0) : Nat.primeCounting' 213908688 = 11805223 :=
  read (n := 213908688) (e203 seed) (by decide)

end ForwardRanks854.Table

namespace W854.Interval
open W854.Forward ForwardRanks854.Table

def v16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope16 (seed : F 0 = 0) : 1868322 ≤ (step 16)^[183] 1 := by
  have rows : AllRanks (requirements 16 1 v16) :=
    ⟨(q16_1 seed).ge, (q16_2 seed).ge, (q16_3 seed).ge, (q16_4 seed).ge, (q16_5 seed).ge, (q16_6 seed).ge, (q16_7 seed).ge, (q16_8 seed).ge, (q16_9 seed).ge, (q16_10 seed).ge, (q16_11 seed).ge, (q16_12 seed).ge, (q16_13 seed).ge, (q16_14 seed).ge, (q16_15 seed).ge, (q16_16 seed).ge, (q16_17 seed).ge, (q16_18 seed).ge, (q16_19 seed).ge, (q16_20 seed).ge, (q16_21 seed).ge, (q16_22 seed).ge, (q16_23 seed).ge, (q16_24 seed).ge, (q16_25 seed).ge, (q16_26 seed).ge, (q16_27 seed).ge, (q16_28 seed).ge, (q16_29 seed).ge, (q16_30 seed).ge, (q16_31 seed).ge, (q16_32 seed).ge, (q16_33 seed).ge, (q16_34 seed).ge, (q16_35 seed).ge, (q16_36 seed).ge, (q16_37 seed).ge, (q16_38 seed).ge, (q16_39 seed).ge, (q16_40 seed).ge, (q16_41 seed).ge, (q16_42 seed).ge, (q16_43 seed).ge, (q16_44 seed).ge, (q16_45 seed).ge, (q16_46 seed).ge, (q16_47 seed).ge, (q16_48 seed).ge, (q16_49 seed).ge, (q16_50 seed).ge, (q16_51 seed).ge, (q16_52 seed).ge, (q16_53 seed).ge, (q16_54 seed).ge, (q16_55 seed).ge, (q16_56 seed).ge, (q16_57 seed).ge, (q16_58 seed).ge, (q16_59 seed).ge, (q16_60 seed).ge, (q16_61 seed).ge, (q16_62 seed).ge, (q16_63 seed).ge, (q16_64 seed).ge, (q16_65 seed).ge, (q16_66 seed).ge, (q16_67 seed).ge, (q16_68 seed).ge, (q16_69 seed).ge, (q16_70 seed).ge, (q16_71 seed).ge, (q16_72 seed).ge, (q16_73 seed).ge, (q16_74 seed).ge, (q16_75 seed).ge, (q16_76 seed).ge, (q16_77 seed).ge, (q16_78 seed).ge, (q16_79 seed).ge, (q16_80 seed).ge, (q16_81 seed).ge, (q16_82 seed).ge, (q16_83 seed).ge, (q16_84 seed).ge, (q16_85 seed).ge, (q16_86 seed).ge, (q16_87 seed).ge, (q16_88 seed).ge, (q16_89 seed).ge, (q16_90 seed).ge, (q16_91 seed).ge, (q16_92 seed).ge, (q16_93 seed).ge, (q16_94 seed).ge, (q16_95 seed).ge, (q16_96 seed).ge, (q16_97 seed).ge, (q16_98 seed).ge, (q16_99 seed).ge, (q16_100 seed).ge, (q16_101 seed).ge, (q16_102 seed).ge, (q16_103 seed).ge, (q16_104 seed).ge, (q16_105 seed).ge, (q16_106 seed).ge, (q16_107 seed).ge, (q16_108 seed).ge, (q16_109 seed).ge, (q16_110 seed).ge, (q16_111 seed).ge, (q16_112 seed).ge, (q16_113 seed).ge, (q16_114 seed).ge, (q16_115 seed).ge, (q16_116 seed).ge, (q16_117 seed).ge, (q16_118 seed).ge, (q16_119 seed).ge, (q16_120 seed).ge, (q16_121 seed).ge, (q16_122 seed).ge, (q16_123 seed).ge, (q16_124 seed).ge, (q16_125 seed).ge, (q16_126 seed).ge, (q16_127 seed).ge, (q16_128 seed).ge, (q16_129 seed).ge, (q16_130 seed).ge, (q16_131 seed).ge, (q16_132 seed).ge, (q16_133 seed).ge, (q16_134 seed).ge, (q16_135 seed).ge, (q16_136 seed).ge, (q16_137 seed).ge, (q16_138 seed).ge, (q16_139 seed).ge, (q16_140 seed).ge, (q16_141 seed).ge, (q16_142 seed).ge, (q16_143 seed).ge, (q16_144 seed).ge, (q16_145 seed).ge, (q16_146 seed).ge, (q16_147 seed).ge, (q16_148 seed).ge, (q16_149 seed).ge, (q16_150 seed).ge, (q16_151 seed).ge, (q16_152 seed).ge, (q16_153 seed).ge, (q16_154 seed).ge, (q16_155 seed).ge, (q16_156 seed).ge, (q16_157 seed).ge, (q16_158 seed).ge, (q16_159 seed).ge, (q16_160 seed).ge, (q16_161 seed).ge, (q16_162 seed).ge, (q16_163 seed).ge, (q16_164 seed).ge, (q16_165 seed).ge, (q16_166 seed).ge, (q16_167 seed).ge, (q16_168 seed).ge, (q16_169 seed).ge, (q16_170 seed).ge, (q16_171 seed).ge, (q16_172 seed).ge, (q16_173 seed).ge, (q16_174 seed).ge, (q16_175 seed).ge, (q16_176 seed).ge, (q16_177 seed).ge, (q16_178 seed).ge, (q16_179 seed).ge, (q16_180 seed).ge, (q16_181 seed).ge, (q16_182 seed).ge, (q16_183 seed).ge, trivial⟩
  have good := fromRanks 16 v16 (a := 1) (by decide +kernel) (allRanks_sound rows)
  exact (show 1868322 ≤ lastFrom 1 v16 from by decide +kernel).trans
    (follow 16 v16 (a := 1) (start := 1) le_rfl good)

def v17 : List ℕ := [121734,261914,416751,583283,758756,940897,1127603,1316808,1506769,1696125,1883591,2067990,2248157,2423823,2594010,2758410,2916417,3068009,3212962,3351245,3482788,3607698,3725934,3837733,3943413,4043090,4136942,4225196,4308104,4385825,4458811,4527014,4590688,4650220,4705780,4757810,4806302,4851493,4893649,4932847,4969295,5003258,5034802,5064119,5091318,5116638,5140103,5162023,5182384,5201133,5218492,5234692,5249720,5263650,5276593,5288705,5299854,5310246,5319800,5328671,5336906,5344500,5351545,5358068,5364137,5369761,5375001,5379809,5384194,5388226,5392023,5395520,5398754,5401787,5404560,5407174,5409583,5411798,5413817,5415701,5417440,5419012,5420471,5421833,5423073,5424193,5425277,5426270,5427187,5428033,5428831,5429589,5430296,5430967,5431594,5432159,5432663,5433153,5433596,5434001,5434368,5434713,5435022,5435322,5435598,5435838,5436069,5436288,5436519,5436745,5436956,5437160,5437347,5437513,5437665,5437811,5437932,5438052,5438166,5438276,5438380,5438489,5438598,5438697,5438783,5438864,5438945,5439026,5439098,5439156,5439218,5439277,5439322,5439364,5439413,5439462,5439503,5439537,5439569,5439606,5439643,5439672,5439697,5439720,5439734,5439747,5439758,5439767,5439778,5439785,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439810,5439815,5439819,5439822,5439823,5439825,5439828,5439829,5439830,5439831]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope17 (seed : F 0 = 0) : 5439831 ≤ (step 17)^[169] 1 := by
  have rows : AllRanks (requirements 17 1 v17) :=
    ⟨(q17_1 seed).ge, (q17_2 seed).ge, (q17_3 seed).ge, (q17_4 seed).ge, (q17_5 seed).ge, (q17_6 seed).ge, (q17_7 seed).ge, (q17_8 seed).ge, (q17_9 seed).ge, (q17_10 seed).ge, (q17_11 seed).ge, (q17_12 seed).ge, (q17_13 seed).ge, (q17_14 seed).ge, (q17_15 seed).ge, (q17_16 seed).ge, (q17_17 seed).ge, (q17_18 seed).ge, (q17_19 seed).ge, (q17_20 seed).ge, (q17_21 seed).ge, (q17_22 seed).ge, (q17_23 seed).ge, (q17_24 seed).ge, (q17_25 seed).ge, (q17_26 seed).ge, (q17_27 seed).ge, (q17_28 seed).ge, (q17_29 seed).ge, (q17_30 seed).ge, (q17_31 seed).ge, (q17_32 seed).ge, (q17_33 seed).ge, (q17_34 seed).ge, (q17_35 seed).ge, (q17_36 seed).ge, (q17_37 seed).ge, (q17_38 seed).ge, (q17_39 seed).ge, (q17_40 seed).ge, (q17_41 seed).ge, (q17_42 seed).ge, (q17_43 seed).ge, (q17_44 seed).ge, (q17_45 seed).ge, (q17_46 seed).ge, (q17_47 seed).ge, (q17_48 seed).ge, (q17_49 seed).ge, (q17_50 seed).ge, (q17_51 seed).ge, (q17_52 seed).ge, (q17_53 seed).ge, (q17_54 seed).ge, (q17_55 seed).ge, (q17_56 seed).ge, (q17_57 seed).ge, (q17_58 seed).ge, (q17_59 seed).ge, (q17_60 seed).ge, (q17_61 seed).ge, (q17_62 seed).ge, (q17_63 seed).ge, (q17_64 seed).ge, (q17_65 seed).ge, (q17_66 seed).ge, (q17_67 seed).ge, (q17_68 seed).ge, (q17_69 seed).ge, (q17_70 seed).ge, (q17_71 seed).ge, (q17_72 seed).ge, (q17_73 seed).ge, (q17_74 seed).ge, (q17_75 seed).ge, (q17_76 seed).ge, (q17_77 seed).ge, (q17_78 seed).ge, (q17_79 seed).ge, (q17_80 seed).ge, (q17_81 seed).ge, (q17_82 seed).ge, (q17_83 seed).ge, (q17_84 seed).ge, (q17_85 seed).ge, (q17_86 seed).ge, (q17_87 seed).ge, (q17_88 seed).ge, (q17_89 seed).ge, (q17_90 seed).ge, (q17_91 seed).ge, (q17_92 seed).ge, (q17_93 seed).ge, (q17_94 seed).ge, (q17_95 seed).ge, (q17_96 seed).ge, (q17_97 seed).ge, (q17_98 seed).ge, (q17_99 seed).ge, (q17_100 seed).ge, (q17_101 seed).ge, (q17_102 seed).ge, (q17_103 seed).ge, (q17_104 seed).ge, (q17_105 seed).ge, (q17_106 seed).ge, (q17_107 seed).ge, (q17_108 seed).ge, (q17_109 seed).ge, (q17_110 seed).ge, (q17_111 seed).ge, (q17_112 seed).ge, (q17_113 seed).ge, (q17_114 seed).ge, (q17_115 seed).ge, (q17_116 seed).ge, (q17_117 seed).ge, (q17_118 seed).ge, (q17_119 seed).ge, (q17_120 seed).ge, (q17_121 seed).ge, (q17_122 seed).ge, (q17_123 seed).ge, (q17_124 seed).ge, (q17_125 seed).ge, (q17_126 seed).ge, (q17_127 seed).ge, (q17_128 seed).ge, (q17_129 seed).ge, (q17_130 seed).ge, (q17_131 seed).ge, (q17_132 seed).ge, (q17_133 seed).ge, (q17_134 seed).ge, (q17_135 seed).ge, (q17_136 seed).ge, (q17_137 seed).ge, (q17_138 seed).ge, (q17_139 seed).ge, (q17_140 seed).ge, (q17_141 seed).ge, (q17_142 seed).ge, (q17_143 seed).ge, (q17_144 seed).ge, (q17_145 seed).ge, (q17_146 seed).ge, (q17_147 seed).ge, (q17_148 seed).ge, (q17_149 seed).ge, (q17_150 seed).ge, (q17_151 seed).ge, (q17_152 seed).ge, (q17_153 seed).ge, (q17_154 seed).ge, (q17_155 seed).ge, (q17_156 seed).ge, (q17_157 seed).ge, (q17_158 seed).ge, (q17_159 seed).ge, (q17_160 seed).ge, (q17_161 seed).ge, (q17_162 seed).ge, (q17_163 seed).ge, (q17_164 seed).ge, (q17_165 seed).ge, (q17_166 seed).ge, (q17_167 seed).ge, (q17_168 seed).ge, (q17_169 seed).ge, trivial⟩
  have good := fromRanks 17 v17 (a := 1) (by decide +kernel) (allRanks_sound rows)
  exact (show 5439831 ≤ lastFrom 1 v17 from by decide +kernel).trans
    (follow 17 v17 (a := 1) (start := 1) le_rfl good)

def v18 : List ℕ := [212159,460671,740258,1046463,1375414,1723215,2086432,2461463,2845061,3234148,3626089,4018400,4408772,4795174,5175894,5549399,5914513,6270331,6615541,6949593,7272284,7582965,7881421,8167804,8441845,8703395,8952790,9190410,9416325,9631079,9834819,10028101,10210545,10383387,10546567,10700408,10845642,10982165,11110892,11231965,11345968,11453129,11553759,11648356,11737173]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope18 (seed : F 0 = 0) : 11737173 ≤ (step 18)^[45] 1 := by
  have rows : AllRanks (requirements 18 1 v18) :=
    ⟨(q18_1 seed).ge, (q18_2 seed).ge, (q18_3 seed).ge, (q18_4 seed).ge, (q18_5 seed).ge, (q18_6 seed).ge, (q18_7 seed).ge, (q18_8 seed).ge, (q18_9 seed).ge, (q18_10 seed).ge, (q18_11 seed).ge, (q18_12 seed).ge, (q18_13 seed).ge, (q18_14 seed).ge, (q18_15 seed).ge, (q18_16 seed).ge, (q18_17 seed).ge, (q18_18 seed).ge, (q18_19 seed).ge, (q18_20 seed).ge, (q18_21 seed).ge, (q18_22 seed).ge, (q18_23 seed).ge, (q18_24 seed).ge, (q18_25 seed).ge, (q18_26 seed).ge, (q18_27 seed).ge, (q18_28 seed).ge, (q18_29 seed).ge, (q18_30 seed).ge, (q18_31 seed).ge, (q18_32 seed).ge, (q18_33 seed).ge, (q18_34 seed).ge, (q18_35 seed).ge, (q18_36 seed).ge, (q18_37 seed).ge, (q18_38 seed).ge, (q18_39 seed).ge, (q18_40 seed).ge, (q18_41 seed).ge, (q18_42 seed).ge, (q18_43 seed).ge, (q18_44 seed).ge, (q18_45 seed).ge, trivial⟩
  have good := fromRanks 18 v18 (a := 1) (by decide +kernel) (allRanks_sound rows)
  exact (show 11737173 ≤ lastFrom 1 v18 from by decide +kernel).trans
    (follow 18 v18 (a := 1) (start := 1) le_rfl good)

def v19 : List ℕ := [299763,661410,1080450,1553168,2075726,2643825,3253330,3899842,4578711,5285243,6014968,6763131,7525341,8297560,9075281,9855485,10634314,11408567]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 (seed : F 0 = 0) : 11408567 ≤ (step 19)^[18] 1 := by
  have rows : AllRanks (requirements 19 1 v19) :=
    ⟨(q19_1 seed).ge, (q19_2 seed).ge, (q19_3 seed).ge, (q19_4 seed).ge, (q19_5 seed).ge, (q19_6 seed).ge, (q19_7 seed).ge, (q19_8 seed).ge, (q19_9 seed).ge, (q19_10 seed).ge, (q19_11 seed).ge, (q19_12 seed).ge, (q19_13 seed).ge, (q19_14 seed).ge, (q19_15 seed).ge, (q19_16 seed).ge, (q19_17 seed).ge, (q19_18 seed).ge, trivial⟩
  have good := fromRanks 19 v19 (a := 1) (by decide +kernel) (allRanks_sound rows)
  exact (show 11408567 ≤ lastFrom 1 v19 from by decide +kernel).trans
    (follow 19 v19 (a := 1) (start := 1) le_rfl good)

end W854.Interval

open ForwardRanks854.Table W854.Interval in
/-- The rank seam and the trajectories through this sieve interval. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H1 := by
  have seed : F 0 = 0 := initial
  refine ⟨finishSeam seed, ?_⟩
  intro k lo hi
  interval_cases k
  · exact slope16 seed
  · exact slope17 seed
  · exact slope18 seed
  · exact slope19 seed
