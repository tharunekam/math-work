import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Forward rank interval 4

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

def r456 : List (ℕ × ℕ) := [(524286,25313454)]
set_option maxRecDepth 250000 in
theorem b456 (seed : F 239074416 = 25260942) : Good 239074416 r456 := seal 239074416 524286 24301 25260942 r456 (by decide) seed (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e456 (seed : F 239074416 = 25260942) : F 239598702 = 25313454 := b456 seed (524286,25313454) (by decide)

def r457 : List (ℕ × ℕ) := [(524286,25366097)]
set_option maxRecDepth 250000 in
theorem b457 (seed : F 239074416 = 25260942) : Good 239598702 r457 := seal 239598702 524286 24301 25313454 r457 (by decide) (e456 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e457 (seed : F 239074416 = 25260942) : F 240122988 = 25366097 := b457 seed (524286,25366097) (by decide)

def r458 : List (ℕ × ℕ) := [(524286,25418472)]
set_option maxRecDepth 250000 in
theorem b458 (seed : F 239074416 = 25260942) : Good 240122988 r458 := seal 240122988 524286 24301 25366097 r458 (by decide) (e457 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e458 (seed : F 239074416 = 25260942) : F 240647274 = 25418472 := b458 seed (524286,25418472) (by decide)

def r459 : List (ℕ × ℕ) := [(524286,25470849)]
set_option maxRecDepth 250000 in
theorem b459 (seed : F 239074416 = 25260942) : Good 240647274 r459 := seal 240647274 524286 24301 25418472 r459 (by decide) (e458 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e459 (seed : F 239074416 = 25260942) : F 241171560 = 25470849 := b459 seed (524286,25470849) (by decide)

def r460 : List (ℕ × ℕ) := [(524286,25523299)]
set_option maxRecDepth 250000 in
theorem b460 (seed : F 239074416 = 25260942) : Good 241171560 r460 := seal 241171560 524286 24301 25470849 r460 (by decide) (e459 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e460 (seed : F 239074416 = 25260942) : F 241695846 = 25523299 := b460 seed (524286,25523299) (by decide)

def r461 : List (ℕ × ℕ) := [(247820,25548053),(524286,25575789)]
set_option maxRecDepth 250000 in
theorem b461 (seed : F 239074416 = 25260942) : Good 241695846 r461 := seal 241695846 524286 24301 25523299 r461 (by decide) (e460 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e461 (seed : F 239074416 = 25260942) : F 242220132 = 25575789 := b461 seed (524286,25575789) (by decide)

def r462 : List (ℕ × ℕ) := [(524286,25628168)]
set_option maxRecDepth 250000 in
theorem b462 (seed : F 239074416 = 25260942) : Good 242220132 r462 := seal 242220132 524286 24301 25575789 r462 (by decide) (e461 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e462 (seed : F 239074416 = 25260942) : F 242744418 = 25628168 := b462 seed (524286,25628168) (by decide)

def r463 : List (ℕ × ℕ) := [(524286,25680622)]
set_option maxRecDepth 250000 in
theorem b463 (seed : F 239074416 = 25260942) : Good 242744418 r463 := seal 242744418 524286 24301 25628168 r463 (by decide) (e462 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e463 (seed : F 239074416 = 25260942) : F 243268704 = 25680622 := b463 seed (524286,25680622) (by decide)

def r464 : List (ℕ × ℕ) := [(524286,25732967)]
set_option maxRecDepth 250000 in
theorem b464 (seed : F 239074416 = 25260942) : Good 243268704 r464 := seal 243268704 524286 24301 25680622 r464 (by decide) (e463 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e464 (seed : F 239074416 = 25260942) : F 243792990 = 25732967 := b464 seed (524286,25732967) (by decide)

def r465 : List (ℕ × ℕ) := [(524286,25785334)]
set_option maxRecDepth 250000 in
theorem b465 (seed : F 239074416 = 25260942) : Good 243792990 r465 := seal 243792990 524286 24301 25732967 r465 (by decide) (e464 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e465 (seed : F 239074416 = 25260942) : F 244317276 = 25785334 := b465 seed (524286,25785334) (by decide)

def r466 : List (ℕ × ℕ) := [(524286,25837723)]
set_option maxRecDepth 250000 in
theorem b466 (seed : F 239074416 = 25260942) : Good 244317276 r466 := seal 244317276 524286 24301 25785334 r466 (by decide) (e465 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e466 (seed : F 239074416 = 25260942) : F 244841562 = 25837723 := b466 seed (524286,25837723) (by decide)

def r467 : List (ℕ × ℕ) := [(16913,25839438),(524286,25890203)]
set_option maxRecDepth 250000 in
theorem b467 (seed : F 239074416 = 25260942) : Good 244841562 r467 := seal 244841562 524286 24301 25837723 r467 (by decide) (e466 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e467 (seed : F 239074416 = 25260942) : F 245365848 = 25890203 := b467 seed (524286,25890203) (by decide)

def r468 : List (ℕ × ℕ) := [(524286,25942593)]
set_option maxRecDepth 250000 in
theorem b468 (seed : F 239074416 = 25260942) : Good 245365848 r468 := seal 245365848 524286 24301 25890203 r468 (by decide) (e467 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e468 (seed : F 239074416 = 25260942) : F 245890134 = 25942593 := b468 seed (524286,25942593) (by decide)

def r469 : List (ℕ × ℕ) := [(524286,25994966)]
set_option maxRecDepth 250000 in
theorem b469 (seed : F 239074416 = 25260942) : Good 245890134 r469 := seal 245890134 524286 24301 25942593 r469 (by decide) (e468 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e469 (seed : F 239074416 = 25260942) : F 246414420 = 25994966 := b469 seed (524286,25994966) (by decide)

def r470 : List (ℕ × ℕ) := [(524286,26047351)]
set_option maxRecDepth 250000 in
theorem b470 (seed : F 239074416 = 25260942) : Good 246414420 r470 := seal 246414420 524286 24301 25994966 r470 (by decide) (e469 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e470 (seed : F 239074416 = 25260942) : F 246938706 = 26047351 := b470 seed (524286,26047351) (by decide)

def r471 : List (ℕ × ℕ) := [(524286,26099715)]
set_option maxRecDepth 250000 in
theorem b471 (seed : F 239074416 = 25260942) : Good 246938706 r471 := seal 246938706 524286 24301 26047351 r471 (by decide) (e470 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e471 (seed : F 239074416 = 25260942) : F 247462992 = 26099715 := b471 seed (524286,26099715) (by decide)

def r472 : List (ℕ × ℕ) := [(163640,26116132),(524286,26152263)]
set_option maxRecDepth 250000 in
theorem b472 (seed : F 239074416 = 25260942) : Good 247462992 r472 := seal 247462992 524286 24301 26099715 r472 (by decide) (e471 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e472 (seed : F 239074416 = 25260942) : F 247987278 = 26152263 := b472 seed (524286,26152263) (by decide)

def r473 : List (ℕ × ℕ) := [(524286,26204602)]
set_option maxRecDepth 250000 in
theorem b473 (seed : F 239074416 = 25260942) : Good 247987278 r473 := seal 247987278 524286 24301 26152263 r473 (by decide) (e472 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e473 (seed : F 239074416 = 25260942) : F 248511564 = 26204602 := b473 seed (524286,26204602) (by decide)

def r474 : List (ℕ × ℕ) := [(524286,26256941)]
set_option maxRecDepth 250000 in
theorem b474 (seed : F 239074416 = 25260942) : Good 248511564 r474 := seal 248511564 524286 24301 26204602 r474 (by decide) (e473 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e474 (seed : F 239074416 = 25260942) : F 249035850 = 26256941 := b474 seed (524286,26256941) (by decide)

def r475 : List (ℕ × ℕ) := [(524286,26309266)]
set_option maxRecDepth 250000 in
theorem b475 (seed : F 239074416 = 25260942) : Good 249035850 r475 := seal 249035850 524286 24301 26256941 r475 (by decide) (e474 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e475 (seed : F 239074416 = 25260942) : F 249560136 = 26309266 := b475 seed (524286,26309266) (by decide)

def r476 : List (ℕ × ℕ) := [(524286,26361513)]
set_option maxRecDepth 250000 in
theorem b476 (seed : F 239074416 = 25260942) : Good 249560136 r476 := seal 249560136 524286 24301 26309266 r476 (by decide) (e475 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e476 (seed : F 239074416 = 25260942) : F 250084422 = 26361513 := b476 seed (524286,26361513) (by decide)

def r477 : List (ℕ × ℕ) := [(170803,26378667),(524286,26413873)]
set_option maxRecDepth 250000 in
theorem b477 (seed : F 239074416 = 25260942) : Good 250084422 r477 := seal 250084422 524286 24301 26361513 r477 (by decide) (e476 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e477 (seed : F 239074416 = 25260942) : F 250608708 = 26413873 := b477 seed (524286,26413873) (by decide)

def r478 : List (ℕ × ℕ) := [(524286,26466022)]
set_option maxRecDepth 250000 in
theorem b478 (seed : F 239074416 = 25260942) : Good 250608708 r478 := seal 250608708 524286 24301 26413873 r478 (by decide) (e477 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e478 (seed : F 239074416 = 25260942) : F 251132994 = 26466022 := b478 seed (524286,26466022) (by decide)

def r479 : List (ℕ × ℕ) := [(524286,26518219)]
set_option maxRecDepth 250000 in
theorem b479 (seed : F 239074416 = 25260942) : Good 251132994 r479 := seal 251132994 524286 24301 26466022 r479 (by decide) (e478 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e479 (seed : F 239074416 = 25260942) : F 251657280 = 26518219 := b479 seed (524286,26518219) (by decide)

def r480 : List (ℕ × ℕ) := [(524286,26570586)]
set_option maxRecDepth 250000 in
theorem b480 (seed : F 239074416 = 25260942) : Good 251657280 r480 := seal 251657280 524286 24301 26518219 r480 (by decide) (e479 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e480 (seed : F 239074416 = 25260942) : F 252181566 = 26570586 := b480 seed (524286,26570586) (by decide)

def r481 : List (ℕ × ℕ) := [(524286,26622712)]
set_option maxRecDepth 250000 in
theorem b481 (seed : F 239074416 = 25260942) : Good 252181566 r481 := seal 252181566 524286 24301 26570586 r481 (by decide) (e480 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e481 (seed : F 239074416 = 25260942) : F 252705852 = 26622712 := b481 seed (524286,26622712) (by decide)

def r482 : List (ℕ × ℕ) := [(43456,26627105),(524286,26675096)]
set_option maxRecDepth 250000 in
theorem b482 (seed : F 239074416 = 25260942) : Good 252705852 r482 := seal 252705852 524286 24301 26622712 r482 (by decide) (e481 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e482 (seed : F 239074416 = 25260942) : F 253230138 = 26675096 := b482 seed (524286,26675096) (by decide)

def r483 : List (ℕ × ℕ) := [(524286,26727315)]
set_option maxRecDepth 250000 in
theorem b483 (seed : F 239074416 = 25260942) : Good 253230138 r483 := seal 253230138 524286 24301 26675096 r483 (by decide) (e482 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e483 (seed : F 239074416 = 25260942) : F 253754424 = 26727315 := b483 seed (524286,26727315) (by decide)

def r484 : List (ℕ × ℕ) := [(524286,26779660)]
set_option maxRecDepth 250000 in
theorem b484 (seed : F 239074416 = 25260942) : Good 253754424 r484 := seal 253754424 524286 24301 26727315 r484 (by decide) (e483 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e484 (seed : F 239074416 = 25260942) : F 254278710 = 26779660 := b484 seed (524286,26779660) (by decide)

def r485 : List (ℕ × ℕ) := [(524286,26832077)]
set_option maxRecDepth 250000 in
theorem b485 (seed : F 239074416 = 25260942) : Good 254278710 r485 := seal 254278710 524286 24301 26779660 r485 (by decide) (e484 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e485 (seed : F 239074416 = 25260942) : F 254802996 = 26832077 := b485 seed (524286,26832077) (by decide)

def r486 : List (ℕ × ℕ) := [(306473,26862445),(524286,26884158)]
set_option maxRecDepth 250000 in
theorem b486 (seed : F 239074416 = 25260942) : Good 254802996 r486 := seal 254802996 524286 24301 26832077 r486 (by decide) (e485 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e486 (seed : F 239074416 = 25260942) : F 255327282 = 26884158 := b486 seed (524286,26884158) (by decide)

def r487 : List (ℕ × ℕ) := [(524286,26936190)]
set_option maxRecDepth 250000 in
theorem b487 (seed : F 239074416 = 25260942) : Good 255327282 r487 := seal 255327282 524286 24301 26884158 r487 (by decide) (e486 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e487 (seed : F 239074416 = 25260942) : F 255851568 = 26936190 := b487 seed (524286,26936190) (by decide)

def r488 : List (ℕ × ℕ) := [(524286,26988612)]
set_option maxRecDepth 250000 in
theorem b488 (seed : F 239074416 = 25260942) : Good 255851568 r488 := seal 255851568 524286 24301 26936190 r488 (by decide) (e487 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e488 (seed : F 239074416 = 25260942) : F 256375854 = 26988612 := b488 seed (524286,26988612) (by decide)

def r489 : List (ℕ × ℕ) := [(524286,27040828)]
set_option maxRecDepth 250000 in
theorem b489 (seed : F 239074416 = 25260942) : Good 256375854 r489 := seal 256375854 524286 24301 26988612 r489 (by decide) (e488 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e489 (seed : F 239074416 = 25260942) : F 256900140 = 27040828 := b489 seed (524286,27040828) (by decide)

def r490 : List (ℕ × ℕ) := [(445059,27085051),(524286,27092951)]
set_option maxRecDepth 250000 in
theorem b490 (seed : F 239074416 = 25260942) : Good 256900140 r490 := seal 256900140 524286 24301 27040828 r490 (by decide) (e489 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e490 (seed : F 239074416 = 25260942) : F 257424426 = 27092951 := b490 seed (524286,27092951) (by decide)

def r491 : List (ℕ × ℕ) := [(524286,27145156)]
set_option maxRecDepth 250000 in
theorem b491 (seed : F 239074416 = 25260942) : Good 257424426 r491 := seal 257424426 524286 24301 27092951 r491 (by decide) (e490 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e491 (seed : F 239074416 = 25260942) : F 257948712 = 27145156 := b491 seed (524286,27145156) (by decide)

def r492 : List (ℕ × ℕ) := [(524286,27197621)]
set_option maxRecDepth 250000 in
theorem b492 (seed : F 239074416 = 25260942) : Good 257948712 r492 := seal 257948712 524286 24301 27145156 r492 (by decide) (e491 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e492 (seed : F 239074416 = 25260942) : F 258472998 = 27197621 := b492 seed (524286,27197621) (by decide)

def r493 : List (ℕ × ℕ) := [(524286,27250000)]
set_option maxRecDepth 250000 in
theorem b493 (seed : F 239074416 = 25260942) : Good 258472998 r493 := seal 258472998 524286 24301 27197621 r493 (by decide) (e492 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e493 (seed : F 239074416 = 25260942) : F 258997284 = 27250000 := b493 seed (524286,27250000) (by decide)

def r494 : List (ℕ × ℕ) := [(462672,27296079),(524286,27302248)]
set_option maxRecDepth 250000 in
theorem b494 (seed : F 239074416 = 25260942) : Good 258997284 r494 := seal 258997284 524286 24301 27250000 r494 (by decide) (e493 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e494 (seed : F 239074416 = 25260942) : F 259521570 = 27302248 := b494 seed (524286,27302248) (by decide)

def r495 : List (ℕ × ℕ) := [(524286,27354564)]
set_option maxRecDepth 250000 in
theorem b495 (seed : F 239074416 = 25260942) : Good 259521570 r495 := seal 259521570 524286 24301 27302248 r495 (by decide) (e494 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e495 (seed : F 239074416 = 25260942) : F 260045856 = 27354564 := b495 seed (524286,27354564) (by decide)

def r496 : List (ℕ × ℕ) := [(524286,27406617)]
set_option maxRecDepth 250000 in
theorem b496 (seed : F 239074416 = 25260942) : Good 260045856 r496 := seal 260045856 524286 24301 27354564 r496 (by decide) (e495 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e496 (seed : F 239074416 = 25260942) : F 260570142 = 27406617 := b496 seed (524286,27406617) (by decide)

def r497 : List (ℕ × ℕ) := [(524286,27458822)]
set_option maxRecDepth 250000 in
theorem b497 (seed : F 239074416 = 25260942) : Good 260570142 r497 := seal 260570142 524286 24301 27406617 r497 (by decide) (e496 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e497 (seed : F 239074416 = 25260942) : F 261094428 = 27458822 := b497 seed (524286,27458822) (by decide)

def r498 : List (ℕ × ℕ) := [(370294,27495772),(524286,27511187)]
set_option maxRecDepth 250000 in
theorem b498 (seed : F 239074416 = 25260942) : Good 261094428 r498 := seal 261094428 524286 24301 27458822 r498 (by decide) (e497 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e498 (seed : F 239074416 = 25260942) : F 261618714 = 27511187 := b498 seed (524286,27511187) (by decide)

def r499 : List (ℕ × ℕ) := [(524286,27563360)]
set_option maxRecDepth 250000 in
theorem b499 (seed : F 239074416 = 25260942) : Good 261618714 r499 := seal 261618714 524286 24301 27511187 r499 (by decide) (e498 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e499 (seed : F 239074416 = 25260942) : F 262143000 = 27563360 := b499 seed (524286,27563360) (by decide)

def r500 : List (ℕ × ℕ) := [(524286,27615626)]
set_option maxRecDepth 250000 in
theorem b500 (seed : F 239074416 = 25260942) : Good 262143000 r500 := seal 262143000 524286 24301 27563360 r500 (by decide) (e499 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e500 (seed : F 239074416 = 25260942) : F 262667286 = 27615626 := b500 seed (524286,27615626) (by decide)

def r501 : List (ℕ × ℕ) := [(524286,27667739)]
set_option maxRecDepth 250000 in
theorem b501 (seed : F 239074416 = 25260942) : Good 262667286 r501 := seal 262667286 524286 24301 27615626 r501 (by decide) (e500 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e501 (seed : F 239074416 = 25260942) : F 263191572 = 27667739 := b501 seed (524286,27667739) (by decide)

def r502 : List (ℕ × ℕ) := [(170233,27684764),(524286,27720044)]
set_option maxRecDepth 250000 in
theorem b502 (seed : F 239074416 = 25260942) : Good 263191572 r502 := seal 263191572 524286 24301 27667739 r502 (by decide) (e501 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e502 (seed : F 239074416 = 25260942) : F 263715858 = 27720044 := b502 seed (524286,27720044) (by decide)

def r503 : List (ℕ × ℕ) := [(524286,27772359)]
set_option maxRecDepth 250000 in
theorem b503 (seed : F 239074416 = 25260942) : Good 263715858 r503 := seal 263715858 524286 24301 27720044 r503 (by decide) (e502 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e503 (seed : F 239074416 = 25260942) : F 264240144 = 27772359 := b503 seed (524286,27772359) (by decide)

def r504 : List (ℕ × ℕ) := [(524286,27824498)]
set_option maxRecDepth 250000 in
theorem b504 (seed : F 239074416 = 25260942) : Good 264240144 r504 := seal 264240144 524286 24301 27772359 r504 (by decide) (e503 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e504 (seed : F 239074416 = 25260942) : F 264764430 = 27824498 := b504 seed (524286,27824498) (by decide)

def r505 : List (ℕ × ℕ) := [(392799,27863723),(524286,27876806)]
set_option maxRecDepth 250000 in
theorem b505 (seed : F 239074416 = 25260942) : Good 264764430 r505 := seal 264764430 524286 24301 27824498 r505 (by decide) (e504 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e505 (seed : F 239074416 = 25260942) : F 265288716 = 27876806 := b505 seed (524286,27876806) (by decide)

def r506 : List (ℕ × ℕ) := [(524286,27928876)]
set_option maxRecDepth 250000 in
theorem b506 (seed : F 239074416 = 25260942) : Good 265288716 r506 := seal 265288716 524286 24301 27876806 r506 (by decide) (e505 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e506 (seed : F 239074416 = 25260942) : F 265813002 = 27928876 := b506 seed (524286,27928876) (by decide)

def r507 : List (ℕ × ℕ) := [(524286,27981043)]
set_option maxRecDepth 250000 in
theorem b507 (seed : F 239074416 = 25260942) : Good 265813002 r507 := seal 265813002 524286 24301 27928876 r507 (by decide) (e506 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e507 (seed : F 239074416 = 25260942) : F 266337288 = 27981043 := b507 seed (524286,27981043) (by decide)

def r508 : List (ℕ × ℕ) := [(520052,28032802),(524286,28033198)]
set_option maxRecDepth 250000 in
theorem b508 (seed : F 239074416 = 25260942) : Good 266337288 r508 := seal 266337288 524286 24301 27981043 r508 (by decide) (e507 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e508 (seed : F 239074416 = 25260942) : F 266861574 = 28033198 := b508 seed (524286,28033198) (by decide)

def r509 : List (ℕ × ℕ) := [(524286,28085393)]
set_option maxRecDepth 250000 in
theorem b509 (seed : F 239074416 = 25260942) : Good 266861574 r509 := seal 266861574 524286 24301 28033198 r509 (by decide) (e508 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e509 (seed : F 239074416 = 25260942) : F 267385860 = 28085393 := b509 seed (524286,28085393) (by decide)

def r510 : List (ℕ × ℕ) := [(524286,28137686)]
set_option maxRecDepth 250000 in
theorem b510 (seed : F 239074416 = 25260942) : Good 267385860 r510 := seal 267385860 524286 24301 28085393 r510 (by decide) (e509 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e510 (seed : F 239074416 = 25260942) : F 267910146 = 28137686 := b510 seed (524286,28137686) (by decide)

def r511 : List (ℕ × ℕ) := [(524286,28189951)]
set_option maxRecDepth 250000 in
theorem b511 (seed : F 239074416 = 25260942) : Good 267910146 r511 := seal 267910146 524286 24301 28137686 r511 (by decide) (e510 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e511 (seed : F 239074416 = 25260942) : F 268434432 = 28189951 := b511 seed (524286,28189951) (by decide)

def r512 : List (ℕ × ℕ) := [(29158,28192873),(524286,28242150)]
set_option maxRecDepth 250000 in
theorem b512 (seed : F 239074416 = 25260942) : Good 268434432 r512 := seal 268434432 524286 24301 28189951 r512 (by decide) (e511 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e512 (seed : F 239074416 = 25260942) : F 268958718 = 28242150 := b512 seed (524286,28242150) (by decide)

def r513 : List (ℕ × ℕ) := [(524286,28294194)]
set_option maxRecDepth 250000 in
theorem b513 (seed : F 239074416 = 25260942) : Good 268958718 r513 := seal 268958718 524286 24301 28242150 r513 (by decide) (e512 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e513 (seed : F 239074416 = 25260942) : F 269483004 = 28294194 := b513 seed (524286,28294194) (by decide)

def r514 : List (ℕ × ℕ) := [(501261,28344140),(524286,28346385)]
set_option maxRecDepth 250000 in
theorem b514 (seed : F 239074416 = 25260942) : Good 269483004 r514 := seal 269483004 524286 24301 28294194 r514 (by decide) (e513 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e514 (seed : F 239074416 = 25260942) : F 270007290 = 28346385 := b514 seed (524286,28346385) (by decide)

def r515 : List (ℕ × ℕ) := [(524286,28398589)]
set_option maxRecDepth 250000 in
theorem b515 (seed : F 239074416 = 25260942) : Good 270007290 r515 := seal 270007290 524286 24301 28346385 r515 (by decide) (e514 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e515 (seed : F 239074416 = 25260942) : F 270531576 = 28398589 := b515 seed (524286,28398589) (by decide)

def r516 : List (ℕ × ℕ) := [(524286,28450592)]
set_option maxRecDepth 250000 in
theorem b516 (seed : F 239074416 = 25260942) : Good 270531576 r516 := seal 270531576 524286 24301 28398589 r516 (by decide) (e515 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e516 (seed : F 239074416 = 25260942) : F 271055862 = 28450592 := b516 seed (524286,28450592) (by decide)

def r517 : List (ℕ × ℕ) := [(365439,28486880),(524286,28502671)]
set_option maxRecDepth 250000 in
theorem b517 (seed : F 239074416 = 25260942) : Good 271055862 r517 := seal 271055862 524286 24301 28450592 r517 (by decide) (e516 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e517 (seed : F 239074416 = 25260942) : F 271580148 = 28502671 := b517 seed (524286,28502671) (by decide)

def r518 : List (ℕ × ℕ) := [(524286,28554706)]
set_option maxRecDepth 250000 in
theorem b518 (seed : F 239074416 = 25260942) : Good 271580148 r518 := seal 271580148 524286 24301 28502671 r518 (by decide) (e517 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e518 (seed : F 239074416 = 25260942) : F 272104434 = 28554706 := b518 seed (524286,28554706) (by decide)

def r519 : List (ℕ × ℕ) := [(524286,28606778)]
set_option maxRecDepth 250000 in
theorem b519 (seed : F 239074416 = 25260942) : Good 272104434 r519 := seal 272104434 524286 24301 28554706 r519 (by decide) (e518 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e519 (seed : F 239074416 = 25260942) : F 272628720 = 28606778 := b519 seed (524286,28606778) (by decide)

def r520 : List (ℕ × ℕ) := [(148611,28621503),(524286,28658896)]
set_option maxRecDepth 250000 in
theorem b520 (seed : F 239074416 = 25260942) : Good 272628720 r520 := seal 272628720 524286 24301 28606778 r520 (by decide) (e519 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e520 (seed : F 239074416 = 25260942) : F 273153006 = 28658896 := b520 seed (524286,28658896) (by decide)

def r521 : List (ℕ × ℕ) := [(524286,28711089)]
set_option maxRecDepth 250000 in
theorem b521 (seed : F 239074416 = 25260942) : Good 273153006 r521 := seal 273153006 524286 24301 28658896 r521 (by decide) (e520 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e521 (seed : F 239074416 = 25260942) : F 273677292 = 28711089 := b521 seed (524286,28711089) (by decide)

def r522 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244)]
set_option maxRecDepth 250000 in
theorem b522 (seed : F 239074416 = 25260942) : Good 273677292 r522 := seal 273677292 524286 24301 28711089 r522 (by decide) (e521 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e522 (seed : F 239074416 = 25260942) : F 274201578 = 28763244 := b522 seed (524286,28763244) (by decide)

def r523 : List (ℕ × ℕ) := [(524286,28815351)]
set_option maxRecDepth 250000 in
theorem b523 (seed : F 239074416 = 25260942) : Good 274201578 r523 := seal 274201578 524286 24301 28763244 r523 (by decide) (e522 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e523 (seed : F 239074416 = 25260942) : F 274725864 = 28815351 := b523 seed (524286,28815351) (by decide)

def r524 : List (ℕ × ℕ) := [(524286,28867608)]
set_option maxRecDepth 250000 in
theorem b524 (seed : F 239074416 = 25260942) : Good 274725864 r524 := seal 274725864 524286 24301 28815351 r524 (by decide) (e523 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e524 (seed : F 239074416 = 25260942) : F 275250150 = 28867608 := b524 seed (524286,28867608) (by decide)

def r525 : List (ℕ × ℕ) := [(15355,28869152),(524286,28919775)]
set_option maxRecDepth 250000 in
theorem b525 (seed : F 239074416 = 25260942) : Good 275250150 r525 := seal 275250150 524286 24301 28867608 r525 (by decide) (e524 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e525 (seed : F 239074416 = 25260942) : F 275774436 = 28919775 := b525 seed (524286,28919775) (by decide)

def r526 : List (ℕ × ℕ) := [(524286,28971961)]
set_option maxRecDepth 250000 in
theorem b526 (seed : F 239074416 = 25260942) : Good 275774436 r526 := seal 275774436 524286 24301 28919775 r526 (by decide) (e525 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e526 (seed : F 239074416 = 25260942) : F 276298722 = 28971961 := b526 seed (524286,28971961) (by decide)

def r527 : List (ℕ × ℕ) := [(110193,28982951),(524286,29024185)]
set_option maxRecDepth 250000 in
theorem b527 (seed : F 239074416 = 25260942) : Good 276298722 r527 := seal 276298722 524286 24301 28971961 r527 (by decide) (e526 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e527 (seed : F 239074416 = 25260942) : F 276823008 = 29024185 := b527 seed (524286,29024185) (by decide)

def r528 : List (ℕ × ℕ) := [(524286,29076087)]
set_option maxRecDepth 250000 in
theorem b528 (seed : F 239074416 = 25260942) : Good 276823008 r528 := seal 276823008 524286 24301 29024185 r528 (by decide) (e527 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e528 (seed : F 239074416 = 25260942) : F 277347294 = 29076087 := b528 seed (524286,29076087) (by decide)

def r529 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223)]
set_option maxRecDepth 250000 in
theorem b529 (seed : F 239074416 = 25260942) : Good 277347294 r529 := seal 277347294 524286 24301 29076087 r529 (by decide) (e528 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e529 (seed : F 239074416 = 25260942) : F 277871580 = 29128223 := b529 seed (524286,29128223) (by decide)

def r530 : List (ℕ × ℕ) := [(524286,29180250)]
set_option maxRecDepth 250000 in
theorem b530 (seed : F 239074416 = 25260942) : Good 277871580 r530 := seal 277871580 524286 24301 29128223 r530 (by decide) (e529 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e530 (seed : F 239074416 = 25260942) : F 278395866 = 29180250 := b530 seed (524286,29180250) (by decide)

def r531 : List (ℕ × ℕ) := [(113708,29191500),(524286,29232250)]
set_option maxRecDepth 250000 in
theorem b531 (seed : F 239074416 = 25260942) : Good 278395866 r531 := seal 278395866 524286 24301 29180250 r531 (by decide) (e530 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e531 (seed : F 239074416 = 25260942) : F 278920152 = 29232250 := b531 seed (524286,29232250) (by decide)

def r532 : List (ℕ × ℕ) := [(524286,29284427)]
set_option maxRecDepth 250000 in
theorem b532 (seed : F 239074416 = 25260942) : Good 278920152 r532 := seal 278920152 524286 24301 29232250 r532 (by decide) (e531 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e532 (seed : F 239074416 = 25260942) : F 279444438 = 29284427 := b532 seed (524286,29284427) (by decide)

def r533 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371)]
set_option maxRecDepth 250000 in
theorem b533 (seed : F 239074416 = 25260942) : Good 279444438 r533 := seal 279444438 524286 24301 29284427 r533 (by decide) (e532 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e533 (seed : F 239074416 = 25260942) : F 279968724 = 29336371 := b533 seed (524286,29336371) (by decide)

def r534 : List (ℕ × ℕ) := [(410602,29377179),(524286,29388415)]
set_option maxRecDepth 250000 in
theorem b534 (seed : F 239074416 = 25260942) : Good 279968724 r534 := seal 279968724 524286 24301 29336371 r534 (by decide) (e533 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e534 (seed : F 239074416 = 25260942) : F 280493010 = 29388415 := b534 seed (524286,29388415) (by decide)

def r535 : List (ℕ × ℕ) := [(524286,29440482)]
set_option maxRecDepth 250000 in
theorem b535 (seed : F 239074416 = 25260942) : Good 280493010 r535 := seal 280493010 524286 24301 29388415 r535 (by decide) (e534 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e535 (seed : F 239074416 = 25260942) : F 281017296 = 29440482 := b535 seed (524286,29440482) (by decide)

def r536 : List (ℕ × ℕ) := [(217876,29462189),(524286,29492599)]
set_option maxRecDepth 250000 in
theorem b536 (seed : F 239074416 = 25260942) : Good 281017296 r536 := seal 281017296 524286 24301 29440482 r536 (by decide) (e535 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e536 (seed : F 239074416 = 25260942) : F 281541582 = 29492599 := b536 seed (524286,29492599) (by decide)

def r537 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608)]
set_option maxRecDepth 250000 in
theorem b537 (seed : F 239074416 = 25260942) : Good 281541582 r537 := seal 281541582 524286 24301 29492599 r537 (by decide) (e536 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e537 (seed : F 239074416 = 25260942) : F 282065868 = 29544608 := b537 seed (524286,29544608) (by decide)

def r538 : List (ℕ × ℕ) := [(524286,29596603)]
set_option maxRecDepth 250000 in
theorem b538 (seed : F 239074416 = 25260942) : Good 282065868 r538 := seal 282065868 524286 24301 29544608 r538 (by decide) (e537 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e538 (seed : F 239074416 = 25260942) : F 282590154 = 29596603 := b538 seed (524286,29596603) (by decide)

def r539 : List (ℕ × ℕ) := [(213914,29617767),(524286,29648573)]
set_option maxRecDepth 250000 in
theorem b539 (seed : F 239074416 = 25260942) : Good 282590154 r539 := seal 282590154 524286 24301 29596603 r539 (by decide) (e538 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e539 (seed : F 239074416 = 25260942) : F 283114440 = 29648573 := b539 seed (524286,29648573) (by decide)

def r540 : List (ℕ × ℕ) := [(406318,29688920),(524286,29700569)]
set_option maxRecDepth 250000 in
theorem b540 (seed : F 239074416 = 25260942) : Good 283114440 r540 := seal 283114440 524286 24301 29648573 r540 (by decide) (e539 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e540 (seed : F 239074416 = 25260942) : F 283638726 = 29700569 := b540 seed (524286,29700569) (by decide)

def r541 : List (ℕ × ℕ) := [(524286,29752695)]
set_option maxRecDepth 250000 in
theorem b541 (seed : F 239074416 = 25260942) : Good 283638726 r541 := seal 283638726 524286 24301 29700569 r541 (by decide) (e540 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e541 (seed : F 239074416 = 25260942) : F 284163012 = 29752695 := b541 seed (524286,29752695) (by decide)

def r542 : List (ℕ × ℕ) := [(33699,29755993),(524286,29804652)]
set_option maxRecDepth 250000 in
theorem b542 (seed : F 239074416 = 25260942) : Good 284163012 r542 := seal 284163012 524286 24301 29752695 r542 (by decide) (e541 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e542 (seed : F 239074416 = 25260942) : F 284687298 = 29804652 := b542 seed (524286,29804652) (by decide)

def r543 : List (ℕ × ℕ) := [(146607,29819218),(524286,29856593)]
set_option maxRecDepth 250000 in
theorem b543 (seed : F 239074416 = 25260942) : Good 284687298 r543 := seal 284687298 524286 24301 29804652 r543 (by decide) (e542 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e543 (seed : F 239074416 = 25260942) : F 285211584 = 29856593 := b543 seed (524286,29856593) (by decide)

def r544 : List (ℕ × ℕ) := [(222958,29878629),(524286,29908507)]
set_option maxRecDepth 250000 in
theorem b544 (seed : F 239074416 = 25260942) : Good 285211584 r544 := seal 285211584 524286 24301 29856593 r544 (by decide) (e543 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e544 (seed : F 239074416 = 25260942) : F 285735870 = 29908507 := b544 seed (524286,29908507) (by decide)

def r545 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594)]
set_option maxRecDepth 250000 in
theorem b545 (seed : F 239074416 = 25260942) : Good 285735870 r545 := seal 285735870 524286 24301 29908507 r545 (by decide) (e544 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e545 (seed : F 239074416 = 25260942) : F 286260156 = 29960594 := b545 seed (524286,29960594) (by decide)

def r546 : List (ℕ × ℕ) := [(270544,29987462),(524286,30012683)]
set_option maxRecDepth 250000 in
theorem b546 (seed : F 239074416 = 25260942) : Good 286260156 r546 := seal 286260156 524286 24301 29960594 r546 (by decide) (e545 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e546 (seed : F 239074416 = 25260942) : F 286784442 = 30012683 := b546 seed (524286,30012683) (by decide)

def r547 : List (ℕ × ℕ) := [(248418,30037296),(524286,30064507)]
set_option maxRecDepth 250000 in
theorem b547 (seed : F 239074416 = 25260942) : Good 286784442 r547 := seal 286784442 524286 24301 30012683 r547 (by decide) (e546 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e547 (seed : F 239074416 = 25260942) : F 287308728 = 30064507 := b547 seed (524286,30064507) (by decide)

def r548 : List (ℕ × ℕ) := [(197555,30084238),(524286,30116570)]
set_option maxRecDepth 250000 in
theorem b548 (seed : F 239074416 = 25260942) : Good 287308728 r548 := seal 287308728 524286 24301 30064507 r548 (by decide) (e547 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e548 (seed : F 239074416 = 25260942) : F 287833014 = 30116570 := b548 seed (524286,30116570) (by decide)

def r549 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588)]
set_option maxRecDepth 250000 in
theorem b549 (seed : F 239074416 = 25260942) : Good 287833014 r549 := seal 287833014 524286 24301 30116570 r549 (by decide) (e548 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e549 (seed : F 239074416 = 25260942) : F 288357300 = 30168588 := b549 seed (524286,30168588) (by decide)

def r550 : List (ℕ × ℕ) := [(14310,30170060),(410241,30209289),(524286,30220607)]
set_option maxRecDepth 250000 in
theorem b550 (seed : F 239074416 = 25260942) : Good 288357300 r550 := seal 288357300 524286 24301 30168588 r550 (by decide) (e549 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e550 (seed : F 239074416 = 25260942) : F 288881586 = 30220607 := b550 seed (524286,30220607) (by decide)

def r551 : List (ℕ × ℕ) := [(258631,30246151),(524286,30272457)]
set_option maxRecDepth 250000 in
theorem b551 (seed : F 239074416 = 25260942) : Good 288881586 r551 := seal 288881586 524286 24301 30220607 r551 (by decide) (e550 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e551 (seed : F 239074416 = 25260942) : F 289405872 = 30272457 := b551 seed (524286,30272457) (by decide)

def r552 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533)]
set_option maxRecDepth 250000 in
theorem b552 (seed : F 239074416 = 25260942) : Good 289405872 r552 := seal 289405872 524286 24301 30272457 r552 (by decide) (e551 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e552 (seed : F 239074416 = 25260942) : F 289930158 = 30324533 := b552 seed (524286,30324533) (by decide)

def r553 : List (ℕ × ℕ) := [(201498,30344458),(494164,30373577),(524286,30376530)]
set_option maxRecDepth 250000 in
theorem b553 (seed : F 239074416 = 25260942) : Good 289930158 r553 := seal 289930158 524286 24301 30324533 r553 (by decide) (e552 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e553 (seed : F 239074416 = 25260942) : F 290454444 = 30376530 := b553 seed (524286,30376530) (by decide)

def r554 : List (ℕ × ℕ) := [(246509,30400808),(505203,30426533),(524286,30428397)]
set_option maxRecDepth 250000 in
theorem b554 (seed : F 239074416 = 25260942) : Good 290454444 r554 := seal 290454444 524286 24301 30376530 r554 (by decide) (e553 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e554 (seed : F 239074416 = 25260942) : F 290978730 = 30428397 := b554 seed (524286,30428397) (by decide)

def r555 : List (ℕ × ℕ) := [(225305,30450764),(455499,30473651),(524286,30480538)]
set_option maxRecDepth 250000 in
theorem b555 (seed : F 239074416 = 25260942) : Good 290978730 r555 := seal 290978730 524286 24301 30428397 r555 (by decide) (e554 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e555 (seed : F 239074416 = 25260942) : F 291503016 = 30480538 := b555 seed (524286,30480538) (by decide)

def r556 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532)]
set_option maxRecDepth 250000 in
theorem b556 (seed : F 239074416 = 25260942) : Good 291503016 r556 := seal 291503016 524286 24301 30480538 r556 (by decide) (e555 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e556 (seed : F 239074416 = 25260942) : F 292027302 = 30532532 := b556 seed (524286,30532532) (by decide)

def r557 : List (ℕ × ℕ) := [(23297,30534789),(205165,30552692),(375243,30569641),(524286,30584309)]
set_option maxRecDepth 250000 in
theorem b557 (seed : F 239074416 = 25260942) : Good 292027302 r557 := seal 292027302 524286 24301 30532532 r557 (by decide) (e556 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e557 (seed : F 239074416 = 25260942) : F 292551588 = 30584309 := b557 seed (524286,30584309) (by decide)

def r558 : List (ℕ × ℕ) := [(11973,30585472),(162367,30600338),(303594,30614459),(437744,30627635),(524286,30636080)]
set_option maxRecDepth 250000 in
theorem b558 (seed : F 239074416 = 25260942) : Good 292551588 r558 := seal 292551588 524286 24301 30584309 r558 (by decide) (e557 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e558 (seed : F 239074416 = 25260942) : F 293075874 = 30636080 := b558 seed (524286,30636080) (by decide)

def r559 : List (ℕ × ℕ) := [(38630,30639952),(155641,30651541),(265737,30662563),(370446,30672916),(468799,30682621),(524286,30688095)]
set_option maxRecDepth 250000 in
theorem b559 (seed : F 239074416 = 25260942) : Good 293075874 r559 := seal 293075874 524286 24301 30636080 r559 (by decide) (e558 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e559 (seed : F 239074416 = 25260942) : F 293600160 = 30688095 := b559 seed (524286,30688095) (by decide)

def r560 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869)]
set_option maxRecDepth 250000 in
theorem b560 (seed : F 239074416 = 25260942) : Good 293600160 r560 := seal 293600160 524286 24301 30688095 r560 (by decide) (e559 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e560 (seed : F 239074416 = 25260942) : F 294124446 = 30739869 := b560 seed (524286,30739869) (by decide)

def r561 : List (ℕ × ℕ) := [(19924,30741905),(75623,30747435),(128158,30752648),(177681,30757459),(223386,30761943),(265984,30766158),(306026,30770146),(343912,30773949),(380041,30777576),(414497,30780985),(446883,30784213),(477549,30787306),(506932,30790232),(524286,30791925)]
set_option maxRecDepth 250000 in
theorem b561 (seed : F 239074416 = 25260942) : Good 294124446 r561 := seal 294124446 524286 24301 30739869 r561 (by decide) (e560 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e561 (seed : F 239074416 = 25260942) : F 294648732 = 30791925 := b561 seed (524286,30791925) (by decide)

def r562 : List (ℕ × ℕ) := [(10443,30792989),(36635,30795543),(60898,30797979),(84040,30800282),(105918,30802430),(126324,30804443),(145448,30806373),(163783,30808150),(180664,30809827),(196596,30811413),(211663,30812913),(225913,30814314),(239222,30815656),(251971,30816904),(263827,30818117),(275351,30819267),(286276,30820373),(296783,30821418),(306710,30822405),(316087,30823330),(324874,30824219),(333320,30825029),(341015,30825819),(348520,30826565),(355607,30827305),(362637,30827977),(369021,30828604),(374977,30829180),(380449,30829727),(385646,30830248),(390595,30830743),(395298,30831214),(399772,30831663),(404038,30832052),(407733,30832414),(411172,30832777),(414621,30833101),(417699,30833411),(420644,30833703),(423418,30833979),(426040,30834225),(428377,30834460),(430609,30834682),(432718,30834903),(434818,30835115),(436832,30835311),(438694,30835503),(440518,30835675),(442152,30835832),(443643,30835981),(445059,30836122),(446398,30836263),(447738,30836393),(448973,30836511),(450094,30836613),(451063,30836705),(451937,30836797),(452811,30836891),(453704,30836982),(454568,30837074),(455442,30837164),(456297,30837253),(457143,30837339),(457960,30837416),(458691,30837490),(459394,30837569),(460145,30837645),(460867,30837718),(461560,30837789),(462235,30837847),(462786,30837908),(463365,30837959),(463850,30838002),(464258,30838046),(464676,30838092),(465113,30838130),(465474,30838168),(465835,30838202),(466158,30838231),(466434,30838254),(466652,30838277),(466871,30838300),(467089,30838319),(467270,30838342),(467488,30838361),(467669,30838375),(467802,30838390),(467944,30838408),(468115,30838422),(468248,30838439),(468410,30838453),(468543,30838470),(468704,30838485),(468847,30838503),(469018,30838522),(469198,30838535),(469322,30838544),(469407,30838552),(469483,30838559),(469550,30838567),(469626,30838580),(469749,30838589),(469835,30838598),(469920,30838602),(469958,30838605),(469987,30838608),(470015,30838610),(470034,30838611)]
set_option maxRecDepth 250000 in
theorem b562 (seed : F 239074416 = 25260942) : Good 294648732 r562 := seal 294648732 470034 24301 30791925 r562 (by decide) (e561 seed) (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e562 (seed : F 239074416 = 25260942) : F 295118766 = 30838611 := b562 seed (470034,30838611) (by decide)

set_option maxRecDepth 250000 in
theorem q19_44 (seed : F 239074416 = 25260942) : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (b461 seed (247820,25548053) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_45 (seed : F 239074416 = 25260942) : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (b467 seed (16913,25839438) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_46 (seed : F 239074416 = 25260942) : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (b472 seed (163640,26116132) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_47 (seed : F 239074416 = 25260942) : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (b477 seed (170803,26378667) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_48 (seed : F 239074416 = 25260942) : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (b482 seed (43456,26627105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_49 (seed : F 239074416 = 25260942) : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (b486 seed (306473,26862445) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_50 (seed : F 239074416 = 25260942) : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (b490 seed (445059,27085051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_51 (seed : F 239074416 = 25260942) : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (b494 seed (462672,27296079) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_52 (seed : F 239074416 = 25260942) : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (b498 seed (370294,27495772) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_53 (seed : F 239074416 = 25260942) : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (b502 seed (170233,27684764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_54 (seed : F 239074416 = 25260942) : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (b505 seed (392799,27863723) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_55 (seed : F 239074416 = 25260942) : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (b508 seed (520052,28032802) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_56 (seed : F 239074416 = 25260942) : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (b512 seed (29158,28192873) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_57 (seed : F 239074416 = 25260942) : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (b514 seed (501261,28344140) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_58 (seed : F 239074416 = 25260942) : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (b517 seed (365439,28486880) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_59 (seed : F 239074416 = 25260942) : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (b520 seed (148611,28621503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_60 (seed : F 239074416 = 25260942) : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b522 seed (378958,28748793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_61 (seed : F 239074416 = 25260942) : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b525 seed (15355,28869152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_62 (seed : F 239074416 = 25260942) : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b527 seed (110193,28982951) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_63 (seed : F 239074416 = 25260942) : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b529 seed (142712,29090274) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_64 (seed : F 239074416 = 25260942) : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b531 seed (113708,29191500) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_65 (seed : F 239074416 = 25260942) : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b533 seed (26783,29287090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_66 (seed : F 239074416 = 25260942) : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b534 seed (410602,29377179) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_67 (seed : F 239074416 = 25260942) : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b536 seed (217876,29462189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_68 (seed : F 239074416 = 25260942) : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b537 seed (501185,29542326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_69 (seed : F 239074416 = 25260942) : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b539 seed (213914,29617767) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_70 (seed : F 239074416 = 25260942) : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b540 seed (406318,29688920) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_71 (seed : F 239074416 = 25260942) : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b542 seed (33699,29755993) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_72 (seed : F 239074416 = 25260942) : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b543 seed (146607,29819218) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_73 (seed : F 239074416 = 25260942) : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b544 seed (222958,29878629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_74 (seed : F 239074416 = 25260942) : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b545 seed (263077,29934603) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_75 (seed : F 239074416 = 25260942) : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b546 seed (270544,29987462) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_76 (seed : F 239074416 = 25260942) : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b547 seed (248418,30037296) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_77 (seed : F 239074416 = 25260942) : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b548 seed (197555,30084238) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_78 (seed : F 239074416 = 25260942) : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b549 seed (119218,30128383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_79 (seed : F 239074416 = 25260942) : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b550 seed (14310,30170060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_80 (seed : F 239074416 = 25260942) : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b550 seed (410241,30209289) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_81 (seed : F 239074416 = 25260942) : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b551 seed (258631,30246151) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_82 (seed : F 239074416 = 25260942) : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b552 seed (84534,30280850) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_83 (seed : F 239074416 = 25260942) : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b552 seed (414174,30313651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_84 (seed : F 239074416 = 25260942) : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b553 seed (201498,30344458) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_85 (seed : F 239074416 = 25260942) : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b553 seed (494164,30373577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_86 (seed : F 239074416 = 25260942) : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b554 seed (246509,30400808) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_87 (seed : F 239074416 = 25260942) : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b554 seed (505203,30426533) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_88 (seed : F 239074416 = 25260942) : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b555 seed (225305,30450764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_89 (seed : F 239074416 = 25260942) : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b555 seed (455499,30473651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_90 (seed : F 239074416 = 25260942) : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b556 seed (148640,30495204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_91 (seed : F 239074416 = 25260942) : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b556 seed (353393,30515645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_92 (seed : F 239074416 = 25260942) : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b557 seed (23297,30534789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_93 (seed : F 239074416 = 25260942) : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b557 seed (205165,30552692) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_94 (seed : F 239074416 = 25260942) : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b557 seed (375243,30569641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_95 (seed : F 239074416 = 25260942) : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b558 seed (11973,30585472) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_96 (seed : F 239074416 = 25260942) : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b558 seed (162367,30600338) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_97 (seed : F 239074416 = 25260942) : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b558 seed (303594,30614459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_98 (seed : F 239074416 = 25260942) : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b558 seed (437744,30627635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_99 (seed : F 239074416 = 25260942) : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b559 seed (38630,30639952) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_100 (seed : F 239074416 = 25260942) : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b559 seed (155641,30651541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_101 (seed : F 239074416 = 25260942) : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b559 seed (265737,30662563) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_102 (seed : F 239074416 = 25260942) : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b559 seed (370446,30672916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_103 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b559 seed (468799,30682621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_104 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b560 seed (36711,30691698) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_105 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b560 seed (122942,30700292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_106 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b560 seed (204585,30708417) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_107 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b560 seed (281773,30716000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_108 (seed : F 239074416 = 25260942) : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b560 seed (353811,30723159) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_109 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b560 seed (421822,30729790) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_110 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b560 seed (484816,30736042) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_111 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b561 seed (19924,30741905) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_112 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b561 seed (75623,30747435) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_113 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b561 seed (128158,30752648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_114 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b561 seed (177681,30757459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_115 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b561 seed (223386,30761943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_116 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b561 seed (265984,30766158) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_117 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b561 seed (306026,30770146) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_118 (seed : F 239074416 = 25260942) : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b561 seed (343912,30773949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_119 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b561 seed (380041,30777576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_120 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b561 seed (414497,30780985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_121 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b561 seed (446883,30784213) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_122 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b561 seed (477549,30787306) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_123 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b561 seed (506932,30790232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_124 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b562 seed (10443,30792989) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_125 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b562 seed (36635,30795543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_126 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b562 seed (60898,30797979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_127 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b562 seed (84040,30800282) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_128 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b562 seed (105918,30802430) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_129 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b562 seed (126324,30804443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_130 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b562 seed (145448,30806373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_131 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b562 seed (163783,30808150) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_132 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b562 seed (180664,30809827) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_133 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b562 seed (196596,30811413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_134 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b562 seed (211663,30812913) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_135 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b562 seed (225913,30814314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_136 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b562 seed (239222,30815656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_137 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b562 seed (251971,30816904) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_138 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b562 seed (263827,30818117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_139 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b562 seed (275351,30819267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_140 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b562 seed (286276,30820373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_141 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b562 seed (296783,30821418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_142 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b562 seed (306710,30822405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_143 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b562 seed (316087,30823330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_144 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b562 seed (324874,30824219) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_145 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b562 seed (333320,30825029) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_146 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b562 seed (341015,30825819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_147 (seed : F 239074416 = 25260942) : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b562 seed (348520,30826565) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_148 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b562 seed (355607,30827305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_149 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b562 seed (362637,30827977) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_150 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b562 seed (369021,30828604) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_151 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b562 seed (374977,30829180) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_152 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b562 seed (380449,30829727) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_153 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b562 seed (385646,30830248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_154 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b562 seed (390595,30830743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_155 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b562 seed (395298,30831214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_156 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b562 seed (399772,30831663) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_157 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b562 seed (404038,30832052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_158 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b562 seed (407733,30832414) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_159 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b562 seed (411172,30832777) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_160 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b562 seed (414621,30833101) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_161 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b562 seed (417699,30833411) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_162 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b562 seed (420644,30833703) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_163 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b562 seed (423418,30833979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_164 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b562 seed (426040,30834225) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_165 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b562 seed (428377,30834460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_166 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b562 seed (430609,30834682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_167 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b562 seed (432718,30834903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_168 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b562 seed (434818,30835115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_169 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b562 seed (436832,30835311) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_170 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b562 seed (438694,30835503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_171 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b562 seed (440518,30835675) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_172 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b562 seed (442152,30835832) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_173 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b562 seed (443643,30835981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_174 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b562 seed (445059,30836122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_175 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b562 seed (446398,30836263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_176 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b562 seed (447738,30836393) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_177 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b562 seed (448973,30836511) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_178 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b562 seed (450094,30836613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_179 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b562 seed (451063,30836705) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_180 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b562 seed (451937,30836797) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_181 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b562 seed (452811,30836891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_182 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b562 seed (453704,30836982) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_183 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b562 seed (454568,30837074) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_184 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b562 seed (455442,30837164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_185 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b562 seed (456297,30837253) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_186 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b562 seed (457143,30837339) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_187 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b562 seed (457960,30837416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_188 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b562 seed (458691,30837490) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_189 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b562 seed (459394,30837569) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_190 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b562 seed (460145,30837645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_191 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b562 seed (460867,30837718) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_192 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b562 seed (461560,30837789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_193 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b562 seed (462235,30837847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_194 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b562 seed (462786,30837908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_195 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b562 seed (463365,30837959) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_196 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b562 seed (463850,30838002) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_197 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b562 seed (464258,30838046) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_198 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b562 seed (464676,30838092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_199 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b562 seed (465113,30838130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_200 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b562 seed (465474,30838168) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_201 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b562 seed (465835,30838202) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_202 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b562 seed (466158,30838231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_203 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b562 seed (466434,30838254) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_204 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b562 seed (466652,30838277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_205 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b562 seed (466871,30838300) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_206 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b562 seed (467089,30838319) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_207 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b562 seed (467270,30838342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_208 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b562 seed (467488,30838361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_209 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b562 seed (467669,30838375) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_210 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b562 seed (467802,30838390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_211 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b562 seed (467944,30838408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_212 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b562 seed (468115,30838422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_213 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b562 seed (468248,30838439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_214 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b562 seed (468410,30838453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_215 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b562 seed (468543,30838470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_216 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b562 seed (468704,30838485) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_217 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b562 seed (468847,30838503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_218 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b562 seed (469018,30838522) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_219 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b562 seed (469198,30838535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_220 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b562 seed (469322,30838544) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_221 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b562 seed (469407,30838552) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_222 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b562 seed (469483,30838559) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_223 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b562 seed (469550,30838567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_224 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b562 seed (469626,30838580) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_225 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b562 seed (469749,30838589) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_226 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b562 seed (469835,30838598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_227 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b562 seed (469920,30838602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_228 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b562 seed (469958,30838605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_229 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b562 seed (469987,30838608) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_230 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b562 seed (470015,30838610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_231 (seed : F 239074416 = 25260942) : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b562 seed (470034,30838611) (by decide)) (by decide)

end ForwardRanks854.Table

namespace W854.Interval
open W854.Forward ForwardRanks854.Table

theorem slope16 : 1868322 ≤ (step 16)^[0] 1868322 := le_rfl

theorem slope17 : 5439831 ≤ (step 17)^[0] 5439831 := le_rfl

theorem slope18 : 13035617 ≤ (step 18)^[0] 13035617 := le_rfl

def v19 : List ℕ := [25550753,25842138,26118832,26381367,26629805,26865145,27087751,27298779,27498472,27687464,27866423,28035502,28195573,28346840,28489580,28624203,28751493,28871852,28985651,29092974,29194200,29289790,29379879,29464889,29545026,29620467,29691620,29758693,29821918,29881329,29937303,29990162,30039996,30086938,30131083,30172760,30211989,30248851,30283550,30316351,30347158,30376277,30403508,30429233,30453464,30476351,30497904,30518345,30537489,30555392,30572341,30588172,30603038,30617159,30630335,30642652,30654241,30665263,30675616,30685321,30694398,30702992,30711117,30718700,30725859,30732490,30738742,30744605,30750135,30755348,30760159,30764643,30768858,30772846,30776649,30780276,30783685,30786913,30790006,30792932,30795689,30798243,30800679,30802982,30805130,30807143,30809073,30810850,30812527,30814113,30815613,30817014,30818356,30819604,30820817,30821967,30823073,30824118,30825105,30826030,30826919,30827729,30828519,30829265,30830005,30830677,30831304,30831880,30832427,30832948,30833443,30833914,30834363,30834752,30835114,30835477,30835801,30836111,30836403,30836679,30836925,30837160,30837382,30837603,30837815,30838011,30838203,30838375,30838532,30838681,30838822,30838963,30839093,30839211,30839313,30839405,30839497,30839591,30839682,30839774,30839864,30839953,30840039,30840116,30840190,30840269,30840345,30840418,30840489,30840547,30840608,30840659,30840702,30840746,30840792,30840830,30840868,30840902,30840931,30840954,30840977,30841000,30841019,30841042,30841061,30841075,30841090,30841108,30841122,30841139,30841153,30841170,30841185,30841203,30841222,30841235,30841244,30841252,30841259,30841267,30841280,30841289,30841298,30841302,30841305,30841308,30841310,30841311]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem slope19 (seed : F 239074416 = 25260942) : 30841311 ≤ (step 19)^[188] 25243931 := by
  have rows : AllRanks (requirements 19 25243931 v19) :=
    ⟨(q19_44 seed).ge, (q19_45 seed).ge, (q19_46 seed).ge, (q19_47 seed).ge, (q19_48 seed).ge, (q19_49 seed).ge, (q19_50 seed).ge, (q19_51 seed).ge, (q19_52 seed).ge, (q19_53 seed).ge, (q19_54 seed).ge, (q19_55 seed).ge, (q19_56 seed).ge, (q19_57 seed).ge, (q19_58 seed).ge, (q19_59 seed).ge, (q19_60 seed).ge, (q19_61 seed).ge, (q19_62 seed).ge, (q19_63 seed).ge, (q19_64 seed).ge, (q19_65 seed).ge, (q19_66 seed).ge, (q19_67 seed).ge, (q19_68 seed).ge, (q19_69 seed).ge, (q19_70 seed).ge, (q19_71 seed).ge, (q19_72 seed).ge, (q19_73 seed).ge, (q19_74 seed).ge, (q19_75 seed).ge, (q19_76 seed).ge, (q19_77 seed).ge, (q19_78 seed).ge, (q19_79 seed).ge, (q19_80 seed).ge, (q19_81 seed).ge, (q19_82 seed).ge, (q19_83 seed).ge, (q19_84 seed).ge, (q19_85 seed).ge, (q19_86 seed).ge, (q19_87 seed).ge, (q19_88 seed).ge, (q19_89 seed).ge, (q19_90 seed).ge, (q19_91 seed).ge, (q19_92 seed).ge, (q19_93 seed).ge, (q19_94 seed).ge, (q19_95 seed).ge, (q19_96 seed).ge, (q19_97 seed).ge, (q19_98 seed).ge, (q19_99 seed).ge, (q19_100 seed).ge, (q19_101 seed).ge, (q19_102 seed).ge, (q19_103 seed).ge, (q19_104 seed).ge, (q19_105 seed).ge, (q19_106 seed).ge, (q19_107 seed).ge, (q19_108 seed).ge, (q19_109 seed).ge, (q19_110 seed).ge, (q19_111 seed).ge, (q19_112 seed).ge, (q19_113 seed).ge, (q19_114 seed).ge, (q19_115 seed).ge, (q19_116 seed).ge, (q19_117 seed).ge, (q19_118 seed).ge, (q19_119 seed).ge, (q19_120 seed).ge, (q19_121 seed).ge, (q19_122 seed).ge, (q19_123 seed).ge, (q19_124 seed).ge, (q19_125 seed).ge, (q19_126 seed).ge, (q19_127 seed).ge, (q19_128 seed).ge, (q19_129 seed).ge, (q19_130 seed).ge, (q19_131 seed).ge, (q19_132 seed).ge, (q19_133 seed).ge, (q19_134 seed).ge, (q19_135 seed).ge, (q19_136 seed).ge, (q19_137 seed).ge, (q19_138 seed).ge, (q19_139 seed).ge, (q19_140 seed).ge, (q19_141 seed).ge, (q19_142 seed).ge, (q19_143 seed).ge, (q19_144 seed).ge, (q19_145 seed).ge, (q19_146 seed).ge, (q19_147 seed).ge, (q19_148 seed).ge, (q19_149 seed).ge, (q19_150 seed).ge, (q19_151 seed).ge, (q19_152 seed).ge, (q19_153 seed).ge, (q19_154 seed).ge, (q19_155 seed).ge, (q19_156 seed).ge, (q19_157 seed).ge, (q19_158 seed).ge, (q19_159 seed).ge, (q19_160 seed).ge, (q19_161 seed).ge, (q19_162 seed).ge, (q19_163 seed).ge, (q19_164 seed).ge, (q19_165 seed).ge, (q19_166 seed).ge, (q19_167 seed).ge, (q19_168 seed).ge, (q19_169 seed).ge, (q19_170 seed).ge, (q19_171 seed).ge, (q19_172 seed).ge, (q19_173 seed).ge, (q19_174 seed).ge, (q19_175 seed).ge, (q19_176 seed).ge, (q19_177 seed).ge, (q19_178 seed).ge, (q19_179 seed).ge, (q19_180 seed).ge, (q19_181 seed).ge, (q19_182 seed).ge, (q19_183 seed).ge, (q19_184 seed).ge, (q19_185 seed).ge, (q19_186 seed).ge, (q19_187 seed).ge, (q19_188 seed).ge, (q19_189 seed).ge, (q19_190 seed).ge, (q19_191 seed).ge, (q19_192 seed).ge, (q19_193 seed).ge, (q19_194 seed).ge, (q19_195 seed).ge, (q19_196 seed).ge, (q19_197 seed).ge, (q19_198 seed).ge, (q19_199 seed).ge, (q19_200 seed).ge, (q19_201 seed).ge, (q19_202 seed).ge, (q19_203 seed).ge, (q19_204 seed).ge, (q19_205 seed).ge, (q19_206 seed).ge, (q19_207 seed).ge, (q19_208 seed).ge, (q19_209 seed).ge, (q19_210 seed).ge, (q19_211 seed).ge, (q19_212 seed).ge, (q19_213 seed).ge, (q19_214 seed).ge, (q19_215 seed).ge, (q19_216 seed).ge, (q19_217 seed).ge, (q19_218 seed).ge, (q19_219 seed).ge, (q19_220 seed).ge, (q19_221 seed).ge, (q19_222 seed).ge, (q19_223 seed).ge, (q19_224 seed).ge, (q19_225 seed).ge, (q19_226 seed).ge, (q19_227 seed).ge, (q19_228 seed).ge, (q19_229 seed).ge, (q19_230 seed).ge, (q19_231 seed).ge, trivial⟩
  have good := fromRanks 19 v19 (a := 25243931) (by decide +kernel) (allRanks_sound rows)
  exact (show 30841311 ≤ lastFrom 25243931 v19 from by decide +kernel).trans
    (follow 19 v19 (a := 25243931) (start := 25243931) le_rfl good)

end W854.Interval

open ForwardRanks854.Table W854.Interval in
/-- The rank seam and the trajectories through this sieve interval. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H4 := by
  intro previous
  have seed : F 239074416 = 25260942 := by
    have rank := read (n := 478148832) (i := 239074416) (c := F 239074416) rfl (by decide)
    omega
  intro k lo hi
  interval_cases k
  · exact slope16
  · exact slope17
  · exact slope18
  · exact slope19 seed
