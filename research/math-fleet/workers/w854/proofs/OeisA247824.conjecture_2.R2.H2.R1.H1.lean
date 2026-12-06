import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Forward rank traps for slopes 16 through 19

For each slope the certificate computes the strict prime ranks along a finite
increasing trajectory, then uses monotonicity to extend the trajectory to
850 iterations. A shared segmented sieve covers every rank query.

Zhi-Wei Sun posed the conjecture and Khai-Hoan Nguyen-Dang found the
counterexample. This proof follows the registered reductions of @steveDOTdigital,
@connoranderson and @Wrosoly. The segmented sieve and modular population count
are due to @tushargupta-hy (PRs #167887, #168753 and #188865). The simultaneous
interval certificate and the trajectory assembly are by @tharunekam.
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
set_option maxRecDepth 100000 in
def size2399 : (primes 2399).length = 357 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi2399 : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2399
set_option maxRecDepth 100000 in
def size22301 : (primes 22301).length = 2498 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi22301 : Nat.primeCounting 22301 = 2498 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size22301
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
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi3330466 : Nat.primeCounting 3330466 = 238935 :=
  pi_from_fc (z := 3330466) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc1665233 pi2399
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

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF


abbrev F := Fc 24301
abbrev Good (A : ℕ) (rows : List (ℕ × ℕ)) := ∀ p ∈ rows, F (A+p.1) = p.2
set_option maxRecDepth 250000 in
theorem certifyBlock (A S k c : ℕ) (rows : List (ℕ × ℕ))
    (bounds : 3 ≤ k ∧ k ≤ 31111 ∧ S ≤ 524286 ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S (filt k H2FL.FL)) S 0 c rows = true) : Good A rows :=
  verify_correct (k := k) (o := 0) (c := c)
    (H2FL.okF (k := k) (by omega) bounds.2.1) bounds.1 bounds.2.2.2
    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok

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
theorem b0 : Good 0 r0 := certifyBlock 0 524286 24301 0 r0 (by decide) initial (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e0 : F 524286 = 79325 := b0 (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
set_option maxRecDepth 250000 in
theorem b1 : Good 524286 r1 := certifyBlock 524286 524286 2048 79325 r1 (by decide) e0 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e1 : F 1048572 = 152912 := b1 (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849)]
set_option maxRecDepth 250000 in
theorem b2 : Good 1048572 r2 := certifyBlock 1048572 524286 2048 152912 r2 (by decide) e1 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e2 : F 1572858 = 223849 := b2 (524286,223849) (by decide)

def r3 : List (ℕ × ℕ) := [(266038,259214),(351857,270587),(524286,293247)]
set_option maxRecDepth 250000 in
theorem b3 : Good 1572858 r3 := certifyBlock 1572858 524286 2048 223849 r3 (by decide) e2 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e3 : F 2097144 = 293247 := b3 (524286,293247) (by decide)

def r4 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495)]
set_option maxRecDepth 250000 in
theorem b4 : Good 2097144 r4 := certifyBlock 2097144 524286 4096 293247 r4 (by decide) e3 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e4 : F 2621430 = 361495 := b4 (524286,361495) (by decide)

def r5 : List (ℕ × ℕ) := [(131621,378497),(408996,414051),(524286,428801)]
set_option maxRecDepth 250000 in
theorem b5 : Good 2621430 r5 := certifyBlock 2621430 524286 4096 361495 r5 (by decide) e4 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e5 : F 3145716 = 428801 := b5 (524286,428801) (by decide)

def r6 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477)]
set_option maxRecDepth 250000 in
theorem b6 : Good 3145716 r6 := certifyBlock 3145716 524286 4096 428801 r6 (by decide) e5 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e6 : F 3670002 = 495477 := b6 (524286,495477) (by decide)

def r7 : List (ℕ × ℕ) := [(431153,549761),(524286,561461)]
set_option maxRecDepth 250000 in
theorem b7 : Good 3670002 r7 := certifyBlock 3670002 524286 4096 495477 r7 (by decide) e6 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e7 : F 4194288 = 561461 := b7 (524286,561461) (by decide)

def r8 : List (ℕ × ℕ) := [(152253,580583),(368475,607542),(524286,626984)]
set_option maxRecDepth 250000 in
theorem b8 : Good 4194288 r8 := certifyBlock 4194288 524286 4096 561461 r8 (by decide) e7 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e8 : F 4718574 = 626984 := b8 (524286,626984) (by decide)

def r9 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014)]
set_option maxRecDepth 250000 in
theorem b9 : Good 4718574 r9 := certifyBlock 4718574 524286 4096 626984 r9 (by decide) e8 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e9 : F 5242860 = 692014 := b9 (524286,692014) (by decide)

def r10 : List (ℕ × ℕ) := [(241911,721957),(368418,737558),(519203,756056),(524286,756700)]
set_option maxRecDepth 250000 in
theorem b10 : Good 5242860 r10 := certifyBlock 5242860 524286 4096 692014 r10 (by decide) e9 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e10 : F 5767146 = 756700 := b10 (524286,756700) (by decide)

def r11 : List (ℕ × ℕ) := [(173185,778032),(524286,821049)]
set_option maxRecDepth 250000 in
theorem b11 : Good 5767146 r11 := certifyBlock 5767146 524286 4096 756700 r11 (by decide) e10 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e11 : F 6291432 = 821049 := b11 (524286,821049) (by decide)

def r12 : List (ℕ × ℕ) := [(97499,833041),(524286,884941)]
set_option maxRecDepth 250000 in
theorem b12 : Good 6291432 r12 := certifyBlock 6291432 524286 4096 821049 r12 (by decide) e11 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e12 : F 6815718 = 884941 := b12 (524286,884941) (by decide)

def r13 : List (ℕ × ℕ) := [(13285,886567),(437865,938197),(441493,938634),(524286,948650)]
set_option maxRecDepth 250000 in
theorem b13 : Good 6815718 r13 := certifyBlock 6815718 524286 4096 884941 r13 (by decide) e12 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e13 : F 7340004 = 948650 := b13 (524286,948650) (by decide)

def r14 : List (ℕ × ℕ) := [(333743,989022),(524286,1012032)]
set_option maxRecDepth 250000 in
theorem b14 : Good 7340004 r14 := certifyBlock 7340004 524286 4096 948650 r14 (by decide) e13 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e14 : F 7864290 = 1012032 := b14 (524286,1012032) (by decide)

def r15 : List (ℕ × ℕ) := [(212561,1037655),(263271,1043763),(524286,1075168)]
set_option maxRecDepth 250000 in
theorem b15 : Good 7864290 r15 := certifyBlock 7864290 524286 4096 1012032 r15 (by decide) e14 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e15 : F 8388576 = 1075168 := b15 (524286,1075168) (by decide)

def r16 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175)]
set_option maxRecDepth 250000 in
theorem b16 : Good 8388576 r16 := certifyBlock 8388576 524286 8192 1075168 r16 (by decide) e15 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e16 : F 8912862 = 1138175 := b16 (524286,1138175) (by decide)

def r17 : List (ℕ × ℕ) := [(287749,1172591),(524286,1200863)]
set_option maxRecDepth 250000 in
theorem b17 : Good 8912862 r17 := certifyBlock 8912862 524286 8192 1138175 r17 (by decide) e16 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e17 : F 9437148 = 1200863 := b17 (524286,1200863) (by decide)

def r18 : List (ℕ × ℕ) := [(108255,1213752),(437543,1252941),(524286,1263309)]
set_option maxRecDepth 250000 in
theorem b18 : Good 9437148 r18 := certifyBlock 9437148 524286 8192 1200863 r18 (by decide) e17 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e18 : F 9961434 = 1263309 := b18 (524286,1263309) (by decide)

def r19 : List (ℕ × ℕ) := [(226769,1290264),(427349,1314108),(524286,1325528)]
set_option maxRecDepth 250000 in
theorem b19 : Good 9961434 r19 := certifyBlock 9961434 524286 8192 1263309 r19 (by decide) e18 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e19 : F 10485720 = 1325528 := b19 (524286,1325528) (by decide)

def r20 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735)]
set_option maxRecDepth 250000 in
theorem b20 : Good 10485720 r20 := certifyBlock 10485720 524286 8192 1325528 r20 (by decide) e19 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e20 : F 11010006 = 1387735 := b20 (524286,1387735) (by decide)

def r21 : List (ℕ × ℕ) := [(28589,1391148),(283853,1421189),(524181,1449598),(524286,1449611)]
set_option maxRecDepth 250000 in
theorem b21 : Good 11010006 r21 := certifyBlock 11010006 524286 8192 1387735 r21 (by decide) e20 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e21 : F 11534292 = 1449611 := b21 (524286,1449611) (by decide)

def r22 : List (ℕ × ℕ) := [(227167,1476358),(441247,1501549),(462733,1504069),(524286,1511319)]
set_option maxRecDepth 250000 in
theorem b22 : Good 11534292 r22 := certifyBlock 11534292 524286 8192 1449611 r22 (by decide) e21 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e22 : F 12058578 = 1511319 := b22 (524286,1511319) (by decide)

def r23 : List (ℕ × ℕ) := [(118489,1525314),(308609,1547708),(332018,1550468),(487761,1568682),(524286,1572957)]
set_option maxRecDepth 250000 in
theorem b23 : Good 12058578 r23 := certifyBlock 12058578 524286 8192 1511319 r23 (by decide) e22 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e23 : F 12582864 = 1572957 := b23 (524286,1572957) (by decide)

def r24 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
set_option maxRecDepth 250000 in
theorem b24 : Good 12582864 r24 := certifyBlock 12582864 524286 8192 1572957 r24 (by decide) e23 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e24 : F 13107150 = 1634349 := b24 (524286,1634349) (by decide)

def r25 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715)]
set_option maxRecDepth 250000 in
theorem b25 : Good 13107150 r25 := certifyBlock 13107150 524286 8192 1634349 r25 (by decide) e24 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e25 : F 13631436 = 1695715 := b25 (524286,1695715) (by decide)

def r26 : List (ℕ × ℕ) := [(93623,1706648),(186423,1717509),(212529,1720515),(273311,1727637),(354335,1737100),(430039,1745897),(500415,1754116),(524286,1756945)]
set_option maxRecDepth 250000 in
theorem b26 : Good 13631436 r26 := certifyBlock 13631436 524286 8192 1695715 r26 (by decide) e25 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e26 : F 14155722 = 1756945 := b26 (524286,1756945) (by decide)

def r27 : List (ℕ × ℕ) := [(41881,1761794),(103305,1768975),(160753,1775674),(214345,1781902),(264169,1787641),(310081,1793021),(353121,1798005),(392993,1802624),(429945,1806890),(464073,1810823),(495537,1814541),(524286,1817940)]
set_option maxRecDepth 250000 in
theorem b27 : Good 14155722 r27 := certifyBlock 14155722 524286 8192 1756945 r27 (by decide) e26 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e27 : F 14680008 = 1817940 := b27 (524286,1817940) (by decide)

def r28 : List (ℕ × ℕ) := [(995,1818058),(29131,1821287),(54963,1824240),(78587,1826994),(100619,1829558),(121131,1831957),(140323,1834178),(158091,1836260),(174747,1838208),(190331,1840060),(205147,1841709),(218339,1843230),(230507,1844631),(241715,1845937),(252163,1847196),(262235,1848384),(271739,1849502),(280683,1850535),(288947,1851509),(296739,1852452),(304283,1853313),(311171,1854111),(317555,1854874),(323659,1855594),(329419,1856283),(334931,1856921),(340035,1857512),(344763,1858065),(349187,1858572),(353243,1859051),(357075,1859495),(360627,1859923),(364051,1860346),(367435,1860734),(370539,1861084),(373339,1861397),(375843,1861685),(378147,1861938),(380171,1862192),(382203,1862413),(383971,1862629),(385699,1862841),(387395,1863044),(389019,1863233),(390531,1863400),(391867,1863575),(393267,1863745),(394627,1863910),(395947,1864054),(397099,1864183),(398131,1864299),(399059,1864418),(400011,1864521),(400835,1864607),(401523,1864683),(402131,1864750),(402667,1864806),(403115,1864854),(403499,1864901),(403875,1864946),(404235,1864985),(404547,1865012),(404763,1865044),(405019,1865077),(405283,1865108),(405531,1865135),(405747,1865162),(405963,1865187),(406163,1865215),(406387,1865245),(406627,1865262),(406763,1865277),(406883,1865295),(407027,1865315),(407187,1865334),(407339,1865353),(407491,1865367),(407603,1865380),(407707,1865392),(407803,1865400),(407867,1865408),(407931,1865416),(407995,1865425),(408067,1865436),(408155,1865443),(408211,1865453),(408291,1865465),(408387,1865477),(408483,1865484),(408539,1865491),(408595,1865496),(408635,1865502),(408683,1865506),(408715,1865510),(408747,1865518),(408811,1865528),(408891,1865537),(408963,1865545),(409027,1865553),(409091,1865556),(409115,1865558),(409131,1865560),(409147,1865562),(409163,1865564),(409179,1865566),(409195,1865568),(409211,1865571),(409235,1865576),(409275,1865581),(409315,1865586),(409355,1865592),(409403,1865599),(409459,1865605),(409507,1865609),(409539,1865611),(409555,1865613),(409571,1865616),(409595,1865619),(409619,1865620),(409627,1865621),(409635,1865622),(524286,1879012)]
set_option maxRecDepth 250000 in
theorem b28 : Good 14680008 r28 := certifyBlock 14680008 524286 8192 1817940 r28 (by decide) e27 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e28 : F 15204294 = 1879012 := b28 (524286,1879012) (by decide)

def r29 : List (ℕ × ℕ) := [(16926,1880891),(524286,1939679)]
set_option maxRecDepth 250000 in
theorem b29 : Good 15204294 r29 := certifyBlock 15204294 524286 8192 1879012 r29 (by decide) e28 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e29 : F 15728580 = 1939679 := b29 (524286,1939679) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,2000385)]
set_option maxRecDepth 250000 in
theorem b30 : Good 15728580 r30 := certifyBlock 15728580 524286 8192 1939679 r30 (by decide) e29 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e30 : F 16252866 = 2000385 := b30 (524286,2000385) (by decide)

def r31 : List (ℕ × ℕ) := [(524286,2060984)]
set_option maxRecDepth 250000 in
theorem b31 : Good 16252866 r31 := certifyBlock 16252866 524286 8192 2000385 r31 (by decide) e30 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e31 : F 16777152 = 2060984 := b31 (524286,2060984) (by decide)

def r32 : List (ℕ × ℕ) := [(37529,2065290),(104265,2073026),(197022,2083732),(524286,2121262)]
set_option maxRecDepth 250000 in
theorem b32 : Good 16777152 r32 := certifyBlock 16777152 524286 8192 2060984 r32 (by decide) e31 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e32 : F 17301438 = 2121262 := b32 (524286,2121262) (by decide)

def r33 : List (ℕ × ℕ) := [(524286,2181545)]
set_option maxRecDepth 250000 in
theorem b33 : Good 17301438 r33 := certifyBlock 17301438 524286 8192 2121262 r33 (by decide) e32 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e33 : F 17825724 = 2181545 := b33 (524286,2181545) (by decide)

def r34 : List (ℕ × ℕ) := [(524286,2241774)]
set_option maxRecDepth 250000 in
theorem b34 : Good 17825724 r34 := certifyBlock 17825724 524286 8192 2181545 r34 (by decide) e33 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e34 : F 18350010 = 2241774 := b34 (524286,2241774) (by decide)

def r35 : List (ℕ × ℕ) := [(32062,2245457),(524286,2301947)]
set_option maxRecDepth 250000 in
theorem b35 : Good 18350010 r35 := certifyBlock 18350010 524286 8192 2241774 r35 (by decide) e34 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e35 : F 18874296 = 2301947 := b35 (524286,2301947) (by decide)

def r36 : List (ℕ × ℕ) := [(524286,2362082)]
set_option maxRecDepth 250000 in
theorem b36 : Good 18874296 r36 := certifyBlock 18874296 524286 8192 2301947 r36 (by decide) e35 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e36 : F 19398582 = 2362082 := b36 (524286,2362082) (by decide)

def r37 : List (ℕ × ℕ) := [(514910,2421123),(524286,2422195)]
set_option maxRecDepth 250000 in
theorem b37 : Good 19398582 r37 := certifyBlock 19398582 524286 8192 2362082 r37 (by decide) e36 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e37 : F 19922868 = 2422195 := b37 (524286,2422195) (by decide)

def r38 : List (ℕ × ℕ) := [(320259,2458763),(524286,2482062)]
set_option maxRecDepth 250000 in
theorem b38 : Good 19922868 r38 := certifyBlock 19922868 524286 8192 2422195 r38 (by decide) e37 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e38 : F 20447154 = 2482062 := b38 (524286,2482062) (by decide)

def r39 : List (ℕ × ℕ) := [(524286,2541694)]
set_option maxRecDepth 250000 in
theorem b39 : Good 20447154 r39 := certifyBlock 20447154 524286 8192 2482062 r39 (by decide) e38 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e39 : F 20971440 = 2541694 := b39 (524286,2541694) (by decide)

def r40 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343)]
set_option maxRecDepth 250000 in
theorem b40 : Good 20971440 r40 := certifyBlock 20971440 524286 8192 2541694 r40 (by decide) e39 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e40 : F 21495726 = 2601343 := b40 (524286,2601343) (by decide)

def r41 : List (ℕ × ℕ) := [(349992,2641125),(524286,2660947)]
set_option maxRecDepth 250000 in
theorem b41 : Good 21495726 r41 := certifyBlock 21495726 524286 8192 2601343 r41 (by decide) e40 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e41 : F 22020012 = 2660947 := b41 (524286,2660947) (by decide)

def r42 : List (ℕ × ℕ) := [(524286,2720557)]
set_option maxRecDepth 250000 in
theorem b42 : Good 22020012 r42 := certifyBlock 22020012 524286 8192 2660947 r42 (by decide) e41 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e42 : F 22544298 = 2720557 := b42 (524286,2720557) (by decide)

def r43 : List (ℕ × ℕ) := [(308944,2755710),(524286,2780095)]
set_option maxRecDepth 250000 in
theorem b43 : Good 22544298 r43 := certifyBlock 22544298 524286 8192 2720557 r43 (by decide) e42 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e43 : F 23068584 = 2780095 := b43 (524286,2780095) (by decide)

def r44 : List (ℕ × ℕ) := [(524286,2839484)]
set_option maxRecDepth 250000 in
theorem b44 : Good 23068584 r44 := certifyBlock 23068584 524286 8192 2780095 r44 (by decide) e43 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e44 : F 23592870 = 2839484 := b44 (524286,2839484) (by decide)

def r45 : List (ℕ × ℕ) := [(25536,2842361),(524286,2898602)]
set_option maxRecDepth 250000 in
theorem b45 : Good 23592870 r45 := certifyBlock 23592870 524286 8192 2839484 r45 (by decide) e44 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e45 : F 24117156 = 2898602 := b45 (524286,2898602) (by decide)

def r46 : List (ℕ × ℕ) := [(133486,2913717),(524286,2957829)]
set_option maxRecDepth 250000 in
theorem b46 : Good 24117156 r46 := certifyBlock 24117156 524286 8192 2898602 r46 (by decide) e45 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e46 : F 24641442 = 2957829 := b46 (524286,2957829) (by decide)

def r47 : List (ℕ × ℕ) := [(524286,3017109)]
set_option maxRecDepth 250000 in
theorem b47 : Good 24641442 r47 := certifyBlock 24641442 524286 8192 2957829 r47 (by decide) e46 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e47 : F 25165728 = 3017109 := b47 (524286,3017109) (by decide)

def r48 : List (ℕ × ℕ) := [(427974,3065309),(524286,3076191)]
set_option maxRecDepth 250000 in
theorem b48 : Good 25165728 r48 := certifyBlock 25165728 524286 8192 3017109 r48 (by decide) e47 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e48 : F 25690014 = 3076191 := b48 (524286,3076191) (by decide)

def r49 : List (ℕ × ℕ) := [(524286,3135202)]
set_option maxRecDepth 250000 in
theorem b49 : Good 25690014 r49 := certifyBlock 25690014 524286 8192 3076191 r49 (by decide) e48 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e49 : F 26214300 = 3135202 := b49 (524286,3135202) (by decide)

def r50 : List (ℕ × ℕ) := [(524286,3194166)]
set_option maxRecDepth 250000 in
theorem b50 : Good 26214300 r50 := certifyBlock 26214300 524286 8192 3135202 r50 (by decide) e49 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e50 : F 26738586 = 3194166 := b50 (524286,3194166) (by decide)

def r51 : List (ℕ × ℕ) := [(143648,3210262),(332202,3231448),(504073,3250630),(524286,3252896)]
set_option maxRecDepth 250000 in
theorem b51 : Good 26738586 r51 := certifyBlock 26738586 524286 8192 3194166 r51 (by decide) e50 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e51 : F 27262872 = 3252896 := b51 (524286,3252896) (by decide)

def r52 : List (ℕ × ℕ) := [(524286,3311699)]
set_option maxRecDepth 250000 in
theorem b52 : Good 27262872 r52 := certifyBlock 27262872 524286 8192 3252896 r52 (by decide) e51 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e52 : F 27787158 = 3311699 := b52 (524286,3311699) (by decide)

def r53 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533)]
set_option maxRecDepth 250000 in
theorem b53 : Good 27787158 r53 := certifyBlock 27787158 524286 8192 3311699 r53 (by decide) e52 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e53 : F 28311444 = 3370533 := b53 (524286,3370533) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,3429368)]
set_option maxRecDepth 250000 in
theorem b54 : Good 28311444 r54 := certifyBlock 28311444 524286 8192 3370533 r54 (by decide) e53 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e54 : F 28835730 = 3429368 := b54 (524286,3429368) (by decide)

def r55 : List (ℕ × ℕ) := [(454010,3480088),(524286,3487941)]
set_option maxRecDepth 250000 in
theorem b55 : Good 28835730 r55 := certifyBlock 28835730 524286 8192 3429368 r55 (by decide) e54 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e55 : F 29360016 = 3487941 := b55 (524286,3487941) (by decide)

def r56 : List (ℕ × ℕ) := [(524286,3546473)]
set_option maxRecDepth 250000 in
theorem b56 : Good 29360016 r56 := certifyBlock 29360016 524286 8192 3487941 r56 (by decide) e55 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e56 : F 29884302 = 3546473 := b56 (524286,3546473) (by decide)

def r57 : List (ℕ × ℕ) := [(523553,3604998),(524286,3605076)]
set_option maxRecDepth 250000 in
theorem b57 : Good 29884302 r57 := certifyBlock 29884302 524286 8192 3546473 r57 (by decide) e56 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e57 : F 30408588 = 3605076 := b57 (524286,3605076) (by decide)

def r58 : List (ℕ × ℕ) := [(163983,3623389),(524286,3663427)]
set_option maxRecDepth 250000 in
theorem b58 : Good 30408588 r58 := certifyBlock 30408588 524286 8192 3605076 r58 (by decide) e57 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e58 : F 30932874 = 3663427 := b58 (524286,3663427) (by decide)

def r59 : List (ℕ × ℕ) := [(524286,3721869)]
set_option maxRecDepth 250000 in
theorem b59 : Good 30932874 r59 := certifyBlock 30932874 524286 8192 3663427 r59 (by decide) e58 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e59 : F 31457160 = 3721869 := b59 (524286,3721869) (by decide)

def r60 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329)]
set_option maxRecDepth 250000 in
theorem b60 : Good 31457160 r60 := certifyBlock 31457160 524286 8192 3721869 r60 (by decide) e59 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e60 : F 31981446 = 3780329 := b60 (524286,3780329) (by decide)

def r61 : List (ℕ × ℕ) := [(493150,3835033),(524286,3838484)]
set_option maxRecDepth 250000 in
theorem b61 : Good 31981446 r61 := certifyBlock 31981446 524286 8192 3780329 r61 (by decide) e60 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e61 : F 32505732 = 3838484 := b61 (524286,3838484) (by decide)

def r62 : List (ℕ × ℕ) := [(524286,3896796)]
set_option maxRecDepth 250000 in
theorem b62 : Good 32505732 r62 := certifyBlock 32505732 524286 8192 3838484 r62 (by decide) e61 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e62 : F 33030018 = 3896796 := b62 (524286,3896796) (by decide)

def r63 : List (ℕ × ℕ) := [(2938,3897142),(394870,3940713),(524286,3955092)]
set_option maxRecDepth 250000 in
theorem b63 : Good 33030018 r63 := certifyBlock 33030018 524286 8192 3896796 r63 (by decide) e62 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e63 : F 33554304 = 3955092 := b63 (524286,3955092) (by decide)

def r64 : List (ℕ × ℕ) := [(524286,4013328)]
set_option maxRecDepth 250000 in
theorem b64 : Good 33554304 r64 := certifyBlock 33554304 524286 12288 3955092 r64 (by decide) e63 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e64 : F 34078590 = 4013328 := b64 (524286,4013328) (by decide)

def r65 : List (ℕ × ℕ) := [(21450,4015700),(244578,4040390),(524286,4071329)]
set_option maxRecDepth 250000 in
theorem b65 : Good 34078590 r65 := certifyBlock 34078590 524286 12288 4013328 r65 (by decide) e64 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e65 : F 34602876 = 4071329 := b65 (524286,4071329) (by decide)

def r66 : List (ℕ × ℕ) := [(524286,4129445)]
set_option maxRecDepth 250000 in
theorem b66 : Good 34602876 r66 := certifyBlock 34602876 524286 12288 4071329 r66 (by decide) e65 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e66 : F 35127162 = 4129445 := b66 (524286,4129445) (by decide)

def r67 : List (ℕ × ℕ) := [(43260,4134242),(524286,4187438)]
set_option maxRecDepth 250000 in
theorem b67 : Good 35127162 r67 := certifyBlock 35127162 524286 12288 4129445 r67 (by decide) e66 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e67 : F 35651448 = 4187438 := b67 (524286,4187438) (by decide)

def r68 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556)]
set_option maxRecDepth 250000 in
theorem b68 : Good 35651448 r68 := certifyBlock 35651448 524286 12288 4187438 r68 (by decide) e67 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e68 : F 36175734 = 4245556 := b68 (524286,4245556) (by decide)

def r69 : List (ℕ × ℕ) := [(524286,4303427)]
set_option maxRecDepth 250000 in
theorem b69 : Good 36175734 r69 := certifyBlock 36175734 524286 12288 4245556 r69 (by decide) e68 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e69 : F 36700020 = 4303427 := b69 (524286,4303427) (by decide)

def r70 : List (ℕ × ℕ) := [(18303,4305404),(524286,4361229)]
set_option maxRecDepth 250000 in
theorem b70 : Good 36700020 r70 := certifyBlock 36700020 524286 12288 4303427 r70 (by decide) e69 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e70 : F 37224306 = 4361229 := b70 (524286,4361229) (by decide)

def r71 : List (ℕ × ℕ) := [(198735,4383125),(406533,4406072),(524286,4419102)]
set_option maxRecDepth 250000 in
theorem b71 : Good 37224306 r71 := certifyBlock 37224306 524286 12288 4361229 r71 (by decide) e70 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e71 : F 37748592 = 4419102 := b71 (524286,4419102) (by decide)

def r72 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865)]
set_option maxRecDepth 250000 in
theorem b72 : Good 37748592 r72 := certifyBlock 37748592 524286 12288 4419102 r72 (by decide) e71 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e72 : F 38272878 = 4476865 := b72 (524286,4476865) (by decide)

def r73 : List (ℕ × ℕ) := [(431173,4524314),(524286,4534562)]
set_option maxRecDepth 250000 in
theorem b73 : Good 38272878 r73 := certifyBlock 38272878 524286 12288 4476865 r73 (by decide) e72 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e73 : F 38797164 = 4534562 := b73 (524286,4534562) (by decide)

def r74 : List (ℕ × ℕ) := [(377656,4576011),(486612,4587988),(524286,4592117)]
set_option maxRecDepth 250000 in
theorem b74 : Good 38797164 r74 := certifyBlock 38797164 524286 12288 4534562 r74 (by decide) e73 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e74 : F 39321450 = 4592117 := b74 (524286,4592117) (by decide)

def r75 : List (ℕ × ℕ) := [(503555,4647520),(524286,4649771)]
set_option maxRecDepth 250000 in
theorem b75 : Good 39321450 r75 := certifyBlock 39321450 524286 12288 4592117 r75 (by decide) e74 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e75 : F 39845736 = 4649771 := b75 (524286,4649771) (by decide)

def r76 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349)]
set_option maxRecDepth 250000 in
theorem b76 : Good 39845736 r76 := certifyBlock 39845736 524286 12288 4649771 r76 (by decide) e75 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e76 : F 40370022 = 4707349 := b76 (524286,4707349) (by decide)

def r77 : List (ℕ × ℕ) := [(433265,4755110),(524286,4765088)]
set_option maxRecDepth 250000 in
theorem b77 : Good 40370022 r77 := certifyBlock 40370022 524286 12288 4707349 r77 (by decide) e76 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e77 : F 40894308 = 4765088 := b77 (524286,4765088) (by decide)

def r78 : List (ℕ × ℕ) := [(249879,4792474),(351234,4803602),(524286,4822660)]
set_option maxRecDepth 250000 in
theorem b78 : Good 40894308 r78 := certifyBlock 40894308 524286 12288 4765088 r78 (by decide) e77 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e78 : F 41418594 = 4822660 := b78 (524286,4822660) (by decide)

def r79 : List (ℕ × ℕ) := [(239130,4848793),(524286,4880089)]
set_option maxRecDepth 250000 in
theorem b79 : Good 41418594 r79 := certifyBlock 41418594 524286 12288 4822660 r79 (by decide) e78 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e79 : F 41942880 = 4880089 := b79 (524286,4880089) (by decide)

def r80 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
set_option maxRecDepth 250000 in
theorem b80 : Good 41942880 r80 := certifyBlock 41942880 524286 12288 4880089 r80 (by decide) e79 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e80 : F 42467166 = 4937398 := b80 (524286,4937398) (by decide)

def r81 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851)]
set_option maxRecDepth 250000 in
theorem b81 : Good 42467166 r81 := certifyBlock 42467166 524286 12288 4937398 r81 (by decide) e80 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e81 : F 42991452 = 4994851 := b81 (524286,4994851) (by decide)

def r82 : List (ℕ × ℕ) := [(51713,5000558),(340398,5032102),(524286,5052244)]
set_option maxRecDepth 250000 in
theorem b82 : Good 42991452 r82 := certifyBlock 42991452 524286 12288 4994851 r82 (by decide) e81 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e82 : F 43515738 = 5052244 := b82 (524286,5052244) (by decide)

def r83 : List (ℕ × ℕ) := [(84236,5061419),(333431,5088618),(524286,5109559)]
set_option maxRecDepth 250000 in
theorem b83 : Good 43515738 r83 := certifyBlock 43515738 524286 12288 5052244 r83 (by decide) e82 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e83 : F 44040024 = 5109559 := b83 (524286,5109559) (by decide)

def r84 : List (ℕ × ℕ) := [(40336,5113938),(255556,5137403),(455009,5159323),(524286,5166863)]
set_option maxRecDepth 250000 in
theorem b84 : Good 44040024 r84 := certifyBlock 44040024 524286 12288 5109559 r84 (by decide) e83 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e84 : F 44564310 = 5166863 := b84 (524286,5166863) (by decide)

def r85 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021)]
set_option maxRecDepth 250000 in
theorem b85 : Good 44564310 r85 := certifyBlock 44564310 524286 12288 5166863 r85 (by decide) e84 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e85 : F 45088596 = 5224021 := b85 (524286,5224021) (by decide)

def r86 : List (ℕ × ℕ) := [(72743,5231992),(210443,5247020),(338181,5260950),(456586,5273893),(524286,5281322)]
set_option maxRecDepth 250000 in
theorem b86 : Good 45088596 r86 := certifyBlock 45088596 524286 12288 5224021 r86 (by decide) e85 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e86 : F 45612882 = 5281322 := b86 (524286,5281322) (by decide)

def r87 : List (ℕ × ℕ) := [(11194,5282543),(42316,5286005),(145268,5297154),(240034,5307546),(328366,5317100),(409575,5325971),(484979,5334206),(524286,5338482)]
set_option maxRecDepth 250000 in
theorem b87 : Good 45612882 r87 := certifyBlock 45612882 524286 12288 5281322 r87 (by decide) e86 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e87 : F 46137168 = 5338482 := b87 (524286,5338482) (by decide)

def r88 : List (ℕ × ℕ) := [(30690,5341800),(95239,5348845),(155122,5355368),(210567,5361437),(262154,5367061),(309958,5372301),(354498,5377109),(395366,5381494),(432638,5385526),(466910,5389323),(499185,5392820),(524286,5395526)]
set_option maxRecDepth 250000 in
theorem b88 : Good 46137168 r88 := certifyBlock 46137168 524286 12288 5338482 r88 (by decide) e87 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e88 : F 46661454 = 5395526 := b88 (524286,5395526) (by decide)

def r89 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
set_option maxRecDepth 250000 in
theorem b89 : Good 46661454 r89 := certifyBlock 46661454 524286 12288 5395526 r89 (by decide) e88 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e89 : F 47185740 = 5452661 := b89 (524286,5452661) (by decide)

def r90 : List (ℕ × ℕ) := [(524286,5509882)]
set_option maxRecDepth 250000 in
theorem b90 : Good 47185740 r90 := certifyBlock 47185740 524286 12288 5452661 r90 (by decide) e89 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e90 : F 47710026 = 5509882 := b90 (524286,5509882) (by decide)

def r91 : List (ℕ × ℕ) := [(338259,5546699),(524286,5566912)]
set_option maxRecDepth 250000 in
theorem b91 : Good 47710026 r91 := certifyBlock 47710026 524286 12288 5509882 r91 (by decide) e90 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e91 : F 48234312 = 5566912 := b91 (524286,5566912) (by decide)

def r92 : List (ℕ × ℕ) := [(524286,5623986)]
set_option maxRecDepth 250000 in
theorem b92 : Good 48234312 r92 := certifyBlock 48234312 524286 12288 5566912 r92 (by decide) e91 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e92 : F 48758598 = 5623986 := b92 (524286,5623986) (by decide)

def r93 : List (ℕ × ℕ) := [(524286,5681030)]
set_option maxRecDepth 250000 in
theorem b93 : Good 48758598 r93 := certifyBlock 48758598 524286 12288 5623986 r93 (by decide) e92 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e93 : F 49282884 = 5681030 := b93 (524286,5681030) (by decide)

def r94 : List (ℕ × ℕ) := [(524286,5737830)]
set_option maxRecDepth 250000 in
theorem b94 : Good 49282884 r94 := certifyBlock 49282884 524286 12288 5681030 r94 (by decide) e93 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e94 : F 49807170 = 5737830 := b94 (524286,5737830) (by decide)

def r95 : List (ℕ × ℕ) := [(524286,5794685)]
set_option maxRecDepth 250000 in
theorem b95 : Good 49807170 r95 := certifyBlock 49807170 524286 12288 5737830 r95 (by decide) e94 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e95 : F 50331456 = 5794685 := b95 (524286,5794685) (by decide)

def r96 : List (ℕ × ℕ) := [(524286,5851586)]
set_option maxRecDepth 250000 in
theorem b96 : Good 50331456 r96 := certifyBlock 50331456 524286 12288 5794685 r96 (by decide) e95 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e96 : F 50855742 = 5851586 := b96 (524286,5851586) (by decide)

def r97 : List (ℕ × ℕ) := [(524286,5908635)]
set_option maxRecDepth 250000 in
theorem b97 : Good 50855742 r97 := certifyBlock 50855742 524286 12288 5851586 r97 (by decide) e96 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e97 : F 51380028 = 5908635 := b97 (524286,5908635) (by decide)

def r98 : List (ℕ × ℕ) := [(29802,5911813),(524286,5965377)]
set_option maxRecDepth 250000 in
theorem b98 : Good 51380028 r98 := certifyBlock 51380028 524286 12288 5908635 r98 (by decide) e97 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e98 : F 51904314 = 5965377 := b98 (524286,5965377) (by decide)

def r99 : List (ℕ × ℕ) := [(431816,6012268),(524286,6022289)]
set_option maxRecDepth 250000 in
theorem b99 : Good 51904314 r99 := certifyBlock 51904314 524286 12288 5965377 r99 (by decide) e98 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e99 : F 52428600 = 6022289 := b99 (524286,6022289) (by decide)

def r100 : List (ℕ × ℕ) := [(524286,6079010)]
set_option maxRecDepth 250000 in
theorem b100 : Good 52428600 r100 := certifyBlock 52428600 524286 12288 6022289 r100 (by decide) e99 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e100 : F 52952886 = 6079010 := b100 (524286,6079010) (by decide)

def r101 : List (ℕ × ℕ) := [(524286,6135637)]
set_option maxRecDepth 250000 in
theorem b101 : Good 52952886 r101 := certifyBlock 52952886 524286 12288 6079010 r101 (by decide) e100 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e101 : F 53477172 = 6135637 := b101 (524286,6135637) (by decide)

def r102 : List (ℕ × ℕ) := [(524286,6192425)]
set_option maxRecDepth 250000 in
theorem b102 : Good 53477172 r102 := certifyBlock 53477172 524286 12288 6135637 r102 (by decide) e101 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e102 : F 54001458 = 6192425 := b102 (524286,6192425) (by decide)

def r103 : List (ℕ × ℕ) := [(524286,6249261)]
set_option maxRecDepth 250000 in
theorem b103 : Good 54001458 r103 := certifyBlock 54001458 524286 12288 6192425 r103 (by decide) e102 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e103 : F 54525744 = 6249261 := b103 (524286,6249261) (by decide)

def r104 : List (ℕ × ℕ) := [(170112,6267631),(524286,6306116)]
set_option maxRecDepth 250000 in
theorem b104 : Good 54525744 r104 := certifyBlock 54525744 524286 12288 6249261 r104 (by decide) e103 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e104 : F 55050030 = 6306116 := b104 (524286,6306116) (by decide)

def r105 : List (ℕ × ℕ) := [(524286,6362519)]
set_option maxRecDepth 250000 in
theorem b105 : Good 55050030 r105 := certifyBlock 55050030 524286 12288 6306116 r105 (by decide) e104 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e105 : F 55574316 = 6362519 := b105 (524286,6362519) (by decide)

def r106 : List (ℕ × ℕ) := [(524286,6419141)]
set_option maxRecDepth 250000 in
theorem b106 : Good 55574316 r106 := certifyBlock 55574316 524286 12288 6362519 r106 (by decide) e105 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e106 : F 56098602 = 6419141 := b106 (524286,6419141) (by decide)

def r107 : List (ℕ × ℕ) := [(524286,6475671)]
set_option maxRecDepth 250000 in
theorem b107 : Good 56098602 r107 := certifyBlock 56098602 524286 12288 6419141 r107 (by decide) e106 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e107 : F 56622888 = 6475671 := b107 (524286,6475671) (by decide)

def r108 : List (ℕ × ℕ) := [(524286,6532038)]
set_option maxRecDepth 250000 in
theorem b108 : Good 56622888 r108 := certifyBlock 56622888 524286 12288 6475671 r108 (by decide) e107 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e108 : F 57147174 = 6532038 := b108 (524286,6532038) (by decide)

def r109 : List (ℕ × ℕ) := [(524286,6588424)]
set_option maxRecDepth 250000 in
theorem b109 : Good 57147174 r109 := certifyBlock 57147174 524286 12288 6532038 r109 (by decide) e108 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e109 : F 57671460 = 6588424 := b109 (524286,6588424) (by decide)

def r110 : List (ℕ × ℕ) := [(226758,6612841),(524286,6645017)]
set_option maxRecDepth 250000 in
theorem b110 : Good 57671460 r110 := certifyBlock 57671460 524286 12288 6588424 r110 (by decide) e109 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e110 : F 58195746 = 6645017 := b110 (524286,6645017) (by decide)

def r111 : List (ℕ × ℕ) := [(524286,6701370)]
set_option maxRecDepth 250000 in
theorem b111 : Good 58195746 r111 := certifyBlock 58195746 524286 12288 6645017 r111 (by decide) e110 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e111 : F 58720032 = 6701370 := b111 (524286,6701370) (by decide)

def r112 : List (ℕ × ℕ) := [(524286,6757832)]
set_option maxRecDepth 250000 in
theorem b112 : Good 58720032 r112 := certifyBlock 58720032 524286 12288 6701370 r112 (by decide) e111 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e112 : F 59244318 = 6757832 := b112 (524286,6757832) (by decide)

def r113 : List (ℕ × ℕ) := [(24199,6760431),(524286,6814027)]
set_option maxRecDepth 250000 in
theorem b113 : Good 59244318 r113 := certifyBlock 59244318 524286 12288 6757832 r113 (by decide) e112 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e113 : F 59768604 = 6814027 := b113 (524286,6814027) (by decide)

def r114 : List (ℕ × ℕ) := [(524286,6870381)]
set_option maxRecDepth 250000 in
theorem b114 : Good 59768604 r114 := certifyBlock 59768604 524286 12288 6814027 r114 (by decide) e113 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e114 : F 60292890 = 6870381 := b114 (524286,6870381) (by decide)

def r115 : List (ℕ × ℕ) := [(524286,6926703)]
set_option maxRecDepth 250000 in
theorem b115 : Good 60292890 r115 := certifyBlock 60292890 524286 12288 6870381 r115 (by decide) e114 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e115 : F 60817176 = 6926703 := b115 (524286,6926703) (by decide)

def r116 : List (ℕ × ℕ) := [(187932,6946893),(524286,6982901)]
set_option maxRecDepth 250000 in
theorem b116 : Good 60817176 r116 := certifyBlock 60817176 524286 12288 6926703 r116 (by decide) e115 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e116 : F 61341462 = 6982901 := b116 (524286,6982901) (by decide)

def r117 : List (ℕ × ℕ) := [(524286,7039293)]
set_option maxRecDepth 250000 in
theorem b117 : Good 61341462 r117 := certifyBlock 61341462 524286 12288 6982901 r117 (by decide) e116 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e117 : F 61865748 = 7039293 := b117 (524286,7039293) (by decide)

def r118 : List (ℕ × ℕ) := [(524286,7095649)]
set_option maxRecDepth 250000 in
theorem b118 : Good 61865748 r118 := certifyBlock 61865748 524286 12288 7039293 r118 (by decide) e117 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e118 : F 62390034 = 7095649 := b118 (524286,7095649) (by decide)

def r119 : List (ℕ × ℕ) := [(524286,7151904)]
set_option maxRecDepth 250000 in
theorem b119 : Good 62390034 r119 := certifyBlock 62390034 524286 12288 7095649 r119 (by decide) e118 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e119 : F 62914320 = 7151904 := b119 (524286,7151904) (by decide)

def r120 : List (ℕ × ℕ) := [(524286,7208153)]
set_option maxRecDepth 250000 in
theorem b120 : Good 62914320 r120 := certifyBlock 62914320 524286 12288 7151904 r120 (by decide) e119 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e120 : F 63438606 = 7208153 := b120 (524286,7208153) (by decide)

def r121 : List (ℕ × ℕ) := [(524286,7264276)]
set_option maxRecDepth 250000 in
theorem b121 : Good 63438606 r121 := certifyBlock 63438606 524286 12288 7208153 r121 (by decide) e120 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e121 : F 63962892 = 7264276 := b121 (524286,7264276) (by decide)

def r122 : List (ℕ × ℕ) := [(48684,7269584),(524286,7320623)]
set_option maxRecDepth 250000 in
theorem b122 : Good 63962892 r122 := certifyBlock 63962892 524286 12288 7264276 r122 (by decide) e121 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e122 : F 64487178 = 7320623 := b122 (524286,7320623) (by decide)

def r123 : List (ℕ × ℕ) := [(524286,7376681)]
set_option maxRecDepth 250000 in
theorem b123 : Good 64487178 r123 := certifyBlock 64487178 524286 12288 7320623 r123 (by decide) e122 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e123 : F 65011464 = 7376681 := b123 (524286,7376681) (by decide)

def r124 : List (ℕ × ℕ) := [(524286,7432876)]
set_option maxRecDepth 250000 in
theorem b124 : Good 65011464 r124 := certifyBlock 65011464 524286 12288 7376681 r124 (by decide) e123 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e124 : F 65535750 = 7432876 := b124 (524286,7432876) (by decide)

def r125 : List (ℕ × ℕ) := [(524286,7488859)]
set_option maxRecDepth 250000 in
theorem b125 : Good 65535750 r125 := certifyBlock 65535750 524286 12288 7432876 r125 (by decide) e124 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e125 : F 66060036 = 7488859 := b125 (524286,7488859) (by decide)

def r126 : List (ℕ × ℕ) := [(316030,7522641),(524286,7544974)]
set_option maxRecDepth 250000 in
theorem b126 : Good 66060036 r126 := certifyBlock 66060036 524286 12288 7488859 r126 (by decide) e125 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e126 : F 66584322 = 7544974 := b126 (524286,7544974) (by decide)

def r127 : List (ℕ × ℕ) := [(331473,7580265),(524286,7600828)]
set_option maxRecDepth 250000 in
theorem b127 : Good 66584322 r127 := certifyBlock 66584322 524286 12288 7544974 r127 (by decide) e126 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e127 : F 67108608 = 7600828 := b127 (524286,7600828) (by decide)

def r128 : List (ℕ × ℕ) := [(524286,7656979)]
set_option maxRecDepth 250000 in
theorem b128 : Good 67108608 r128 := certifyBlock 67108608 524286 12288 7600828 r128 (by decide) e127 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e128 : F 67632894 = 7656979 := b128 (524286,7656979) (by decide)

def r129 : List (ℕ × ℕ) := [(524286,7712763)]
set_option maxRecDepth 250000 in
theorem b129 : Good 67632894 r129 := certifyBlock 67632894 524286 12288 7656979 r129 (by decide) e128 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e129 : F 68157180 = 7712763 := b129 (524286,7712763) (by decide)

def r130 : List (ℕ × ℕ) := [(524286,7768837)]
set_option maxRecDepth 250000 in
theorem b130 : Good 68157180 r130 := certifyBlock 68157180 524286 12288 7712763 r130 (by decide) e129 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e130 : F 68681466 = 7768837 := b130 (524286,7768837) (by decide)

def r131 : List (ℕ × ℕ) := [(524286,7824689)]
set_option maxRecDepth 250000 in
theorem b131 : Good 68681466 r131 := certifyBlock 68681466 524286 12288 7768837 r131 (by decide) e130 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e131 : F 69205752 = 7824689 := b131 (524286,7824689) (by decide)

def r132 : List (ℕ × ℕ) := [(506172,7878721),(524286,7880642)]
set_option maxRecDepth 250000 in
theorem b132 : Good 69205752 r132 := certifyBlock 69205752 524286 12288 7824689 r132 (by decide) e131 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e132 : F 69730038 = 7880642 := b132 (524286,7880642) (by decide)

def r133 : List (ℕ × ℕ) := [(524286,7936534)]
set_option maxRecDepth 250000 in
theorem b133 : Good 69730038 r133 := certifyBlock 69730038 524286 12288 7880642 r133 (by decide) e132 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e133 : F 70254324 = 7936534 := b133 (524286,7936534) (by decide)

def r134 : List (ℕ × ℕ) := [(524286,7992299)]
set_option maxRecDepth 250000 in
theorem b134 : Good 70254324 r134 := certifyBlock 70254324 524286 12288 7936534 r134 (by decide) e133 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e134 : F 70778610 = 7992299 := b134 (524286,7992299) (by decide)

def r135 : List (ℕ × ℕ) := [(524286,8048308)]
set_option maxRecDepth 250000 in
theorem b135 : Good 70778610 r135 := certifyBlock 70778610 524286 12288 7992299 r135 (by decide) e134 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e135 : F 71302896 = 8048308 := b135 (524286,8048308) (by decide)

def r136 : List (ℕ × ℕ) := [(524286,8104287)]
set_option maxRecDepth 250000 in
theorem b136 : Good 71302896 r136 := certifyBlock 71302896 524286 12288 8048308 r136 (by decide) e135 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e136 : F 71827182 = 8104287 := b136 (524286,8104287) (by decide)

def r137 : List (ℕ × ℕ) := [(524286,8160198)]
set_option maxRecDepth 250000 in
theorem b137 : Good 71827182 r137 := certifyBlock 71827182 524286 12288 8104287 r137 (by decide) e136 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e137 : F 72351468 = 8160198 := b137 (524286,8160198) (by decide)

def r138 : List (ℕ × ℕ) := [(46560,8165104),(524286,8215860)]
set_option maxRecDepth 250000 in
theorem b138 : Good 72351468 r138 := certifyBlock 72351468 524286 12288 8160198 r138 (by decide) e137 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e138 : F 72875754 = 8215860 := b138 (524286,8215860) (by decide)

def r139 : List (ℕ × ℕ) := [(524286,8271700)]
set_option maxRecDepth 250000 in
theorem b139 : Good 72875754 r139 := certifyBlock 72875754 524286 12288 8215860 r139 (by decide) e138 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e139 : F 73400040 = 8271700 := b139 (524286,8271700) (by decide)

def r140 : List (ℕ × ℕ) := [(217021,8294860),(524286,8327438)]
set_option maxRecDepth 250000 in
theorem b140 : Good 73400040 r140 := certifyBlock 73400040 524286 12288 8271700 r140 (by decide) e139 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e140 : F 73924326 = 8327438 := b140 (524286,8327438) (by decide)

def r141 : List (ℕ × ℕ) := [(524286,8383211)]
set_option maxRecDepth 250000 in
theorem b141 : Good 73924326 r141 := certifyBlock 73924326 524286 12288 8327438 r141 (by decide) e140 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e141 : F 74448612 = 8383211 := b141 (524286,8383211) (by decide)

def r142 : List (ℕ × ℕ) := [(524286,8438857)]
set_option maxRecDepth 250000 in
theorem b142 : Good 74448612 r142 := certifyBlock 74448612 524286 12288 8383211 r142 (by decide) e141 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e142 : F 74972898 = 8438857 := b142 (524286,8438857) (by decide)

def r143 : List (ℕ × ℕ) := [(2577,8439145),(524286,8494397)]
set_option maxRecDepth 250000 in
theorem b143 : Good 74972898 r143 := certifyBlock 74972898 524286 12288 8438857 r143 (by decide) e142 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e143 : F 75497184 = 8494397 := b143 (524286,8494397) (by decide)

def r144 : List (ℕ × ℕ) := [(524286,8550012)]
set_option maxRecDepth 250000 in
theorem b144 : Good 75497184 r144 := certifyBlock 75497184 524286 16384 8494397 r144 (by decide) e143 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e144 : F 76021470 = 8550012 := b144 (524286,8550012) (by decide)

def r145 : List (ℕ × ℕ) := [(524286,8605646)]
set_option maxRecDepth 250000 in
theorem b145 : Good 76021470 r145 := certifyBlock 76021470 524286 16384 8550012 r145 (by decide) e144 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e145 : F 76545756 = 8605646 := b145 (524286,8605646) (by decide)

def r146 : List (ℕ × ℕ) := [(524286,8661253)]
set_option maxRecDepth 250000 in
theorem b146 : Good 76545756 r146 := certifyBlock 76545756 524286 16384 8605646 r146 (by decide) e145 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e146 : F 77070042 = 8661253 := b146 (524286,8661253) (by decide)

def r147 : List (ℕ × ℕ) := [(371802,8700695),(524286,8716891)]
set_option maxRecDepth 250000 in
theorem b147 : Good 77070042 r147 := certifyBlock 77070042 524286 16384 8661253 r147 (by decide) e146 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e147 : F 77594328 = 8716891 := b147 (524286,8716891) (by decide)

def r148 : List (ℕ × ℕ) := [(524286,8772516)]
set_option maxRecDepth 250000 in
theorem b148 : Good 77594328 r148 := certifyBlock 77594328 524286 16384 8716891 r148 (by decide) e147 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e148 : F 78118614 = 8772516 := b148 (524286,8772516) (by decide)

def r149 : List (ℕ × ℕ) := [(524286,8828116)]
set_option maxRecDepth 250000 in
theorem b149 : Good 78118614 r149 := certifyBlock 78118614 524286 16384 8772516 r149 (by decide) e148 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e149 : F 78642900 = 8828116 := b149 (524286,8828116) (by decide)

def r150 : List (ℕ × ℕ) := [(524286,8883626)]
set_option maxRecDepth 250000 in
theorem b150 : Good 78642900 r150 := certifyBlock 78642900 524286 16384 8828116 r150 (by decide) e149 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e150 : F 79167186 = 8883626 := b150 (524286,8883626) (by decide)

def r151 : List (ℕ × ℕ) := [(524286,8939071)]
set_option maxRecDepth 250000 in
theorem b151 : Good 79167186 r151 := certifyBlock 79167186 524286 16384 8883626 r151 (by decide) e150 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e151 : F 79691472 = 8939071 := b151 (524286,8939071) (by decide)

def r152 : List (ℕ × ℕ) := [(104322,8950090),(524286,8994588)]
set_option maxRecDepth 250000 in
theorem b152 : Good 79691472 r152 := certifyBlock 79691472 524286 16384 8939071 r152 (by decide) e151 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e152 : F 80215758 = 8994588 := b152 (524286,8994588) (by decide)

def r153 : List (ℕ × ℕ) := [(524286,9050065)]
set_option maxRecDepth 250000 in
theorem b153 : Good 80215758 r153 := certifyBlock 80215758 524286 16384 8994588 r153 (by decide) e152 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e153 : F 80740044 = 9050065 := b153 (524286,9050065) (by decide)

def r154 : List (ℕ × ℕ) := [(213097,9072581),(524286,9105494)]
set_option maxRecDepth 250000 in
theorem b154 : Good 80740044 r154 := certifyBlock 80740044 524286 16384 9050065 r154 (by decide) e153 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e154 : F 81264330 = 9105494 := b154 (524286,9105494) (by decide)

def r155 : List (ℕ × ℕ) := [(524286,9161089)]
set_option maxRecDepth 250000 in
theorem b155 : Good 81264330 r155 := certifyBlock 81264330 524286 16384 9105494 r155 (by decide) e154 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e155 : F 81788616 = 9161089 := b155 (524286,9161089) (by decide)

def r156 : List (ℕ × ℕ) := [(251733,9187710),(524286,9216537)]
set_option maxRecDepth 250000 in
theorem b156 : Good 81788616 r156 := certifyBlock 81788616 524286 16384 9161089 r156 (by decide) e155 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e156 : F 82312902 = 9216537 := b156 (524286,9216537) (by decide)

def r157 : List (ℕ × ℕ) := [(524286,9271724)]
set_option maxRecDepth 250000 in
theorem b157 : Good 82312902 r157 := certifyBlock 82312902 524286 16384 9216537 r157 (by decide) e156 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e157 : F 82837188 = 9271724 := b157 (524286,9271724) (by decide)

def r158 : List (ℕ × ℕ) := [(524286,9327234)]
set_option maxRecDepth 250000 in
theorem b158 : Good 82837188 r158 := certifyBlock 82837188 524286 16384 9271724 r158 (by decide) e157 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e158 : F 83361474 = 9327234 := b158 (524286,9327234) (by decide)

def r159 : List (ℕ × ℕ) := [(524286,9382664)]
set_option maxRecDepth 250000 in
theorem b159 : Good 83361474 r159 := certifyBlock 83361474 524286 16384 9327234 r159 (by decide) e158 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e159 : F 83885760 = 9382664 := b159 (524286,9382664) (by decide)

def r160 : List (ℕ × ℕ) := [(293169,9413625),(524286,9438001)]
set_option maxRecDepth 250000 in
theorem b160 : Good 83885760 r160 := certifyBlock 83885760 524286 16384 9382664 r160 (by decide) e159 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e160 : F 84410046 = 9438001 := b160 (524286,9438001) (by decide)

def r161 : List (ℕ × ℕ) := [(524286,9493486)]
set_option maxRecDepth 250000 in
theorem b161 : Good 84410046 r161 := certifyBlock 84410046 524286 16384 9438001 r161 (by decide) e160 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e161 : F 84934332 = 9493486 := b161 (524286,9493486) (by decide)

def r162 : List (ℕ × ℕ) := [(524286,9548763)]
set_option maxRecDepth 250000 in
theorem b162 : Good 84934332 r162 := certifyBlock 84934332 524286 16384 9493486 r162 (by decide) e161 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e162 : F 85458618 = 9548763 := b162 (524286,9548763) (by decide)

def r163 : List (ℕ × ℕ) := [(524286,9604212)]
set_option maxRecDepth 250000 in
theorem b163 : Good 85458618 r163 := certifyBlock 85458618 524286 16384 9548763 r163 (by decide) e162 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e163 : F 85982904 = 9604212 := b163 (524286,9604212) (by decide)

def r164 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461)]
set_option maxRecDepth 250000 in
theorem b164 : Good 85982904 r164 := certifyBlock 85982904 524286 16384 9604212 r164 (by decide) e163 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e164 : F 86507190 = 9659461 := b164 (524286,9659461) (by decide)

def r165 : List (ℕ × ℕ) := [(524286,9714833)]
set_option maxRecDepth 250000 in
theorem b165 : Good 86507190 r165 := certifyBlock 86507190 524286 16384 9659461 r165 (by decide) e164 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e165 : F 87031476 = 9714833 := b165 (524286,9714833) (by decide)

def r166 : List (ℕ × ℕ) := [(524286,9769949)]
set_option maxRecDepth 250000 in
theorem b166 : Good 87031476 r166 := certifyBlock 87031476 524286 16384 9714833 r166 (by decide) e165 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e166 : F 87555762 = 9769949 := b166 (524286,9769949) (by decide)

def r167 : List (ℕ × ℕ) := [(524286,9825296)]
set_option maxRecDepth 250000 in
theorem b167 : Good 87555762 r167 := certifyBlock 87555762 524286 16384 9769949 r167 (by decide) e166 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e167 : F 88080048 = 9825296 := b167 (524286,9825296) (by decide)

def r168 : List (ℕ × ℕ) := [(64902,9832119),(261443,9852785),(524286,9880625)]
set_option maxRecDepth 250000 in
theorem b168 : Good 88080048 r168 := certifyBlock 88080048 524286 16384 9825296 r168 (by decide) e167 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e168 : F 88604334 = 9880625 := b168 (524286,9880625) (by decide)

def r169 : List (ℕ × ℕ) := [(524286,9935956)]
set_option maxRecDepth 250000 in
theorem b169 : Good 88604334 r169 := certifyBlock 88604334 524286 16384 9880625 r169 (by decide) e168 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e169 : F 89128620 = 9935956 := b169 (524286,9935956) (by decide)

def r170 : List (ℕ × ℕ) := [(524286,9991005)]
set_option maxRecDepth 250000 in
theorem b170 : Good 89128620 r170 := certifyBlock 89128620 524286 16384 9935956 r170 (by decide) e169 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e170 : F 89652906 = 9991005 := b170 (524286,9991005) (by decide)

def r171 : List (ℕ × ℕ) := [(325704,10025401),(524286,10046297)]
set_option maxRecDepth 250000 in
theorem b171 : Good 89652906 r171 := certifyBlock 89652906 524286 16384 9991005 r171 (by decide) e170 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e171 : F 90177192 = 10046297 := b171 (524286,10046297) (by decide)

def r172 : List (ℕ × ℕ) := [(524286,10101240)]
set_option maxRecDepth 250000 in
theorem b172 : Good 90177192 r172 := certifyBlock 90177192 524286 16384 10046297 r172 (by decide) e171 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e172 : F 90701478 = 10101240 := b172 (524286,10101240) (by decide)

def r173 : List (ℕ × ℕ) := [(524286,10156206)]
set_option maxRecDepth 250000 in
theorem b173 : Good 90701478 r173 := certifyBlock 90701478 524286 16384 10101240 r173 (by decide) e172 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e173 : F 91225764 = 10156206 := b173 (524286,10156206) (by decide)

def r174 : List (ℕ × ℕ) := [(492384,10207845),(524286,10211199)]
set_option maxRecDepth 250000 in
theorem b174 : Good 91225764 r174 := certifyBlock 91225764 524286 16384 10156206 r174 (by decide) e173 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e174 : F 91750050 = 10211199 := b174 (524286,10211199) (by decide)

def r175 : List (ℕ × ℕ) := [(524286,10266474)]
set_option maxRecDepth 250000 in
theorem b175 : Good 91750050 r175 := certifyBlock 91750050 524286 16384 10211199 r175 (by decide) e174 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e175 : F 92274336 = 10266474 := b175 (524286,10266474) (by decide)

def r176 : List (ℕ × ℕ) := [(524286,10321691)]
set_option maxRecDepth 250000 in
theorem b176 : Good 92274336 r176 := certifyBlock 92274336 524286 16384 10266474 r176 (by decide) e175 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e176 : F 92798622 = 10321691 := b176 (524286,10321691) (by decide)

def r177 : List (ℕ × ℕ) := [(524286,10376752)]
set_option maxRecDepth 250000 in
theorem b177 : Good 92798622 r177 := certifyBlock 92798622 524286 16384 10321691 r177 (by decide) e176 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e177 : F 93322908 = 10376752 := b177 (524286,10376752) (by decide)

def r178 : List (ℕ × ℕ) := [(37236,10380687),(524286,10431776)]
set_option maxRecDepth 250000 in
theorem b178 : Good 93322908 r178 := certifyBlock 93322908 524286 16384 10376752 r178 (by decide) e177 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e178 : F 93847194 = 10431776 := b178 (524286,10431776) (by decide)

def r179 : List (ℕ × ℕ) := [(524286,10486745)]
set_option maxRecDepth 250000 in
theorem b179 : Good 93847194 r179 := certifyBlock 93847194 524286 16384 10431776 r179 (by decide) e178 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e179 : F 94371480 = 10486745 := b179 (524286,10486745) (by decide)

def r180 : List (ℕ × ℕ) := [(524286,10541774)]
set_option maxRecDepth 250000 in
theorem b180 : Good 94371480 r180 := certifyBlock 94371480 524286 16384 10486745 r180 (by decide) e179 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e180 : F 94895766 = 10541774 := b180 (524286,10541774) (by decide)

def r181 : List (ℕ × ℕ) := [(19956,10543867),(524286,10596785)]
set_option maxRecDepth 250000 in
theorem b181 : Good 94895766 r181 := certifyBlock 94895766 524286 16384 10541774 r181 (by decide) e180 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e181 : F 95420052 = 10596785 := b181 (524286,10596785) (by decide)

def r182 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494)]
set_option maxRecDepth 250000 in
theorem b182 : Good 95420052 r182 := certifyBlock 95420052 524286 16384 10596785 r182 (by decide) e181 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e182 : F 95944338 = 10651494 := b182 (524286,10651494) (by decide)

def r183 : List (ℕ × ℕ) := [(440004,10697708),(524286,10706542)]
set_option maxRecDepth 250000 in
theorem b183 : Good 95944338 r183 := certifyBlock 95944338 524286 16384 10651494 r183 (by decide) e182 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e183 : F 96468624 = 10706542 := b183 (524286,10706542) (by decide)

def r184 : List (ℕ × ℕ) := [(524286,10761605)]
set_option maxRecDepth 250000 in
theorem b184 : Good 96468624 r184 := certifyBlock 96468624 524286 16384 10706542 r184 (by decide) e183 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e184 : F 96992910 = 10761605 := b184 (524286,10761605) (by decide)

def r185 : List (ℕ × ℕ) := [(524286,10816683)]
set_option maxRecDepth 250000 in
theorem b185 : Good 96992910 r185 := certifyBlock 96992910 524286 16384 10761605 r185 (by decide) e184 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e185 : F 97517196 = 10816683 := b185 (524286,10816683) (by decide)

def r186 : List (ℕ × ℕ) := [(251715,10842942),(524286,10871545)]
set_option maxRecDepth 250000 in
theorem b186 : Good 97517196 r186 := certifyBlock 97517196 524286 16384 10816683 r186 (by decide) e185 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e186 : F 98041482 = 10871545 := b186 (524286,10871545) (by decide)

def r187 : List (ℕ × ℕ) := [(524286,10926258)]
set_option maxRecDepth 250000 in
theorem b187 : Good 98041482 r187 := certifyBlock 98041482 524286 16384 10871545 r187 (by decide) e186 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e187 : F 98565768 = 10926258 := b187 (524286,10926258) (by decide)

def r188 : List (ℕ × ℕ) := [(510249,10979465),(524286,10980895)]
set_option maxRecDepth 250000 in
theorem b188 : Good 98565768 r188 := certifyBlock 98565768 524286 16384 10926258 r188 (by decide) e187 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e188 : F 99090054 = 10980895 := b188 (524286,10980895) (by decide)

def r189 : List (ℕ × ℕ) := [(524286,11035806)]
set_option maxRecDepth 250000 in
theorem b189 : Good 99090054 r189 := certifyBlock 99090054 524286 16384 10980895 r189 (by decide) e188 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e189 : F 99614340 = 11035806 := b189 (524286,11035806) (by decide)

def r190 : List (ℕ × ℕ) := [(524286,11090891)]
set_option maxRecDepth 250000 in
theorem b190 : Good 99614340 r190 := certifyBlock 99614340 524286 16384 11035806 r190 (by decide) e189 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e190 : F 100138626 = 11090891 := b190 (524286,11090891) (by decide)

def r191 : List (ℕ × ℕ) := [(166098,11108192),(524286,11145640)]
set_option maxRecDepth 250000 in
theorem b191 : Good 100138626 r191 := certifyBlock 100138626 524286 16384 11090891 r191 (by decide) e190 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e191 : F 100662912 = 11145640 := b191 (524286,11145640) (by decide)

def r192 : List (ℕ × ℕ) := [(524286,11200488)]
set_option maxRecDepth 250000 in
theorem b192 : Good 100662912 r192 := certifyBlock 100662912 524286 16384 11145640 r192 (by decide) e191 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e192 : F 101187198 = 11200488 := b192 (524286,11200488) (by decide)

def r193 : List (ℕ × ℕ) := [(276069,11229265),(524286,11255319)]
set_option maxRecDepth 250000 in
theorem b193 : Good 101187198 r193 := certifyBlock 101187198 524286 16384 11200488 r193 (by decide) e192 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e193 : F 101711484 = 11255319 := b193 (524286,11255319) (by decide)

def r194 : List (ℕ × ℕ) := [(524286,11310080)]
set_option maxRecDepth 250000 in
theorem b194 : Good 101711484 r194 := certifyBlock 101711484 524286 16384 11255319 r194 (by decide) e193 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e194 : F 102235770 = 11310080 := b194 (524286,11310080) (by decide)

def r195 : List (ℕ × ℕ) := [(317154,11343268),(524286,11364911)]
set_option maxRecDepth 250000 in
theorem b195 : Good 102235770 r195 := certifyBlock 102235770 524286 16384 11310080 r195 (by decide) e194 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e195 : F 102760056 = 11364911 := b195 (524286,11364911) (by decide)

def r196 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643)]
set_option maxRecDepth 250000 in
theorem b196 : Good 102760056 r196 := certifyBlock 102760056 524286 16384 11364911 r196 (by decide) e195 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e196 : F 103284342 = 11419643 := b196 (524286,11419643) (by decide)

def r197 : List (ℕ × ℕ) := [(294609,11450429),(524286,11474493)]
set_option maxRecDepth 250000 in
theorem b197 : Good 103284342 r197 := certifyBlock 103284342 524286 16384 11419643 r197 (by decide) e196 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e197 : F 103808628 = 11474493 := b197 (524286,11474493) (by decide)

def r198 : List (ℕ × ℕ) := [(524286,11529141)]
set_option maxRecDepth 250000 in
theorem b198 : Good 103808628 r198 := certifyBlock 103808628 524286 16384 11474493 r198 (by decide) e197 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e198 : F 104332914 = 11529141 := b198 (524286,11529141) (by decide)

def r199 : List (ℕ × ℕ) := [(210486,11551059),(524286,11584003)]
set_option maxRecDepth 250000 in
theorem b199 : Good 104332914 r199 := certifyBlock 104332914 524286 16384 11529141 r199 (by decide) e198 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e199 : F 104857200 = 11584003 := b199 (524286,11584003) (by decide)

def r200 : List (ℕ × ℕ) := [(524286,11638597)]
set_option maxRecDepth 250000 in
theorem b200 : Good 104857200 r200 := certifyBlock 104857200 524286 16384 11584003 r200 (by decide) e199 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e200 : F 105381486 = 11638597 := b200 (524286,11638597) (by decide)

def r201 : List (ℕ × ℕ) := [(67584,11645656),(524286,11693363)]
set_option maxRecDepth 250000 in
theorem b201 : Good 105381486 r201 := certifyBlock 105381486 524286 16384 11638597 r201 (by decide) e200 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e201 : F 105905772 = 11693363 := b201 (524286,11693363) (by decide)

def r202 : List (ℕ × ℕ) := [(394671,11734473),(524286,11747921)]
set_option maxRecDepth 250000 in
theorem b202 : Good 105905772 r202 := certifyBlock 105905772 524286 16384 11693363 r202 (by decide) e201 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e202 : F 106430058 = 11747921 := b202 (524286,11747921) (by decide)

def r203 : List (ℕ × ℕ) := [(524286,11802524)]
set_option maxRecDepth 250000 in
theorem b203 : Good 106430058 r203 := certifyBlock 106430058 524286 16384 11747921 r203 (by decide) e202 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e203 : F 106954344 = 11802524 := b203 (524286,11802524) (by decide)

def r204 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351)]
set_option maxRecDepth 250000 in
theorem b204 : Good 106954344 r204 := certifyBlock 106954344 524286 16384 11802524 r204 (by decide) e203 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e204 : F 107478630 = 11857351 := b204 (524286,11857351) (by decide)

def r205 : List (ℕ × ℕ) := [(370389,11895976),(524286,11912001)]
set_option maxRecDepth 250000 in
theorem b205 : Good 107478630 r205 := certifyBlock 107478630 524286 16384 11857351 r205 (by decide) e204 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e205 : F 108002916 = 11912001 := b205 (524286,11912001) (by decide)

def r206 : List (ℕ × ℕ) := [(524286,11966522)]
set_option maxRecDepth 250000 in
theorem b206 : Good 108002916 r206 := certifyBlock 108002916 524286 16384 11912001 r206 (by decide) e205 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e206 : F 108527202 = 11966522 := b206 (524286,11966522) (by decide)

def r207 : List (ℕ × ℕ) := [(26121,11969229),(524286,12021153)]
set_option maxRecDepth 250000 in
theorem b207 : Good 108527202 r207 := certifyBlock 108527202 524286 16384 11966522 r207 (by decide) e206 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e207 : F 109051488 = 12021153 := b207 (524286,12021153) (by decide)

def r208 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739)]
set_option maxRecDepth 250000 in
theorem b208 : Good 109051488 r208 := certifyBlock 109051488 524286 16384 12021153 r208 (by decide) e207 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e208 : F 109575774 = 12075739 := b208 (524286,12075739) (by decide)

def r209 : List (ℕ × ℕ) := [(254973,12102240),(524286,12130252)]
set_option maxRecDepth 250000 in
theorem b209 : Good 109575774 r209 := certifyBlock 109575774 524286 16384 12075739 r209 (by decide) e208 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e209 : F 110100060 = 12130252 := b209 (524286,12130252) (by decide)

def r210 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778)]
set_option maxRecDepth 250000 in
theorem b210 : Good 110100060 r210 := certifyBlock 110100060 524286 16384 12130252 r210 (by decide) e209 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e210 : F 110624346 = 12184778 := b210 (524286,12184778) (by decide)

def r211 : List (ℕ × ℕ) := [(326262,12218713),(524286,12239455)]
set_option maxRecDepth 250000 in
theorem b211 : Good 110624346 r211 := certifyBlock 110624346 524286 16384 12184778 r211 (by decide) e210 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e211 : F 111148632 = 12239455 := b211 (524286,12239455) (by decide)

def r212 : List (ℕ × ℕ) := [(309324,12271577),(524286,12294098)]
set_option maxRecDepth 250000 in
theorem b212 : Good 111148632 r212 := certifyBlock 111148632 524286 16384 12239455 r212 (by decide) e211 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e212 : F 111672918 = 12294098 := b212 (524286,12294098) (by decide)

def r213 : List (ℕ × ℕ) := [(260814,12321251),(524286,12348746)]
set_option maxRecDepth 250000 in
theorem b213 : Good 111672918 r213 := certifyBlock 111672918 524286 16384 12294098 r213 (by decide) e212 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e213 : F 112197204 = 12348746 := b213 (524286,12348746) (by decide)

def r214 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090)]
set_option maxRecDepth 250000 in
theorem b214 : Good 112197204 r214 := certifyBlock 112197204 524286 16384 12348746 r214 (by decide) e213 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e214 : F 112721490 = 12403090 := b214 (524286,12403090) (by decide)

def r215 : List (ℕ × ℕ) := [(77826,12411160),(468489,12451815),(524286,12457634)]
set_option maxRecDepth 250000 in
theorem b215 : Good 112721490 r215 := certifyBlock 112721490 524286 16384 12403090 r215 (by decide) e214 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e215 : F 113245776 = 12457634 := b215 (524286,12457634) (by decide)

def r216 : List (ℕ × ℕ) := [(310098,12489902),(524286,12512144)]
set_option maxRecDepth 250000 in
theorem b216 : Good 113245776 r216 := certifyBlock 113245776 524286 16384 12457634 r216 (by decide) e215 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e216 : F 113770062 = 12512144 := b216 (524286,12512144) (by decide)

def r217 : List (ℕ × ℕ) := [(128595,12525394),(448023,12558576),(524286,12566488)]
set_option maxRecDepth 250000 in
theorem b217 : Good 113770062 r217 := certifyBlock 113770062 524286 16384 12512144 r217 (by decide) e216 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e217 : F 114294348 = 12566488 := b217 (524286,12566488) (by decide)

def r218 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901)]
set_option maxRecDepth 250000 in
theorem b218 : Good 114294348 r218 := certifyBlock 114294348 524286 16384 12566488 r218 (by decide) e217 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e218 : F 114818634 = 12620901 := b218 (524286,12620901) (by decide)

def r219 : List (ℕ × ℕ) := [(239268,12645916),(484149,12671346),(524286,12675567)]
set_option maxRecDepth 250000 in
theorem b219 : Good 114818634 r219 := certifyBlock 114818634 524286 16384 12620901 r219 (by decide) e218 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e219 : F 115342920 = 12675567 := b219 (524286,12675567) (by decide)

def r220 : List (ℕ × ℕ) := [(188733,12695173),(403176,12717528),(524286,12730070)]
set_option maxRecDepth 250000 in
theorem b220 : Good 115342920 r220 := certifyBlock 115342920 524286 16384 12675567 r220 (by decide) e219 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e220 : F 115867206 = 12730070 := b220 (524286,12730070) (by decide)

def r221 : List (ℕ × ℕ) := [(80085,12738372),(267681,12757818),(442695,12775908),(524286,12784420)]
set_option maxRecDepth 250000 in
theorem b221 : Good 115867206 r221 := certifyBlock 115867206 524286 16384 12730070 r221 (by decide) e220 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e221 : F 116391492 = 12784420 := b221 (524286,12784420) (by decide)

def r222 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636)]
set_option maxRecDepth 250000 in
theorem b222 : Good 116391492 r222 := certifyBlock 116391492 524286 16384 12784420 r222 (by decide) e221 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e222 : F 116915778 = 12838636 := b222 (524286,12838636) (by decide)

def r223 : List (ℕ × ℕ) := [(106311,12849594),(220107,12861441),(326730,12872459),(425892,12882748),(518493,12892531),(524286,12893111)]
set_option maxRecDepth 250000 in
theorem b223 : Good 116915778 r223 := certifyBlock 116915778 524286 16384 12838636 r223 (by decide) e222 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e223 : F 117440064 = 12893111 := b223 (524286,12893111) (by decide)

def r224 : List (ℕ × ℕ) := [(82254,12901647),(164298,12910144),(240771,12918171),(313014,12925629),(351873,12929712),(380136,12932640),(443235,12939105),(501420,12945127),(524286,12947500)]
set_option maxRecDepth 250000 in
theorem b224 : Good 117440064 r224 := certifyBlock 117440064 524286 16384 12893111 r224 (by decide) e223 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e224 : F 117964350 = 12947500 := b224 (524286,12947500) (by decide)

def r225 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029)]
set_option maxRecDepth 250000 in
theorem b225 : Good 117964350 r225 := certifyBlock 117964350 524286 16384 12947500 r225 (by decide) e224 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e225 : F 118488636 = 13002029 := b225 (524286,13002029) (by decide)

def r226 : List (ℕ × ℕ) := [(1929,13002228),(20955,13004187),(38586,13006038),(55245,13007743),(70590,13009324),(84819,13010826),(98337,13012229),(110964,13013550),(122853,13014794),(134049,13015973),(144660,13017052),(154371,13018055),(163398,13018986),(171777,13019852),(179571,13020660),(186843,13021426),(193737,13022157),(200316,13022798),(206085,13023405),(211548,13023981),(216732,13024540),(221763,13025054),(226389,13025530),(230673,13025983),(234750,13026387),(238386,13026755),(241698,13027102),(244821,13027418),(247665,13027717),(250356,13027996),(252867,13028239),(255054,13028475),(257178,13028711),(259302,13028928),(261255,13029120),(262983,13029301),(264612,13029470),(266133,13029635),(267618,13029785),(268968,13029936),(270327,13030083),(271650,13030227),(272946,13030361),(274152,13030480),(275223,13030590),(276213,13030694),(277149,13030799),(278094,13030897),(278976,13030995),(279858,13031086),(280677,13031172),(281451,13031263),(282270,13031351),(283062,13031437),(283836,13031518),(284565,13031585),(285168,13031655),(285798,13031721),(286392,13031783),(286950,13031844),(287499,13031900),(288003,13031958),(288525,13032012),(289011,13032058),(289425,13032100),(289803,13032127),(290046,13032152),(290271,13032182),(290541,13032204),(290739,13032220),(290883,13032234),(291009,13032248),(291135,13032260),(291243,13032270),(291333,13032276),(291387,13032280),(291423,13032283),(291450,13032288),(291495,13032291),(291522,13032294),(291549,13032298),(291585,13032301),(291612,13032303),(291630,13032305),(291648,13032307),(291666,13032310),(291693,13032314),(291729,13032316),(291747,13032318),(291765,13032321),(291792,13032324),(291819,13032330),(291873,13032333),(291900,13032337),(291936,13032342),(291981,13032351),(292062,13032361),(292152,13032372),(292251,13032383),(292350,13032390),(292413,13032397),(292476,13032405),(292548,13032415),(292638,13032426),(292737,13032439),(292854,13032453),(292980,13032464),(293079,13032482),(293241,13032504),(293439,13032521),(293592,13032536),(293727,13032554),(293889,13032572),(294051,13032588),(294195,13032609),(294384,13032633),(294600,13032664),(294879,13032690),(295113,13032714),(295329,13032731),(295482,13032746),(295617,13032758),(295725,13032774),(295869,13032784),(295959,13032799),(296094,13032818),(296265,13032833),(296400,13032847),(296526,13032867),(296706,13032884),(296859,13032897),(296976,13032908),(297075,13032915),(297138,13032917),(524286,13056574)]
set_option maxRecDepth 250000 in
theorem b226 : Good 118488636 r226 := certifyBlock 118488636 524286 16384 13002029 r226 (by decide) e225 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e226 : F 119012922 = 13056574 := b226 (524286,13056574) (by decide)

def r227 : List (ℕ × ℕ) := [(524286,13110911)]
set_option maxRecDepth 250000 in
theorem b227 : Good 119012922 r227 := certifyBlock 119012922 524286 16384 13056574 r227 (by decide) e226 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e227 : F 119537208 = 13110911 := b227 (524286,13110911) (by decide)

def r228 : List (ℕ × ℕ) := [(524286,13165268)]
set_option maxRecDepth 250000 in
theorem b228 : Good 119537208 r228 := certifyBlock 119537208 524286 16384 13110911 r228 (by decide) e227 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e228 : F 120061494 = 13165268 := b228 (524286,13165268) (by decide)

def r229 : List (ℕ × ℕ) := [(524286,13219757)]
set_option maxRecDepth 250000 in
theorem b229 : Good 120061494 r229 := certifyBlock 120061494 524286 16384 13165268 r229 (by decide) e228 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e229 : F 120585780 = 13219757 := b229 (524286,13219757) (by decide)

def r230 : List (ℕ × ℕ) := [(524286,13273977)]
set_option maxRecDepth 250000 in
theorem b230 : Good 120585780 r230 := certifyBlock 120585780 524286 16384 13219757 r230 (by decide) e229 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e230 : F 121110066 = 13273977 := b230 (524286,13273977) (by decide)

def r231 : List (ℕ × ℕ) := [(524286,13328169)]
set_option maxRecDepth 250000 in
theorem b231 : Good 121110066 r231 := certifyBlock 121110066 524286 16384 13273977 r231 (by decide) e230 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e231 : F 121634352 = 13328169 := b231 (524286,13328169) (by decide)

def r232 : List (ℕ × ℕ) := [(524286,13382332)]
set_option maxRecDepth 250000 in
theorem b232 : Good 121634352 r232 := certifyBlock 121634352 524286 16384 13328169 r232 (by decide) e231 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e232 : F 122158638 = 13382332 := b232 (524286,13382332) (by decide)

def r233 : List (ℕ × ℕ) := [(524286,13436926)]
set_option maxRecDepth 250000 in
theorem b233 : Good 122158638 r233 := certifyBlock 122158638 524286 16384 13382332 r233 (by decide) e232 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e233 : F 122682924 = 13436926 := b233 (524286,13436926) (by decide)

def r234 : List (ℕ × ℕ) := [(524286,13491041)]
set_option maxRecDepth 250000 in
theorem b234 : Good 122682924 r234 := certifyBlock 122682924 524286 16384 13436926 r234 (by decide) e233 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e234 : F 123207210 = 13491041 := b234 (524286,13491041) (by decide)

def r235 : List (ℕ × ℕ) := [(524286,13545325)]
set_option maxRecDepth 250000 in
theorem b235 : Good 123207210 r235 := certifyBlock 123207210 524286 16384 13491041 r235 (by decide) e234 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e235 : F 123731496 = 13545325 := b235 (524286,13545325) (by decide)

def r236 : List (ℕ × ℕ) := [(524286,13599610)]
set_option maxRecDepth 250000 in
theorem b236 : Good 123731496 r236 := certifyBlock 123731496 524286 16384 13545325 r236 (by decide) e235 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e236 : F 124255782 = 13599610 := b236 (524286,13599610) (by decide)

def r237 : List (ℕ × ℕ) := [(524286,13653892)]
set_option maxRecDepth 250000 in
theorem b237 : Good 124255782 r237 := certifyBlock 124255782 524286 16384 13599610 r237 (by decide) e236 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e237 : F 124780068 = 13653892 := b237 (524286,13653892) (by decide)

def r238 : List (ℕ × ℕ) := [(204167,13675015),(524286,13708107)]
set_option maxRecDepth 250000 in
theorem b238 : Good 124780068 r238 := certifyBlock 124780068 524286 16384 13653892 r238 (by decide) e237 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e238 : F 125304354 = 13708107 := b238 (524286,13708107) (by decide)

def r239 : List (ℕ × ℕ) := [(524286,13762424)]
set_option maxRecDepth 250000 in
theorem b239 : Good 125304354 r239 := certifyBlock 125304354 524286 16384 13708107 r239 (by decide) e238 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e239 : F 125828640 = 13762424 := b239 (524286,13762424) (by decide)

def r240 : List (ℕ × ℕ) := [(524286,13816474)]
set_option maxRecDepth 250000 in
theorem b240 : Good 125828640 r240 := certifyBlock 125828640 524286 16384 13762424 r240 (by decide) e239 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e240 : F 126352926 = 13816474 := b240 (524286,13816474) (by decide)

def r241 : List (ℕ × ℕ) := [(524286,13870616)]
set_option maxRecDepth 250000 in
theorem b241 : Good 126352926 r241 := certifyBlock 126352926 524286 16384 13816474 r241 (by decide) e240 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e241 : F 126877212 = 13870616 := b241 (524286,13870616) (by decide)

def r242 : List (ℕ × ℕ) := [(524286,13924905)]
set_option maxRecDepth 250000 in
theorem b242 : Good 126877212 r242 := certifyBlock 126877212 524286 16384 13870616 r242 (by decide) e241 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e242 : F 127401498 = 13924905 := b242 (524286,13924905) (by decide)

def r243 : List (ℕ × ℕ) := [(524286,13979156)]
set_option maxRecDepth 250000 in
theorem b243 : Good 127401498 r243 := certifyBlock 127401498 524286 16384 13924905 r243 (by decide) e242 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e243 : F 127925784 = 13979156 := b243 (524286,13979156) (by decide)

def r244 : List (ℕ × ℕ) := [(524286,14033070)]
set_option maxRecDepth 250000 in
theorem b244 : Good 127925784 r244 := certifyBlock 127925784 524286 16384 13979156 r244 (by decide) e243 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e244 : F 128450070 = 14033070 := b244 (524286,14033070) (by decide)

def r245 : List (ℕ × ℕ) := [(524286,14087354)]
set_option maxRecDepth 250000 in
theorem b245 : Good 128450070 r245 := certifyBlock 128450070 524286 16384 14033070 r245 (by decide) e244 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e245 : F 128974356 = 14087354 := b245 (524286,14087354) (by decide)

def r246 : List (ℕ × ℕ) := [(524286,14141461)]
set_option maxRecDepth 250000 in
theorem b246 : Good 128974356 r246 := certifyBlock 128974356 524286 16384 14087354 r246 (by decide) e245 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e246 : F 129498642 = 14141461 := b246 (524286,14141461) (by decide)

def r247 : List (ℕ × ℕ) := [(524286,14195567)]
set_option maxRecDepth 250000 in
theorem b247 : Good 129498642 r247 := certifyBlock 129498642 524286 16384 14141461 r247 (by decide) e246 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e247 : F 130022928 = 14195567 := b247 (524286,14195567) (by decide)

def r248 : List (ℕ × ℕ) := [(524286,14249684)]
set_option maxRecDepth 250000 in
theorem b248 : Good 130022928 r248 := certifyBlock 130022928 524286 16384 14195567 r248 (by decide) e247 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e248 : F 130547214 = 14249684 := b248 (524286,14249684) (by decide)

def r249 : List (ℕ × ℕ) := [(524286,14303925)]
set_option maxRecDepth 250000 in
theorem b249 : Good 130547214 r249 := certifyBlock 130547214 524286 16384 14249684 r249 (by decide) e248 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e249 : F 131071500 = 14303925 := b249 (524286,14303925) (by decide)

def r250 : List (ℕ × ℕ) := [(524286,14358116)]
set_option maxRecDepth 250000 in
theorem b250 : Good 131071500 r250 := certifyBlock 131071500 524286 16384 14303925 r250 (by decide) e249 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e250 : F 131595786 = 14358116 := b250 (524286,14358116) (by decide)

def r251 : List (ℕ × ℕ) := [(468828,14406131),(524286,14411908)]
set_option maxRecDepth 250000 in
theorem b251 : Good 131595786 r251 := certifyBlock 131595786 524286 16384 14358116 r251 (by decide) e250 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e251 : F 132120072 = 14411908 := b251 (524286,14411908) (by decide)

def r252 : List (ℕ × ℕ) := [(524286,14465998)]
set_option maxRecDepth 250000 in
theorem b252 : Good 132120072 r252 := certifyBlock 132120072 524286 16384 14411908 r252 (by decide) e251 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e252 : F 132644358 = 14465998 := b252 (524286,14465998) (by decide)

def r253 : List (ℕ × ℕ) := [(524286,14520238)]
set_option maxRecDepth 250000 in
theorem b253 : Good 132644358 r253 := certifyBlock 132644358 524286 16384 14465998 r253 (by decide) e252 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e253 : F 133168644 = 14520238 := b253 (524286,14520238) (by decide)

def r254 : List (ℕ × ℕ) := [(524286,14574063)]
set_option maxRecDepth 250000 in
theorem b254 : Good 133168644 r254 := certifyBlock 133168644 524286 16384 14520238 r254 (by decide) e253 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e254 : F 133692930 = 14574063 := b254 (524286,14574063) (by decide)

def r255 : List (ℕ × ℕ) := [(524286,14628086)]
set_option maxRecDepth 250000 in
theorem b255 : Good 133692930 r255 := certifyBlock 133692930 524286 16384 14574063 r255 (by decide) e254 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e255 : F 134217216 = 14628086 := b255 (524286,14628086) (by decide)

def r256 : List (ℕ × ℕ) := [(524286,14682235)]
set_option maxRecDepth 250000 in
theorem b256 : Good 134217216 r256 := certifyBlock 134217216 524286 20480 14628086 r256 (by decide) e255 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e256 : F 134741502 = 14682235 := b256 (524286,14682235) (by decide)

def r257 : List (ℕ × ℕ) := [(524286,14736062)]
set_option maxRecDepth 250000 in
theorem b257 : Good 134741502 r257 := certifyBlock 134741502 524286 20480 14682235 r257 (by decide) e256 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e257 : F 135265788 = 14736062 := b257 (524286,14736062) (by decide)

def r258 : List (ℕ × ℕ) := [(524286,14789825)]
set_option maxRecDepth 250000 in
theorem b258 : Good 135265788 r258 := certifyBlock 135265788 524286 20480 14736062 r258 (by decide) e257 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e258 : F 135790074 = 14789825 := b258 (524286,14789825) (by decide)

def r259 : List (ℕ × ℕ) := [(524286,14844003)]
set_option maxRecDepth 250000 in
theorem b259 : Good 135790074 r259 := certifyBlock 135790074 524286 20480 14789825 r259 (by decide) e258 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e259 : F 136314360 = 14844003 := b259 (524286,14844003) (by decide)

def r260 : List (ℕ × ℕ) := [(524286,14897848)]
set_option maxRecDepth 250000 in
theorem b260 : Good 136314360 r260 := certifyBlock 136314360 524286 20480 14844003 r260 (by decide) e259 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e260 : F 136838646 = 14897848 := b260 (524286,14897848) (by decide)

def r261 : List (ℕ × ℕ) := [(524286,14952060)]
set_option maxRecDepth 250000 in
theorem b261 : Good 136838646 r261 := certifyBlock 136838646 524286 20480 14897848 r261 (by decide) e260 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e261 : F 137362932 = 14952060 := b261 (524286,14952060) (by decide)

def r262 : List (ℕ × ℕ) := [(524286,15006048)]
set_option maxRecDepth 250000 in
theorem b262 : Good 137362932 r262 := certifyBlock 137362932 524286 20480 14952060 r262 (by decide) e261 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e262 : F 137887218 = 15006048 := b262 (524286,15006048) (by decide)

def r263 : List (ℕ × ℕ) := [(524286,15059997)]
set_option maxRecDepth 250000 in
theorem b263 : Good 137887218 r263 := certifyBlock 137887218 524286 20480 15006048 r263 (by decide) e262 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e263 : F 138411504 = 15059997 := b263 (524286,15059997) (by decide)

def r264 : List (ℕ × ℕ) := [(524286,15114024)]
set_option maxRecDepth 250000 in
theorem b264 : Good 138411504 r264 := certifyBlock 138411504 524286 20480 15059997 r264 (by decide) e263 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e264 : F 138935790 = 15114024 := b264 (524286,15114024) (by decide)

def r265 : List (ℕ × ℕ) := [(74426,15121619),(524286,15167737)]
set_option maxRecDepth 250000 in
theorem b265 : Good 138935790 r265 := certifyBlock 138935790 524286 20480 15114024 r265 (by decide) e264 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e265 : F 139460076 = 15167737 := b265 (524286,15167737) (by decide)

def r266 : List (ℕ × ℕ) := [(524286,15221745)]
set_option maxRecDepth 250000 in
theorem b266 : Good 139460076 r266 := certifyBlock 139460076 524286 20480 15167737 r266 (by decide) e265 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e266 : F 139984362 = 15221745 := b266 (524286,15221745) (by decide)

def r267 : List (ℕ × ℕ) := [(524286,15275666)]
set_option maxRecDepth 250000 in
theorem b267 : Good 139984362 r267 := certifyBlock 139984362 524286 20480 15221745 r267 (by decide) e266 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e267 : F 140508648 = 15275666 := b267 (524286,15275666) (by decide)

def r268 : List (ℕ × ℕ) := [(524286,15329622)]
set_option maxRecDepth 250000 in
theorem b268 : Good 140508648 r268 := certifyBlock 140508648 524286 20480 15275666 r268 (by decide) e267 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e268 : F 141032934 = 15329622 := b268 (524286,15329622) (by decide)

def r269 : List (ℕ × ℕ) := [(524286,15383462)]
set_option maxRecDepth 250000 in
theorem b269 : Good 141032934 r269 := certifyBlock 141032934 524286 20480 15329622 r269 (by decide) e268 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e269 : F 141557220 = 15383462 := b269 (524286,15383462) (by decide)

def r270 : List (ℕ × ℕ) := [(524286,15437334)]
set_option maxRecDepth 250000 in
theorem b270 : Good 141557220 r270 := certifyBlock 141557220 524286 20480 15383462 r270 (by decide) e269 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e270 : F 142081506 = 15437334 := b270 (524286,15437334) (by decide)

def r271 : List (ℕ × ℕ) := [(524286,15490911)]
set_option maxRecDepth 250000 in
theorem b271 : Good 142081506 r271 := certifyBlock 142081506 524286 20480 15437334 r271 (by decide) e270 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e271 : F 142605792 = 15490911 := b271 (524286,15490911) (by decide)

def r272 : List (ℕ × ℕ) := [(524286,15544805)]
set_option maxRecDepth 250000 in
theorem b272 : Good 142605792 r272 := certifyBlock 142605792 524286 20480 15490911 r272 (by decide) e271 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e272 : F 143130078 = 15544805 := b272 (524286,15544805) (by decide)

def r273 : List (ℕ × ℕ) := [(524286,15598698)]
set_option maxRecDepth 250000 in
theorem b273 : Good 143130078 r273 := certifyBlock 143130078 524286 20480 15544805 r273 (by decide) e272 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e273 : F 143654364 = 15598698 := b273 (524286,15598698) (by decide)

def r274 : List (ℕ × ℕ) := [(524286,15652419)]
set_option maxRecDepth 250000 in
theorem b274 : Good 143654364 r274 := certifyBlock 143654364 524286 20480 15598698 r274 (by decide) e273 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e274 : F 144178650 = 15652419 := b274 (524286,15652419) (by decide)

def r275 : List (ℕ × ℕ) := [(524286,15706324)]
set_option maxRecDepth 250000 in
theorem b275 : Good 144178650 r275 := certifyBlock 144178650 524286 20480 15652419 r275 (by decide) e274 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e275 : F 144702936 = 15706324 := b275 (524286,15706324) (by decide)

def r276 : List (ℕ × ℕ) := [(524286,15760110)]
set_option maxRecDepth 250000 in
theorem b276 : Good 144702936 r276 := certifyBlock 144702936 524286 20480 15706324 r276 (by decide) e275 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e276 : F 145227222 = 15760110 := b276 (524286,15760110) (by decide)

def r277 : List (ℕ × ℕ) := [(524286,15813927)]
set_option maxRecDepth 250000 in
theorem b277 : Good 145227222 r277 := certifyBlock 145227222 524286 20480 15760110 r277 (by decide) e276 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e277 : F 145751508 = 15813927 := b277 (524286,15813927) (by decide)

def r278 : List (ℕ × ℕ) := [(55844,15819633),(524286,15867866)]
set_option maxRecDepth 250000 in
theorem b278 : Good 145751508 r278 := certifyBlock 145751508 524286 20480 15813927 r278 (by decide) e277 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e278 : F 146275794 = 15867866 := b278 (524286,15867866) (by decide)

def r279 : List (ℕ × ℕ) := [(524286,15921588)]
set_option maxRecDepth 250000 in
theorem b279 : Good 146275794 r279 := certifyBlock 146275794 524286 20480 15867866 r279 (by decide) e278 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e279 : F 146800080 = 15921588 := b279 (524286,15921588) (by decide)

def r280 : List (ℕ × ℕ) := [(524286,15975503)]
set_option maxRecDepth 250000 in
theorem b280 : Good 146800080 r280 := certifyBlock 146800080 524286 20480 15921588 r280 (by decide) e279 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e280 : F 147324366 = 15975503 := b280 (524286,15975503) (by decide)

def r281 : List (ℕ × ℕ) := [(524286,16029116)]
set_option maxRecDepth 250000 in
theorem b281 : Good 147324366 r281 := certifyBlock 147324366 524286 20480 15975503 r281 (by decide) e280 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e281 : F 147848652 = 16029116 := b281 (524286,16029116) (by decide)

def r282 : List (ℕ × ℕ) := [(524286,16082927)]
set_option maxRecDepth 250000 in
theorem b282 : Good 147848652 r282 := certifyBlock 147848652 524286 20480 16029116 r282 (by decide) e281 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e282 : F 148372938 = 16082927 := b282 (524286,16082927) (by decide)

def r283 : List (ℕ × ℕ) := [(524286,16136629)]
set_option maxRecDepth 250000 in
theorem b283 : Good 148372938 r283 := certifyBlock 148372938 524286 20480 16082927 r283 (by decide) e282 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e283 : F 148897224 = 16136629 := b283 (524286,16136629) (by decide)

def r284 : List (ℕ × ℕ) := [(524286,16190291)]
set_option maxRecDepth 250000 in
theorem b284 : Good 148897224 r284 := certifyBlock 148897224 524286 20480 16136629 r284 (by decide) e283 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e284 : F 149421510 = 16190291 := b284 (524286,16190291) (by decide)

def r285 : List (ℕ × ℕ) := [(524286,16244085)]
set_option maxRecDepth 250000 in
theorem b285 : Good 149421510 r285 := certifyBlock 149421510 524286 20480 16190291 r285 (by decide) e284 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e285 : F 149945796 = 16244085 := b285 (524286,16244085) (by decide)

def r286 : List (ℕ × ℕ) := [(524286,16297903)]
set_option maxRecDepth 250000 in
theorem b286 : Good 149945796 r286 := certifyBlock 149945796 524286 20480 16244085 r286 (by decide) e285 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e286 : F 150470082 = 16297903 := b286 (524286,16297903) (by decide)

def r287 : List (ℕ × ℕ) := [(524286,16351617)]
set_option maxRecDepth 250000 in
theorem b287 : Good 150470082 r287 := certifyBlock 150470082 524286 20480 16297903 r287 (by decide) e286 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e287 : F 150994368 = 16351617 := b287 (524286,16351617) (by decide)

def r288 : List (ℕ × ℕ) := [(524286,16405208)]
set_option maxRecDepth 250000 in
theorem b288 : Good 150994368 r288 := certifyBlock 150994368 524286 20480 16351617 r288 (by decide) e287 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e288 : F 151518654 = 16405208 := b288 (524286,16405208) (by decide)

def r289 : List (ℕ × ℕ) := [(524286,16458703)]
set_option maxRecDepth 250000 in
theorem b289 : Good 151518654 r289 := certifyBlock 151518654 524286 20480 16405208 r289 (by decide) e288 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e289 : F 152042940 = 16458703 := b289 (524286,16458703) (by decide)

def r290 : List (ℕ × ℕ) := [(395545,16499383),(524286,16512617)]
set_option maxRecDepth 250000 in
theorem b290 : Good 152042940 r290 := certifyBlock 152042940 524286 20480 16458703 r290 (by decide) e289 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e290 : F 152567226 = 16512617 := b290 (524286,16512617) (by decide)

def r291 : List (ℕ × ℕ) := [(524286,16566281)]
set_option maxRecDepth 250000 in
theorem b291 : Good 152567226 r291 := certifyBlock 152567226 524286 20480 16512617 r291 (by decide) e290 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e291 : F 153091512 = 16566281 := b291 (524286,16566281) (by decide)

def r292 : List (ℕ × ℕ) := [(524286,16619995)]
set_option maxRecDepth 250000 in
theorem b292 : Good 153091512 r292 := certifyBlock 153091512 524286 20480 16566281 r292 (by decide) e291 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e292 : F 153615798 = 16619995 := b292 (524286,16619995) (by decide)

def r293 : List (ℕ × ℕ) := [(524286,16673752)]
set_option maxRecDepth 250000 in
theorem b293 : Good 153615798 r293 := certifyBlock 153615798 524286 20480 16619995 r293 (by decide) e292 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e293 : F 154140084 = 16673752 := b293 (524286,16673752) (by decide)

def r294 : List (ℕ × ℕ) := [(524286,16727464)]
set_option maxRecDepth 250000 in
theorem b294 : Good 154140084 r294 := certifyBlock 154140084 524286 20480 16673752 r294 (by decide) e293 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e294 : F 154664370 = 16727464 := b294 (524286,16727464) (by decide)

def r295 : List (ℕ × ℕ) := [(524286,16781111)]
set_option maxRecDepth 250000 in
theorem b295 : Good 154664370 r295 := certifyBlock 154664370 524286 20480 16727464 r295 (by decide) e294 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e295 : F 155188656 = 16781111 := b295 (524286,16781111) (by decide)

def r296 : List (ℕ × ℕ) := [(524286,16834572)]
set_option maxRecDepth 250000 in
theorem b296 : Good 155188656 r296 := certifyBlock 155188656 524286 20480 16781111 r296 (by decide) e295 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e296 : F 155712942 = 16834572 := b296 (524286,16834572) (by decide)

def r297 : List (ℕ × ℕ) := [(524286,16888286)]
set_option maxRecDepth 250000 in
theorem b297 : Good 155712942 r297 := certifyBlock 155712942 524286 20480 16834572 r297 (by decide) e296 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e297 : F 156237228 = 16888286 := b297 (524286,16888286) (by decide)

def r298 : List (ℕ × ℕ) := [(524286,16941846)]
set_option maxRecDepth 250000 in
theorem b298 : Good 156237228 r298 := certifyBlock 156237228 524286 20480 16888286 r298 (by decide) e297 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e298 : F 156761514 = 16941846 := b298 (524286,16941846) (by decide)

def r299 : List (ℕ × ℕ) := [(524286,16995507)]
set_option maxRecDepth 250000 in
theorem b299 : Good 156761514 r299 := certifyBlock 156761514 524286 20480 16941846 r299 (by decide) e298 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e299 : F 157285800 = 16995507 := b299 (524286,16995507) (by decide)

def r300 : List (ℕ × ℕ) := [(524286,17049033)]
set_option maxRecDepth 250000 in
theorem b300 : Good 157285800 r300 := certifyBlock 157285800 524286 20480 16995507 r300 (by decide) e299 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e300 : F 157810086 = 17049033 := b300 (524286,17049033) (by decide)

def r301 : List (ℕ × ℕ) := [(524286,17102565)]
set_option maxRecDepth 250000 in
theorem b301 : Good 157810086 r301 := certifyBlock 157810086 524286 20480 17049033 r301 (by decide) e300 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e301 : F 158334372 = 17102565 := b301 (524286,17102565) (by decide)

def r302 : List (ℕ × ℕ) := [(524286,17156120)]
set_option maxRecDepth 250000 in
theorem b302 : Good 158334372 r302 := certifyBlock 158334372 524286 20480 17102565 r302 (by decide) e301 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e302 : F 158858658 = 17156120 := b302 (524286,17156120) (by decide)

def r303 : List (ℕ × ℕ) := [(37452,17159934),(524286,17209600)]
set_option maxRecDepth 250000 in
theorem b303 : Good 158858658 r303 := certifyBlock 158858658 524286 20480 17156120 r303 (by decide) e302 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e303 : F 159382944 = 17209600 := b303 (524286,17209600) (by decide)

def r304 : List (ℕ × ℕ) := [(524286,17263030)]
set_option maxRecDepth 250000 in
theorem b304 : Good 159382944 r304 := certifyBlock 159382944 524286 20480 17209600 r304 (by decide) e303 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e304 : F 159907230 = 17263030 := b304 (524286,17263030) (by decide)

def r305 : List (ℕ × ℕ) := [(524286,17316669)]
set_option maxRecDepth 250000 in
theorem b305 : Good 159907230 r305 := certifyBlock 159907230 524286 20480 17263030 r305 (by decide) e304 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e305 : F 160431516 = 17316669 := b305 (524286,17316669) (by decide)

def r306 : List (ℕ × ℕ) := [(524286,17370019)]
set_option maxRecDepth 250000 in
theorem b306 : Good 160431516 r306 := certifyBlock 160431516 524286 20480 17316669 r306 (by decide) e305 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e306 : F 160955802 = 17370019 := b306 (524286,17370019) (by decide)

def r307 : List (ℕ × ℕ) := [(524286,17423546)]
set_option maxRecDepth 250000 in
theorem b307 : Good 160955802 r307 := certifyBlock 160955802 524286 20480 17370019 r307 (by decide) e306 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e307 : F 161480088 = 17423546 := b307 (524286,17423546) (by decide)

def r308 : List (ℕ × ℕ) := [(524286,17477161)]
set_option maxRecDepth 250000 in
theorem b308 : Good 161480088 r308 := certifyBlock 161480088 524286 20480 17423546 r308 (by decide) e307 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e308 : F 162004374 = 17477161 := b308 (524286,17477161) (by decide)

def r309 : List (ℕ × ℕ) := [(524286,17530598)]
set_option maxRecDepth 250000 in
theorem b309 : Good 162004374 r309 := certifyBlock 162004374 524286 20480 17477161 r309 (by decide) e308 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e309 : F 162528660 = 17530598 := b309 (524286,17530598) (by decide)

def r310 : List (ℕ × ℕ) := [(524286,17584123)]
set_option maxRecDepth 250000 in
theorem b310 : Good 162528660 r310 := certifyBlock 162528660 524286 20480 17530598 r310 (by decide) e309 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e310 : F 163052946 = 17584123 := b310 (524286,17584123) (by decide)

def r311 : List (ℕ × ℕ) := [(524286,17637602)]
set_option maxRecDepth 250000 in
theorem b311 : Good 163052946 r311 := certifyBlock 163052946 524286 20480 17584123 r311 (by decide) e310 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e311 : F 163577232 = 17637602 := b311 (524286,17637602) (by decide)

def r312 : List (ℕ × ℕ) := [(524286,17691126)]
set_option maxRecDepth 250000 in
theorem b312 : Good 163577232 r312 := certifyBlock 163577232 524286 20480 17637602 r312 (by decide) e311 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e312 : F 164101518 = 17691126 := b312 (524286,17691126) (by decide)

def r313 : List (ℕ × ℕ) := [(524286,17744487)]
set_option maxRecDepth 250000 in
theorem b313 : Good 164101518 r313 := certifyBlock 164101518 524286 20480 17691126 r313 (by decide) e312 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e313 : F 164625804 = 17744487 := b313 (524286,17744487) (by decide)

def r314 : List (ℕ × ℕ) := [(524286,17797932)]
set_option maxRecDepth 250000 in
theorem b314 : Good 164625804 r314 := certifyBlock 164625804 524286 20480 17744487 r314 (by decide) e313 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e314 : F 165150090 = 17797932 := b314 (524286,17797932) (by decide)

def r315 : List (ℕ × ℕ) := [(21254,17800064),(524286,17851365)]
set_option maxRecDepth 250000 in
theorem b315 : Good 165150090 r315 := certifyBlock 165150090 524286 20480 17797932 r315 (by decide) e314 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e315 : F 165674376 = 17851365 := b315 (524286,17851365) (by decide)

def r316 : List (ℕ × ℕ) := [(524286,17904678)]
set_option maxRecDepth 250000 in
theorem b316 : Good 165674376 r316 := certifyBlock 165674376 524286 20480 17851365 r316 (by decide) e315 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e316 : F 166198662 = 17904678 := b316 (524286,17904678) (by decide)

def r317 : List (ℕ × ℕ) := [(524286,17958207)]
set_option maxRecDepth 250000 in
theorem b317 : Good 166198662 r317 := certifyBlock 166198662 524286 20480 17904678 r317 (by decide) e316 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e317 : F 166722948 = 17958207 := b317 (524286,17958207) (by decide)

def r318 : List (ℕ × ℕ) := [(524286,18011598)]
set_option maxRecDepth 250000 in
theorem b318 : Good 166722948 r318 := certifyBlock 166722948 524286 20480 17958207 r318 (by decide) e317 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e318 : F 167247234 = 18011598 := b318 (524286,18011598) (by decide)

def r319 : List (ℕ × ℕ) := [(524286,18065167)]
set_option maxRecDepth 250000 in
theorem b319 : Good 167247234 r319 := certifyBlock 167247234 524286 20480 18011598 r319 (by decide) e318 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e319 : F 167771520 = 18065167 := b319 (524286,18065167) (by decide)

def r320 : List (ℕ × ℕ) := [(524286,18118455)]
set_option maxRecDepth 250000 in
theorem b320 : Good 167771520 r320 := certifyBlock 167771520 524286 20480 18065167 r320 (by decide) e319 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e320 : F 168295806 = 18118455 := b320 (524286,18118455) (by decide)

def r321 : List (ℕ × ℕ) := [(524286,18171867)]
set_option maxRecDepth 250000 in
theorem b321 : Good 168295806 r321 := certifyBlock 168295806 524286 20480 18118455 r321 (by decide) e320 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e321 : F 168820092 = 18171867 := b321 (524286,18171867) (by decide)

def r322 : List (ℕ × ℕ) := [(524286,18225106)]
set_option maxRecDepth 250000 in
theorem b322 : Good 168820092 r322 := certifyBlock 168820092 524286 20480 18171867 r322 (by decide) e321 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e322 : F 169344378 = 18225106 := b322 (524286,18225106) (by decide)

def r323 : List (ℕ × ℕ) := [(524286,18278572)]
set_option maxRecDepth 250000 in
theorem b323 : Good 169344378 r323 := certifyBlock 169344378 524286 20480 18225106 r323 (by decide) e322 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e323 : F 169868664 = 18278572 := b323 (524286,18278572) (by decide)

def r324 : List (ℕ × ℕ) := [(524286,18332085)]
set_option maxRecDepth 250000 in
theorem b324 : Good 169868664 r324 := certifyBlock 169868664 524286 20480 18278572 r324 (by decide) e323 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e324 : F 170392950 = 18332085 := b324 (524286,18332085) (by decide)

def r325 : List (ℕ × ℕ) := [(524286,18385503)]
set_option maxRecDepth 250000 in
theorem b325 : Good 170392950 r325 := certifyBlock 170392950 524286 20480 18332085 r325 (by decide) e324 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e325 : F 170917236 = 18385503 := b325 (524286,18385503) (by decide)

def r326 : List (ℕ × ℕ) := [(335343,18419642),(524286,18438746)]
set_option maxRecDepth 250000 in
theorem b326 : Good 170917236 r326 := certifyBlock 170917236 524286 20480 18385503 r326 (by decide) e325 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e326 : F 171441522 = 18438746 := b326 (524286,18438746) (by decide)

def r327 : List (ℕ × ℕ) := [(524286,18492221)]
set_option maxRecDepth 250000 in
theorem b327 : Good 171441522 r327 := certifyBlock 171441522 524286 20480 18438746 r327 (by decide) e326 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e327 : F 171965808 = 18492221 := b327 (524286,18492221) (by decide)

def r328 : List (ℕ × ℕ) := [(524286,18545613)]
set_option maxRecDepth 250000 in
theorem b328 : Good 171965808 r328 := certifyBlock 171965808 524286 20480 18492221 r328 (by decide) e327 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e328 : F 172490094 = 18545613 := b328 (524286,18545613) (by decide)

def r329 : List (ℕ × ℕ) := [(524286,18598916)]
set_option maxRecDepth 250000 in
theorem b329 : Good 172490094 r329 := certifyBlock 172490094 524286 20480 18545613 r329 (by decide) e328 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e329 : F 173014380 = 18598916 := b329 (524286,18598916) (by decide)

def r330 : List (ℕ × ℕ) := [(524286,18652227)]
set_option maxRecDepth 250000 in
theorem b330 : Good 173014380 r330 := certifyBlock 173014380 524286 20480 18598916 r330 (by decide) e329 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e330 : F 173538666 = 18652227 := b330 (524286,18652227) (by decide)

def r331 : List (ℕ × ℕ) := [(524286,18705392)]
set_option maxRecDepth 250000 in
theorem b331 : Good 173538666 r331 := certifyBlock 173538666 524286 20480 18652227 r331 (by decide) e330 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e331 : F 174062952 = 18705392 := b331 (524286,18705392) (by decide)

def r332 : List (ℕ × ℕ) := [(524286,18758648)]
set_option maxRecDepth 250000 in
theorem b332 : Good 174062952 r332 := certifyBlock 174062952 524286 20480 18705392 r332 (by decide) e331 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e332 : F 174587238 = 18758648 := b332 (524286,18758648) (by decide)

def r333 : List (ℕ × ℕ) := [(524286,18812168)]
set_option maxRecDepth 250000 in
theorem b333 : Good 174587238 r333 := certifyBlock 174587238 524286 20480 18758648 r333 (by decide) e332 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e333 : F 175111524 = 18812168 := b333 (524286,18812168) (by decide)

def r334 : List (ℕ × ℕ) := [(524286,18865468)]
set_option maxRecDepth 250000 in
theorem b334 : Good 175111524 r334 := certifyBlock 175111524 524286 20480 18812168 r334 (by decide) e333 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e334 : F 175635810 = 18865468 := b334 (524286,18865468) (by decide)

def r335 : List (ℕ × ℕ) := [(524286,18918545)]
set_option maxRecDepth 250000 in
theorem b335 : Good 175635810 r335 := certifyBlock 175635810 524286 20480 18865468 r335 (by decide) e334 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e335 : F 176160096 = 18918545 := b335 (524286,18918545) (by decide)

def r336 : List (ℕ × ℕ) := [(524286,18971934)]
set_option maxRecDepth 250000 in
theorem b336 : Good 176160096 r336 := certifyBlock 176160096 524286 20480 18918545 r336 (by decide) e335 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e336 : F 176684382 = 18971934 := b336 (524286,18971934) (by decide)

def r337 : List (ℕ × ℕ) := [(454188,19018123),(524286,19025249)]
set_option maxRecDepth 250000 in
theorem b337 : Good 176684382 r337 := certifyBlock 176684382 524286 20480 18971934 r337 (by decide) e336 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e337 : F 177208668 = 19025249 := b337 (524286,19025249) (by decide)

def r338 : List (ℕ × ℕ) := [(524286,19078511)]
set_option maxRecDepth 250000 in
theorem b338 : Good 177208668 r338 := certifyBlock 177208668 524286 20480 19025249 r338 (by decide) e337 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e338 : F 177732954 = 19078511 := b338 (524286,19078511) (by decide)

def r339 : List (ℕ × ℕ) := [(524286,19131748)]
set_option maxRecDepth 250000 in
theorem b339 : Good 177732954 r339 := certifyBlock 177732954 524286 20480 19078511 r339 (by decide) e338 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e339 : F 178257240 = 19131748 := b339 (524286,19131748) (by decide)

def r340 : List (ℕ × ℕ) := [(524286,19184945)]
set_option maxRecDepth 250000 in
theorem b340 : Good 178257240 r340 := certifyBlock 178257240 524286 20480 19131748 r340 (by decide) e339 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e340 : F 178781526 = 19184945 := b340 (524286,19184945) (by decide)

def r341 : List (ℕ × ℕ) := [(524286,19238118)]
set_option maxRecDepth 250000 in
theorem b341 : Good 178781526 r341 := certifyBlock 178781526 524286 20480 19184945 r341 (by decide) e340 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e341 : F 179305812 = 19238118 := b341 (524286,19238118) (by decide)

def r342 : List (ℕ × ℕ) := [(524286,19291357)]
set_option maxRecDepth 250000 in
theorem b342 : Good 179305812 r342 := certifyBlock 179305812 524286 20480 19238118 r342 (by decide) e341 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e342 : F 179830098 = 19291357 := b342 (524286,19291357) (by decide)

def r343 : List (ℕ × ℕ) := [(524286,19344307)]
set_option maxRecDepth 250000 in
theorem b343 : Good 179830098 r343 := certifyBlock 179830098 524286 20480 19291357 r343 (by decide) e342 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e343 : F 180354384 = 19344307 := b343 (524286,19344307) (by decide)

def r344 : List (ℕ × ℕ) := [(524286,19397667)]
set_option maxRecDepth 250000 in
theorem b344 : Good 180354384 r344 := certifyBlock 180354384 524286 20480 19344307 r344 (by decide) e343 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e344 : F 180878670 = 19397667 := b344 (524286,19397667) (by decide)

def r345 : List (ℕ × ℕ) := [(524286,19450771)]
set_option maxRecDepth 250000 in
theorem b345 : Good 180878670 r345 := certifyBlock 180878670 524286 20480 19397667 r345 (by decide) e344 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e345 : F 181402956 = 19450771 := b345 (524286,19450771) (by decide)

def r346 : List (ℕ × ℕ) := [(524286,19504113)]
set_option maxRecDepth 250000 in
theorem b346 : Good 181402956 r346 := certifyBlock 181402956 524286 20480 19450771 r346 (by decide) e345 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e346 : F 181927242 = 19504113 := b346 (524286,19504113) (by decide)

def r347 : List (ℕ × ℕ) := [(524286,19557151)]
set_option maxRecDepth 250000 in
theorem b347 : Good 181927242 r347 := certifyBlock 181927242 524286 20480 19504113 r347 (by decide) e346 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e347 : F 182451528 = 19557151 := b347 (524286,19557151) (by decide)

def r348 : List (ℕ × ℕ) := [(372612,19595149),(524286,19610435)]
set_option maxRecDepth 250000 in
theorem b348 : Good 182451528 r348 := certifyBlock 182451528 524286 20480 19557151 r348 (by decide) e347 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e348 : F 182975814 = 19610435 := b348 (524286,19610435) (by decide)

def r349 : List (ℕ × ℕ) := [(524286,19663748)]
set_option maxRecDepth 250000 in
theorem b349 : Good 182975814 r349 := certifyBlock 182975814 524286 20480 19610435 r349 (by decide) e348 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e349 : F 183500100 = 19663748 := b349 (524286,19663748) (by decide)

def r350 : List (ℕ × ℕ) := [(524286,19716957)]
set_option maxRecDepth 250000 in
theorem b350 : Good 183500100 r350 := certifyBlock 183500100 524286 20480 19663748 r350 (by decide) e349 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e350 : F 184024386 = 19716957 := b350 (524286,19716957) (by decide)

def r351 : List (ℕ × ℕ) := [(524286,19769981)]
set_option maxRecDepth 250000 in
theorem b351 : Good 184024386 r351 := certifyBlock 184024386 524286 20480 19716957 r351 (by decide) e350 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e351 : F 184548672 = 19769981 := b351 (524286,19769981) (by decide)

def r352 : List (ℕ × ℕ) := [(524286,19823045)]
set_option maxRecDepth 250000 in
theorem b352 : Good 184548672 r352 := certifyBlock 184548672 524286 20480 19769981 r352 (by decide) e351 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e352 : F 185072958 = 19823045 := b352 (524286,19823045) (by decide)

def r353 : List (ℕ × ℕ) := [(524286,19876071)]
set_option maxRecDepth 250000 in
theorem b353 : Good 185072958 r353 := certifyBlock 185072958 524286 20480 19823045 r353 (by decide) e352 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e353 : F 185597244 = 19876071 := b353 (524286,19876071) (by decide)

def r354 : List (ℕ × ℕ) := [(524286,19929245)]
set_option maxRecDepth 250000 in
theorem b354 : Good 185597244 r354 := certifyBlock 185597244 524286 20480 19876071 r354 (by decide) e353 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e354 : F 186121530 = 19929245 := b354 (524286,19929245) (by decide)

def r355 : List (ℕ × ℕ) := [(524286,19982234)]
set_option maxRecDepth 250000 in
theorem b355 : Good 186121530 r355 := certifyBlock 186121530 524286 20480 19929245 r355 (by decide) e354 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e355 : F 186645816 = 19982234 := b355 (524286,19982234) (by decide)

def r356 : List (ℕ × ℕ) := [(524286,20035415)]
set_option maxRecDepth 250000 in
theorem b356 : Good 186645816 r356 := certifyBlock 186645816 524286 20480 19982234 r356 (by decide) e355 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e356 : F 187170102 = 20035415 := b356 (524286,20035415) (by decide)

def r357 : List (ℕ × ℕ) := [(524286,20088795)]
set_option maxRecDepth 250000 in
theorem b357 : Good 187170102 r357 := certifyBlock 187170102 524286 20480 20035415 r357 (by decide) e356 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e357 : F 187694388 = 20088795 := b357 (524286,20088795) (by decide)

def r358 : List (ℕ × ℕ) := [(524286,20141932)]
set_option maxRecDepth 250000 in
theorem b358 : Good 187694388 r358 := certifyBlock 187694388 524286 20480 20088795 r358 (by decide) e357 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e358 : F 188218674 = 20141932 := b358 (524286,20141932) (by decide)

def r359 : List (ℕ × ℕ) := [(87213,20150826),(524286,20195128)]
set_option maxRecDepth 250000 in
theorem b359 : Good 188218674 r359 := certifyBlock 188218674 524286 20480 20141932 r359 (by decide) e358 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e359 : F 188742960 = 20195128 := b359 (524286,20195128) (by decide)

def r360 : List (ℕ × ℕ) := [(524286,20248518)]
set_option maxRecDepth 250000 in
theorem b360 : Good 188742960 r360 := certifyBlock 188742960 524286 20480 20195128 r360 (by decide) e359 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e360 : F 189267246 = 20248518 := b360 (524286,20248518) (by decide)

def r361 : List (ℕ × ℕ) := [(524286,20301538)]
set_option maxRecDepth 250000 in
theorem b361 : Good 189267246 r361 := certifyBlock 189267246 524286 20480 20248518 r361 (by decide) e360 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e361 : F 189791532 = 20301538 := b361 (524286,20301538) (by decide)

def r362 : List (ℕ × ℕ) := [(524286,20354787)]
set_option maxRecDepth 250000 in
theorem b362 : Good 189791532 r362 := certifyBlock 189791532 524286 20480 20301538 r362 (by decide) e361 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e362 : F 190315818 = 20354787 := b362 (524286,20354787) (by decide)

def r363 : List (ℕ × ℕ) := [(524286,20407915)]
set_option maxRecDepth 250000 in
theorem b363 : Good 190315818 r363 := certifyBlock 190315818 524286 20480 20354787 r363 (by decide) e362 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e363 : F 190840104 = 20407915 := b363 (524286,20407915) (by decide)

def r364 : List (ℕ × ℕ) := [(524286,20460961)]
set_option maxRecDepth 250000 in
theorem b364 : Good 190840104 r364 := certifyBlock 190840104 524286 20480 20407915 r364 (by decide) e363 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e364 : F 191364390 = 20460961 := b364 (524286,20460961) (by decide)

def r365 : List (ℕ × ℕ) := [(524286,20514005)]
set_option maxRecDepth 250000 in
theorem b365 : Good 191364390 r365 := certifyBlock 191364390 524286 20480 20460961 r365 (by decide) e364 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e365 : F 191888676 = 20514005 := b365 (524286,20514005) (by decide)

def r366 : List (ℕ × ℕ) := [(524286,20566952)]
set_option maxRecDepth 250000 in
theorem b366 : Good 191888676 r366 := certifyBlock 191888676 524286 20480 20514005 r366 (by decide) e365 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e366 : F 192412962 = 20566952 := b366 (524286,20566952) (by decide)

def r367 : List (ℕ × ℕ) := [(524286,20619912)]
set_option maxRecDepth 250000 in
theorem b367 : Good 192412962 r367 := certifyBlock 192412962 524286 20480 20566952 r367 (by decide) e366 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e367 : F 192937248 = 20619912 := b367 (524286,20619912) (by decide)

def r368 : List (ℕ × ℕ) := [(524286,20672881)]
set_option maxRecDepth 250000 in
theorem b368 : Good 192937248 r368 := certifyBlock 192937248 524286 20480 20619912 r368 (by decide) e367 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e368 : F 193461534 = 20672881 := b368 (524286,20672881) (by decide)

def r369 : List (ℕ × ℕ) := [(123284,20685390),(524286,20726041)]
set_option maxRecDepth 250000 in
theorem b369 : Good 193461534 r369 := certifyBlock 193461534 524286 20480 20672881 r369 (by decide) e368 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e369 : F 193985820 = 20726041 := b369 (524286,20726041) (by decide)

def r370 : List (ℕ × ℕ) := [(524286,20778973)]
set_option maxRecDepth 250000 in
theorem b370 : Good 193985820 r370 := certifyBlock 193985820 524286 20480 20726041 r370 (by decide) e369 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e370 : F 194510106 = 20778973 := b370 (524286,20778973) (by decide)

def r371 : List (ℕ × ℕ) := [(524286,20831931)]
set_option maxRecDepth 250000 in
theorem b371 : Good 194510106 r371 := certifyBlock 194510106 524286 20480 20778973 r371 (by decide) e370 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e371 : F 195034392 = 20831931 := b371 (524286,20831931) (by decide)

def r372 : List (ℕ × ℕ) := [(524286,20884819)]
set_option maxRecDepth 250000 in
theorem b372 : Good 195034392 r372 := certifyBlock 195034392 524286 20480 20831931 r372 (by decide) e371 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e372 : F 195558678 = 20884819 := b372 (524286,20884819) (by decide)

def r373 : List (ℕ × ℕ) := [(524286,20937952)]
set_option maxRecDepth 250000 in
theorem b373 : Good 195558678 r373 := certifyBlock 195558678 524286 20480 20884819 r373 (by decide) e372 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e373 : F 196082964 = 20937952 := b373 (524286,20937952) (by decide)

def r374 : List (ℕ × ℕ) := [(524286,20990849)]
set_option maxRecDepth 250000 in
theorem b374 : Good 196082964 r374 := certifyBlock 196082964 524286 20480 20937952 r374 (by decide) e373 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e374 : F 196607250 = 20990849 := b374 (524286,20990849) (by decide)

def r375 : List (ℕ × ℕ) := [(524286,21043890)]
set_option maxRecDepth 250000 in
theorem b375 : Good 196607250 r375 := certifyBlock 196607250 524286 20480 20990849 r375 (by decide) e374 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e375 : F 197131536 = 21043890 := b375 (524286,21043890) (by decide)

def r376 : List (ℕ × ℕ) := [(524286,21096945)]
set_option maxRecDepth 250000 in
theorem b376 : Good 197131536 r376 := certifyBlock 197131536 524286 20480 21043890 r376 (by decide) e375 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e376 : F 197655822 = 21096945 := b376 (524286,21096945) (by decide)

def r377 : List (ℕ × ℕ) := [(524286,21149623)]
set_option maxRecDepth 250000 in
theorem b377 : Good 197655822 r377 := certifyBlock 197655822 524286 20480 21096945 r377 (by decide) e376 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e377 : F 198180108 = 21149623 := b377 (524286,21149623) (by decide)

def r378 : List (ℕ × ℕ) := [(483068,21198448),(524286,21202608)]
set_option maxRecDepth 250000 in
theorem b378 : Good 198180108 r378 := certifyBlock 198180108 524286 20480 21149623 r378 (by decide) e377 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e378 : F 198704394 = 21202608 := b378 (524286,21202608) (by decide)

def r379 : List (ℕ × ℕ) := [(524286,21255697)]
set_option maxRecDepth 250000 in
theorem b379 : Good 198704394 r379 := certifyBlock 198704394 524286 20480 21202608 r379 (by decide) e378 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e379 : F 199228680 = 21255697 := b379 (524286,21255697) (by decide)

def r380 : List (ℕ × ℕ) := [(524286,21308476)]
set_option maxRecDepth 250000 in
theorem b380 : Good 199228680 r380 := certifyBlock 199228680 524286 20480 21255697 r380 (by decide) e379 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e380 : F 199752966 = 21308476 := b380 (524286,21308476) (by decide)

def r381 : List (ℕ × ℕ) := [(524286,21361528)]
set_option maxRecDepth 250000 in
theorem b381 : Good 199752966 r381 := certifyBlock 199752966 524286 20480 21308476 r381 (by decide) e380 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e381 : F 200277252 = 21361528 := b381 (524286,21361528) (by decide)

def r382 : List (ℕ × ℕ) := [(524286,21414389)]
set_option maxRecDepth 250000 in
theorem b382 : Good 200277252 r382 := certifyBlock 200277252 524286 20480 21361528 r382 (by decide) e381 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e382 : F 200801538 = 21414389 := b382 (524286,21414389) (by decide)

def r383 : List (ℕ × ℕ) := [(524286,21467360)]
set_option maxRecDepth 250000 in
theorem b383 : Good 200801538 r383 := certifyBlock 200801538 524286 20480 21414389 r383 (by decide) e382 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e383 : F 201325824 = 21467360 := b383 (524286,21467360) (by decide)

def r384 : List (ℕ × ℕ) := [(524286,21520354)]
set_option maxRecDepth 250000 in
theorem b384 : Good 201325824 r384 := certifyBlock 201325824 524286 20480 21467360 r384 (by decide) e383 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e384 : F 201850110 = 21520354 := b384 (524286,21520354) (by decide)

def r385 : List (ℕ × ℕ) := [(524286,21573198)]
set_option maxRecDepth 250000 in
theorem b385 : Good 201850110 r385 := certifyBlock 201850110 524286 20480 21520354 r385 (by decide) e384 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e385 : F 202374396 = 21573198 := b385 (524286,21573198) (by decide)

def r386 : List (ℕ × ℕ) := [(524286,21626140)]
set_option maxRecDepth 250000 in
theorem b386 : Good 202374396 r386 := certifyBlock 202374396 524286 20480 21573198 r386 (by decide) e385 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e386 : F 202898682 = 21626140 := b386 (524286,21626140) (by decide)

def r387 : List (ℕ × ℕ) := [(524286,21679019)]
set_option maxRecDepth 250000 in
theorem b387 : Good 202898682 r387 := certifyBlock 202898682 524286 20480 21626140 r387 (by decide) e386 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e387 : F 203422968 = 21679019 := b387 (524286,21679019) (by decide)

def r388 : List (ℕ × ℕ) := [(114259,21690651),(524286,21731937)]
set_option maxRecDepth 250000 in
theorem b388 : Good 203422968 r388 := certifyBlock 203422968 524286 20480 21679019 r388 (by decide) e387 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e388 : F 203947254 = 21731937 := b388 (524286,21731937) (by decide)

def r389 : List (ℕ × ℕ) := [(524286,21784787)]
set_option maxRecDepth 250000 in
theorem b389 : Good 203947254 r389 := certifyBlock 203947254 524286 20480 21731937 r389 (by decide) e388 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e389 : F 204471540 = 21784787 := b389 (524286,21784787) (by decide)

def r390 : List (ℕ × ℕ) := [(524286,21837597)]
set_option maxRecDepth 250000 in
theorem b390 : Good 204471540 r390 := certifyBlock 204471540 524286 20480 21784787 r390 (by decide) e389 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e390 : F 204995826 = 21837597 := b390 (524286,21837597) (by decide)

def r391 : List (ℕ × ℕ) := [(524286,21890517)]
set_option maxRecDepth 250000 in
theorem b391 : Good 204995826 r391 := certifyBlock 204995826 524286 20480 21837597 r391 (by decide) e390 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e391 : F 205520112 = 21890517 := b391 (524286,21890517) (by decide)

def r392 : List (ℕ × ℕ) := [(524286,21943374)]
set_option maxRecDepth 250000 in
theorem b392 : Good 205520112 r392 := certifyBlock 205520112 524286 20480 21890517 r392 (by decide) e391 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e392 : F 206044398 = 21943374 := b392 (524286,21943374) (by decide)

def r393 : List (ℕ × ℕ) := [(524286,21996241)]
set_option maxRecDepth 250000 in
theorem b393 : Good 206044398 r393 := certifyBlock 206044398 524286 20480 21943374 r393 (by decide) e392 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e393 : F 206568684 = 21996241 := b393 (524286,21996241) (by decide)

def r394 : List (ℕ × ℕ) := [(524286,22049107)]
set_option maxRecDepth 250000 in
theorem b394 : Good 206568684 r394 := certifyBlock 206568684 524286 20480 21996241 r394 (by decide) e393 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e394 : F 207092970 = 22049107 := b394 (524286,22049107) (by decide)

def r395 : List (ℕ × ℕ) := [(524286,22101998)]
set_option maxRecDepth 250000 in
theorem b395 : Good 207092970 r395 := certifyBlock 207092970 524286 20480 22049107 r395 (by decide) e394 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e395 : F 207617256 = 22101998 := b395 (524286,22101998) (by decide)

def r396 : List (ℕ × ℕ) := [(524286,22154769)]
set_option maxRecDepth 250000 in
theorem b396 : Good 207617256 r396 := certifyBlock 207617256 524286 20480 22101998 r396 (by decide) e395 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e396 : F 208141542 = 22154769 := b396 (524286,22154769) (by decide)

def r397 : List (ℕ × ℕ) := [(71614,22162010),(524286,22207720)]
set_option maxRecDepth 250000 in
theorem b397 : Good 208141542 r397 := certifyBlock 208141542 524286 20480 22154769 r397 (by decide) e396 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e397 : F 208665828 = 22207720 := b397 (524286,22207720) (by decide)

def r398 : List (ℕ × ℕ) := [(524286,22260465)]
set_option maxRecDepth 250000 in
theorem b398 : Good 208665828 r398 := certifyBlock 208665828 524286 20480 22207720 r398 (by decide) e397 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e398 : F 209190114 = 22260465 := b398 (524286,22260465) (by decide)

def r399 : List (ℕ × ℕ) := [(524286,22313139)]
set_option maxRecDepth 250000 in
theorem b399 : Good 209190114 r399 := certifyBlock 209190114 524286 20480 22260465 r399 (by decide) e398 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e399 : F 209714400 = 22313139 := b399 (524286,22313139) (by decide)

def r400 : List (ℕ × ℕ) := [(524286,22365788)]
set_option maxRecDepth 250000 in
theorem b400 : Good 209714400 r400 := certifyBlock 209714400 524286 24301 22313139 r400 (by decide) e399 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e400 : F 210238686 = 22365788 := b400 (524286,22365788) (by decide)

def r401 : List (ℕ × ℕ) := [(524286,22418676)]
set_option maxRecDepth 250000 in
theorem b401 : Good 210238686 r401 := certifyBlock 210238686 524286 24301 22365788 r401 (by decide) e400 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e401 : F 210762972 = 22418676 := b401 (524286,22418676) (by decide)

def r402 : List (ℕ × ℕ) := [(524286,22471494)]
set_option maxRecDepth 250000 in
theorem b402 : Good 210762972 r402 := certifyBlock 210762972 524286 24301 22418676 r402 (by decide) e401 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e402 : F 211287258 = 22471494 := b402 (524286,22471494) (by decide)

def r403 : List (ℕ × ℕ) := [(524286,22524384)]
set_option maxRecDepth 250000 in
theorem b403 : Good 211287258 r403 := certifyBlock 211287258 524286 24301 22471494 r403 (by decide) e402 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e403 : F 211811544 = 22524384 := b403 (524286,22524384) (by decide)

def r404 : List (ℕ × ℕ) := [(524286,22577288)]
set_option maxRecDepth 250000 in
theorem b404 : Good 211811544 r404 := certifyBlock 211811544 524286 24301 22524384 r404 (by decide) e403 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e404 : F 212335830 = 22577288 := b404 (524286,22577288) (by decide)

def r405 : List (ℕ × ℕ) := [(355236,22613050),(524286,22630175)]
set_option maxRecDepth 250000 in
theorem b405 : Good 212335830 r405 := certifyBlock 212335830 524286 24301 22577288 r405 (by decide) e404 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e405 : F 212860116 = 22630175 := b405 (524286,22630175) (by decide)

def r406 : List (ℕ × ℕ) := [(524286,22682867)]
set_option maxRecDepth 250000 in
theorem b406 : Good 212860116 r406 := certifyBlock 212860116 524286 24301 22630175 r406 (by decide) e405 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e406 : F 213384402 = 22682867 := b406 (524286,22682867) (by decide)

def r407 : List (ℕ × ℕ) := [(524286,22735544)]
set_option maxRecDepth 250000 in
theorem b407 : Good 213384402 r407 := certifyBlock 213384402 524286 24301 22682867 r407 (by decide) e406 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e407 : F 213908688 = 22735544 := b407 (524286,22735544) (by decide)

def r408 : List (ℕ × ℕ) := [(524286,22788393)]
set_option maxRecDepth 250000 in
theorem b408 : Good 213908688 r408 := certifyBlock 213908688 524286 24301 22735544 r408 (by decide) e407 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e408 : F 214432974 = 22788393 := b408 (524286,22788393) (by decide)

def r409 : List (ℕ × ℕ) := [(524286,22841022)]
set_option maxRecDepth 250000 in
theorem b409 : Good 214432974 r409 := certifyBlock 214432974 524286 24301 22788393 r409 (by decide) e408 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e409 : F 214957260 = 22841022 := b409 (524286,22841022) (by decide)

def r410 : List (ℕ × ℕ) := [(524286,22893811)]
set_option maxRecDepth 250000 in
theorem b410 : Good 214957260 r410 := certifyBlock 214957260 524286 24301 22841022 r410 (by decide) e409 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e410 : F 215481546 = 22893811 := b410 (524286,22893811) (by decide)

def r411 : List (ℕ × ℕ) := [(524286,22946474)]
set_option maxRecDepth 250000 in
theorem b411 : Good 215481546 r411 := certifyBlock 215481546 524286 24301 22893811 r411 (by decide) e410 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e411 : F 216005832 = 22946474 := b411 (524286,22946474) (by decide)

def r412 : List (ℕ × ℕ) := [(524286,22999118)]
set_option maxRecDepth 250000 in
theorem b412 : Good 216005832 r412 := certifyBlock 216005832 524286 24301 22946474 r412 (by decide) e411 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e412 : F 216530118 = 22999118 := b412 (524286,22999118) (by decide)

def r413 : List (ℕ × ℕ) := [(445828,23043839),(524286,23051757)]
set_option maxRecDepth 250000 in
theorem b413 : Good 216530118 r413 := certifyBlock 216530118 524286 24301 22999118 r413 (by decide) e412 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e413 : F 217054404 = 23051757 := b413 (524286,23051757) (by decide)

def r414 : List (ℕ × ℕ) := [(524286,23104580)]
set_option maxRecDepth 250000 in
theorem b414 : Good 217054404 r414 := certifyBlock 217054404 524286 24301 23051757 r414 (by decide) e413 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e414 : F 217578690 = 23104580 := b414 (524286,23104580) (by decide)

def r415 : List (ℕ × ℕ) := [(524286,23157169)]
set_option maxRecDepth 250000 in
theorem b415 : Good 217578690 r415 := certifyBlock 217578690 524286 24301 23104580 r415 (by decide) e414 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e415 : F 218102976 = 23157169 := b415 (524286,23157169) (by decide)

def r416 : List (ℕ × ℕ) := [(524286,23209911)]
set_option maxRecDepth 250000 in
theorem b416 : Good 218102976 r416 := certifyBlock 218102976 524286 24301 23157169 r416 (by decide) e415 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e416 : F 218627262 = 23209911 := b416 (524286,23209911) (by decide)

def r417 : List (ℕ × ℕ) := [(524286,23262591)]
set_option maxRecDepth 250000 in
theorem b417 : Good 218627262 r417 := certifyBlock 218627262 524286 24301 23209911 r417 (by decide) e416 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e417 : F 219151548 = 23262591 := b417 (524286,23262591) (by decide)

def r418 : List (ℕ × ℕ) := [(524286,23315343)]
set_option maxRecDepth 250000 in
theorem b418 : Good 219151548 r418 := certifyBlock 219151548 524286 24301 23262591 r418 (by decide) e417 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e418 : F 219675834 = 23315343 := b418 (524286,23315343) (by decide)

def r419 : List (ℕ × ℕ) := [(524286,23367958)]
set_option maxRecDepth 250000 in
theorem b419 : Good 219675834 r419 := certifyBlock 219675834 524286 24301 23315343 r419 (by decide) e418 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e419 : F 220200120 = 23367958 := b419 (524286,23367958) (by decide)

def r420 : List (ℕ × ℕ) := [(524286,23420839)]
set_option maxRecDepth 250000 in
theorem b420 : Good 220200120 r420 := certifyBlock 220200120 524286 24301 23367958 r420 (by decide) e419 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e420 : F 220724406 = 23420839 := b420 (524286,23420839) (by decide)

def r421 : List (ℕ × ℕ) := [(344036,23455428),(524286,23473524)]
set_option maxRecDepth 250000 in
theorem b421 : Good 220724406 r421 := certifyBlock 220724406 524286 24301 23420839 r421 (by decide) e420 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e421 : F 221248692 = 23473524 := b421 (524286,23473524) (by decide)

def r422 : List (ℕ × ℕ) := [(524286,23526455)]
set_option maxRecDepth 250000 in
theorem b422 : Good 221248692 r422 := certifyBlock 221248692 524286 24301 23473524 r422 (by decide) e421 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e422 : F 221772978 = 23526455 := b422 (524286,23526455) (by decide)

def r423 : List (ℕ × ℕ) := [(524286,23578982)]
set_option maxRecDepth 250000 in
theorem b423 : Good 221772978 r423 := certifyBlock 221772978 524286 24301 23526455 r423 (by decide) e422 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e423 : F 222297264 = 23578982 := b423 (524286,23578982) (by decide)

def r424 : List (ℕ × ℕ) := [(524286,23631516)]
set_option maxRecDepth 250000 in
theorem b424 : Good 222297264 r424 := certifyBlock 222297264 524286 24301 23578982 r424 (by decide) e423 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e424 : F 222821550 = 23631516 := b424 (524286,23631516) (by decide)

def r425 : List (ℕ × ℕ) := [(524286,23684204)]
set_option maxRecDepth 250000 in
theorem b425 : Good 222821550 r425 := certifyBlock 222821550 524286 24301 23631516 r425 (by decide) e424 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e425 : F 223345836 = 23684204 := b425 (524286,23684204) (by decide)

def r426 : List (ℕ × ℕ) := [(524286,23736931)]
set_option maxRecDepth 250000 in
theorem b426 : Good 223345836 r426 := certifyBlock 223345836 524286 24301 23684204 r426 (by decide) e425 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e426 : F 223870122 = 23736931 := b426 (524286,23736931) (by decide)

def r427 : List (ℕ × ℕ) := [(524286,23789477)]
set_option maxRecDepth 250000 in
theorem b427 : Good 223870122 r427 := certifyBlock 223870122 524286 24301 23736931 r427 (by decide) e426 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e427 : F 224394408 = 23789477 := b427 (524286,23789477) (by decide)

def r428 : List (ℕ × ℕ) := [(524286,23842196)]
set_option maxRecDepth 250000 in
theorem b428 : Good 224394408 r428 := certifyBlock 224394408 524286 24301 23789477 r428 (by decide) e427 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e428 : F 224918694 = 23842196 := b428 (524286,23842196) (by decide)

def r429 : List (ℕ × ℕ) := [(59843,23848170),(524286,23894672)]
set_option maxRecDepth 250000 in
theorem b429 : Good 224918694 r429 := certifyBlock 224918694 524286 24301 23842196 r429 (by decide) e428 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e429 : F 225442980 = 23894672 := b429 (524286,23894672) (by decide)

def r430 : List (ℕ × ℕ) := [(524286,23947370)]
set_option maxRecDepth 250000 in
theorem b430 : Good 225442980 r430 := certifyBlock 225442980 524286 24301 23894672 r430 (by decide) e429 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e430 : F 225967266 = 23947370 := b430 (524286,23947370) (by decide)

def r431 : List (ℕ × ℕ) := [(524286,23999927)]
set_option maxRecDepth 250000 in
theorem b431 : Good 225967266 r431 := certifyBlock 225967266 524286 24301 23947370 r431 (by decide) e430 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e431 : F 226491552 = 23999927 := b431 (524286,23999927) (by decide)

def r432 : List (ℕ × ℕ) := [(524286,24052598)]
set_option maxRecDepth 250000 in
theorem b432 : Good 226491552 r432 := certifyBlock 226491552 524286 24301 23999927 r432 (by decide) e431 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e432 : F 227015838 = 24052598 := b432 (524286,24052598) (by decide)

def r433 : List (ℕ × ℕ) := [(524286,24105104)]
set_option maxRecDepth 250000 in
theorem b433 : Good 227015838 r433 := certifyBlock 227015838 524286 24301 24052598 r433 (by decide) e432 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e433 : F 227540124 = 24105104 := b433 (524286,24105104) (by decide)

def r434 : List (ℕ × ℕ) := [(524286,24157844)]
set_option maxRecDepth 250000 in
theorem b434 : Good 227540124 r434 := certifyBlock 227540124 524286 24301 24105104 r434 (by decide) e433 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e434 : F 228064410 = 24157844 := b434 (524286,24157844) (by decide)

def r435 : List (ℕ × ℕ) := [(524286,24210504)]
set_option maxRecDepth 250000 in
theorem b435 : Good 228064410 r435 := certifyBlock 228064410 524286 24301 24157844 r435 (by decide) e434 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e435 : F 228588696 = 24210504 := b435 (524286,24210504) (by decide)

def r436 : List (ℕ × ℕ) := [(120890,24222530),(524286,24262978)]
set_option maxRecDepth 250000 in
theorem b436 : Good 228588696 r436 := certifyBlock 228588696 524286 24301 24210504 r436 (by decide) e435 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e436 : F 229112982 = 24262978 := b436 (524286,24262978) (by decide)

def r437 : List (ℕ × ℕ) := [(524286,24315531)]
set_option maxRecDepth 250000 in
theorem b437 : Good 229112982 r437 := certifyBlock 229112982 524286 24301 24262978 r437 (by decide) e436 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e437 : F 229637268 = 24315531 := b437 (524286,24315531) (by decide)

def r438 : List (ℕ × ℕ) := [(524286,24368031)]
set_option maxRecDepth 250000 in
theorem b438 : Good 229637268 r438 := certifyBlock 229637268 524286 24301 24315531 r438 (by decide) e437 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e438 : F 230161554 = 24368031 := b438 (524286,24368031) (by decide)

def r439 : List (ℕ × ℕ) := [(524286,24420585)]
set_option maxRecDepth 250000 in
theorem b439 : Good 230161554 r439 := certifyBlock 230161554 524286 24301 24368031 r439 (by decide) e438 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e439 : F 230685840 = 24420585 := b439 (524286,24420585) (by decide)

def r440 : List (ℕ × ℕ) := [(524286,24473081)]
set_option maxRecDepth 250000 in
theorem b440 : Good 230685840 r440 := certifyBlock 230685840 524286 24301 24420585 r440 (by decide) e439 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e440 : F 231210126 = 24473081 := b440 (524286,24473081) (by decide)

def r441 : List (ℕ × ℕ) := [(524286,24525792)]
set_option maxRecDepth 250000 in
theorem b441 : Good 231210126 r441 := certifyBlock 231210126 524286 24301 24473081 r441 (by decide) e440 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e441 : F 231734412 = 24525792 := b441 (524286,24525792) (by decide)

def r442 : List (ℕ × ℕ) := [(524286,24578379)]
set_option maxRecDepth 250000 in
theorem b442 : Good 231734412 r442 := certifyBlock 231734412 524286 24301 24525792 r442 (by decide) e441 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e442 : F 232258698 = 24578379 := b442 (524286,24578379) (by decide)

def r443 : List (ℕ × ℕ) := [(7308,24579085),(524286,24630835)]
set_option maxRecDepth 250000 in
theorem b443 : Good 232258698 r443 := certifyBlock 232258698 524286 24301 24578379 r443 (by decide) e442 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e443 : F 232782984 = 24630835 := b443 (524286,24630835) (by decide)

def r444 : List (ℕ × ℕ) := [(524286,24683507)]
set_option maxRecDepth 250000 in
theorem b444 : Good 232782984 r444 := certifyBlock 232782984 524286 24301 24630835 r444 (by decide) e443 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e444 : F 233307270 = 24683507 := b444 (524286,24683507) (by decide)

def r445 : List (ℕ × ℕ) := [(524286,24736097)]
set_option maxRecDepth 250000 in
theorem b445 : Good 233307270 r445 := certifyBlock 233307270 524286 24301 24683507 r445 (by decide) e444 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e445 : F 233831556 = 24736097 := b445 (524286,24736097) (by decide)

def r446 : List (ℕ × ℕ) := [(524286,24788656)]
set_option maxRecDepth 250000 in
theorem b446 : Good 233831556 r446 := certifyBlock 233831556 524286 24301 24736097 r446 (by decide) e445 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e446 : F 234355842 = 24788656 := b446 (524286,24788656) (by decide)

def r447 : List (ℕ × ℕ) := [(524286,24841029)]
set_option maxRecDepth 250000 in
theorem b447 : Good 234355842 r447 := certifyBlock 234355842 524286 24301 24788656 r447 (by decide) e446 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e447 : F 234880128 = 24841029 := b447 (524286,24841029) (by decide)

def r448 : List (ℕ × ℕ) := [(524286,24893597)]
set_option maxRecDepth 250000 in
theorem b448 : Good 234880128 r448 := certifyBlock 234880128 524286 24301 24841029 r448 (by decide) e447 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e448 : F 235404414 = 24893597 := b448 (524286,24893597) (by decide)

def r449 : List (ℕ × ℕ) := [(248865,24918558),(524286,24946114)]
set_option maxRecDepth 250000 in
theorem b449 : Good 235404414 r449 := certifyBlock 235404414 524286 24301 24893597 r449 (by decide) e448 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e449 : F 235928700 = 24946114 := b449 (524286,24946114) (by decide)

def r450 : List (ℕ × ℕ) := [(524286,24998512)]
set_option maxRecDepth 250000 in
theorem b450 : Good 235928700 r450 := certifyBlock 235928700 524286 24301 24946114 r450 (by decide) e449 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e450 : F 236452986 = 24998512 := b450 (524286,24998512) (by decide)

def r451 : List (ℕ × ℕ) := [(524286,25050883)]
set_option maxRecDepth 250000 in
theorem b451 : Good 236452986 r451 := certifyBlock 236452986 524286 24301 24998512 r451 (by decide) e450 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e451 : F 236977272 = 25050883 := b451 (524286,25050883) (by decide)

def r452 : List (ℕ × ℕ) := [(524286,25103296)]
set_option maxRecDepth 250000 in
theorem b452 : Good 236977272 r452 := certifyBlock 236977272 524286 24301 25050883 r452 (by decide) e451 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e452 : F 237501558 = 25103296 := b452 (524286,25103296) (by decide)

def r453 : List (ℕ × ℕ) := [(524286,25155759)]
set_option maxRecDepth 250000 in
theorem b453 : Good 237501558 r453 := certifyBlock 237501558 524286 24301 25103296 r453 (by decide) e452 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e453 : F 238025844 = 25155759 := b453 (524286,25155759) (by decide)

def r454 : List (ℕ × ℕ) := [(524286,25208282)]
set_option maxRecDepth 250000 in
theorem b454 : Good 238025844 r454 := certifyBlock 238025844 524286 24301 25155759 r454 (by decide) e453 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e454 : F 238550130 = 25208282 := b454 (524286,25208282) (by decide)

def r455 : List (ℕ × ℕ) := [(328142,25241231),(524286,25260942)]
set_option maxRecDepth 250000 in
theorem b455 : Good 238550130 r455 := certifyBlock 238550130 524286 24301 25208282 r455 (by decide) e454 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e455 : F 239074416 = 25260942 := b455 (524286,25260942) (by decide)

def r456 : List (ℕ × ℕ) := [(524286,25313454)]
set_option maxRecDepth 250000 in
theorem b456 : Good 239074416 r456 := certifyBlock 239074416 524286 24301 25260942 r456 (by decide) e455 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e456 : F 239598702 = 25313454 := b456 (524286,25313454) (by decide)

def r457 : List (ℕ × ℕ) := [(524286,25366097)]
set_option maxRecDepth 250000 in
theorem b457 : Good 239598702 r457 := certifyBlock 239598702 524286 24301 25313454 r457 (by decide) e456 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e457 : F 240122988 = 25366097 := b457 (524286,25366097) (by decide)

def r458 : List (ℕ × ℕ) := [(524286,25418472)]
set_option maxRecDepth 250000 in
theorem b458 : Good 240122988 r458 := certifyBlock 240122988 524286 24301 25366097 r458 (by decide) e457 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e458 : F 240647274 = 25418472 := b458 (524286,25418472) (by decide)

def r459 : List (ℕ × ℕ) := [(524286,25470849)]
set_option maxRecDepth 250000 in
theorem b459 : Good 240647274 r459 := certifyBlock 240647274 524286 24301 25418472 r459 (by decide) e458 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e459 : F 241171560 = 25470849 := b459 (524286,25470849) (by decide)

def r460 : List (ℕ × ℕ) := [(524286,25523299)]
set_option maxRecDepth 250000 in
theorem b460 : Good 241171560 r460 := certifyBlock 241171560 524286 24301 25470849 r460 (by decide) e459 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e460 : F 241695846 = 25523299 := b460 (524286,25523299) (by decide)

def r461 : List (ℕ × ℕ) := [(247820,25548053),(524286,25575789)]
set_option maxRecDepth 250000 in
theorem b461 : Good 241695846 r461 := certifyBlock 241695846 524286 24301 25523299 r461 (by decide) e460 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e461 : F 242220132 = 25575789 := b461 (524286,25575789) (by decide)

def r462 : List (ℕ × ℕ) := [(524286,25628168)]
set_option maxRecDepth 250000 in
theorem b462 : Good 242220132 r462 := certifyBlock 242220132 524286 24301 25575789 r462 (by decide) e461 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e462 : F 242744418 = 25628168 := b462 (524286,25628168) (by decide)

def r463 : List (ℕ × ℕ) := [(524286,25680622)]
set_option maxRecDepth 250000 in
theorem b463 : Good 242744418 r463 := certifyBlock 242744418 524286 24301 25628168 r463 (by decide) e462 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e463 : F 243268704 = 25680622 := b463 (524286,25680622) (by decide)

def r464 : List (ℕ × ℕ) := [(524286,25732967)]
set_option maxRecDepth 250000 in
theorem b464 : Good 243268704 r464 := certifyBlock 243268704 524286 24301 25680622 r464 (by decide) e463 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e464 : F 243792990 = 25732967 := b464 (524286,25732967) (by decide)

def r465 : List (ℕ × ℕ) := [(524286,25785334)]
set_option maxRecDepth 250000 in
theorem b465 : Good 243792990 r465 := certifyBlock 243792990 524286 24301 25732967 r465 (by decide) e464 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e465 : F 244317276 = 25785334 := b465 (524286,25785334) (by decide)

def r466 : List (ℕ × ℕ) := [(524286,25837723)]
set_option maxRecDepth 250000 in
theorem b466 : Good 244317276 r466 := certifyBlock 244317276 524286 24301 25785334 r466 (by decide) e465 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e466 : F 244841562 = 25837723 := b466 (524286,25837723) (by decide)

def r467 : List (ℕ × ℕ) := [(16913,25839438),(524286,25890203)]
set_option maxRecDepth 250000 in
theorem b467 : Good 244841562 r467 := certifyBlock 244841562 524286 24301 25837723 r467 (by decide) e466 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e467 : F 245365848 = 25890203 := b467 (524286,25890203) (by decide)

def r468 : List (ℕ × ℕ) := [(524286,25942593)]
set_option maxRecDepth 250000 in
theorem b468 : Good 245365848 r468 := certifyBlock 245365848 524286 24301 25890203 r468 (by decide) e467 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e468 : F 245890134 = 25942593 := b468 (524286,25942593) (by decide)

def r469 : List (ℕ × ℕ) := [(524286,25994966)]
set_option maxRecDepth 250000 in
theorem b469 : Good 245890134 r469 := certifyBlock 245890134 524286 24301 25942593 r469 (by decide) e468 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e469 : F 246414420 = 25994966 := b469 (524286,25994966) (by decide)

def r470 : List (ℕ × ℕ) := [(524286,26047351)]
set_option maxRecDepth 250000 in
theorem b470 : Good 246414420 r470 := certifyBlock 246414420 524286 24301 25994966 r470 (by decide) e469 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e470 : F 246938706 = 26047351 := b470 (524286,26047351) (by decide)

def r471 : List (ℕ × ℕ) := [(524286,26099715)]
set_option maxRecDepth 250000 in
theorem b471 : Good 246938706 r471 := certifyBlock 246938706 524286 24301 26047351 r471 (by decide) e470 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e471 : F 247462992 = 26099715 := b471 (524286,26099715) (by decide)

def r472 : List (ℕ × ℕ) := [(163640,26116132),(524286,26152263)]
set_option maxRecDepth 250000 in
theorem b472 : Good 247462992 r472 := certifyBlock 247462992 524286 24301 26099715 r472 (by decide) e471 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e472 : F 247987278 = 26152263 := b472 (524286,26152263) (by decide)

def r473 : List (ℕ × ℕ) := [(524286,26204602)]
set_option maxRecDepth 250000 in
theorem b473 : Good 247987278 r473 := certifyBlock 247987278 524286 24301 26152263 r473 (by decide) e472 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e473 : F 248511564 = 26204602 := b473 (524286,26204602) (by decide)

def r474 : List (ℕ × ℕ) := [(524286,26256941)]
set_option maxRecDepth 250000 in
theorem b474 : Good 248511564 r474 := certifyBlock 248511564 524286 24301 26204602 r474 (by decide) e473 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e474 : F 249035850 = 26256941 := b474 (524286,26256941) (by decide)

def r475 : List (ℕ × ℕ) := [(524286,26309266)]
set_option maxRecDepth 250000 in
theorem b475 : Good 249035850 r475 := certifyBlock 249035850 524286 24301 26256941 r475 (by decide) e474 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e475 : F 249560136 = 26309266 := b475 (524286,26309266) (by decide)

def r476 : List (ℕ × ℕ) := [(524286,26361513)]
set_option maxRecDepth 250000 in
theorem b476 : Good 249560136 r476 := certifyBlock 249560136 524286 24301 26309266 r476 (by decide) e475 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e476 : F 250084422 = 26361513 := b476 (524286,26361513) (by decide)

def r477 : List (ℕ × ℕ) := [(170803,26378667),(524286,26413873)]
set_option maxRecDepth 250000 in
theorem b477 : Good 250084422 r477 := certifyBlock 250084422 524286 24301 26361513 r477 (by decide) e476 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e477 : F 250608708 = 26413873 := b477 (524286,26413873) (by decide)

def r478 : List (ℕ × ℕ) := [(524286,26466022)]
set_option maxRecDepth 250000 in
theorem b478 : Good 250608708 r478 := certifyBlock 250608708 524286 24301 26413873 r478 (by decide) e477 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e478 : F 251132994 = 26466022 := b478 (524286,26466022) (by decide)

def r479 : List (ℕ × ℕ) := [(524286,26518219)]
set_option maxRecDepth 250000 in
theorem b479 : Good 251132994 r479 := certifyBlock 251132994 524286 24301 26466022 r479 (by decide) e478 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e479 : F 251657280 = 26518219 := b479 (524286,26518219) (by decide)

def r480 : List (ℕ × ℕ) := [(524286,26570586)]
set_option maxRecDepth 250000 in
theorem b480 : Good 251657280 r480 := certifyBlock 251657280 524286 24301 26518219 r480 (by decide) e479 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e480 : F 252181566 = 26570586 := b480 (524286,26570586) (by decide)

def r481 : List (ℕ × ℕ) := [(524286,26622712)]
set_option maxRecDepth 250000 in
theorem b481 : Good 252181566 r481 := certifyBlock 252181566 524286 24301 26570586 r481 (by decide) e480 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e481 : F 252705852 = 26622712 := b481 (524286,26622712) (by decide)

def r482 : List (ℕ × ℕ) := [(43456,26627105),(524286,26675096)]
set_option maxRecDepth 250000 in
theorem b482 : Good 252705852 r482 := certifyBlock 252705852 524286 24301 26622712 r482 (by decide) e481 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e482 : F 253230138 = 26675096 := b482 (524286,26675096) (by decide)

def r483 : List (ℕ × ℕ) := [(524286,26727315)]
set_option maxRecDepth 250000 in
theorem b483 : Good 253230138 r483 := certifyBlock 253230138 524286 24301 26675096 r483 (by decide) e482 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e483 : F 253754424 = 26727315 := b483 (524286,26727315) (by decide)

def r484 : List (ℕ × ℕ) := [(524286,26779660)]
set_option maxRecDepth 250000 in
theorem b484 : Good 253754424 r484 := certifyBlock 253754424 524286 24301 26727315 r484 (by decide) e483 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e484 : F 254278710 = 26779660 := b484 (524286,26779660) (by decide)

def r485 : List (ℕ × ℕ) := [(524286,26832077)]
set_option maxRecDepth 250000 in
theorem b485 : Good 254278710 r485 := certifyBlock 254278710 524286 24301 26779660 r485 (by decide) e484 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e485 : F 254802996 = 26832077 := b485 (524286,26832077) (by decide)

def r486 : List (ℕ × ℕ) := [(306473,26862445),(524286,26884158)]
set_option maxRecDepth 250000 in
theorem b486 : Good 254802996 r486 := certifyBlock 254802996 524286 24301 26832077 r486 (by decide) e485 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e486 : F 255327282 = 26884158 := b486 (524286,26884158) (by decide)

def r487 : List (ℕ × ℕ) := [(524286,26936190)]
set_option maxRecDepth 250000 in
theorem b487 : Good 255327282 r487 := certifyBlock 255327282 524286 24301 26884158 r487 (by decide) e486 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e487 : F 255851568 = 26936190 := b487 (524286,26936190) (by decide)

def r488 : List (ℕ × ℕ) := [(524286,26988612)]
set_option maxRecDepth 250000 in
theorem b488 : Good 255851568 r488 := certifyBlock 255851568 524286 24301 26936190 r488 (by decide) e487 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e488 : F 256375854 = 26988612 := b488 (524286,26988612) (by decide)

def r489 : List (ℕ × ℕ) := [(524286,27040828)]
set_option maxRecDepth 250000 in
theorem b489 : Good 256375854 r489 := certifyBlock 256375854 524286 24301 26988612 r489 (by decide) e488 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e489 : F 256900140 = 27040828 := b489 (524286,27040828) (by decide)

def r490 : List (ℕ × ℕ) := [(445059,27085051),(524286,27092951)]
set_option maxRecDepth 250000 in
theorem b490 : Good 256900140 r490 := certifyBlock 256900140 524286 24301 27040828 r490 (by decide) e489 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e490 : F 257424426 = 27092951 := b490 (524286,27092951) (by decide)

def r491 : List (ℕ × ℕ) := [(524286,27145156)]
set_option maxRecDepth 250000 in
theorem b491 : Good 257424426 r491 := certifyBlock 257424426 524286 24301 27092951 r491 (by decide) e490 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e491 : F 257948712 = 27145156 := b491 (524286,27145156) (by decide)

def r492 : List (ℕ × ℕ) := [(524286,27197621)]
set_option maxRecDepth 250000 in
theorem b492 : Good 257948712 r492 := certifyBlock 257948712 524286 24301 27145156 r492 (by decide) e491 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e492 : F 258472998 = 27197621 := b492 (524286,27197621) (by decide)

def r493 : List (ℕ × ℕ) := [(524286,27250000)]
set_option maxRecDepth 250000 in
theorem b493 : Good 258472998 r493 := certifyBlock 258472998 524286 24301 27197621 r493 (by decide) e492 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e493 : F 258997284 = 27250000 := b493 (524286,27250000) (by decide)

def r494 : List (ℕ × ℕ) := [(462672,27296079),(524286,27302248)]
set_option maxRecDepth 250000 in
theorem b494 : Good 258997284 r494 := certifyBlock 258997284 524286 24301 27250000 r494 (by decide) e493 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e494 : F 259521570 = 27302248 := b494 (524286,27302248) (by decide)

def r495 : List (ℕ × ℕ) := [(524286,27354564)]
set_option maxRecDepth 250000 in
theorem b495 : Good 259521570 r495 := certifyBlock 259521570 524286 24301 27302248 r495 (by decide) e494 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e495 : F 260045856 = 27354564 := b495 (524286,27354564) (by decide)

def r496 : List (ℕ × ℕ) := [(524286,27406617)]
set_option maxRecDepth 250000 in
theorem b496 : Good 260045856 r496 := certifyBlock 260045856 524286 24301 27354564 r496 (by decide) e495 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e496 : F 260570142 = 27406617 := b496 (524286,27406617) (by decide)

def r497 : List (ℕ × ℕ) := [(524286,27458822)]
set_option maxRecDepth 250000 in
theorem b497 : Good 260570142 r497 := certifyBlock 260570142 524286 24301 27406617 r497 (by decide) e496 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e497 : F 261094428 = 27458822 := b497 (524286,27458822) (by decide)

def r498 : List (ℕ × ℕ) := [(370294,27495772),(524286,27511187)]
set_option maxRecDepth 250000 in
theorem b498 : Good 261094428 r498 := certifyBlock 261094428 524286 24301 27458822 r498 (by decide) e497 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e498 : F 261618714 = 27511187 := b498 (524286,27511187) (by decide)

def r499 : List (ℕ × ℕ) := [(524286,27563360)]
set_option maxRecDepth 250000 in
theorem b499 : Good 261618714 r499 := certifyBlock 261618714 524286 24301 27511187 r499 (by decide) e498 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e499 : F 262143000 = 27563360 := b499 (524286,27563360) (by decide)

def r500 : List (ℕ × ℕ) := [(524286,27615626)]
set_option maxRecDepth 250000 in
theorem b500 : Good 262143000 r500 := certifyBlock 262143000 524286 24301 27563360 r500 (by decide) e499 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e500 : F 262667286 = 27615626 := b500 (524286,27615626) (by decide)

def r501 : List (ℕ × ℕ) := [(524286,27667739)]
set_option maxRecDepth 250000 in
theorem b501 : Good 262667286 r501 := certifyBlock 262667286 524286 24301 27615626 r501 (by decide) e500 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e501 : F 263191572 = 27667739 := b501 (524286,27667739) (by decide)

def r502 : List (ℕ × ℕ) := [(170233,27684764),(524286,27720044)]
set_option maxRecDepth 250000 in
theorem b502 : Good 263191572 r502 := certifyBlock 263191572 524286 24301 27667739 r502 (by decide) e501 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e502 : F 263715858 = 27720044 := b502 (524286,27720044) (by decide)

def r503 : List (ℕ × ℕ) := [(524286,27772359)]
set_option maxRecDepth 250000 in
theorem b503 : Good 263715858 r503 := certifyBlock 263715858 524286 24301 27720044 r503 (by decide) e502 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e503 : F 264240144 = 27772359 := b503 (524286,27772359) (by decide)

def r504 : List (ℕ × ℕ) := [(524286,27824498)]
set_option maxRecDepth 250000 in
theorem b504 : Good 264240144 r504 := certifyBlock 264240144 524286 24301 27772359 r504 (by decide) e503 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e504 : F 264764430 = 27824498 := b504 (524286,27824498) (by decide)

def r505 : List (ℕ × ℕ) := [(392799,27863723),(524286,27876806)]
set_option maxRecDepth 250000 in
theorem b505 : Good 264764430 r505 := certifyBlock 264764430 524286 24301 27824498 r505 (by decide) e504 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e505 : F 265288716 = 27876806 := b505 (524286,27876806) (by decide)

def r506 : List (ℕ × ℕ) := [(524286,27928876)]
set_option maxRecDepth 250000 in
theorem b506 : Good 265288716 r506 := certifyBlock 265288716 524286 24301 27876806 r506 (by decide) e505 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e506 : F 265813002 = 27928876 := b506 (524286,27928876) (by decide)

def r507 : List (ℕ × ℕ) := [(524286,27981043)]
set_option maxRecDepth 250000 in
theorem b507 : Good 265813002 r507 := certifyBlock 265813002 524286 24301 27928876 r507 (by decide) e506 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e507 : F 266337288 = 27981043 := b507 (524286,27981043) (by decide)

def r508 : List (ℕ × ℕ) := [(520052,28032802),(524286,28033198)]
set_option maxRecDepth 250000 in
theorem b508 : Good 266337288 r508 := certifyBlock 266337288 524286 24301 27981043 r508 (by decide) e507 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e508 : F 266861574 = 28033198 := b508 (524286,28033198) (by decide)

def r509 : List (ℕ × ℕ) := [(524286,28085393)]
set_option maxRecDepth 250000 in
theorem b509 : Good 266861574 r509 := certifyBlock 266861574 524286 24301 28033198 r509 (by decide) e508 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e509 : F 267385860 = 28085393 := b509 (524286,28085393) (by decide)

def r510 : List (ℕ × ℕ) := [(524286,28137686)]
set_option maxRecDepth 250000 in
theorem b510 : Good 267385860 r510 := certifyBlock 267385860 524286 24301 28085393 r510 (by decide) e509 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e510 : F 267910146 = 28137686 := b510 (524286,28137686) (by decide)

def r511 : List (ℕ × ℕ) := [(524286,28189951)]
set_option maxRecDepth 250000 in
theorem b511 : Good 267910146 r511 := certifyBlock 267910146 524286 24301 28137686 r511 (by decide) e510 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e511 : F 268434432 = 28189951 := b511 (524286,28189951) (by decide)

def r512 : List (ℕ × ℕ) := [(29158,28192873),(524286,28242150)]
set_option maxRecDepth 250000 in
theorem b512 : Good 268434432 r512 := certifyBlock 268434432 524286 24301 28189951 r512 (by decide) e511 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e512 : F 268958718 = 28242150 := b512 (524286,28242150) (by decide)

def r513 : List (ℕ × ℕ) := [(524286,28294194)]
set_option maxRecDepth 250000 in
theorem b513 : Good 268958718 r513 := certifyBlock 268958718 524286 24301 28242150 r513 (by decide) e512 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e513 : F 269483004 = 28294194 := b513 (524286,28294194) (by decide)

def r514 : List (ℕ × ℕ) := [(501261,28344140),(524286,28346385)]
set_option maxRecDepth 250000 in
theorem b514 : Good 269483004 r514 := certifyBlock 269483004 524286 24301 28294194 r514 (by decide) e513 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e514 : F 270007290 = 28346385 := b514 (524286,28346385) (by decide)

def r515 : List (ℕ × ℕ) := [(524286,28398589)]
set_option maxRecDepth 250000 in
theorem b515 : Good 270007290 r515 := certifyBlock 270007290 524286 24301 28346385 r515 (by decide) e514 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e515 : F 270531576 = 28398589 := b515 (524286,28398589) (by decide)

def r516 : List (ℕ × ℕ) := [(524286,28450592)]
set_option maxRecDepth 250000 in
theorem b516 : Good 270531576 r516 := certifyBlock 270531576 524286 24301 28398589 r516 (by decide) e515 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e516 : F 271055862 = 28450592 := b516 (524286,28450592) (by decide)

def r517 : List (ℕ × ℕ) := [(365439,28486880),(524286,28502671)]
set_option maxRecDepth 250000 in
theorem b517 : Good 271055862 r517 := certifyBlock 271055862 524286 24301 28450592 r517 (by decide) e516 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e517 : F 271580148 = 28502671 := b517 (524286,28502671) (by decide)

def r518 : List (ℕ × ℕ) := [(524286,28554706)]
set_option maxRecDepth 250000 in
theorem b518 : Good 271580148 r518 := certifyBlock 271580148 524286 24301 28502671 r518 (by decide) e517 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e518 : F 272104434 = 28554706 := b518 (524286,28554706) (by decide)

def r519 : List (ℕ × ℕ) := [(524286,28606778)]
set_option maxRecDepth 250000 in
theorem b519 : Good 272104434 r519 := certifyBlock 272104434 524286 24301 28554706 r519 (by decide) e518 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e519 : F 272628720 = 28606778 := b519 (524286,28606778) (by decide)

def r520 : List (ℕ × ℕ) := [(148611,28621503),(524286,28658896)]
set_option maxRecDepth 250000 in
theorem b520 : Good 272628720 r520 := certifyBlock 272628720 524286 24301 28606778 r520 (by decide) e519 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e520 : F 273153006 = 28658896 := b520 (524286,28658896) (by decide)

def r521 : List (ℕ × ℕ) := [(524286,28711089)]
set_option maxRecDepth 250000 in
theorem b521 : Good 273153006 r521 := certifyBlock 273153006 524286 24301 28658896 r521 (by decide) e520 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e521 : F 273677292 = 28711089 := b521 (524286,28711089) (by decide)

def r522 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244)]
set_option maxRecDepth 250000 in
theorem b522 : Good 273677292 r522 := certifyBlock 273677292 524286 24301 28711089 r522 (by decide) e521 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e522 : F 274201578 = 28763244 := b522 (524286,28763244) (by decide)

def r523 : List (ℕ × ℕ) := [(524286,28815351)]
set_option maxRecDepth 250000 in
theorem b523 : Good 274201578 r523 := certifyBlock 274201578 524286 24301 28763244 r523 (by decide) e522 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e523 : F 274725864 = 28815351 := b523 (524286,28815351) (by decide)

def r524 : List (ℕ × ℕ) := [(524286,28867608)]
set_option maxRecDepth 250000 in
theorem b524 : Good 274725864 r524 := certifyBlock 274725864 524286 24301 28815351 r524 (by decide) e523 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e524 : F 275250150 = 28867608 := b524 (524286,28867608) (by decide)

def r525 : List (ℕ × ℕ) := [(15355,28869152),(524286,28919775)]
set_option maxRecDepth 250000 in
theorem b525 : Good 275250150 r525 := certifyBlock 275250150 524286 24301 28867608 r525 (by decide) e524 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e525 : F 275774436 = 28919775 := b525 (524286,28919775) (by decide)

def r526 : List (ℕ × ℕ) := [(524286,28971961)]
set_option maxRecDepth 250000 in
theorem b526 : Good 275774436 r526 := certifyBlock 275774436 524286 24301 28919775 r526 (by decide) e525 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e526 : F 276298722 = 28971961 := b526 (524286,28971961) (by decide)

def r527 : List (ℕ × ℕ) := [(110193,28982951),(524286,29024185)]
set_option maxRecDepth 250000 in
theorem b527 : Good 276298722 r527 := certifyBlock 276298722 524286 24301 28971961 r527 (by decide) e526 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e527 : F 276823008 = 29024185 := b527 (524286,29024185) (by decide)

def r528 : List (ℕ × ℕ) := [(524286,29076087)]
set_option maxRecDepth 250000 in
theorem b528 : Good 276823008 r528 := certifyBlock 276823008 524286 24301 29024185 r528 (by decide) e527 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e528 : F 277347294 = 29076087 := b528 (524286,29076087) (by decide)

def r529 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223)]
set_option maxRecDepth 250000 in
theorem b529 : Good 277347294 r529 := certifyBlock 277347294 524286 24301 29076087 r529 (by decide) e528 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e529 : F 277871580 = 29128223 := b529 (524286,29128223) (by decide)

def r530 : List (ℕ × ℕ) := [(524286,29180250)]
set_option maxRecDepth 250000 in
theorem b530 : Good 277871580 r530 := certifyBlock 277871580 524286 24301 29128223 r530 (by decide) e529 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e530 : F 278395866 = 29180250 := b530 (524286,29180250) (by decide)

def r531 : List (ℕ × ℕ) := [(113708,29191500),(524286,29232250)]
set_option maxRecDepth 250000 in
theorem b531 : Good 278395866 r531 := certifyBlock 278395866 524286 24301 29180250 r531 (by decide) e530 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e531 : F 278920152 = 29232250 := b531 (524286,29232250) (by decide)

def r532 : List (ℕ × ℕ) := [(524286,29284427)]
set_option maxRecDepth 250000 in
theorem b532 : Good 278920152 r532 := certifyBlock 278920152 524286 24301 29232250 r532 (by decide) e531 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e532 : F 279444438 = 29284427 := b532 (524286,29284427) (by decide)

def r533 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371)]
set_option maxRecDepth 250000 in
theorem b533 : Good 279444438 r533 := certifyBlock 279444438 524286 24301 29284427 r533 (by decide) e532 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e533 : F 279968724 = 29336371 := b533 (524286,29336371) (by decide)

def r534 : List (ℕ × ℕ) := [(410602,29377179),(524286,29388415)]
set_option maxRecDepth 250000 in
theorem b534 : Good 279968724 r534 := certifyBlock 279968724 524286 24301 29336371 r534 (by decide) e533 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e534 : F 280493010 = 29388415 := b534 (524286,29388415) (by decide)

def r535 : List (ℕ × ℕ) := [(524286,29440482)]
set_option maxRecDepth 250000 in
theorem b535 : Good 280493010 r535 := certifyBlock 280493010 524286 24301 29388415 r535 (by decide) e534 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e535 : F 281017296 = 29440482 := b535 (524286,29440482) (by decide)

def r536 : List (ℕ × ℕ) := [(217876,29462189),(524286,29492599)]
set_option maxRecDepth 250000 in
theorem b536 : Good 281017296 r536 := certifyBlock 281017296 524286 24301 29440482 r536 (by decide) e535 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e536 : F 281541582 = 29492599 := b536 (524286,29492599) (by decide)

def r537 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608)]
set_option maxRecDepth 250000 in
theorem b537 : Good 281541582 r537 := certifyBlock 281541582 524286 24301 29492599 r537 (by decide) e536 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e537 : F 282065868 = 29544608 := b537 (524286,29544608) (by decide)

def r538 : List (ℕ × ℕ) := [(524286,29596603)]
set_option maxRecDepth 250000 in
theorem b538 : Good 282065868 r538 := certifyBlock 282065868 524286 24301 29544608 r538 (by decide) e537 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e538 : F 282590154 = 29596603 := b538 (524286,29596603) (by decide)

def r539 : List (ℕ × ℕ) := [(213914,29617767),(524286,29648573)]
set_option maxRecDepth 250000 in
theorem b539 : Good 282590154 r539 := certifyBlock 282590154 524286 24301 29596603 r539 (by decide) e538 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e539 : F 283114440 = 29648573 := b539 (524286,29648573) (by decide)

def r540 : List (ℕ × ℕ) := [(406318,29688920),(524286,29700569)]
set_option maxRecDepth 250000 in
theorem b540 : Good 283114440 r540 := certifyBlock 283114440 524286 24301 29648573 r540 (by decide) e539 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e540 : F 283638726 = 29700569 := b540 (524286,29700569) (by decide)

def r541 : List (ℕ × ℕ) := [(524286,29752695)]
set_option maxRecDepth 250000 in
theorem b541 : Good 283638726 r541 := certifyBlock 283638726 524286 24301 29700569 r541 (by decide) e540 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e541 : F 284163012 = 29752695 := b541 (524286,29752695) (by decide)

def r542 : List (ℕ × ℕ) := [(33699,29755993),(524286,29804652)]
set_option maxRecDepth 250000 in
theorem b542 : Good 284163012 r542 := certifyBlock 284163012 524286 24301 29752695 r542 (by decide) e541 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e542 : F 284687298 = 29804652 := b542 (524286,29804652) (by decide)

def r543 : List (ℕ × ℕ) := [(146607,29819218),(524286,29856593)]
set_option maxRecDepth 250000 in
theorem b543 : Good 284687298 r543 := certifyBlock 284687298 524286 24301 29804652 r543 (by decide) e542 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e543 : F 285211584 = 29856593 := b543 (524286,29856593) (by decide)

def r544 : List (ℕ × ℕ) := [(222958,29878629),(524286,29908507)]
set_option maxRecDepth 250000 in
theorem b544 : Good 285211584 r544 := certifyBlock 285211584 524286 24301 29856593 r544 (by decide) e543 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e544 : F 285735870 = 29908507 := b544 (524286,29908507) (by decide)

def r545 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594)]
set_option maxRecDepth 250000 in
theorem b545 : Good 285735870 r545 := certifyBlock 285735870 524286 24301 29908507 r545 (by decide) e544 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e545 : F 286260156 = 29960594 := b545 (524286,29960594) (by decide)

def r546 : List (ℕ × ℕ) := [(270544,29987462),(524286,30012683)]
set_option maxRecDepth 250000 in
theorem b546 : Good 286260156 r546 := certifyBlock 286260156 524286 24301 29960594 r546 (by decide) e545 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e546 : F 286784442 = 30012683 := b546 (524286,30012683) (by decide)

def r547 : List (ℕ × ℕ) := [(248418,30037296),(524286,30064507)]
set_option maxRecDepth 250000 in
theorem b547 : Good 286784442 r547 := certifyBlock 286784442 524286 24301 30012683 r547 (by decide) e546 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e547 : F 287308728 = 30064507 := b547 (524286,30064507) (by decide)

def r548 : List (ℕ × ℕ) := [(197555,30084238),(524286,30116570)]
set_option maxRecDepth 250000 in
theorem b548 : Good 287308728 r548 := certifyBlock 287308728 524286 24301 30064507 r548 (by decide) e547 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e548 : F 287833014 = 30116570 := b548 (524286,30116570) (by decide)

def r549 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588)]
set_option maxRecDepth 250000 in
theorem b549 : Good 287833014 r549 := certifyBlock 287833014 524286 24301 30116570 r549 (by decide) e548 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e549 : F 288357300 = 30168588 := b549 (524286,30168588) (by decide)

def r550 : List (ℕ × ℕ) := [(14310,30170060),(410241,30209289),(524286,30220607)]
set_option maxRecDepth 250000 in
theorem b550 : Good 288357300 r550 := certifyBlock 288357300 524286 24301 30168588 r550 (by decide) e549 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e550 : F 288881586 = 30220607 := b550 (524286,30220607) (by decide)

def r551 : List (ℕ × ℕ) := [(258631,30246151),(524286,30272457)]
set_option maxRecDepth 250000 in
theorem b551 : Good 288881586 r551 := certifyBlock 288881586 524286 24301 30220607 r551 (by decide) e550 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e551 : F 289405872 = 30272457 := b551 (524286,30272457) (by decide)

def r552 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533)]
set_option maxRecDepth 250000 in
theorem b552 : Good 289405872 r552 := certifyBlock 289405872 524286 24301 30272457 r552 (by decide) e551 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e552 : F 289930158 = 30324533 := b552 (524286,30324533) (by decide)

def r553 : List (ℕ × ℕ) := [(201498,30344458),(494164,30373577),(524286,30376530)]
set_option maxRecDepth 250000 in
theorem b553 : Good 289930158 r553 := certifyBlock 289930158 524286 24301 30324533 r553 (by decide) e552 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e553 : F 290454444 = 30376530 := b553 (524286,30376530) (by decide)

def r554 : List (ℕ × ℕ) := [(246509,30400808),(505203,30426533),(524286,30428397)]
set_option maxRecDepth 250000 in
theorem b554 : Good 290454444 r554 := certifyBlock 290454444 524286 24301 30376530 r554 (by decide) e553 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e554 : F 290978730 = 30428397 := b554 (524286,30428397) (by decide)

def r555 : List (ℕ × ℕ) := [(225305,30450764),(455499,30473651),(524286,30480538)]
set_option maxRecDepth 250000 in
theorem b555 : Good 290978730 r555 := certifyBlock 290978730 524286 24301 30428397 r555 (by decide) e554 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e555 : F 291503016 = 30480538 := b555 (524286,30480538) (by decide)

def r556 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532)]
set_option maxRecDepth 250000 in
theorem b556 : Good 291503016 r556 := certifyBlock 291503016 524286 24301 30480538 r556 (by decide) e555 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e556 : F 292027302 = 30532532 := b556 (524286,30532532) (by decide)

def r557 : List (ℕ × ℕ) := [(23297,30534789),(205165,30552692),(375243,30569641),(524286,30584309)]
set_option maxRecDepth 250000 in
theorem b557 : Good 292027302 r557 := certifyBlock 292027302 524286 24301 30532532 r557 (by decide) e556 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e557 : F 292551588 = 30584309 := b557 (524286,30584309) (by decide)

def r558 : List (ℕ × ℕ) := [(11973,30585472),(162367,30600338),(303594,30614459),(437744,30627635),(524286,30636080)]
set_option maxRecDepth 250000 in
theorem b558 : Good 292551588 r558 := certifyBlock 292551588 524286 24301 30584309 r558 (by decide) e557 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e558 : F 293075874 = 30636080 := b558 (524286,30636080) (by decide)

def r559 : List (ℕ × ℕ) := [(38630,30639952),(155641,30651541),(265737,30662563),(370446,30672916),(468799,30682621),(524286,30688095)]
set_option maxRecDepth 250000 in
theorem b559 : Good 293075874 r559 := certifyBlock 293075874 524286 24301 30636080 r559 (by decide) e558 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e559 : F 293600160 = 30688095 := b559 (524286,30688095) (by decide)

def r560 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869)]
set_option maxRecDepth 250000 in
theorem b560 : Good 293600160 r560 := certifyBlock 293600160 524286 24301 30688095 r560 (by decide) e559 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e560 : F 294124446 = 30739869 := b560 (524286,30739869) (by decide)

def r561 : List (ℕ × ℕ) := [(19924,30741905),(75623,30747435),(128158,30752648),(177681,30757459),(223386,30761943),(265984,30766158),(306026,30770146),(343912,30773949),(380041,30777576),(414497,30780985),(446883,30784213),(477549,30787306),(506932,30790232),(524286,30791925)]
set_option maxRecDepth 250000 in
theorem b561 : Good 294124446 r561 := certifyBlock 294124446 524286 24301 30739869 r561 (by decide) e560 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e561 : F 294648732 = 30791925 := b561 (524286,30791925) (by decide)

def r562 : List (ℕ × ℕ) := [(10443,30792989),(36635,30795543),(60898,30797979),(84040,30800282),(105918,30802430),(126324,30804443),(145448,30806373),(163783,30808150),(180664,30809827),(196596,30811413),(211663,30812913),(225913,30814314),(239222,30815656),(251971,30816904),(263827,30818117),(275351,30819267),(286276,30820373),(296783,30821418),(306710,30822405),(316087,30823330),(324874,30824219),(333320,30825029),(341015,30825819),(348520,30826565),(355607,30827305),(362637,30827977),(369021,30828604),(374977,30829180),(380449,30829727),(385646,30830248),(390595,30830743),(395298,30831214),(399772,30831663),(404038,30832052),(407733,30832414),(411172,30832777),(414621,30833101),(417699,30833411),(420644,30833703),(423418,30833979),(426040,30834225),(428377,30834460),(430609,30834682),(432718,30834903),(434818,30835115),(436832,30835311),(438694,30835503),(440518,30835675),(442152,30835832),(443643,30835981),(445059,30836122),(446398,30836263),(447738,30836393),(448973,30836511),(450094,30836613),(451063,30836705),(451937,30836797),(452811,30836891),(453704,30836982),(454568,30837074),(455442,30837164),(456297,30837253),(457143,30837339),(457960,30837416),(458691,30837490),(459394,30837569),(460145,30837645),(460867,30837718),(461560,30837789),(462235,30837847),(462786,30837908),(463365,30837959),(463850,30838002),(464258,30838046),(464676,30838092),(465113,30838130),(465474,30838168),(465835,30838202),(466158,30838231),(466434,30838254),(466652,30838277),(466871,30838300),(467089,30838319),(467270,30838342),(467488,30838361),(467669,30838375),(467802,30838390),(467944,30838408),(468115,30838422),(468248,30838439),(468410,30838453),(468543,30838470),(468704,30838485),(468847,30838503),(469018,30838522),(469198,30838535),(469322,30838544),(469407,30838552),(469483,30838559),(469550,30838567),(469626,30838580),(469749,30838589),(469835,30838598),(469920,30838602),(469958,30838605),(469987,30838608),(470015,30838610),(470034,30838611)]
set_option maxRecDepth 250000 in
theorem b562 : Good 294648732 r562 := certifyBlock 294648732 470034 24301 30791925 r562 (by decide) e561 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e562 : F 295118766 = 30838611 := b562 (470034,30838611) (by decide)

set_option maxRecDepth 250000 in
theorem q16_1 : Nat.primeCounting' 286167 = 24931 :=
  read (n := 286167) (b0 (143083,22232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_2 : Nat.primeCounting' 685063 = 55438 :=
  read (n := 685063) (b0 (342531,52739) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_3 : Nat.primeCounting' 1173175 = 90991 :=
  read (n := 1173175) (b1 (62301,88292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_4 : Nat.primeCounting' 1742023 = 131039 :=
  read (n := 1742023) (b1 (346725,128340) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_5 : Nat.primeCounting' 2382791 = 175121 :=
  read (n := 2382791) (b2 (142823,172422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_6 : Nat.primeCounting' 3088103 = 222704 :=
  read (n := 3088103) (b2 (495479,220005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_7 : Nat.primeCounting' 3849431 = 273286 :=
  read (n := 3849431) (b3 (351857,270587) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_8 : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b4 (232227,323547) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_9 : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b5 (131621,378497) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_10 : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b6 (46935,434779) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_11 : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b6 (497191,492060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_12 : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b7 (431153,549761) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_13 : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b8 (368475,607542) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_14 : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b9 (306437,665012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_15 : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b10 (241911,721957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_16 : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b11 (173185,778032) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_17 : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b12 (97499,833041) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_18 : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b13 (13285,886567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_19 : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b13 (441493,938634) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_20 : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b14 (333743,989022) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_21 : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b15 (212561,1037655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_22 : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b16 (77339,1084455) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_23 : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b16 (451739,1129492) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_24 : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b17 (287749,1172591) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_25 : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b18 (108255,1213752) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_26 : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b18 (437543,1252941) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_27 : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b19 (226769,1290264) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_28 : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b20 (1067,1325659) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_29 : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b20 (284227,1359240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_30 : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b21 (28589,1391148) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_31 : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b21 (283853,1421189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_32 : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b21 (524181,1449598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_33 : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b22 (227167,1476358) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_34 : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b22 (441247,1501549) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_35 : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b23 (118489,1525314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_36 : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b23 (308609,1547708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_37 : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b23 (487761,1568682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_38 : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b24 (131267,1588241) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_39 : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b24 (287739,1606610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_40 : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b24 (434691,1623869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_41 : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b25 (48477,1640000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_42 : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b25 (177525,1655191) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_43 : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b25 (299053,1669347) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_44 : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b25 (412301,1682622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_45 : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b25 (518501,1695048) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_46 : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b26 (93623,1706648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_47 : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b26 (186423,1717509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_48 : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b26 (273311,1727637) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_49 : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b26 (354335,1737100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_50 : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b26 (430039,1745897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_51 : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b26 (500415,1754116) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_52 : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b27 (41881,1761794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_53 : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b27 (103305,1768975) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_54 : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b27 (160753,1775674) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_55 : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b27 (214345,1781902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_56 : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b27 (264169,1787641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_57 : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b27 (310081,1793021) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_58 : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b27 (353121,1798005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_59 : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b27 (392993,1802624) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_60 : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b27 (429945,1806890) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_61 : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b27 (464073,1810823) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_62 : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b27 (495537,1814541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_63 : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b28 (995,1818058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_64 : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b28 (29131,1821287) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_65 : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b28 (54963,1824240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_66 : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b28 (78587,1826994) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_67 : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b28 (100619,1829558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_68 : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b28 (121131,1831957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_69 : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b28 (140323,1834178) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_70 : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b28 (158091,1836260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_71 : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b28 (174747,1838208) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_72 : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b28 (190331,1840060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_73 : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b28 (205147,1841709) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_74 : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b28 (218339,1843230) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_75 : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b28 (230507,1844631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_76 : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b28 (241715,1845937) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_77 : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b28 (252163,1847196) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_78 : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b28 (262235,1848384) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_79 : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b28 (271739,1849502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_80 : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b28 (280683,1850535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_81 : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b28 (288947,1851509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_82 : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b28 (296739,1852452) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_83 : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b28 (304283,1853313) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_84 : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b28 (311171,1854111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_85 : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b28 (317555,1854874) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_86 : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b28 (323659,1855594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_87 : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b28 (329419,1856283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_88 : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b28 (334931,1856921) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_89 : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b28 (340035,1857512) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_90 : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b28 (344763,1858065) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_91 : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b28 (349187,1858572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_92 : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b28 (353243,1859051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_93 : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b28 (357075,1859495) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_94 : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b28 (360627,1859923) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_95 : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b28 (364051,1860346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_96 : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b28 (367435,1860734) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_97 : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b28 (370539,1861084) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_98 : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b28 (373339,1861397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_99 : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b28 (375843,1861685) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_100 : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b28 (378147,1861938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_101 : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b28 (380171,1862192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_102 : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b28 (382203,1862413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_103 : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b28 (383971,1862629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_104 : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b28 (385699,1862841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_105 : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b28 (387395,1863044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_106 : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b28 (389019,1863233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_107 : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b28 (390531,1863400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_108 : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b28 (391867,1863575) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_109 : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b28 (393267,1863745) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_110 : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b28 (394627,1863910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_111 : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b28 (395947,1864054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_112 : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b28 (397099,1864183) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_113 : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b28 (398131,1864299) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_114 : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b28 (399059,1864418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_115 : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b28 (400011,1864521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_116 : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b28 (400835,1864607) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_117 : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b28 (401523,1864683) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_118 : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b28 (402131,1864750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_119 : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b28 (402667,1864806) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_120 : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b28 (403115,1864854) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_121 : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b28 (403499,1864901) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_122 : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b28 (403875,1864946) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_123 : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b28 (404235,1864985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_124 : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b28 (404547,1865012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_125 : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b28 (404763,1865044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_126 : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b28 (405019,1865077) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_127 : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b28 (405283,1865108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_128 : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b28 (405531,1865135) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_129 : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b28 (405747,1865162) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_130 : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b28 (405963,1865187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_131 : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b28 (406163,1865215) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_132 : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b28 (406387,1865245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_133 : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b28 (406627,1865262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_134 : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b28 (406763,1865277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_135 : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b28 (406883,1865295) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_136 : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b28 (407027,1865315) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_137 : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b28 (407187,1865334) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_138 : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b28 (407339,1865353) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_139 : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b28 (407491,1865367) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_140 : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b28 (407603,1865380) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_141 : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b28 (407707,1865392) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_142 : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b28 (407803,1865400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_143 : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b28 (407867,1865408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_144 : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b28 (407931,1865416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_145 : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b28 (407995,1865425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_146 : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b28 (408067,1865436) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_147 : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b28 (408155,1865443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_148 : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b28 (408211,1865453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_149 : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b28 (408291,1865465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_150 : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b28 (408387,1865477) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_151 : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b28 (408483,1865484) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_152 : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b28 (408539,1865491) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_153 : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b28 (408595,1865496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_154 : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b28 (408635,1865502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_155 : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b28 (408683,1865506) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_156 : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b28 (408715,1865510) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_157 : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b28 (408747,1865518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_158 : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b28 (408811,1865528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_159 : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b28 (408891,1865537) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_160 : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b28 (408963,1865545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_161 : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b28 (409027,1865553) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_162 : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b28 (409091,1865556) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_163 : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b28 (409115,1865558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_164 : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b28 (409131,1865560) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_165 : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b28 (409147,1865562) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_166 : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b28 (409163,1865564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_167 : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b28 (409179,1865566) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_168 : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b28 (409195,1865568) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_169 : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b28 (409211,1865571) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_170 : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b28 (409235,1865576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_171 : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b28 (409275,1865581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_172 : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b28 (409315,1865586) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_173 : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b28 (409355,1865592) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_174 : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b28 (409403,1865599) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_175 : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b28 (409459,1865605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_176 : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b28 (409507,1865609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_177 : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b28 (409539,1865611) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_178 : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b28 (409555,1865613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_179 : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b28 (409571,1865616) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_180 : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b28 (409595,1865619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_181 : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b28 (409619,1865620) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_182 : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b28 (409627,1865621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_183 : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b28 (409635,1865622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_1 : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 (279880,119034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_2 : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b3 (266038,259214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_3 : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b5 (408996,414051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_4 : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b8 (152253,580583) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_5 : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b10 (519203,756056) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_6 : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b13 (437865,938197) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_7 : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b16 (413206,1124903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_8 : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b19 (427349,1314108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_9 : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b22 (462733,1504069) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_10 : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b25 (504544,1693425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_11 : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b29 (16926,1880891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_12 : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (b32 (37529,2065290) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_13 : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (b35 (32062,2245457) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_14 : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (b37 (514910,2421123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_15 : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b40 (435213,2591310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_16 : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b43 (308944,2755710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_17 : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b46 (133486,2913717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_18 : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (b48 (427974,3065309) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_19 : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b51 (143648,3210262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_20 : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b53 (327176,3348545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_21 : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b55 (454010,3480088) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_22 : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b57 (523553,3604998) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_23 : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b60 (12430,3723234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_24 : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b61 (493150,3835033) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_25 : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b63 (394870,3940713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_26 : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b65 (244578,4040390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_27 : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b67 (43260,4134242) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_28 : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b68 (316716,4222496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_29 : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b70 (18303,4305404) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_30 : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b71 (198735,4383125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_31 : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b72 (335078,4456111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_32 : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b73 (431173,4524314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_33 : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b74 (486612,4587988) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_34 : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b75 (503555,4647520) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_35 : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b76 (485291,4703080) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_36 : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b77 (433265,4755110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_37 : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b78 (351234,4803602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_38 : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b79 (239130,4848793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_39 : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b80 (98968,4890949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_40 : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b80 (457294,4930147) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_41 : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b81 (266191,4966595) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_42 : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b82 (51713,5000558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_43 : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b82 (340398,5032102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_44 : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b83 (84236,5061419) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_45 : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b83 (333431,5088618) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_46 : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b84 (40336,5113938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_47 : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b84 (255556,5137403) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_48 : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b84 (455009,5159323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_49 : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b85 (117043,5179684) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_50 : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b85 (290111,5198433) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_51 : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b85 (449478,5215792) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_52 : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b86 (72743,5231992) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_53 : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b86 (210443,5247020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_54 : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b86 (338181,5260950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_55 : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b86 (456586,5273893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_56 : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b87 (42316,5286005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_57 : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b87 (145268,5297154) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_58 : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b87 (240034,5307546) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_59 : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b87 (328366,5317100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_60 : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b87 (409575,5325971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_61 : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b87 (484979,5334206) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_62 : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b88 (30690,5341800) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_63 : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b88 (95239,5348845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_64 : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b88 (155122,5355368) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_65 : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b88 (210567,5361437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_66 : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b88 (262154,5367061) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_67 : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b88 (309958,5372301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_68 : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b88 (354498,5377109) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_69 : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b88 (395366,5381494) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_70 : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b88 (432638,5385526) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_71 : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b88 (466910,5389323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_72 : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b88 (499185,5392820) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_73 : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b89 (4623,5396054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_74 : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b89 (32112,5399087) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_75 : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b89 (57893,5401860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_76 : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b89 (81463,5404474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_77 : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b89 (103682,5406883) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_78 : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b89 (124159,5409098) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_79 : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b89 (142986,5411117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_80 : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b89 (160148,5413001) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_81 : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b89 (176162,5414740) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_82 : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b89 (190943,5416312) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_83 : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b89 (204305,5417771) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_84 : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b89 (216707,5419133) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_85 : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b89 (228284,5420373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_86 : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b89 (238824,5421493) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_87 : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b89 (248344,5422577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_88 : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b89 (257558,5423570) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_89 : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b89 (265998,5424487) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_90 : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b89 (273793,5425333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_91 : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b89 (280984,5426131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_92 : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b89 (287767,5426889) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_93 : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b89 (294210,5427596) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_94 : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b89 (300219,5428267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_95 : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b89 (305923,5428894) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_96 : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b89 (311252,5429459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_97 : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b89 (316055,5429963) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_98 : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b89 (320339,5430453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_99 : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b89 (324504,5430896) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_100 : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b89 (328269,5431301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_101 : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b89 (331712,5431668) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_102 : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b89 (334831,5432013) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_103 : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b89 (337764,5432322) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_104 : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b89 (340390,5432622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_105 : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b89 (342940,5432898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_106 : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b89 (345286,5433138) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_107 : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b89 (347326,5433369) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_108 : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b89 (349290,5433588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_109 : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b89 (351151,5433819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_110 : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b89 (353115,5434045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_111 : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b89 (355036,5434256) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_112 : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b89 (356829,5434460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_113 : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b89 (358563,5434647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_114 : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b89 (360153,5434813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_115 : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b89 (361564,5434965) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_116 : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b89 (362856,5435111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_117 : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b89 (364097,5435232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_118 : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b89 (365125,5435352) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_119 : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b89 (366145,5435466) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_120 : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b89 (367114,5435576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_121 : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b89 (368049,5435680) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_122 : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b89 (368933,5435789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_123 : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b89 (369860,5435898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_124 : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b89 (370786,5435997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_125 : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b89 (371628,5436083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_126 : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b89 (372359,5436164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_127 : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b89 (373047,5436245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_128 : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b89 (373736,5436326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_129 : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b89 (374424,5436398) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_130 : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b89 (375036,5436456) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_131 : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b89 (375529,5436518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_132 : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b89 (376056,5436577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_133 : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b89 (376558,5436622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_134 : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b89 (376940,5436664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_135 : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b89 (377297,5436713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_136 : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b89 (377714,5436762) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_137 : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b89 (378130,5436803) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_138 : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b89 (378479,5436837) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_139 : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b89 (378768,5436869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_140 : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b89 (379040,5436906) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_141 : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b89 (379354,5436943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_142 : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b89 (379669,5436972) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_143 : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b89 (379915,5436997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_144 : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b89 (380128,5437020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_145 : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b89 (380323,5437034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_146 : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b89 (380442,5437047) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_147 : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b89 (380553,5437058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_148 : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b89 (380646,5437067) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_149 : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b89 (380723,5437078) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_150 : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b89 (380816,5437085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_151 : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b89 (380876,5437089) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_152 : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b89 (380910,5437092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_153 : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b89 (380935,5437094) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_154 : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b89 (380952,5437096) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_155 : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b89 (380969,5437097) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_156 : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b89 (380978,5437099) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_157 : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b89 (380995,5437102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_158 : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b89 (381020,5437106) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_159 : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b89 (381054,5437108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_160 : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b89 (381071,5437110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_161 : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b89 (381088,5437115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_162 : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b89 (381131,5437119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_163 : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b89 (381165,5437122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_164 : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b89 (381190,5437123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_165 : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b89 (381199,5437125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_166 : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b89 (381216,5437128) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_167 : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b89 (381241,5437129) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_168 : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b89 (381250,5437130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_169 : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b89 (381258,5437131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 (416676,209459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_2 : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b6 (228954,457971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_3 : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b10 (368418,737558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_4 : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b15 (263271,1043763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_5 : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b20 (397686,1372714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_6 : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b26 (212529,1720515) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_7 : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b32 (197022,2083732) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_8 : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b38 (320259,2458763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_9 : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b45 (25536,2842361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_10 : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b51 (332202,3231448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_11 : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b58 (163983,3623389) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_12 : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b65 (21450,4015700) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_13 : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b71 (406533,4406072) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_14 : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b78 (249879,4792474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_15 : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b85 (57495,5173194) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_16 : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b91 (338259,5546699) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_17 : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (b98 (29802,5911813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_18 : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (b104 (170112,6267631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_19 : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (b110 (226758,6612841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_20 : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (b116 (187932,6946893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_21 : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (b122 (48684,7269584) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_22 : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b127 (331473,7580265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_23 : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (b132 (506172,7878721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_24 : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (b138 (46560,8165104) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_25 : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (b143 (2577,8439145) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_26 : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (b147 (371802,8700695) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_27 : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (b152 (104322,8950090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_28 : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b156 (251733,9187710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_29 : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (b160 (293169,9413625) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_30 : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (b164 (229260,9628379) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_31 : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (b168 (64902,9832119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_32 : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (b171 (325704,10025401) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_33 : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (b174 (492384,10207845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_34 : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (b178 (37236,10380687) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_35 : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (b181 (19956,10543867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_36 : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b183 (440004,10697708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_37 : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (b186 (251715,10842942) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_38 : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (b188 (510249,10979465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_39 : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b191 (166098,11108192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_40 : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b193 (276069,11229265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_41 : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b195 (317154,11343268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_42 : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b197 (294609,11450429) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_43 : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b199 (210486,11551059) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_44 : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b201 (67584,11645656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_45 : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b202 (394671,11734473) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_46 : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b204 (145452,11817720) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_47 : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b205 (370389,11895976) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_48 : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b207 (26121,11969229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_49 : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b208 (161112,12037912) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_50 : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b209 (254973,12102240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_51 : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b210 (309639,12162341) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_52 : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b211 (326262,12218713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_53 : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b212 (309324,12271577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_54 : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b213 (260814,12321251) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_55 : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b214 (183594,12367753) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_56 : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b215 (77826,12411160) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_57 : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b215 (468489,12451815) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_58 : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b216 (310098,12489902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_59 : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b217 (128595,12525394) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_60 : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b217 (448023,12558576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_61 : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b218 (222375,12589712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_62 : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b218 (502599,12618707) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_63 : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b219 (239268,12645916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_64 : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b219 (484149,12671346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_65 : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b220 (188733,12695173) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_66 : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b220 (403176,12717528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_67 : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b221 (80085,12738372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_68 : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b221 (267681,12757818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_69 : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b221 (442695,12775908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_70 : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b222 (81219,12792900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_71 : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b222 (234147,12808652) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_72 : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b222 (375915,12823288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_73 : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b222 (507639,12836950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_74 : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b223 (106311,12849594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_75 : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b223 (220107,12861441) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_76 : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b223 (326730,12872459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_77 : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b223 (425892,12882748) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_78 : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b223 (518493,12892531) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_79 : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b224 (82254,12901647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_80 : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b224 (164298,12910144) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_81 : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b224 (240771,12918171) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_82 : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b224 (313014,12925629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_83 : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b224 (380136,12932640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_84 : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b224 (443235,12939105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_85 : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b224 (501420,12945127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_86 : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b225 (31332,12950743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_87 : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b225 (81876,12956017) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_88 : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b225 (129342,12960997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_89 : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b225 (174162,12965640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_90 : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b225 (215949,12969986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_91 : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b225 (255063,12974005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_92 : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b225 (291234,12977712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_93 : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b225 (324597,12981233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_94 : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b225 (356286,12984525) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_95 : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b225 (385914,12987561) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_96 : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b225 (413238,12990385) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_97 : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b225 (438654,12993045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_98 : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b225 (462594,12995564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_99 : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b225 (485265,12997910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_100 : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b225 (506379,13000114) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_101 : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b226 (1929,13002228) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_102 : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b226 (20955,13004187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_103 : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b226 (38586,13006038) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_104 : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b226 (55245,13007743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_105 : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b226 (70590,13009324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_106 : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b226 (84819,13010826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_107 : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b226 (98337,13012229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_108 : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b226 (110964,13013550) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_109 : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b226 (122853,13014794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_110 : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b226 (134049,13015973) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_111 : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b226 (144660,13017052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_112 : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b226 (154371,13018055) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_113 : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b226 (163398,13018986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_114 : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b226 (171777,13019852) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_115 : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b226 (179571,13020660) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_116 : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b226 (186843,13021426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_117 : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b226 (193737,13022157) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_118 : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b226 (200316,13022798) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_119 : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b226 (206085,13023405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_120 : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b226 (211548,13023981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_121 : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b226 (216732,13024540) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_122 : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b226 (221763,13025054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_123 : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b226 (226389,13025530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_124 : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b226 (230673,13025983) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_125 : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b226 (234750,13026387) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_126 : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b226 (238386,13026755) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_127 : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b226 (241698,13027102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_128 : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b226 (244821,13027418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_129 : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b226 (247665,13027717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_130 : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b226 (250356,13027996) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_131 : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b226 (252867,13028239) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_132 : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b226 (255054,13028475) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_133 : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b226 (257178,13028711) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_134 : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b226 (259302,13028928) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_135 : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b226 (261255,13029120) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_136 : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b226 (262983,13029301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_137 : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b226 (264612,13029470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_138 : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b226 (266133,13029635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_139 : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b226 (267618,13029785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_140 : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b226 (268968,13029936) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_141 : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b226 (270327,13030083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_142 : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b226 (271650,13030227) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_143 : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b226 (272946,13030361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_144 : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b226 (274152,13030480) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_145 : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b226 (275223,13030590) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_146 : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b226 (276213,13030694) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_147 : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b226 (277149,13030799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_148 : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b226 (278094,13030897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_149 : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b226 (278976,13030995) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_150 : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b226 (279858,13031086) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_151 : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b226 (280677,13031172) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_152 : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b226 (281451,13031263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_153 : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b226 (282270,13031351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_154 : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b226 (283062,13031437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_155 : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b226 (283836,13031518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_156 : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b226 (284565,13031585) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_157 : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b226 (285168,13031655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_158 : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b226 (285798,13031721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_159 : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b226 (286392,13031783) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_160 : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b226 (286950,13031844) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_161 : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b226 (287499,13031900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_162 : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b226 (288003,13031958) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_163 : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b226 (288525,13032012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_164 : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b226 (289011,13032058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_165 : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b226 (289425,13032100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_166 : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b226 (289803,13032127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_167 : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b226 (290046,13032152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_168 : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b226 (290271,13032182) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_169 : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b226 (290541,13032204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_170 : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b226 (290739,13032220) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_171 : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b226 (290883,13032234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_172 : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b226 (291009,13032248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_173 : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b226 (291135,13032260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_174 : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b226 (291243,13032270) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_175 : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b226 (291333,13032276) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_176 : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b226 (291387,13032280) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_177 : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b226 (291423,13032283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_178 : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b226 (291450,13032288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_179 : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b226 (291495,13032291) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_180 : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b226 (291522,13032294) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_181 : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b226 (291549,13032298) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_182 : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b226 (291585,13032301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_183 : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b226 (291612,13032303) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_184 : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b226 (291630,13032305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_185 : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b226 (291648,13032307) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_186 : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b226 (291666,13032310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_187 : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b226 (291693,13032314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_188 : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b226 (291729,13032316) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_189 : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b226 (291747,13032318) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_190 : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b226 (291765,13032321) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_191 : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b226 (291792,13032324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_192 : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b226 (291819,13032330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_193 : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b226 (291873,13032333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_194 : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b226 (291900,13032337) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_195 : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b226 (291936,13032342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_196 : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b226 (291981,13032351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_197 : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b226 (292062,13032361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_198 : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b226 (292152,13032372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_199 : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b226 (292251,13032383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_200 : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b226 (292350,13032390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_201 : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b226 (292413,13032397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_202 : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b226 (292476,13032405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_203 : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b226 (292548,13032415) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_204 : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b226 (292638,13032426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_205 : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b226 (292737,13032439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_206 : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b226 (292854,13032453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_207 : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b226 (292980,13032464) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_208 : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b226 (293079,13032482) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_209 : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b226 (293241,13032504) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_210 : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b226 (293439,13032521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_211 : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b226 (293592,13032536) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_212 : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b226 (293727,13032554) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_213 : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b226 (293889,13032572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_214 : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b226 (294051,13032588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_215 : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b226 (294195,13032609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_216 : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b226 (294384,13032633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_217 : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b226 (294600,13032664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_218 : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b226 (294879,13032690) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_219 : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b226 (295113,13032714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_220 : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b226 (295329,13032731) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_221 : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b226 (295482,13032746) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_222 : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b226 (295617,13032758) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_223 : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b226 (295725,13032774) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_224 : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b226 (295869,13032784) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_225 : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b226 (295959,13032799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_226 : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b226 (296094,13032818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_227 : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b226 (296265,13032833) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_228 : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b226 (296400,13032847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_229 : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b226 (296526,13032867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_230 : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b226 (296706,13032884) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_231 : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b226 (296859,13032897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_232 : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b226 (296976,13032908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_233 : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b226 (297075,13032915) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_234 : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b226 (297138,13032917) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_1 : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b4 (29187,297063) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_2 : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b9 (255496,658710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_3 : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b16 (21140,1077750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_4 : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b23 (332018,1550468) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_5 : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b32 (104265,2073026) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_6 : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b41 (349992,2641125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_7 : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b51 (504073,3250630) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_8 : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b63 (2938,3897142) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_9 : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b74 (377656,4576011) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_10 : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b87 (11194,5282543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_11 : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b99 (431816,6012268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_12 : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (b113 (24199,6760431) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_13 : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (b126 (316030,7522641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_14 : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b140 (217021,8294860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_15 : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b154 (213097,9072581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_16 : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b168 (261443,9852785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_17 : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b182 (333377,10631614) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_18 : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b196 (392248,11405867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_19 : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b210 (407648,12172628) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_20 : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b224 (351873,12929712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_21 : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (b238 (204167,13675015) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_22 : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (b251 (468828,14406131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_23 : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (b265 (74426,15121619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_24 : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (b278 (55844,15819633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_25 : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (b290 (395545,16499383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_26 : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (b303 (37452,17159934) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_27 : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (b315 (21254,17800064) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_28 : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (b326 (335343,18419642) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_29 : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (b337 (454188,19018123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_30 : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (b348 (372612,19595149) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_31 : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (b359 (87213,20150826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_32 : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (b369 (123284,20685390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_33 : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (b378 (483068,21198448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_34 : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (b388 (114259,21690651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_35 : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (b397 (71614,22162010) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_36 : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (b405 (355236,22613050) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_37 : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (b413 (445828,23043839) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_38 : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (b421 (344036,23455428) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_39 : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (b429 (59843,23848170) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_40 : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (b436 (120890,24222530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_41 : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (b443 (7308,24579085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_42 : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (b449 (248865,24918558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_43 : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (b455 (328142,25241231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_44 : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (b461 (247820,25548053) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_45 : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (b467 (16913,25839438) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_46 : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (b472 (163640,26116132) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_47 : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (b477 (170803,26378667) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_48 : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (b482 (43456,26627105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_49 : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (b486 (306473,26862445) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_50 : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (b490 (445059,27085051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_51 : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (b494 (462672,27296079) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_52 : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (b498 (370294,27495772) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_53 : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (b502 (170233,27684764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_54 : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (b505 (392799,27863723) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_55 : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (b508 (520052,28032802) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_56 : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (b512 (29158,28192873) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_57 : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (b514 (501261,28344140) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_58 : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (b517 (365439,28486880) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_59 : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (b520 (148611,28621503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_60 : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b522 (378958,28748793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_61 : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b525 (15355,28869152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_62 : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b527 (110193,28982951) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_63 : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b529 (142712,29090274) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_64 : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b531 (113708,29191500) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_65 : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b533 (26783,29287090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_66 : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b534 (410602,29377179) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_67 : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b536 (217876,29462189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_68 : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b537 (501185,29542326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_69 : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b539 (213914,29617767) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_70 : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b540 (406318,29688920) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_71 : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b542 (33699,29755993) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_72 : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b543 (146607,29819218) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_73 : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b544 (222958,29878629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_74 : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b545 (263077,29934603) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_75 : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b546 (270544,29987462) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_76 : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b547 (248418,30037296) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_77 : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b548 (197555,30084238) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_78 : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b549 (119218,30128383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_79 : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b550 (14310,30170060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_80 : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b550 (410241,30209289) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_81 : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b551 (258631,30246151) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_82 : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b552 (84534,30280850) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_83 : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b552 (414174,30313651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_84 : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b553 (201498,30344458) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_85 : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b553 (494164,30373577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_86 : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b554 (246509,30400808) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_87 : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b554 (505203,30426533) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_88 : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b555 (225305,30450764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_89 : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b555 (455499,30473651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_90 : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b556 (148640,30495204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_91 : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b556 (353393,30515645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_92 : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b557 (23297,30534789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_93 : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b557 (205165,30552692) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_94 : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b557 (375243,30569641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_95 : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b558 (11973,30585472) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_96 : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b558 (162367,30600338) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_97 : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b558 (303594,30614459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_98 : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b558 (437744,30627635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_99 : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b559 (38630,30639952) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_100 : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b559 (155641,30651541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_101 : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b559 (265737,30662563) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_102 : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b559 (370446,30672916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_103 : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b559 (468799,30682621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_104 : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b560 (36711,30691698) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_105 : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b560 (122942,30700292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_106 : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b560 (204585,30708417) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_107 : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b560 (281773,30716000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_108 : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b560 (353811,30723159) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_109 : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b560 (421822,30729790) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_110 : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b560 (484816,30736042) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_111 : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b561 (19924,30741905) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_112 : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b561 (75623,30747435) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_113 : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b561 (128158,30752648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_114 : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b561 (177681,30757459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_115 : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b561 (223386,30761943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_116 : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b561 (265984,30766158) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_117 : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b561 (306026,30770146) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_118 : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b561 (343912,30773949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_119 : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b561 (380041,30777576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_120 : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b561 (414497,30780985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_121 : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b561 (446883,30784213) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_122 : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b561 (477549,30787306) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_123 : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b561 (506932,30790232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_124 : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b562 (10443,30792989) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_125 : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b562 (36635,30795543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_126 : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b562 (60898,30797979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_127 : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b562 (84040,30800282) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_128 : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b562 (105918,30802430) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_129 : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b562 (126324,30804443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_130 : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b562 (145448,30806373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_131 : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b562 (163783,30808150) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_132 : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b562 (180664,30809827) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_133 : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b562 (196596,30811413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_134 : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b562 (211663,30812913) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_135 : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b562 (225913,30814314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_136 : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b562 (239222,30815656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_137 : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b562 (251971,30816904) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_138 : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b562 (263827,30818117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_139 : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b562 (275351,30819267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_140 : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b562 (286276,30820373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_141 : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b562 (296783,30821418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_142 : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b562 (306710,30822405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_143 : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b562 (316087,30823330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_144 : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b562 (324874,30824219) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_145 : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b562 (333320,30825029) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_146 : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b562 (341015,30825819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_147 : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b562 (348520,30826565) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_148 : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b562 (355607,30827305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_149 : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b562 (362637,30827977) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_150 : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b562 (369021,30828604) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_151 : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b562 (374977,30829180) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_152 : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b562 (380449,30829727) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_153 : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b562 (385646,30830248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_154 : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b562 (390595,30830743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_155 : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b562 (395298,30831214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_156 : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b562 (399772,30831663) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_157 : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b562 (404038,30832052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_158 : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b562 (407733,30832414) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_159 : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b562 (411172,30832777) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_160 : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b562 (414621,30833101) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_161 : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b562 (417699,30833411) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_162 : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b562 (420644,30833703) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_163 : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b562 (423418,30833979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_164 : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b562 (426040,30834225) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_165 : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b562 (428377,30834460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_166 : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b562 (430609,30834682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_167 : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b562 (432718,30834903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_168 : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b562 (434818,30835115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_169 : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b562 (436832,30835311) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_170 : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b562 (438694,30835503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_171 : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b562 (440518,30835675) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_172 : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b562 (442152,30835832) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_173 : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b562 (443643,30835981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_174 : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b562 (445059,30836122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_175 : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b562 (446398,30836263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_176 : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b562 (447738,30836393) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_177 : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b562 (448973,30836511) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_178 : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b562 (450094,30836613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_179 : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b562 (451063,30836705) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_180 : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b562 (451937,30836797) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_181 : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b562 (452811,30836891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_182 : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b562 (453704,30836982) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_183 : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b562 (454568,30837074) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_184 : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b562 (455442,30837164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_185 : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b562 (456297,30837253) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_186 : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b562 (457143,30837339) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_187 : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b562 (457960,30837416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_188 : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b562 (458691,30837490) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_189 : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b562 (459394,30837569) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_190 : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b562 (460145,30837645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_191 : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b562 (460867,30837718) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_192 : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b562 (461560,30837789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_193 : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b562 (462235,30837847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_194 : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b562 (462786,30837908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_195 : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b562 (463365,30837959) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_196 : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b562 (463850,30838002) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_197 : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b562 (464258,30838046) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_198 : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b562 (464676,30838092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_199 : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b562 (465113,30838130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_200 : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b562 (465474,30838168) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_201 : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b562 (465835,30838202) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_202 : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b562 (466158,30838231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_203 : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b562 (466434,30838254) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_204 : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b562 (466652,30838277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_205 : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b562 (466871,30838300) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_206 : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b562 (467089,30838319) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_207 : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b562 (467270,30838342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_208 : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b562 (467488,30838361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_209 : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b562 (467669,30838375) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_210 : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b562 (467802,30838390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_211 : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b562 (467944,30838408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_212 : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b562 (468115,30838422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_213 : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b562 (468248,30838439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_214 : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b562 (468410,30838453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_215 : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b562 (468543,30838470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_216 : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b562 (468704,30838485) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_217 : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b562 (468847,30838503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_218 : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b562 (469018,30838522) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_219 : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b562 (469198,30838535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_220 : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b562 (469322,30838544) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_221 : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b562 (469407,30838552) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_222 : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b562 (469483,30838559) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_223 : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b562 (469550,30838567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_224 : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b562 (469626,30838580) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_225 : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b562 (469749,30838589) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_226 : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b562 (469835,30838598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_227 : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b562 (469920,30838602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_228 : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b562 (469958,30838605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_229 : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b562 (469987,30838608) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_230 : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b562 (470015,30838610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_231 : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b562 (470034,30838611) (by decide)) (by decide)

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

def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨
    q16_1.ge, q16_2.ge, q16_3.ge, q16_4.ge, q16_5.ge, q16_6.ge, q16_7.ge, q16_8.ge, q16_9.ge, q16_10.ge, q16_11.ge, q16_12.ge,
    q16_13.ge, q16_14.ge, q16_15.ge, q16_16.ge, q16_17.ge, q16_18.ge, q16_19.ge, q16_20.ge, q16_21.ge, q16_22.ge, q16_23.ge, q16_24.ge,
    q16_25.ge, q16_26.ge, q16_27.ge, q16_28.ge, q16_29.ge, q16_30.ge, q16_31.ge, q16_32.ge, q16_33.ge, q16_34.ge, q16_35.ge, q16_36.ge,
    q16_37.ge, q16_38.ge, q16_39.ge, q16_40.ge, q16_41.ge, q16_42.ge, q16_43.ge, q16_44.ge, q16_45.ge, q16_46.ge, q16_47.ge, q16_48.ge,
    q16_49.ge, q16_50.ge, q16_51.ge, q16_52.ge, q16_53.ge, q16_54.ge, q16_55.ge, q16_56.ge, q16_57.ge, q16_58.ge, q16_59.ge, q16_60.ge,
    q16_61.ge, q16_62.ge, q16_63.ge, q16_64.ge, q16_65.ge, q16_66.ge, q16_67.ge, q16_68.ge, q16_69.ge, q16_70.ge, q16_71.ge, q16_72.ge,
    q16_73.ge, q16_74.ge, q16_75.ge, q16_76.ge, q16_77.ge, q16_78.ge, q16_79.ge, q16_80.ge, q16_81.ge, q16_82.ge, q16_83.ge, q16_84.ge,
    q16_85.ge, q16_86.ge, q16_87.ge, q16_88.ge, q16_89.ge, q16_90.ge, q16_91.ge, q16_92.ge, q16_93.ge, q16_94.ge, q16_95.ge, q16_96.ge,
    q16_97.ge, q16_98.ge, q16_99.ge, q16_100.ge, q16_101.ge, q16_102.ge, q16_103.ge, q16_104.ge, q16_105.ge, q16_106.ge, q16_107.ge, q16_108.ge,
    q16_109.ge, q16_110.ge, q16_111.ge, q16_112.ge, q16_113.ge, q16_114.ge, q16_115.ge, q16_116.ge, q16_117.ge, q16_118.ge, q16_119.ge, q16_120.ge,
    q16_121.ge, q16_122.ge, q16_123.ge, q16_124.ge, q16_125.ge, q16_126.ge, q16_127.ge, q16_128.ge, q16_129.ge, q16_130.ge, q16_131.ge, q16_132.ge,
    q16_133.ge, q16_134.ge, q16_135.ge, q16_136.ge, q16_137.ge, q16_138.ge, q16_139.ge, q16_140.ge, q16_141.ge, q16_142.ge, q16_143.ge, q16_144.ge,
    q16_145.ge, q16_146.ge, q16_147.ge, q16_148.ge, q16_149.ge, q16_150.ge, q16_151.ge, q16_152.ge, q16_153.ge, q16_154.ge, q16_155.ge, q16_156.ge,
    q16_157.ge, q16_158.ge, q16_159.ge, q16_160.ge, q16_161.ge, q16_162.ge, q16_163.ge, q16_164.ge, q16_165.ge, q16_166.ge, q16_167.ge, q16_168.ge,
    q16_169.ge, q16_170.ge, q16_171.ge, q16_172.ge, q16_173.ge, q16_174.ge, q16_175.ge, q16_176.ge, q16_177.ge, q16_178.ge, q16_179.ge, q16_180.ge,
    q16_181.ge, q16_182.ge, q16_183.ge, trivial⟩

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
    q17_1.ge, q17_2.ge, q17_3.ge, q17_4.ge, q17_5.ge, q17_6.ge, q17_7.ge, q17_8.ge, q17_9.ge, q17_10.ge, q17_11.ge, q17_12.ge,
    q17_13.ge, q17_14.ge, q17_15.ge, q17_16.ge, q17_17.ge, q17_18.ge, q17_19.ge, q17_20.ge, q17_21.ge, q17_22.ge, q17_23.ge, q17_24.ge,
    q17_25.ge, q17_26.ge, q17_27.ge, q17_28.ge, q17_29.ge, q17_30.ge, q17_31.ge, q17_32.ge, q17_33.ge, q17_34.ge, q17_35.ge, q17_36.ge,
    q17_37.ge, q17_38.ge, q17_39.ge, q17_40.ge, q17_41.ge, q17_42.ge, q17_43.ge, q17_44.ge, q17_45.ge, q17_46.ge, q17_47.ge, q17_48.ge,
    q17_49.ge, q17_50.ge, q17_51.ge, q17_52.ge, q17_53.ge, q17_54.ge, q17_55.ge, q17_56.ge, q17_57.ge, q17_58.ge, q17_59.ge, q17_60.ge,
    q17_61.ge, q17_62.ge, q17_63.ge, q17_64.ge, q17_65.ge, q17_66.ge, q17_67.ge, q17_68.ge, q17_69.ge, q17_70.ge, q17_71.ge, q17_72.ge,
    q17_73.ge, q17_74.ge, q17_75.ge, q17_76.ge, q17_77.ge, q17_78.ge, q17_79.ge, q17_80.ge, q17_81.ge, q17_82.ge, q17_83.ge, q17_84.ge,
    q17_85.ge, q17_86.ge, q17_87.ge, q17_88.ge, q17_89.ge, q17_90.ge, q17_91.ge, q17_92.ge, q17_93.ge, q17_94.ge, q17_95.ge, q17_96.ge,
    q17_97.ge, q17_98.ge, q17_99.ge, q17_100.ge, q17_101.ge, q17_102.ge, q17_103.ge, q17_104.ge, q17_105.ge, q17_106.ge, q17_107.ge, q17_108.ge,
    q17_109.ge, q17_110.ge, q17_111.ge, q17_112.ge, q17_113.ge, q17_114.ge, q17_115.ge, q17_116.ge, q17_117.ge, q17_118.ge, q17_119.ge, q17_120.ge,
    q17_121.ge, q17_122.ge, q17_123.ge, q17_124.ge, q17_125.ge, q17_126.ge, q17_127.ge, q17_128.ge, q17_129.ge, q17_130.ge, q17_131.ge, q17_132.ge,
    q17_133.ge, q17_134.ge, q17_135.ge, q17_136.ge, q17_137.ge, q17_138.ge, q17_139.ge, q17_140.ge, q17_141.ge, q17_142.ge, q17_143.ge, q17_144.ge,
    q17_145.ge, q17_146.ge, q17_147.ge, q17_148.ge, q17_149.ge, q17_150.ge, q17_151.ge, q17_152.ge, q17_153.ge, q17_154.ge, q17_155.ge, q17_156.ge,
    q17_157.ge, q17_158.ge, q17_159.ge, q17_160.ge, q17_161.ge, q17_162.ge, q17_163.ge, q17_164.ge, q17_165.ge, q17_166.ge, q17_167.ge, q17_168.ge,
    q17_169.ge, trivial⟩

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

/-- All four forward slopes in the first band attain their registered lower bounds. -/
theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact W854.Assembly.slope16
  · exact W854.Assembly.slope17
  · exact W854.Assembly.slope18
  · exact W854.Assembly.slope19
