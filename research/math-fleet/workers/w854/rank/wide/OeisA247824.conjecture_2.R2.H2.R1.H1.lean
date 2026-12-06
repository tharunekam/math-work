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
    (bounds : 3 ≤ k ∧
      (k = 24301 ∨ k ≤ 24301 ∧ 24301 ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (start : F A = c)
    (ok : verify (segTab A S PL) S 0 c rows = true) : Good A rows :=
  verify_correct (A := A) (S := S) (k := k) (Y := 24301) (o := 0) (c := c)
    primes bounds.1 bounds.2 rows (by simpa only [Nat.add_zero] using start) ok

set_option maxRecDepth 250000 in
theorem primeCut : Nat.primeCounting 24300 = 2700 :=
  (H2TargetRank.primeCount_list ok24301).trans (by decide +kernel)
set_option maxRecDepth 250000 in
theorem read {n i c : ℕ} (h : F i = c) (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = i) :
    Nat.primeCounting' n = c+2700-1 :=
  prime_equation (by omega) (by decide) bounds.2.1 bounds.1 (bounds.2.2.symm ▸ h) primeCut

set_option maxRecDepth 250000 in
theorem initial : F 0 = 0 := by simp [F, Fc]

def r0 : List (ℕ × ℕ) := [(143083,22232),(342531,52739),(524286,79325)]
set_option maxRecDepth 250000 in
theorem b0 : Good 0 r0 := certifyBlock 0 524286 24301 0 r0 ok24301 (by decide) initial (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e0 : F 524286 = 79325 := b0 (524286,79325) (by decide)

def r1 : List (ℕ × ℕ) := [(62301,88292),(279880,119034),(346725,128340),(524286,152912)]
set_option maxRecDepth 250000 in
theorem b1 : Good 524286 r1 := certifyBlock 524286 524286 1536 79325 r1 ok1536 (by decide) e0 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e1 : F 1048572 = 152912 := b1 (524286,152912) (by decide)

def r2 : List (ℕ × ℕ) := [(142823,172422),(416676,209459),(495479,220005),(524286,223849),(790324,259214),(876143,270587),(1048572,293247)]
set_option maxRecDepth 250000 in
theorem b2 : Good 1048572 r2 := certifyBlock 1048572 1048572 2048 152912 r2 ok2048 (by decide) e1 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e2 : F 2097144 = 293247 := b2 (1048572,293247) (by decide)

def r3 : List (ℕ × ℕ) := [(29187,297063),(232227,323547),(524286,361495),(655907,378497),(933282,414051),(1048572,428801)]
set_option maxRecDepth 250000 in
theorem b3 : Good 2097144 r3 := certifyBlock 2097144 1048572 2560 293247 r3 ok2560 (by decide) e2 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e3 : F 3145716 = 428801 := b3 (1048572,428801) (by decide)

def r4 : List (ℕ × ℕ) := [(46935,434779),(228954,457971),(497191,492060),(524286,495477),(955439,549761),(1048572,561461),(1200825,580583),(1417047,607542),(1572858,626984)]
set_option maxRecDepth 250000 in
theorem b4 : Good 3145716 r4 := certifyBlock 3145716 1572858 3072 428801 r4 ok3072 (by decide) e3 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e4 : F 4718574 = 626984 := b4 (1572858,626984) (by decide)

def r5 : List (ℕ × ℕ) := [(255496,658710),(306437,665012),(524286,692014),(766197,721957),(892704,737558),(1043489,756056),(1048572,756700),(1221757,778032),(1572858,821049)]
set_option maxRecDepth 250000 in
theorem b5 : Good 4718574 r5 := certifyBlock 4718574 1572858 3584 626984 r5 ok3584 (by decide) e4 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e5 : F 6291432 = 821049 := b5 (1572858,821049) (by decide)

def r6 : List (ℕ × ℕ) := [(97499,833041),(524286,884941),(537571,886567),(962151,938197),(965779,938634),(1048572,948650),(1382315,989022),(1572858,1012032),(1785419,1037655),(1836129,1043763),(2097144,1075168)]
set_option maxRecDepth 250000 in
theorem b6 : Good 6291432 r6 := certifyBlock 6291432 2097144 4096 821049 r6 ok4096 (by decide) e5 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e6 : F 8388576 = 1075168 := b6 (2097144,1075168) (by decide)

def r7 : List (ℕ × ℕ) := [(21140,1077750),(77339,1084455),(413206,1124903),(451739,1129492),(524286,1138175),(812035,1172591),(1048572,1200863),(1156827,1213752),(1486115,1252941),(1572858,1263309),(1799627,1290264),(2000207,1314108),(2097144,1325528)]
set_option maxRecDepth 250000 in
theorem b7 : Good 8388576 r7 := certifyBlock 8388576 2097144 4608 1075168 r7 ok4608 (by decide) e6 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e7 : F 10485720 = 1325528 := b7 (2097144,1325528) (by decide)

def r8 : List (ℕ × ℕ) := [(1067,1325659),(284227,1359240),(397686,1372714),(524286,1387735),(552875,1391148),(808139,1421189),(1048467,1449598),(1048572,1449611),(1275739,1476358),(1489819,1501549),(1511305,1504069),(1572858,1511319),(1691347,1525314),(1881467,1547708),(1904876,1550468),(2060619,1568682),(2097144,1572957)]
set_option maxRecDepth 250000 in
theorem b8 : Good 10485720 r8 := certifyBlock 10485720 2097144 5120 1325528 r8 ok5120 (by decide) e7 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e8 : F 12582864 = 1572957 := b8 (2097144,1572957) (by decide)

def r9 : List (ℕ × ℕ) := [(131267,1588241),(287739,1606610),(434691,1623869),(524286,1634349)]
set_option maxRecDepth 250000 in
theorem b9 : Good 12582864 r9 := certifyBlock 12582864 524286 5120 1572957 r9 ok5120 (by decide) e8 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e9 : F 13107150 = 1634349 := b9 (524286,1634349) (by decide)

def r10 : List (ℕ × ℕ) := [(48477,1640000),(177525,1655191),(299053,1669347),(412301,1682622),(504544,1693425),(518501,1695048),(524286,1695715),(617909,1706648),(710709,1717509),(736815,1720515),(797597,1727637),(878621,1737100),(954325,1745897),(1024701,1754116),(1048572,1756945),(1090453,1761794),(1151877,1768975),(1209325,1775674),(1262917,1781902),(1312741,1787641),(1358653,1793021),(1401693,1798005),(1441565,1802624),(1478517,1806890),(1512645,1810823),(1544109,1814541),(1572858,1817940),(1573853,1818058),(1601989,1821287),(1627821,1824240),(1651445,1826994),(1673477,1829558),(1693989,1831957),(1713181,1834178),(1730949,1836260),(1747605,1838208),(1763189,1840060),(1778005,1841709),(1791197,1843230),(1803365,1844631),(1814573,1845937),(1825021,1847196),(1835093,1848384),(1844597,1849502),(1853541,1850535),(1861805,1851509),(1869597,1852452),(1877141,1853313),(1884029,1854111),(1890413,1854874),(1896517,1855594),(1902277,1856283),(1907789,1856921),(1912893,1857512),(1917621,1858065),(1922045,1858572),(1926101,1859051),(1929933,1859495),(1933485,1859923),(1936909,1860346),(1940293,1860734),(1943397,1861084),(1946197,1861397),(1948701,1861685),(1951005,1861938),(1953029,1862192),(1955061,1862413),(1956829,1862629),(1958557,1862841),(1960253,1863044),(1961877,1863233),(1963389,1863400),(1964725,1863575),(1966125,1863745),(1967485,1863910),(1968805,1864054),(1969957,1864183),(1970989,1864299),(1971917,1864418),(1972869,1864521),(1973693,1864607),(1974381,1864683),(1974989,1864750),(1975525,1864806),(1975973,1864854),(1976357,1864901),(1976733,1864946),(1977093,1864985),(1977405,1865012),(1977621,1865044),(1977877,1865077),(1978141,1865108),(1978389,1865135),(1978605,1865162),(1978821,1865187),(1979021,1865215),(1979245,1865245),(1979485,1865262),(1979621,1865277),(1979741,1865295),(1979885,1865315),(1980045,1865334),(1980197,1865353),(1980349,1865367),(1980461,1865380),(1980565,1865392),(1980661,1865400),(1980725,1865408),(1980789,1865416),(1980853,1865425),(1980925,1865436),(1981013,1865443),(1981069,1865453),(1981149,1865465),(1981245,1865477),(1981341,1865484),(1981397,1865491),(1981453,1865496),(1981493,1865502),(1981541,1865506),(1981573,1865510),(1981605,1865518),(1981669,1865528),(1981749,1865537),(1981821,1865545),(1981885,1865553),(1981949,1865556),(1981973,1865558),(1981989,1865560),(1982005,1865562),(1982021,1865564),(1982037,1865566),(1982053,1865568),(1982069,1865571),(1982093,1865576),(1982133,1865581),(1982173,1865586),(1982213,1865592),(1982261,1865599),(1982317,1865605),(1982365,1865609),(1982397,1865611),(1982413,1865613),(1982429,1865616),(1982453,1865619),(1982477,1865620),(1982485,1865621),(1982493,1865622),(2097144,1879012)]
set_option maxRecDepth 250000 in
theorem b10 : Good 13107150 r10 := certifyBlock 13107150 2097144 5632 1634349 r10 ok5632 (by decide) e9 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e10 : F 15204294 = 1879012 := b10 (2097144,1879012) (by decide)

def r11 : List (ℕ × ℕ) := [(16926,1880891),(524286,1939679)]
set_option maxRecDepth 250000 in
theorem b11 : Good 15204294 r11 := certifyBlock 15204294 524286 5632 1879012 r11 ok5632 (by decide) e10 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e11 : F 15728580 = 1939679 := b11 (524286,1939679) (by decide)

def r12 : List (ℕ × ℕ) := [(524286,2000385),(1048572,2060984),(1086101,2065290),(1152837,2073026),(1245594,2083732),(1572858,2121262),(2097144,2181545)]
set_option maxRecDepth 250000 in
theorem b12 : Good 15728580 r12 := certifyBlock 15728580 2097144 6144 1939679 r12 ok6144 (by decide) e11 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e12 : F 17825724 = 2181545 := b12 (2097144,2181545) (by decide)

def r13 : List (ℕ × ℕ) := [(524286,2241774),(556348,2245457),(1048572,2301947)]
set_option maxRecDepth 250000 in
theorem b13 : Good 17825724 r13 := certifyBlock 17825724 1048572 6144 2181545 r13 ok6144 (by decide) e12 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e13 : F 18874296 = 2301947 := b13 (1048572,2301947) (by decide)

def r14 : List (ℕ × ℕ) := [(524286,2362082),(1039196,2421123),(1048572,2422195),(1368831,2458763),(1572858,2482062),(2097144,2541694)]
set_option maxRecDepth 250000 in
theorem b14 : Good 18874296 r14 := certifyBlock 18874296 2097144 6656 2301947 r14 ok6656 (by decide) e13 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e14 : F 20971440 = 2541694 := b14 (2097144,2541694) (by decide)

def r15 : List (ℕ × ℕ) := [(435213,2591310),(524286,2601343),(874278,2641125),(1048572,2660947)]
set_option maxRecDepth 250000 in
theorem b15 : Good 20971440 r15 := certifyBlock 20971440 1048572 6656 2541694 r15 ok6656 (by decide) e14 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e15 : F 22020012 = 2660947 := b15 (1048572,2660947) (by decide)

def r16 : List (ℕ × ℕ) := [(524286,2720557),(833230,2755710),(1048572,2780095),(1572858,2839484),(1598394,2842361),(2097144,2898602)]
set_option maxRecDepth 250000 in
theorem b16 : Good 22020012 r16 := certifyBlock 22020012 2097144 7168 2660947 r16 ok7168 (by decide) e15 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e16 : F 24117156 = 2898602 := b16 (2097144,2898602) (by decide)

def r17 : List (ℕ × ℕ) := [(133486,2913717),(524286,2957829),(1048572,3017109),(1476546,3065309),(1572858,3076191)]
set_option maxRecDepth 250000 in
theorem b17 : Good 24117156 r17 := certifyBlock 24117156 1572858 7168 2898602 r17 ok7168 (by decide) e16 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e17 : F 25690014 = 3076191 := b17 (1572858,3076191) (by decide)

def r18 : List (ℕ × ℕ) := [(524286,3135202),(1048572,3194166),(1192220,3210262),(1380774,3231448),(1552645,3250630),(1572858,3252896),(2097144,3311699)]
set_option maxRecDepth 250000 in
theorem b18 : Good 25690014 r18 := certifyBlock 25690014 2097144 7680 3076191 r18 ok7680 (by decide) e17 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e18 : F 27787158 = 3311699 := b18 (2097144,3311699) (by decide)

def r19 : List (ℕ × ℕ) := [(327176,3348545),(524286,3370533),(1048572,3429368),(1502582,3480088),(1572858,3487941)]
set_option maxRecDepth 250000 in
theorem b19 : Good 27787158 r19 := certifyBlock 27787158 1572858 7680 3311699 r19 ok7680 (by decide) e18 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e19 : F 29360016 = 3487941 := b19 (1572858,3487941) (by decide)

def r20 : List (ℕ × ℕ) := [(524286,3546473),(1047839,3604998),(1048572,3605076),(1212555,3623389),(1572858,3663427),(2097144,3721869)]
set_option maxRecDepth 250000 in
theorem b20 : Good 29360016 r20 := certifyBlock 29360016 2097144 8192 3487941 r20 ok8192 (by decide) e19 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e20 : F 31457160 = 3721869 := b20 (2097144,3721869) (by decide)

def r21 : List (ℕ × ℕ) := [(12430,3723234),(524286,3780329),(1017436,3835033),(1048572,3838484),(1572858,3896796),(1575796,3897142),(1967728,3940713),(2097144,3955092)]
set_option maxRecDepth 250000 in
theorem b21 : Good 31457160 r21 := certifyBlock 31457160 2097144 8192 3721869 r21 ok8192 (by decide) e20 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e21 : F 33554304 = 3955092 := b21 (2097144,3955092) (by decide)

def r22 : List (ℕ × ℕ) := [(524286,4013328),(545736,4015700),(768864,4040390),(1048572,4071329),(1572858,4129445),(1616118,4134242),(2097144,4187438)]
set_option maxRecDepth 250000 in
theorem b22 : Good 33554304 r22 := certifyBlock 33554304 2097144 8704 3955092 r22 ok8704 (by decide) e21 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e22 : F 35651448 = 4187438 := b22 (2097144,4187438) (by decide)

def r23 : List (ℕ × ℕ) := [(316716,4222496),(524286,4245556),(1048572,4303427),(1066875,4305404),(1572858,4361229),(1771593,4383125),(1979391,4406072),(2097144,4419102)]
set_option maxRecDepth 250000 in
theorem b23 : Good 35651448 r23 := certifyBlock 35651448 2097144 8704 4187438 r23 ok8704 (by decide) e22 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e23 : F 37748592 = 4419102 := b23 (2097144,4419102) (by decide)

def r24 : List (ℕ × ℕ) := [(335078,4456111),(524286,4476865),(955459,4524314),(1048572,4534562),(1426228,4576011),(1535184,4587988),(1572858,4592117),(2076413,4647520),(2097144,4649771)]
set_option maxRecDepth 250000 in
theorem b24 : Good 37748592 r24 := certifyBlock 37748592 2097144 9216 4419102 r24 ok9216 (by decide) e23 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e24 : F 39845736 = 4649771 := b24 (2097144,4649771) (by decide)

def r25 : List (ℕ × ℕ) := [(485291,4703080),(524286,4707349),(957551,4755110),(1048572,4765088),(1298451,4792474),(1399806,4803602),(1572858,4822660),(1811988,4848793),(2097144,4880089)]
set_option maxRecDepth 250000 in
theorem b25 : Good 39845736 r25 := certifyBlock 39845736 2097144 9216 4649771 r25 ok9216 (by decide) e24 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e25 : F 41942880 = 4880089 := b25 (2097144,4880089) (by decide)

def r26 : List (ℕ × ℕ) := [(98968,4890949),(457294,4930147),(524286,4937398)]
set_option maxRecDepth 250000 in
theorem b26 : Good 41942880 r26 := certifyBlock 41942880 524286 9216 4880089 r26 ok9216 (by decide) e25 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e26 : F 42467166 = 4937398 := b26 (524286,4937398) (by decide)

def r27 : List (ℕ × ℕ) := [(266191,4966595),(524286,4994851),(575999,5000558),(864684,5032102),(1048572,5052244),(1132808,5061419),(1382003,5088618),(1572858,5109559),(1613194,5113938),(1828414,5137403),(2027867,5159323),(2097144,5166863)]
set_option maxRecDepth 250000 in
theorem b27 : Good 42467166 r27 := certifyBlock 42467166 2097144 9728 4937398 r27 ok9728 (by decide) e26 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e27 : F 44564310 = 5166863 := b27 (2097144,5166863) (by decide)

def r28 : List (ℕ × ℕ) := [(57495,5173194),(117043,5179684),(290111,5198433),(449478,5215792),(524286,5224021),(597029,5231992),(734729,5247020),(862467,5260950),(980872,5273893),(1048572,5281322),(1059766,5282543),(1090888,5286005),(1193840,5297154),(1288606,5307546),(1376938,5317100),(1458147,5325971),(1533551,5334206),(1572858,5338482),(1603548,5341800),(1668097,5348845),(1727980,5355368),(1783425,5361437),(1835012,5367061),(1882816,5372301),(1927356,5377109),(1968224,5381494),(2005496,5385526),(2039768,5389323),(2072043,5392820),(2097144,5395526)]
set_option maxRecDepth 250000 in
theorem b28 : Good 44564310 r28 := certifyBlock 44564310 2097144 9728 5166863 r28 ok9728 (by decide) e27 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e28 : F 46661454 = 5395526 := b28 (2097144,5395526) (by decide)

def r29 : List (ℕ × ℕ) := [(4623,5396054),(32112,5399087),(57893,5401860),(81463,5404474),(103682,5406883),(124159,5409098),(142986,5411117),(160148,5413001),(176162,5414740),(190943,5416312),(204305,5417771),(216707,5419133),(228284,5420373),(238824,5421493),(248344,5422577),(257558,5423570),(265998,5424487),(273793,5425333),(280984,5426131),(287767,5426889),(294210,5427596),(300219,5428267),(305923,5428894),(311252,5429459),(316055,5429963),(320339,5430453),(324504,5430896),(328269,5431301),(331712,5431668),(334831,5432013),(337764,5432322),(340390,5432622),(342940,5432898),(345286,5433138),(347326,5433369),(349290,5433588),(351151,5433819),(353115,5434045),(355036,5434256),(356829,5434460),(358563,5434647),(360153,5434813),(361564,5434965),(362856,5435111),(364097,5435232),(365125,5435352),(366145,5435466),(367114,5435576),(368049,5435680),(368933,5435789),(369860,5435898),(370786,5435997),(371628,5436083),(372359,5436164),(373047,5436245),(373736,5436326),(374424,5436398),(375036,5436456),(375529,5436518),(376056,5436577),(376558,5436622),(376940,5436664),(377297,5436713),(377714,5436762),(378130,5436803),(378479,5436837),(378768,5436869),(379040,5436906),(379354,5436943),(379669,5436972),(379915,5436997),(380128,5437020),(380323,5437034),(380442,5437047),(380553,5437058),(380646,5437067),(380723,5437078),(380816,5437085),(380876,5437089),(380910,5437092),(380935,5437094),(380952,5437096),(380969,5437097),(380978,5437099),(380995,5437102),(381020,5437106),(381054,5437108),(381071,5437110),(381088,5437115),(381131,5437119),(381165,5437122),(381190,5437123),(381199,5437125),(381216,5437128),(381241,5437129),(381250,5437130),(381258,5437131),(524286,5452661)]
set_option maxRecDepth 250000 in
theorem b29 : Good 46661454 r29 := certifyBlock 46661454 524286 9728 5395526 r29 ok9728 (by decide) e28 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e29 : F 47185740 = 5452661 := b29 (524286,5452661) (by decide)

def r30 : List (ℕ × ℕ) := [(524286,5509882),(862545,5546699),(1048572,5566912),(1572858,5623986),(2097144,5681030)]
set_option maxRecDepth 250000 in
theorem b30 : Good 47185740 r30 := certifyBlock 47185740 2097144 10240 5452661 r30 ok10240 (by decide) e29 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e30 : F 49282884 = 5681030 := b30 (2097144,5681030) (by decide)

def r31 : List (ℕ × ℕ) := [(524286,5737830),(1048572,5794685),(1572858,5851586),(2097144,5908635)]
set_option maxRecDepth 250000 in
theorem b31 : Good 49282884 r31 := certifyBlock 49282884 2097144 10240 5681030 r31 ok10240 (by decide) e30 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e31 : F 51380028 = 5908635 := b31 (2097144,5908635) (by decide)

def r32 : List (ℕ × ℕ) := [(29802,5911813),(524286,5965377),(956102,6012268),(1048572,6022289)]
set_option maxRecDepth 250000 in
theorem b32 : Good 51380028 r32 := certifyBlock 51380028 1048572 10240 5908635 r32 ok10240 (by decide) e31 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e32 : F 52428600 = 6022289 := b32 (1048572,6022289) (by decide)

def r33 : List (ℕ × ℕ) := [(524286,6079010),(1048572,6135637),(1572858,6192425),(2097144,6249261)]
set_option maxRecDepth 250000 in
theorem b33 : Good 52428600 r33 := certifyBlock 52428600 2097144 10752 6022289 r33 ok10752 (by decide) e32 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e33 : F 54525744 = 6249261 := b33 (2097144,6249261) (by decide)

def r34 : List (ℕ × ℕ) := [(170112,6267631),(524286,6306116),(1048572,6362519),(1572858,6419141),(2097144,6475671)]
set_option maxRecDepth 250000 in
theorem b34 : Good 54525744 r34 := certifyBlock 54525744 2097144 10752 6249261 r34 ok10752 (by decide) e33 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e34 : F 56622888 = 6475671 := b34 (2097144,6475671) (by decide)

def r35 : List (ℕ × ℕ) := [(524286,6532038),(1048572,6588424)]
set_option maxRecDepth 250000 in
theorem b35 : Good 56622888 r35 := certifyBlock 56622888 1048572 10752 6475671 r35 ok10752 (by decide) e34 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e35 : F 57671460 = 6588424 := b35 (1048572,6588424) (by decide)

def r36 : List (ℕ × ℕ) := [(226758,6612841),(524286,6645017),(1048572,6701370),(1572858,6757832),(1597057,6760431),(2097144,6814027)]
set_option maxRecDepth 250000 in
theorem b36 : Good 57671460 r36 := certifyBlock 57671460 2097144 11264 6588424 r36 ok11264 (by decide) e35 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e36 : F 59768604 = 6814027 := b36 (2097144,6814027) (by decide)

def r37 : List (ℕ × ℕ) := [(524286,6870381),(1048572,6926703),(1236504,6946893),(1572858,6982901),(2097144,7039293)]
set_option maxRecDepth 250000 in
theorem b37 : Good 59768604 r37 := certifyBlock 59768604 2097144 11264 6814027 r37 ok11264 (by decide) e36 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e37 : F 61865748 = 7039293 := b37 (2097144,7039293) (by decide)

def r38 : List (ℕ × ℕ) := [(524286,7095649),(1048572,7151904),(1572858,7208153)]
set_option maxRecDepth 250000 in
theorem b38 : Good 61865748 r38 := certifyBlock 61865748 1572858 11264 7039293 r38 ok11264 (by decide) e37 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e38 : F 63438606 = 7208153 := b38 (1572858,7208153) (by decide)

def r39 : List (ℕ × ℕ) := [(524286,7264276),(572970,7269584),(1048572,7320623),(1572858,7376681),(2097144,7432876)]
set_option maxRecDepth 250000 in
theorem b39 : Good 63438606 r39 := certifyBlock 63438606 2097144 11776 7208153 r39 ok11776 (by decide) e38 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e39 : F 65535750 = 7432876 := b39 (2097144,7432876) (by decide)

def r40 : List (ℕ × ℕ) := [(524286,7488859),(840316,7522641),(1048572,7544974),(1380045,7580265),(1572858,7600828),(2097144,7656979)]
set_option maxRecDepth 250000 in
theorem b40 : Good 65535750 r40 := certifyBlock 65535750 2097144 11776 7432876 r40 ok11776 (by decide) e39 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e40 : F 67632894 = 7656979 := b40 (2097144,7656979) (by decide)

def r41 : List (ℕ × ℕ) := [(524286,7712763),(1048572,7768837),(1572858,7824689)]
set_option maxRecDepth 250000 in
theorem b41 : Good 67632894 r41 := certifyBlock 67632894 1572858 11776 7656979 r41 ok11776 (by decide) e40 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e41 : F 69205752 = 7824689 := b41 (1572858,7824689) (by decide)

def r42 : List (ℕ × ℕ) := [(506172,7878721),(524286,7880642),(1048572,7936534),(1572858,7992299),(2097144,8048308)]
set_option maxRecDepth 250000 in
theorem b42 : Good 69205752 r42 := certifyBlock 69205752 2097144 12288 7824689 r42 ok12288 (by decide) e41 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e42 : F 71302896 = 8048308 := b42 (2097144,8048308) (by decide)

def r43 : List (ℕ × ℕ) := [(524286,8104287),(1048572,8160198),(1095132,8165104),(1572858,8215860),(2097144,8271700)]
set_option maxRecDepth 250000 in
theorem b43 : Good 71302896 r43 := certifyBlock 71302896 2097144 12288 8048308 r43 ok12288 (by decide) e42 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e43 : F 73400040 = 8271700 := b43 (2097144,8271700) (by decide)

def r44 : List (ℕ × ℕ) := [(217021,8294860),(524286,8327438),(1048572,8383211),(1572858,8438857),(1575435,8439145),(2097144,8494397)]
set_option maxRecDepth 250000 in
theorem b44 : Good 73400040 r44 := certifyBlock 73400040 2097144 12288 8271700 r44 ok12288 (by decide) e43 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e44 : F 75497184 = 8494397 := b44 (2097144,8494397) (by decide)

def r45 : List (ℕ × ℕ) := [(524286,8550012),(1048572,8605646),(1572858,8661253),(1944660,8700695),(2097144,8716891)]
set_option maxRecDepth 250000 in
theorem b45 : Good 75497184 r45 := certifyBlock 75497184 2097144 12800 8494397 r45 ok12800 (by decide) e44 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e45 : F 77594328 = 8716891 := b45 (2097144,8716891) (by decide)

def r46 : List (ℕ × ℕ) := [(524286,8772516),(1048572,8828116),(1572858,8883626),(2097144,8939071)]
set_option maxRecDepth 250000 in
theorem b46 : Good 77594328 r46 := certifyBlock 77594328 2097144 12800 8716891 r46 ok12800 (by decide) e45 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e46 : F 79691472 = 8939071 := b46 (2097144,8939071) (by decide)

def r47 : List (ℕ × ℕ) := [(104322,8950090),(524286,8994588),(1048572,9050065),(1261669,9072581),(1572858,9105494),(2097144,9161089)]
set_option maxRecDepth 250000 in
theorem b47 : Good 79691472 r47 := certifyBlock 79691472 2097144 12800 8939071 r47 ok12800 (by decide) e46 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e47 : F 81788616 = 9161089 := b47 (2097144,9161089) (by decide)

def r48 : List (ℕ × ℕ) := [(251733,9187710),(524286,9216537),(1048572,9271724),(1572858,9327234),(2097144,9382664)]
set_option maxRecDepth 250000 in
theorem b48 : Good 81788616 r48 := certifyBlock 81788616 2097144 13312 9161089 r48 ok13312 (by decide) e47 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e48 : F 83885760 = 9382664 := b48 (2097144,9382664) (by decide)

def r49 : List (ℕ × ℕ) := [(293169,9413625),(524286,9438001),(1048572,9493486),(1572858,9548763),(2097144,9604212)]
set_option maxRecDepth 250000 in
theorem b49 : Good 83885760 r49 := certifyBlock 83885760 2097144 13312 9382664 r49 ok13312 (by decide) e48 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e49 : F 85982904 = 9604212 := b49 (2097144,9604212) (by decide)

def r50 : List (ℕ × ℕ) := [(229260,9628379),(524286,9659461),(1048572,9714833),(1572858,9769949),(2097144,9825296)]
set_option maxRecDepth 250000 in
theorem b50 : Good 85982904 r50 := certifyBlock 85982904 2097144 13312 9604212 r50 ok13312 (by decide) e49 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e50 : F 88080048 = 9825296 := b50 (2097144,9825296) (by decide)

def r51 : List (ℕ × ℕ) := [(64902,9832119),(261443,9852785),(524286,9880625)]
set_option maxRecDepth 250000 in
theorem b51 : Good 88080048 r51 := certifyBlock 88080048 524286 13312 9825296 r51 ok13312 (by decide) e50 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e51 : F 88604334 = 9880625 := b51 (524286,9880625) (by decide)

def r52 : List (ℕ × ℕ) := [(524286,9935956),(1048572,9991005),(1374276,10025401),(1572858,10046297),(2097144,10101240)]
set_option maxRecDepth 250000 in
theorem b52 : Good 88604334 r52 := certifyBlock 88604334 2097144 13824 9880625 r52 ok13824 (by decide) e51 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e52 : F 90701478 = 10101240 := b52 (2097144,10101240) (by decide)

def r53 : List (ℕ × ℕ) := [(524286,10156206),(1016670,10207845),(1048572,10211199),(1572858,10266474),(2097144,10321691)]
set_option maxRecDepth 250000 in
theorem b53 : Good 90701478 r53 := certifyBlock 90701478 2097144 13824 10101240 r53 ok13824 (by decide) e52 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e53 : F 92798622 = 10321691 := b53 (2097144,10321691) (by decide)

def r54 : List (ℕ × ℕ) := [(524286,10376752),(561522,10380687),(1048572,10431776),(1572858,10486745),(2097144,10541774)]
set_option maxRecDepth 250000 in
theorem b54 : Good 92798622 r54 := certifyBlock 92798622 2097144 13824 10321691 r54 ok13824 (by decide) e53 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e54 : F 94895766 = 10541774 := b54 (2097144,10541774) (by decide)

def r55 : List (ℕ × ℕ) := [(19956,10543867),(524286,10596785)]
set_option maxRecDepth 250000 in
theorem b55 : Good 94895766 r55 := certifyBlock 94895766 524286 13824 10541774 r55 ok13824 (by decide) e54 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e55 : F 95420052 = 10596785 := b55 (524286,10596785) (by decide)

def r56 : List (ℕ × ℕ) := [(333377,10631614),(524286,10651494),(964290,10697708),(1048572,10706542),(1572858,10761605),(2097144,10816683)]
set_option maxRecDepth 250000 in
theorem b56 : Good 95420052 r56 := certifyBlock 95420052 2097144 14336 10596785 r56 ok14336 (by decide) e55 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e56 : F 97517196 = 10816683 := b56 (2097144,10816683) (by decide)

def r57 : List (ℕ × ℕ) := [(251715,10842942),(524286,10871545),(1048572,10926258),(1558821,10979465),(1572858,10980895),(2097144,11035806)]
set_option maxRecDepth 250000 in
theorem b57 : Good 97517196 r57 := certifyBlock 97517196 2097144 14336 10816683 r57 ok14336 (by decide) e56 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e57 : F 99614340 = 11035806 := b57 (2097144,11035806) (by decide)

def r58 : List (ℕ × ℕ) := [(524286,11090891),(690384,11108192),(1048572,11145640),(1572858,11200488),(1848927,11229265),(2097144,11255319)]
set_option maxRecDepth 250000 in
theorem b58 : Good 99614340 r58 := certifyBlock 99614340 2097144 14336 11035806 r58 ok14336 (by decide) e57 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e58 : F 101711484 = 11255319 := b58 (2097144,11255319) (by decide)

def r59 : List (ℕ × ℕ) := [(524286,11310080),(841440,11343268),(1048572,11364911)]
set_option maxRecDepth 250000 in
theorem b59 : Good 101711484 r59 := certifyBlock 101711484 1048572 14336 11255319 r59 ok14336 (by decide) e58 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e59 : F 102760056 = 11364911 := b59 (1048572,11364911) (by decide)

def r60 : List (ℕ × ℕ) := [(392248,11405867),(524286,11419643),(818895,11450429),(1048572,11474493),(1572858,11529141),(1783344,11551059),(2097144,11584003)]
set_option maxRecDepth 250000 in
theorem b60 : Good 102760056 r60 := certifyBlock 102760056 2097144 14848 11364911 r60 ok14848 (by decide) e59 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e60 : F 104857200 = 11584003 := b60 (2097144,11584003) (by decide)

def r61 : List (ℕ × ℕ) := [(524286,11638597),(591870,11645656),(1048572,11693363),(1443243,11734473),(1572858,11747921),(2097144,11802524)]
set_option maxRecDepth 250000 in
theorem b61 : Good 104857200 r61 := certifyBlock 104857200 2097144 14848 11584003 r61 ok14848 (by decide) e60 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e61 : F 106954344 = 11802524 := b61 (2097144,11802524) (by decide)

def r62 : List (ℕ × ℕ) := [(145452,11817720),(524286,11857351),(894675,11895976),(1048572,11912001),(1572858,11966522),(1598979,11969229),(2097144,12021153)]
set_option maxRecDepth 250000 in
theorem b62 : Good 106954344 r62 := certifyBlock 106954344 2097144 14848 11802524 r62 ok14848 (by decide) e61 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e62 : F 109051488 = 12021153 := b62 (2097144,12021153) (by decide)

def r63 : List (ℕ × ℕ) := [(161112,12037912),(524286,12075739),(779259,12102240),(1048572,12130252)]
set_option maxRecDepth 250000 in
theorem b63 : Good 109051488 r63 := certifyBlock 109051488 1048572 14848 12021153 r63 ok14848 (by decide) e62 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e63 : F 110100060 = 12130252 := b63 (1048572,12130252) (by decide)

def r64 : List (ℕ × ℕ) := [(309639,12162341),(407648,12172628),(524286,12184778),(850548,12218713),(1048572,12239455),(1357896,12271577),(1572858,12294098),(1833672,12321251),(2097144,12348746)]
set_option maxRecDepth 250000 in
theorem b64 : Good 110100060 r64 := certifyBlock 110100060 2097144 15360 12130252 r64 ok15360 (by decide) e63 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e64 : F 112197204 = 12348746 := b64 (2097144,12348746) (by decide)

def r65 : List (ℕ × ℕ) := [(183594,12367753),(524286,12403090),(602112,12411160),(992775,12451815),(1048572,12457634),(1358670,12489902),(1572858,12512144),(1701453,12525394),(2020881,12558576),(2097144,12566488)]
set_option maxRecDepth 250000 in
theorem b65 : Good 112197204 r65 := certifyBlock 112197204 2097144 15360 12348746 r65 ok15360 (by decide) e64 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e65 : F 114294348 = 12566488 := b65 (2097144,12566488) (by decide)

def r66 : List (ℕ × ℕ) := [(222375,12589712),(502599,12618707),(524286,12620901),(763554,12645916),(1008435,12671346),(1048572,12675567),(1237305,12695173),(1451748,12717528),(1572858,12730070),(1652943,12738372),(1840539,12757818),(2015553,12775908),(2097144,12784420)]
set_option maxRecDepth 250000 in
theorem b66 : Good 114294348 r66 := certifyBlock 114294348 2097144 15360 12566488 r66 ok15360 (by decide) e65 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e66 : F 116391492 = 12784420 := b66 (2097144,12784420) (by decide)

def r67 : List (ℕ × ℕ) := [(81219,12792900),(234147,12808652),(375915,12823288),(507639,12836950),(524286,12838636),(630597,12849594),(744393,12861441),(851016,12872459),(950178,12882748),(1042779,12892531),(1048572,12893111),(1130826,12901647),(1212870,12910144),(1289343,12918171),(1361586,12925629),(1400445,12929712),(1428708,12932640),(1491807,12939105),(1549992,12945127),(1572858,12947500)]
set_option maxRecDepth 250000 in
theorem b67 : Good 116391492 r67 := certifyBlock 116391492 1572858 15360 12784420 r67 ok15360 (by decide) e66 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e67 : F 117964350 = 12947500 := b67 (1572858,12947500) (by decide)

def r68 : List (ℕ × ℕ) := [(31332,12950743),(81876,12956017),(129342,12960997),(174162,12965640),(215949,12969986),(255063,12974005),(291234,12977712),(324597,12981233),(356286,12984525),(385914,12987561),(413238,12990385),(438654,12993045),(462594,12995564),(485265,12997910),(506379,13000114),(524286,13002029),(526215,13002228),(545241,13004187),(562872,13006038),(579531,13007743),(594876,13009324),(609105,13010826),(622623,13012229),(635250,13013550),(647139,13014794),(658335,13015973),(668946,13017052),(678657,13018055),(687684,13018986),(696063,13019852),(703857,13020660),(711129,13021426),(718023,13022157),(724602,13022798),(730371,13023405),(735834,13023981),(741018,13024540),(746049,13025054),(750675,13025530),(754959,13025983),(759036,13026387),(762672,13026755),(765984,13027102),(769107,13027418),(771951,13027717),(774642,13027996),(777153,13028239),(779340,13028475),(781464,13028711),(783588,13028928),(785541,13029120),(787269,13029301),(788898,13029470),(790419,13029635),(791904,13029785),(793254,13029936),(794613,13030083),(795936,13030227),(797232,13030361),(798438,13030480),(799509,13030590),(800499,13030694),(801435,13030799),(802380,13030897),(803262,13030995),(804144,13031086),(804963,13031172),(805737,13031263),(806556,13031351),(807348,13031437),(808122,13031518),(808851,13031585),(809454,13031655),(810084,13031721),(810678,13031783),(811236,13031844),(811785,13031900),(812289,13031958),(812811,13032012),(813297,13032058),(813711,13032100),(814089,13032127),(814332,13032152),(814557,13032182),(814827,13032204),(815025,13032220),(815169,13032234),(815295,13032248),(815421,13032260),(815529,13032270),(815619,13032276),(815673,13032280),(815709,13032283),(815736,13032288),(815781,13032291),(815808,13032294),(815835,13032298),(815871,13032301),(815898,13032303),(815916,13032305),(815934,13032307),(815952,13032310),(815979,13032314),(816015,13032316),(816033,13032318),(816051,13032321),(816078,13032324),(816105,13032330),(816159,13032333),(816186,13032337),(816222,13032342),(816267,13032351),(816348,13032361),(816438,13032372),(816537,13032383),(816636,13032390),(816699,13032397),(816762,13032405),(816834,13032415),(816924,13032426),(817023,13032439),(817140,13032453),(817266,13032464),(817365,13032482),(817527,13032504),(817725,13032521),(817878,13032536),(818013,13032554),(818175,13032572),(818337,13032588),(818481,13032609),(818670,13032633),(818886,13032664),(819165,13032690),(819399,13032714),(819615,13032731),(819768,13032746),(819903,13032758),(820011,13032774),(820155,13032784),(820245,13032799),(820380,13032818),(820551,13032833),(820686,13032847),(820812,13032867),(820992,13032884),(821145,13032897),(821262,13032908),(821361,13032915),(821424,13032917),(1048572,13056574),(1572858,13110911),(2097144,13165268)]
set_option maxRecDepth 250000 in
theorem b68 : Good 117964350 r68 := certifyBlock 117964350 2097144 15872 12947500 r68 ok15872 (by decide) e67 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e68 : F 120061494 = 13165268 := b68 (2097144,13165268) (by decide)

def r69 : List (ℕ × ℕ) := [(524286,13219757),(1048572,13273977),(1572858,13328169),(2097144,13382332)]
set_option maxRecDepth 250000 in
theorem b69 : Good 120061494 r69 := certifyBlock 120061494 2097144 15872 13165268 r69 ok15872 (by decide) e68 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e69 : F 122158638 = 13382332 := b69 (2097144,13382332) (by decide)

def r70 : List (ℕ × ℕ) := [(524286,13436926),(1048572,13491041),(1572858,13545325),(2097144,13599610)]
set_option maxRecDepth 250000 in
theorem b70 : Good 122158638 r70 := certifyBlock 122158638 2097144 15872 13382332 r70 ok15872 (by decide) e69 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e70 : F 124255782 = 13599610 := b70 (2097144,13599610) (by decide)

def r71 : List (ℕ × ℕ) := [(524286,13653892),(728453,13675015),(1048572,13708107),(1572858,13762424)]
set_option maxRecDepth 250000 in
theorem b71 : Good 124255782 r71 := certifyBlock 124255782 1572858 15872 13599610 r71 ok15872 (by decide) e70 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e71 : F 125828640 = 13762424 := b71 (1572858,13762424) (by decide)

def r72 : List (ℕ × ℕ) := [(524286,13816474),(1048572,13870616),(1572858,13924905),(2097144,13979156)]
set_option maxRecDepth 250000 in
theorem b72 : Good 125828640 r72 := certifyBlock 125828640 2097144 16384 13762424 r72 ok16384 (by decide) e71 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e72 : F 127925784 = 13979156 := b72 (2097144,13979156) (by decide)

def r73 : List (ℕ × ℕ) := [(524286,14033070),(1048572,14087354),(1572858,14141461),(2097144,14195567)]
set_option maxRecDepth 250000 in
theorem b73 : Good 127925784 r73 := certifyBlock 127925784 2097144 16384 13979156 r73 ok16384 (by decide) e72 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e73 : F 130022928 = 14195567 := b73 (2097144,14195567) (by decide)

def r74 : List (ℕ × ℕ) := [(524286,14249684),(1048572,14303925),(1572858,14358116),(2041686,14406131),(2097144,14411908)]
set_option maxRecDepth 250000 in
theorem b74 : Good 130022928 r74 := certifyBlock 130022928 2097144 16384 14195567 r74 ok16384 (by decide) e73 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e74 : F 132120072 = 14411908 := b74 (2097144,14411908) (by decide)

def r75 : List (ℕ × ℕ) := [(524286,14465998),(1048572,14520238),(1572858,14574063),(2097144,14628086)]
set_option maxRecDepth 250000 in
theorem b75 : Good 132120072 r75 := certifyBlock 132120072 2097144 16384 14411908 r75 ok16384 (by decide) e74 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e75 : F 134217216 = 14628086 := b75 (2097144,14628086) (by decide)

def r76 : List (ℕ × ℕ) := [(524286,14682235),(1048572,14736062),(1572858,14789825),(2097144,14844003)]
set_option maxRecDepth 250000 in
theorem b76 : Good 134217216 r76 := certifyBlock 134217216 2097144 16896 14628086 r76 ok16896 (by decide) e75 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e76 : F 136314360 = 14844003 := b76 (2097144,14844003) (by decide)

def r77 : List (ℕ × ℕ) := [(524286,14897848),(1048572,14952060),(1572858,15006048),(2097144,15059997)]
set_option maxRecDepth 250000 in
theorem b77 : Good 136314360 r77 := certifyBlock 136314360 2097144 16896 14844003 r77 ok16896 (by decide) e76 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e77 : F 138411504 = 15059997 := b77 (2097144,15059997) (by decide)

def r78 : List (ℕ × ℕ) := [(524286,15114024),(598712,15121619),(1048572,15167737),(1572858,15221745),(2097144,15275666)]
set_option maxRecDepth 250000 in
theorem b78 : Good 138411504 r78 := certifyBlock 138411504 2097144 16896 15059997 r78 ok16896 (by decide) e77 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e78 : F 140508648 = 15275666 := b78 (2097144,15275666) (by decide)

def r79 : List (ℕ × ℕ) := [(524286,15329622),(1048572,15383462),(1572858,15437334),(2097144,15490911)]
set_option maxRecDepth 250000 in
theorem b79 : Good 140508648 r79 := certifyBlock 140508648 2097144 16896 15275666 r79 ok16896 (by decide) e78 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e79 : F 142605792 = 15490911 := b79 (2097144,15490911) (by decide)

def r80 : List (ℕ × ℕ) := [(524286,15544805),(1048572,15598698),(1572858,15652419),(2097144,15706324)]
set_option maxRecDepth 250000 in
theorem b80 : Good 142605792 r80 := certifyBlock 142605792 2097144 17408 15490911 r80 ok17408 (by decide) e79 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e80 : F 144702936 = 15706324 := b80 (2097144,15706324) (by decide)

def r81 : List (ℕ × ℕ) := [(524286,15760110),(1048572,15813927),(1104416,15819633),(1572858,15867866),(2097144,15921588)]
set_option maxRecDepth 250000 in
theorem b81 : Good 144702936 r81 := certifyBlock 144702936 2097144 17408 15706324 r81 ok17408 (by decide) e80 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e81 : F 146800080 = 15921588 := b81 (2097144,15921588) (by decide)

def r82 : List (ℕ × ℕ) := [(524286,15975503),(1048572,16029116),(1572858,16082927),(2097144,16136629)]
set_option maxRecDepth 250000 in
theorem b82 : Good 146800080 r82 := certifyBlock 146800080 2097144 17408 15921588 r82 ok17408 (by decide) e81 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e82 : F 148897224 = 16136629 := b82 (2097144,16136629) (by decide)

def r83 : List (ℕ × ℕ) := [(524286,16190291),(1048572,16244085),(1572858,16297903),(2097144,16351617)]
set_option maxRecDepth 250000 in
theorem b83 : Good 148897224 r83 := certifyBlock 148897224 2097144 17408 16136629 r83 ok17408 (by decide) e82 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e83 : F 150994368 = 16351617 := b83 (2097144,16351617) (by decide)

def r84 : List (ℕ × ℕ) := [(524286,16405208)]
set_option maxRecDepth 250000 in
theorem b84 : Good 150994368 r84 := certifyBlock 150994368 524286 17408 16351617 r84 ok17408 (by decide) e83 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e84 : F 151518654 = 16405208 := b84 (524286,16405208) (by decide)

def r85 : List (ℕ × ℕ) := [(524286,16458703),(919831,16499383),(1048572,16512617),(1572858,16566281),(2097144,16619995)]
set_option maxRecDepth 250000 in
theorem b85 : Good 151518654 r85 := certifyBlock 151518654 2097144 17920 16405208 r85 ok17920 (by decide) e84 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e85 : F 153615798 = 16619995 := b85 (2097144,16619995) (by decide)

def r86 : List (ℕ × ℕ) := [(524286,16673752),(1048572,16727464),(1572858,16781111),(2097144,16834572)]
set_option maxRecDepth 250000 in
theorem b86 : Good 153615798 r86 := certifyBlock 153615798 2097144 17920 16619995 r86 ok17920 (by decide) e85 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e86 : F 155712942 = 16834572 := b86 (2097144,16834572) (by decide)

def r87 : List (ℕ × ℕ) := [(524286,16888286),(1048572,16941846),(1572858,16995507),(2097144,17049033)]
set_option maxRecDepth 250000 in
theorem b87 : Good 155712942 r87 := certifyBlock 155712942 2097144 17920 16834572 r87 ok17920 (by decide) e86 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e87 : F 157810086 = 17049033 := b87 (2097144,17049033) (by decide)

def r88 : List (ℕ × ℕ) := [(524286,17102565),(1048572,17156120),(1086024,17159934),(1572858,17209600),(2097144,17263030)]
set_option maxRecDepth 250000 in
theorem b88 : Good 157810086 r88 := certifyBlock 157810086 2097144 17920 17049033 r88 ok17920 (by decide) e87 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e88 : F 159907230 = 17263030 := b88 (2097144,17263030) (by decide)

def r89 : List (ℕ × ℕ) := [(524286,17316669)]
set_option maxRecDepth 250000 in
theorem b89 : Good 159907230 r89 := certifyBlock 159907230 524286 17920 17263030 r89 ok17920 (by decide) e88 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e89 : F 160431516 = 17316669 := b89 (524286,17316669) (by decide)

def r90 : List (ℕ × ℕ) := [(524286,17370019),(1048572,17423546),(1572858,17477161),(2097144,17530598)]
set_option maxRecDepth 250000 in
theorem b90 : Good 160431516 r90 := certifyBlock 160431516 2097144 18432 17316669 r90 ok18432 (by decide) e89 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e90 : F 162528660 = 17530598 := b90 (2097144,17530598) (by decide)

def r91 : List (ℕ × ℕ) := [(524286,17584123),(1048572,17637602),(1572858,17691126),(2097144,17744487)]
set_option maxRecDepth 250000 in
theorem b91 : Good 162528660 r91 := certifyBlock 162528660 2097144 18432 17530598 r91 ok18432 (by decide) e90 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e91 : F 164625804 = 17744487 := b91 (2097144,17744487) (by decide)

def r92 : List (ℕ × ℕ) := [(524286,17797932),(545540,17800064),(1048572,17851365),(1572858,17904678),(2097144,17958207)]
set_option maxRecDepth 250000 in
theorem b92 : Good 164625804 r92 := certifyBlock 164625804 2097144 18432 17744487 r92 ok18432 (by decide) e91 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e92 : F 166722948 = 17958207 := b92 (2097144,17958207) (by decide)

def r93 : List (ℕ × ℕ) := [(524286,18011598),(1048572,18065167),(1572858,18118455),(2097144,18171867)]
set_option maxRecDepth 250000 in
theorem b93 : Good 166722948 r93 := certifyBlock 166722948 2097144 18432 17958207 r93 ok18432 (by decide) e92 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e93 : F 168820092 = 18171867 := b93 (2097144,18171867) (by decide)

def r94 : List (ℕ × ℕ) := [(524286,18225106),(1048572,18278572)]
set_option maxRecDepth 250000 in
theorem b94 : Good 168820092 r94 := certifyBlock 168820092 1048572 18432 18171867 r94 ok18432 (by decide) e93 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e94 : F 169868664 = 18278572 := b94 (1048572,18278572) (by decide)

def r95 : List (ℕ × ℕ) := [(524286,18332085),(1048572,18385503),(1383915,18419642),(1572858,18438746),(2097144,18492221)]
set_option maxRecDepth 250000 in
theorem b95 : Good 169868664 r95 := certifyBlock 169868664 2097144 18944 18278572 r95 ok18944 (by decide) e94 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e95 : F 171965808 = 18492221 := b95 (2097144,18492221) (by decide)

def r96 : List (ℕ × ℕ) := [(524286,18545613),(1048572,18598916),(1572858,18652227),(2097144,18705392)]
set_option maxRecDepth 250000 in
theorem b96 : Good 171965808 r96 := certifyBlock 171965808 2097144 18944 18492221 r96 ok18944 (by decide) e95 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e96 : F 174062952 = 18705392 := b96 (2097144,18705392) (by decide)

def r97 : List (ℕ × ℕ) := [(524286,18758648),(1048572,18812168),(1572858,18865468),(2097144,18918545)]
set_option maxRecDepth 250000 in
theorem b97 : Good 174062952 r97 := certifyBlock 174062952 2097144 18944 18705392 r97 ok18944 (by decide) e96 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e97 : F 176160096 = 18918545 := b97 (2097144,18918545) (by decide)

def r98 : List (ℕ × ℕ) := [(524286,18971934),(978474,19018123),(1048572,19025249),(1572858,19078511),(2097144,19131748)]
set_option maxRecDepth 250000 in
theorem b98 : Good 176160096 r98 := certifyBlock 176160096 2097144 18944 18918545 r98 ok18944 (by decide) e97 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e98 : F 178257240 = 19131748 := b98 (2097144,19131748) (by decide)

def r99 : List (ℕ × ℕ) := [(524286,19184945),(1048572,19238118)]
set_option maxRecDepth 250000 in
theorem b99 : Good 178257240 r99 := certifyBlock 178257240 1048572 18944 19131748 r99 ok18944 (by decide) e98 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e99 : F 179305812 = 19238118 := b99 (1048572,19238118) (by decide)

def r100 : List (ℕ × ℕ) := [(524286,19291357),(1048572,19344307),(1572858,19397667),(2097144,19450771)]
set_option maxRecDepth 250000 in
theorem b100 : Good 179305812 r100 := certifyBlock 179305812 2097144 19456 19238118 r100 ok19456 (by decide) e99 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e100 : F 181402956 = 19450771 := b100 (2097144,19450771) (by decide)

def r101 : List (ℕ × ℕ) := [(524286,19504113),(1048572,19557151),(1421184,19595149),(1572858,19610435),(2097144,19663748)]
set_option maxRecDepth 250000 in
theorem b101 : Good 181402956 r101 := certifyBlock 181402956 2097144 19456 19450771 r101 ok19456 (by decide) e100 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e101 : F 183500100 = 19663748 := b101 (2097144,19663748) (by decide)

def r102 : List (ℕ × ℕ) := [(524286,19716957),(1048572,19769981),(1572858,19823045),(2097144,19876071)]
set_option maxRecDepth 250000 in
theorem b102 : Good 183500100 r102 := certifyBlock 183500100 2097144 19456 19663748 r102 ok19456 (by decide) e101 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e102 : F 185597244 = 19876071 := b102 (2097144,19876071) (by decide)

def r103 : List (ℕ × ℕ) := [(524286,19929245),(1048572,19982234),(1572858,20035415),(2097144,20088795)]
set_option maxRecDepth 250000 in
theorem b103 : Good 185597244 r103 := certifyBlock 185597244 2097144 19456 19876071 r103 ok19456 (by decide) e102 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e103 : F 187694388 = 20088795 := b103 (2097144,20088795) (by decide)

def r104 : List (ℕ × ℕ) := [(524286,20141932),(611499,20150826),(1048572,20195128),(1572858,20248518)]
set_option maxRecDepth 250000 in
theorem b104 : Good 187694388 r104 := certifyBlock 187694388 1572858 19456 20088795 r104 ok19456 (by decide) e103 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e104 : F 189267246 = 20248518 := b104 (1572858,20248518) (by decide)

def r105 : List (ℕ × ℕ) := [(524286,20301538),(1048572,20354787),(1572858,20407915),(2097144,20460961)]
set_option maxRecDepth 250000 in
theorem b105 : Good 189267246 r105 := certifyBlock 189267246 2097144 19968 20248518 r105 ok19968 (by decide) e104 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e105 : F 191364390 = 20460961 := b105 (2097144,20460961) (by decide)

def r106 : List (ℕ × ℕ) := [(524286,20514005),(1048572,20566952),(1572858,20619912),(2097144,20672881)]
set_option maxRecDepth 250000 in
theorem b106 : Good 191364390 r106 := certifyBlock 191364390 2097144 19968 20460961 r106 ok19968 (by decide) e105 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e106 : F 193461534 = 20672881 := b106 (2097144,20672881) (by decide)

def r107 : List (ℕ × ℕ) := [(123284,20685390),(524286,20726041),(1048572,20778973),(1572858,20831931),(2097144,20884819)]
set_option maxRecDepth 250000 in
theorem b107 : Good 193461534 r107 := certifyBlock 193461534 2097144 19968 20672881 r107 ok19968 (by decide) e106 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e107 : F 195558678 = 20884819 := b107 (2097144,20884819) (by decide)

def r108 : List (ℕ × ℕ) := [(524286,20937952),(1048572,20990849),(1572858,21043890),(2097144,21096945)]
set_option maxRecDepth 250000 in
theorem b108 : Good 195558678 r108 := certifyBlock 195558678 2097144 19968 20884819 r108 ok19968 (by decide) e107 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e108 : F 197655822 = 21096945 := b108 (2097144,21096945) (by decide)

def r109 : List (ℕ × ℕ) := [(524286,21149623),(1007354,21198448),(1048572,21202608),(1572858,21255697)]
set_option maxRecDepth 250000 in
theorem b109 : Good 197655822 r109 := certifyBlock 197655822 1572858 19968 21096945 r109 ok19968 (by decide) e108 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e109 : F 199228680 = 21255697 := b109 (1572858,21255697) (by decide)

def r110 : List (ℕ × ℕ) := [(524286,21308476),(1048572,21361528),(1572858,21414389),(2097144,21467360)]
set_option maxRecDepth 250000 in
theorem b110 : Good 199228680 r110 := certifyBlock 199228680 2097144 20480 21255697 r110 ok20480 (by decide) e109 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e110 : F 201325824 = 21467360 := b110 (2097144,21467360) (by decide)

def r111 : List (ℕ × ℕ) := [(524286,21520354),(1048572,21573198),(1572858,21626140),(2097144,21679019)]
set_option maxRecDepth 250000 in
theorem b111 : Good 201325824 r111 := certifyBlock 201325824 2097144 20480 21467360 r111 ok20480 (by decide) e110 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e111 : F 203422968 = 21679019 := b111 (2097144,21679019) (by decide)

def r112 : List (ℕ × ℕ) := [(114259,21690651),(524286,21731937),(1048572,21784787),(1572858,21837597),(2097144,21890517)]
set_option maxRecDepth 250000 in
theorem b112 : Good 203422968 r112 := certifyBlock 203422968 2097144 20480 21679019 r112 ok20480 (by decide) e111 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e112 : F 205520112 = 21890517 := b112 (2097144,21890517) (by decide)

def r113 : List (ℕ × ℕ) := [(524286,21943374),(1048572,21996241),(1572858,22049107),(2097144,22101998)]
set_option maxRecDepth 250000 in
theorem b113 : Good 205520112 r113 := certifyBlock 205520112 2097144 20480 21890517 r113 ok20480 (by decide) e112 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e113 : F 207617256 = 22101998 := b113 (2097144,22101998) (by decide)

def r114 : List (ℕ × ℕ) := [(524286,22154769),(595900,22162010),(1048572,22207720),(1572858,22260465),(2097144,22313139)]
set_option maxRecDepth 250000 in
theorem b114 : Good 207617256 r114 := certifyBlock 207617256 2097144 20480 22101998 r114 ok20480 (by decide) e113 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e114 : F 209714400 = 22313139 := b114 (2097144,22313139) (by decide)

def r115 : List (ℕ × ℕ) := [(524286,22365788),(1048572,22418676),(1572858,22471494),(2097144,22524384)]
set_option maxRecDepth 250000 in
theorem b115 : Good 209714400 r115 := certifyBlock 209714400 2097144 20992 22313139 r115 ok20992 (by decide) e114 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e115 : F 211811544 = 22524384 := b115 (2097144,22524384) (by decide)

def r116 : List (ℕ × ℕ) := [(524286,22577288),(879522,22613050),(1048572,22630175),(1572858,22682867),(2097144,22735544)]
set_option maxRecDepth 250000 in
theorem b116 : Good 211811544 r116 := certifyBlock 211811544 2097144 20992 22524384 r116 ok20992 (by decide) e115 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e116 : F 213908688 = 22735544 := b116 (2097144,22735544) (by decide)

def r117 : List (ℕ × ℕ) := [(524286,22788393),(1048572,22841022),(1572858,22893811),(2097144,22946474)]
set_option maxRecDepth 250000 in
theorem b117 : Good 213908688 r117 := certifyBlock 213908688 2097144 20992 22735544 r117 ok20992 (by decide) e116 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e117 : F 216005832 = 22946474 := b117 (2097144,22946474) (by decide)

def r118 : List (ℕ × ℕ) := [(524286,22999118),(970114,23043839),(1048572,23051757),(1572858,23104580),(2097144,23157169)]
set_option maxRecDepth 250000 in
theorem b118 : Good 216005832 r118 := certifyBlock 216005832 2097144 20992 22946474 r118 ok20992 (by decide) e117 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e118 : F 218102976 = 23157169 := b118 (2097144,23157169) (by decide)

def r119 : List (ℕ × ℕ) := [(524286,23209911),(1048572,23262591),(1572858,23315343),(2097144,23367958)]
set_option maxRecDepth 250000 in
theorem b119 : Good 218102976 r119 := certifyBlock 218102976 2097144 20992 23157169 r119 ok20992 (by decide) e118 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e119 : F 220200120 = 23367958 := b119 (2097144,23367958) (by decide)

def r120 : List (ℕ × ℕ) := [(524286,23420839),(868322,23455428),(1048572,23473524),(1572858,23526455),(2097144,23578982)]
set_option maxRecDepth 250000 in
theorem b120 : Good 220200120 r120 := certifyBlock 220200120 2097144 21504 23367958 r120 ok21504 (by decide) e119 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e120 : F 222297264 = 23578982 := b120 (2097144,23578982) (by decide)

def r121 : List (ℕ × ℕ) := [(524286,23631516),(1048572,23684204),(1572858,23736931),(2097144,23789477)]
set_option maxRecDepth 250000 in
theorem b121 : Good 222297264 r121 := certifyBlock 222297264 2097144 21504 23578982 r121 ok21504 (by decide) e120 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e121 : F 224394408 = 23789477 := b121 (2097144,23789477) (by decide)

def r122 : List (ℕ × ℕ) := [(524286,23842196),(584129,23848170),(1048572,23894672),(1572858,23947370),(2097144,23999927)]
set_option maxRecDepth 250000 in
theorem b122 : Good 224394408 r122 := certifyBlock 224394408 2097144 21504 23789477 r122 ok21504 (by decide) e121 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e122 : F 226491552 = 23999927 := b122 (2097144,23999927) (by decide)

def r123 : List (ℕ × ℕ) := [(524286,24052598),(1048572,24105104),(1572858,24157844),(2097144,24210504)]
set_option maxRecDepth 250000 in
theorem b123 : Good 226491552 r123 := certifyBlock 226491552 2097144 21504 23999927 r123 ok21504 (by decide) e122 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e123 : F 228588696 = 24210504 := b123 (2097144,24210504) (by decide)

def r124 : List (ℕ × ℕ) := [(120890,24222530),(524286,24262978),(1048572,24315531),(1572858,24368031),(2097144,24420585)]
set_option maxRecDepth 250000 in
theorem b124 : Good 228588696 r124 := certifyBlock 228588696 2097144 21504 24210504 r124 ok21504 (by decide) e123 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e124 : F 230685840 = 24420585 := b124 (2097144,24420585) (by decide)

def r125 : List (ℕ × ℕ) := [(524286,24473081)]
set_option maxRecDepth 250000 in
theorem b125 : Good 230685840 r125 := certifyBlock 230685840 524286 21504 24420585 r125 ok21504 (by decide) e124 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e125 : F 231210126 = 24473081 := b125 (524286,24473081) (by decide)

def r126 : List (ℕ × ℕ) := [(524286,24525792),(1048572,24578379),(1055880,24579085),(1572858,24630835),(2097144,24683507)]
set_option maxRecDepth 250000 in
theorem b126 : Good 231210126 r126 := certifyBlock 231210126 2097144 22016 24473081 r126 ok22016 (by decide) e125 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e126 : F 233307270 = 24683507 := b126 (2097144,24683507) (by decide)

def r127 : List (ℕ × ℕ) := [(524286,24736097),(1048572,24788656),(1572858,24841029),(2097144,24893597)]
set_option maxRecDepth 250000 in
theorem b127 : Good 233307270 r127 := certifyBlock 233307270 2097144 22016 24683507 r127 ok22016 (by decide) e126 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e127 : F 235404414 = 24893597 := b127 (2097144,24893597) (by decide)

def r128 : List (ℕ × ℕ) := [(248865,24918558),(524286,24946114),(1048572,24998512),(1572858,25050883),(2097144,25103296)]
set_option maxRecDepth 250000 in
theorem b128 : Good 235404414 r128 := certifyBlock 235404414 2097144 22016 24893597 r128 ok22016 (by decide) e127 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e128 : F 237501558 = 25103296 := b128 (2097144,25103296) (by decide)

def r129 : List (ℕ × ℕ) := [(524286,25155759),(1048572,25208282),(1376714,25241231),(1572858,25260942),(2097144,25313454)]
set_option maxRecDepth 250000 in
theorem b129 : Good 237501558 r129 := certifyBlock 237501558 2097144 22016 25103296 r129 ok22016 (by decide) e128 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e129 : F 239598702 = 25313454 := b129 (2097144,25313454) (by decide)

def r130 : List (ℕ × ℕ) := [(524286,25366097),(1048572,25418472),(1572858,25470849),(2097144,25523299)]
set_option maxRecDepth 250000 in
theorem b130 : Good 239598702 r130 := certifyBlock 239598702 2097144 22016 25313454 r130 ok22016 (by decide) e129 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e130 : F 241695846 = 25523299 := b130 (2097144,25523299) (by decide)

def r131 : List (ℕ × ℕ) := [(247820,25548053),(524286,25575789)]
set_option maxRecDepth 250000 in
theorem b131 : Good 241695846 r131 := certifyBlock 241695846 524286 22016 25523299 r131 ok22016 (by decide) e130 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e131 : F 242220132 = 25575789 := b131 (524286,25575789) (by decide)

def r132 : List (ℕ × ℕ) := [(524286,25628168),(1048572,25680622),(1572858,25732967),(2097144,25785334)]
set_option maxRecDepth 250000 in
theorem b132 : Good 242220132 r132 := certifyBlock 242220132 2097144 22528 25575789 r132 ok22528 (by decide) e131 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e132 : F 244317276 = 25785334 := b132 (2097144,25785334) (by decide)

def r133 : List (ℕ × ℕ) := [(524286,25837723),(541199,25839438),(1048572,25890203),(1572858,25942593),(2097144,25994966)]
set_option maxRecDepth 250000 in
theorem b133 : Good 244317276 r133 := certifyBlock 244317276 2097144 22528 25785334 r133 ok22528 (by decide) e132 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e133 : F 246414420 = 25994966 := b133 (2097144,25994966) (by decide)

def r134 : List (ℕ × ℕ) := [(524286,26047351),(1048572,26099715),(1212212,26116132),(1572858,26152263),(2097144,26204602)]
set_option maxRecDepth 250000 in
theorem b134 : Good 246414420 r134 := certifyBlock 246414420 2097144 22528 25994966 r134 ok22528 (by decide) e133 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e134 : F 248511564 = 26204602 := b134 (2097144,26204602) (by decide)

def r135 : List (ℕ × ℕ) := [(524286,26256941),(1048572,26309266),(1572858,26361513),(1743661,26378667),(2097144,26413873)]
set_option maxRecDepth 250000 in
theorem b135 : Good 248511564 r135 := certifyBlock 248511564 2097144 22528 26204602 r135 ok22528 (by decide) e134 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e135 : F 250608708 = 26413873 := b135 (2097144,26413873) (by decide)

def r136 : List (ℕ × ℕ) := [(524286,26466022),(1048572,26518219),(1572858,26570586),(2097144,26622712)]
set_option maxRecDepth 250000 in
theorem b136 : Good 250608708 r136 := certifyBlock 250608708 2097144 22528 26413873 r136 ok22528 (by decide) e135 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e136 : F 252705852 = 26622712 := b136 (2097144,26622712) (by decide)

def r137 : List (ℕ × ℕ) := [(43456,26627105),(524286,26675096),(1048572,26727315)]
set_option maxRecDepth 250000 in
theorem b137 : Good 252705852 r137 := certifyBlock 252705852 1048572 22528 26622712 r137 ok22528 (by decide) e136 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e137 : F 253754424 = 26727315 := b137 (1048572,26727315) (by decide)

def r138 : List (ℕ × ℕ) := [(524286,26779660),(1048572,26832077),(1355045,26862445),(1572858,26884158),(2097144,26936190)]
set_option maxRecDepth 250000 in
theorem b138 : Good 253754424 r138 := certifyBlock 253754424 2097144 23040 26727315 r138 ok23040 (by decide) e137 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e138 : F 255851568 = 26936190 := b138 (2097144,26936190) (by decide)

def r139 : List (ℕ × ℕ) := [(524286,26988612),(1048572,27040828),(1493631,27085051),(1572858,27092951),(2097144,27145156)]
set_option maxRecDepth 250000 in
theorem b139 : Good 255851568 r139 := certifyBlock 255851568 2097144 23040 26936190 r139 ok23040 (by decide) e138 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e139 : F 257948712 = 27145156 := b139 (2097144,27145156) (by decide)

def r140 : List (ℕ × ℕ) := [(524286,27197621),(1048572,27250000),(1511244,27296079),(1572858,27302248),(2097144,27354564)]
set_option maxRecDepth 250000 in
theorem b140 : Good 257948712 r140 := certifyBlock 257948712 2097144 23040 27145156 r140 ok23040 (by decide) e139 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e140 : F 260045856 = 27354564 := b140 (2097144,27354564) (by decide)

def r141 : List (ℕ × ℕ) := [(524286,27406617),(1048572,27458822),(1418866,27495772),(1572858,27511187),(2097144,27563360)]
set_option maxRecDepth 250000 in
theorem b141 : Good 260045856 r141 := certifyBlock 260045856 2097144 23040 27354564 r141 ok23040 (by decide) e140 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e141 : F 262143000 = 27563360 := b141 (2097144,27563360) (by decide)

def r142 : List (ℕ × ℕ) := [(524286,27615626),(1048572,27667739),(1218805,27684764),(1572858,27720044),(2097144,27772359)]
set_option maxRecDepth 250000 in
theorem b142 : Good 262143000 r142 := certifyBlock 262143000 2097144 23040 27563360 r142 ok23040 (by decide) e141 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e142 : F 264240144 = 27772359 := b142 (2097144,27772359) (by decide)

def r143 : List (ℕ × ℕ) := [(524286,27824498),(917085,27863723),(1048572,27876806)]
set_option maxRecDepth 250000 in
theorem b143 : Good 264240144 r143 := certifyBlock 264240144 1048572 23040 27772359 r143 ok23040 (by decide) e142 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e143 : F 265288716 = 27876806 := b143 (1048572,27876806) (by decide)

def r144 : List (ℕ × ℕ) := [(524286,27928876),(1048572,27981043),(1568624,28032802),(1572858,28033198),(2097144,28085393)]
set_option maxRecDepth 250000 in
theorem b144 : Good 265288716 r144 := certifyBlock 265288716 2097144 23552 27876806 r144 ok23552 (by decide) e143 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e144 : F 267385860 = 28085393 := b144 (2097144,28085393) (by decide)

def r145 : List (ℕ × ℕ) := [(524286,28137686),(1048572,28189951),(1077730,28192873),(1572858,28242150),(2097144,28294194)]
set_option maxRecDepth 250000 in
theorem b145 : Good 267385860 r145 := certifyBlock 267385860 2097144 23552 28085393 r145 ok23552 (by decide) e144 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e145 : F 269483004 = 28294194 := b145 (2097144,28294194) (by decide)

def r146 : List (ℕ × ℕ) := [(501261,28344140),(524286,28346385),(1048572,28398589),(1572858,28450592),(1938297,28486880),(2097144,28502671)]
set_option maxRecDepth 250000 in
theorem b146 : Good 269483004 r146 := certifyBlock 269483004 2097144 23552 28294194 r146 ok23552 (by decide) e145 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e146 : F 271580148 = 28502671 := b146 (2097144,28502671) (by decide)

def r147 : List (ℕ × ℕ) := [(524286,28554706),(1048572,28606778),(1197183,28621503),(1572858,28658896),(2097144,28711089)]
set_option maxRecDepth 250000 in
theorem b147 : Good 271580148 r147 := certifyBlock 271580148 2097144 23552 28502671 r147 ok23552 (by decide) e146 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e147 : F 273677292 = 28711089 := b147 (2097144,28711089) (by decide)

def r148 : List (ℕ × ℕ) := [(378958,28748793),(524286,28763244),(1048572,28815351),(1572858,28867608),(1588213,28869152),(2097144,28919775)]
set_option maxRecDepth 250000 in
theorem b148 : Good 273677292 r148 := certifyBlock 273677292 2097144 23552 28711089 r148 ok23552 (by decide) e147 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e148 : F 275774436 = 28919775 := b148 (2097144,28919775) (by decide)

def r149 : List (ℕ × ℕ) := [(524286,28971961),(634479,28982951),(1048572,29024185),(1572858,29076087)]
set_option maxRecDepth 250000 in
theorem b149 : Good 275774436 r149 := certifyBlock 275774436 1572858 23552 28919775 r149 ok23552 (by decide) e148 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e149 : F 277347294 = 29076087 := b149 (1572858,29076087) (by decide)

def r150 : List (ℕ × ℕ) := [(142712,29090274),(524286,29128223),(1048572,29180250),(1162280,29191500),(1572858,29232250),(2097144,29284427)]
set_option maxRecDepth 250000 in
theorem b150 : Good 277347294 r150 := certifyBlock 277347294 2097144 24064 29076087 r150 ok24064 (by decide) e149 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e150 : F 279444438 = 29284427 := b150 (2097144,29284427) (by decide)

def r151 : List (ℕ × ℕ) := [(26783,29287090),(524286,29336371),(934888,29377179),(1048572,29388415),(1572858,29440482),(1790734,29462189),(2097144,29492599)]
set_option maxRecDepth 250000 in
theorem b151 : Good 279444438 r151 := certifyBlock 279444438 2097144 24064 29284427 r151 ok24064 (by decide) e150 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e151 : F 281541582 = 29492599 := b151 (2097144,29492599) (by decide)

def r152 : List (ℕ × ℕ) := [(501185,29542326),(524286,29544608),(1048572,29596603),(1262486,29617767),(1572858,29648573),(1979176,29688920),(2097144,29700569)]
set_option maxRecDepth 250000 in
theorem b152 : Good 281541582 r152 := certifyBlock 281541582 2097144 24064 29492599 r152 ok24064 (by decide) e151 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e152 : F 283638726 = 29700569 := b152 (2097144,29700569) (by decide)

def r153 : List (ℕ × ℕ) := [(524286,29752695),(557985,29755993),(1048572,29804652),(1195179,29819218),(1572858,29856593),(1795816,29878629),(2097144,29908507)]
set_option maxRecDepth 250000 in
theorem b153 : Good 283638726 r153 := certifyBlock 283638726 2097144 24064 29700569 r153 ok24064 (by decide) e152 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e153 : F 285735870 = 29908507 := b153 (2097144,29908507) (by decide)

def r154 : List (ℕ × ℕ) := [(263077,29934603),(524286,29960594),(794830,29987462),(1048572,30012683),(1296990,30037296),(1572858,30064507),(1770413,30084238),(2097144,30116570)]
set_option maxRecDepth 250000 in
theorem b154 : Good 285735870 r154 := certifyBlock 285735870 2097144 24064 29908507 r154 ok24064 (by decide) e153 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e154 : F 287833014 = 30116570 := b154 (2097144,30116570) (by decide)

def r155 : List (ℕ × ℕ) := [(119218,30128383),(524286,30168588),(538596,30170060),(934527,30209289),(1048572,30220607),(1307203,30246151),(1572858,30272457)]
set_option maxRecDepth 250000 in
theorem b155 : Good 287833014 r155 := certifyBlock 287833014 1572858 24064 30116570 r155 ok24064 (by decide) e154 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e155 : F 289405872 = 30272457 := b155 (1572858,30272457) (by decide)

def r156 : List (ℕ × ℕ) := [(84534,30280850),(414174,30313651),(524286,30324533),(725784,30344458),(1018450,30373577),(1048572,30376530),(1295081,30400808),(1553775,30426533),(1572858,30428397),(1798163,30450764),(2028357,30473651),(2097144,30480538)]
set_option maxRecDepth 250000 in
theorem b156 : Good 289405872 r156 := certifyBlock 289405872 2097144 24301 30272457 r156 ok24301 (by decide) e155 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e156 : F 291503016 = 30480538 := b156 (2097144,30480538) (by decide)

def r157 : List (ℕ × ℕ) := [(148640,30495204),(353393,30515645),(524286,30532532),(547583,30534789),(729451,30552692),(899529,30569641),(1048572,30584309),(1060545,30585472),(1210939,30600338),(1352166,30614459),(1486316,30627635),(1572858,30636080),(1611488,30639952),(1728499,30651541),(1838595,30662563),(1943304,30672916),(2041657,30682621),(2097144,30688095)]
set_option maxRecDepth 250000 in
theorem b157 : Good 291503016 r157 := certifyBlock 291503016 2097144 24301 30480538 r157 ok24301 (by decide) e156 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e157 : F 293600160 = 30688095 := b157 (2097144,30688095) (by decide)

def r158 : List (ℕ × ℕ) := [(36711,30691698),(122942,30700292),(204585,30708417),(281773,30716000),(353811,30723159),(421822,30729790),(484816,30736042),(524286,30739869),(544210,30741905),(599909,30747435),(652444,30752648),(701967,30757459),(747672,30761943),(790270,30766158),(830312,30770146),(868198,30773949),(904327,30777576),(938783,30780985),(971169,30784213),(1001835,30787306),(1031218,30790232),(1048572,30791925),(1059015,30792989),(1085207,30795543),(1109470,30797979),(1132612,30800282),(1154490,30802430),(1174896,30804443),(1194020,30806373),(1212355,30808150),(1229236,30809827),(1245168,30811413),(1260235,30812913),(1274485,30814314),(1287794,30815656),(1300543,30816904),(1312399,30818117),(1323923,30819267),(1334848,30820373),(1345355,30821418),(1355282,30822405),(1364659,30823330),(1373446,30824219),(1381892,30825029),(1389587,30825819),(1397092,30826565),(1404179,30827305),(1411209,30827977),(1417593,30828604),(1423549,30829180),(1429021,30829727),(1434218,30830248),(1439167,30830743),(1443870,30831214),(1448344,30831663),(1452610,30832052),(1456305,30832414),(1459744,30832777),(1463193,30833101),(1466271,30833411),(1469216,30833703),(1471990,30833979),(1474612,30834225),(1476949,30834460),(1479181,30834682),(1481290,30834903),(1483390,30835115),(1485404,30835311),(1487266,30835503),(1489090,30835675),(1490724,30835832),(1492215,30835981),(1493631,30836122),(1494970,30836263),(1496310,30836393),(1497545,30836511),(1498666,30836613),(1499635,30836705),(1500509,30836797),(1501383,30836891),(1502276,30836982),(1503140,30837074),(1504014,30837164),(1504869,30837253),(1505715,30837339),(1506532,30837416),(1507263,30837490),(1507966,30837569),(1508717,30837645),(1509439,30837718),(1510132,30837789),(1510807,30837847),(1511358,30837908),(1511937,30837959),(1512422,30838002),(1512830,30838046),(1513248,30838092),(1513685,30838130),(1514046,30838168),(1514407,30838202),(1514730,30838231),(1515006,30838254),(1515224,30838277),(1515443,30838300),(1515661,30838319),(1515842,30838342),(1516060,30838361),(1516241,30838375),(1516374,30838390),(1516516,30838408),(1516687,30838422),(1516820,30838439),(1516982,30838453),(1517115,30838470),(1517276,30838485),(1517419,30838503),(1517590,30838522),(1517770,30838535),(1517894,30838544),(1517979,30838552),(1518055,30838559),(1518122,30838567),(1518198,30838580),(1518321,30838589),(1518407,30838598),(1518492,30838602),(1518530,30838605),(1518559,30838608),(1518587,30838610),(1518606,30838611)]
set_option maxRecDepth 250000 in
theorem b158 : Good 293600160 r158 := certifyBlock 293600160 1518606 24301 30688095 r158 ok24301 (by decide) e157 (by decide +kernel)
set_option maxRecDepth 250000 in
theorem e158 : F 295118766 = 30838611 := b158 (1518606,30838611) (by decide)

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
  read (n := 3849431) (b2 (876143,270587) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_8 : Nat.primeCounting' 4658743 = 326246 :=
  read (n := 4658743) (b3 (232227,323547) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_9 : Nat.primeCounting' 5506103 = 381196 :=
  read (n := 5506103) (b3 (655907,378497) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_10 : Nat.primeCounting' 6385303 = 437478 :=
  read (n := 6385303) (b4 (46935,434779) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_11 : Nat.primeCounting' 7285815 = 494759 :=
  read (n := 7285815) (b4 (497191,492060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_12 : Nat.primeCounting' 8202311 = 552460 :=
  read (n := 8202311) (b4 (955439,549761) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_13 : Nat.primeCounting' 9125527 = 610241 :=
  read (n := 9125527) (b4 (1417047,607542) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_14 : Nat.primeCounting' 10050023 = 667711 :=
  read (n := 10050023) (b5 (306437,665012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_15 : Nat.primeCounting' 10969543 = 724656 :=
  read (n := 10969543) (b5 (766197,721957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_16 : Nat.primeCounting' 11880663 = 780731 :=
  read (n := 11880663) (b5 (1221757,778032) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_17 : Nat.primeCounting' 12777863 = 835740 :=
  read (n := 12777863) (b6 (97499,833041) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_18 : Nat.primeCounting' 13658007 = 889266 :=
  read (n := 13658007) (b6 (537571,886567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_19 : Nat.primeCounting' 14514423 = 941333 :=
  read (n := 14514423) (b6 (965779,938634) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_20 : Nat.primeCounting' 15347495 = 991721 :=
  read (n := 15347495) (b6 (1382315,989022) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_21 : Nat.primeCounting' 16153703 = 1040354 :=
  read (n := 16153703) (b6 (1785419,1037655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_22 : Nat.primeCounting' 16931831 = 1087154 :=
  read (n := 16931831) (b7 (77339,1084455) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_23 : Nat.primeCounting' 17680631 = 1132191 :=
  read (n := 17680631) (b7 (451739,1129492) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_24 : Nat.primeCounting' 18401223 = 1175290 :=
  read (n := 18401223) (b7 (812035,1172591) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_25 : Nat.primeCounting' 19090807 = 1216451 :=
  read (n := 19090807) (b7 (1156827,1213752) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_26 : Nat.primeCounting' 19749383 = 1255640 :=
  read (n := 19749383) (b7 (1486115,1252941) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_27 : Nat.primeCounting' 20376407 = 1292963 :=
  read (n := 20376407) (b7 (1799627,1290264) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_28 : Nat.primeCounting' 20973575 = 1328358 :=
  read (n := 20973575) (b8 (1067,1325659) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_29 : Nat.primeCounting' 21539895 = 1361939 :=
  read (n := 21539895) (b8 (284227,1359240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_30 : Nat.primeCounting' 22077191 = 1393847 :=
  read (n := 22077191) (b8 (552875,1391148) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_31 : Nat.primeCounting' 22587719 = 1423888 :=
  read (n := 22587719) (b8 (808139,1421189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_32 : Nat.primeCounting' 23068375 = 1452297 :=
  read (n := 23068375) (b8 (1048467,1449598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_33 : Nat.primeCounting' 23522919 = 1479057 :=
  read (n := 23522919) (b8 (1275739,1476358) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_34 : Nat.primeCounting' 23951079 = 1504248 :=
  read (n := 23951079) (b8 (1489819,1501549) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_35 : Nat.primeCounting' 24354135 = 1528013 :=
  read (n := 24354135) (b8 (1691347,1525314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_36 : Nat.primeCounting' 24734375 = 1550407 :=
  read (n := 24734375) (b8 (1881467,1547708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_37 : Nat.primeCounting' 25092679 = 1571381 :=
  read (n := 25092679) (b8 (2060619,1568682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_38 : Nat.primeCounting' 25428263 = 1590940 :=
  read (n := 25428263) (b9 (131267,1588241) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_39 : Nat.primeCounting' 25741207 = 1609309 :=
  read (n := 25741207) (b9 (287739,1606610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_40 : Nat.primeCounting' 26035111 = 1626568 :=
  read (n := 26035111) (b9 (434691,1623869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_41 : Nat.primeCounting' 26311255 = 1642699 :=
  read (n := 26311255) (b10 (48477,1640000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_42 : Nat.primeCounting' 26569351 = 1657890 :=
  read (n := 26569351) (b10 (177525,1655191) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_43 : Nat.primeCounting' 26812407 = 1672046 :=
  read (n := 26812407) (b10 (299053,1669347) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_44 : Nat.primeCounting' 27038903 = 1685321 :=
  read (n := 27038903) (b10 (412301,1682622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_45 : Nat.primeCounting' 27251303 = 1697747 :=
  read (n := 27251303) (b10 (518501,1695048) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_46 : Nat.primeCounting' 27450119 = 1709347 :=
  read (n := 27450119) (b10 (617909,1706648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_47 : Nat.primeCounting' 27635719 = 1720208 :=
  read (n := 27635719) (b10 (710709,1717509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_48 : Nat.primeCounting' 27809495 = 1730336 :=
  read (n := 27809495) (b10 (797597,1727637) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_49 : Nat.primeCounting' 27971543 = 1739799 :=
  read (n := 27971543) (b10 (878621,1737100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_50 : Nat.primeCounting' 28122951 = 1748596 :=
  read (n := 28122951) (b10 (954325,1745897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_51 : Nat.primeCounting' 28263703 = 1756815 :=
  read (n := 28263703) (b10 (1024701,1754116) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_52 : Nat.primeCounting' 28395207 = 1764493 :=
  read (n := 28395207) (b10 (1090453,1761794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_53 : Nat.primeCounting' 28518055 = 1771674 :=
  read (n := 28518055) (b10 (1151877,1768975) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_54 : Nat.primeCounting' 28632951 = 1778373 :=
  read (n := 28632951) (b10 (1209325,1775674) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_55 : Nat.primeCounting' 28740135 = 1784601 :=
  read (n := 28740135) (b10 (1262917,1781902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_56 : Nat.primeCounting' 28839783 = 1790340 :=
  read (n := 28839783) (b10 (1312741,1787641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_57 : Nat.primeCounting' 28931607 = 1795720 :=
  read (n := 28931607) (b10 (1358653,1793021) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_58 : Nat.primeCounting' 29017687 = 1800704 :=
  read (n := 29017687) (b10 (1401693,1798005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_59 : Nat.primeCounting' 29097431 = 1805323 :=
  read (n := 29097431) (b10 (1441565,1802624) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_60 : Nat.primeCounting' 29171335 = 1809589 :=
  read (n := 29171335) (b10 (1478517,1806890) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_61 : Nat.primeCounting' 29239591 = 1813522 :=
  read (n := 29239591) (b10 (1512645,1810823) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_62 : Nat.primeCounting' 29302519 = 1817240 :=
  read (n := 29302519) (b10 (1544109,1814541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_63 : Nat.primeCounting' 29362007 = 1820757 :=
  read (n := 29362007) (b10 (1573853,1818058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_64 : Nat.primeCounting' 29418279 = 1823986 :=
  read (n := 29418279) (b10 (1601989,1821287) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_65 : Nat.primeCounting' 29469943 = 1826939 :=
  read (n := 29469943) (b10 (1627821,1824240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_66 : Nat.primeCounting' 29517191 = 1829693 :=
  read (n := 29517191) (b10 (1651445,1826994) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_67 : Nat.primeCounting' 29561255 = 1832257 :=
  read (n := 29561255) (b10 (1673477,1829558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_68 : Nat.primeCounting' 29602279 = 1834656 :=
  read (n := 29602279) (b10 (1693989,1831957) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_69 : Nat.primeCounting' 29640663 = 1836877 :=
  read (n := 29640663) (b10 (1713181,1834178) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_70 : Nat.primeCounting' 29676199 = 1838959 :=
  read (n := 29676199) (b10 (1730949,1836260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_71 : Nat.primeCounting' 29709511 = 1840907 :=
  read (n := 29709511) (b10 (1747605,1838208) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_72 : Nat.primeCounting' 29740679 = 1842759 :=
  read (n := 29740679) (b10 (1763189,1840060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_73 : Nat.primeCounting' 29770311 = 1844408 :=
  read (n := 29770311) (b10 (1778005,1841709) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_74 : Nat.primeCounting' 29796695 = 1845929 :=
  read (n := 29796695) (b10 (1791197,1843230) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_75 : Nat.primeCounting' 29821031 = 1847330 :=
  read (n := 29821031) (b10 (1803365,1844631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_76 : Nat.primeCounting' 29843447 = 1848636 :=
  read (n := 29843447) (b10 (1814573,1845937) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_77 : Nat.primeCounting' 29864343 = 1849895 :=
  read (n := 29864343) (b10 (1825021,1847196) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_78 : Nat.primeCounting' 29884487 = 1851083 :=
  read (n := 29884487) (b10 (1835093,1848384) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_79 : Nat.primeCounting' 29903495 = 1852201 :=
  read (n := 29903495) (b10 (1844597,1849502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_80 : Nat.primeCounting' 29921383 = 1853234 :=
  read (n := 29921383) (b10 (1853541,1850535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_81 : Nat.primeCounting' 29937911 = 1854208 :=
  read (n := 29937911) (b10 (1861805,1851509) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_82 : Nat.primeCounting' 29953495 = 1855151 :=
  read (n := 29953495) (b10 (1869597,1852452) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_83 : Nat.primeCounting' 29968583 = 1856012 :=
  read (n := 29968583) (b10 (1877141,1853313) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_84 : Nat.primeCounting' 29982359 = 1856810 :=
  read (n := 29982359) (b10 (1884029,1854111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_85 : Nat.primeCounting' 29995127 = 1857573 :=
  read (n := 29995127) (b10 (1890413,1854874) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_86 : Nat.primeCounting' 30007335 = 1858293 :=
  read (n := 30007335) (b10 (1896517,1855594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_87 : Nat.primeCounting' 30018855 = 1858982 :=
  read (n := 30018855) (b10 (1902277,1856283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_88 : Nat.primeCounting' 30029879 = 1859620 :=
  read (n := 30029879) (b10 (1907789,1856921) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_89 : Nat.primeCounting' 30040087 = 1860211 :=
  read (n := 30040087) (b10 (1912893,1857512) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_90 : Nat.primeCounting' 30049543 = 1860764 :=
  read (n := 30049543) (b10 (1917621,1858065) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_91 : Nat.primeCounting' 30058391 = 1861271 :=
  read (n := 30058391) (b10 (1922045,1858572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_92 : Nat.primeCounting' 30066503 = 1861750 :=
  read (n := 30066503) (b10 (1926101,1859051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_93 : Nat.primeCounting' 30074167 = 1862194 :=
  read (n := 30074167) (b10 (1929933,1859495) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_94 : Nat.primeCounting' 30081271 = 1862622 :=
  read (n := 30081271) (b10 (1933485,1859923) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_95 : Nat.primeCounting' 30088119 = 1863045 :=
  read (n := 30088119) (b10 (1936909,1860346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_96 : Nat.primeCounting' 30094887 = 1863433 :=
  read (n := 30094887) (b10 (1940293,1860734) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_97 : Nat.primeCounting' 30101095 = 1863783 :=
  read (n := 30101095) (b10 (1943397,1861084) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_98 : Nat.primeCounting' 30106695 = 1864096 :=
  read (n := 30106695) (b10 (1946197,1861397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_99 : Nat.primeCounting' 30111703 = 1864384 :=
  read (n := 30111703) (b10 (1948701,1861685) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_100 : Nat.primeCounting' 30116311 = 1864637 :=
  read (n := 30116311) (b10 (1951005,1861938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_101 : Nat.primeCounting' 30120359 = 1864891 :=
  read (n := 30120359) (b10 (1953029,1862192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_102 : Nat.primeCounting' 30124423 = 1865112 :=
  read (n := 30124423) (b10 (1955061,1862413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_103 : Nat.primeCounting' 30127959 = 1865328 :=
  read (n := 30127959) (b10 (1956829,1862629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_104 : Nat.primeCounting' 30131415 = 1865540 :=
  read (n := 30131415) (b10 (1958557,1862841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_105 : Nat.primeCounting' 30134807 = 1865743 :=
  read (n := 30134807) (b10 (1960253,1863044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_106 : Nat.primeCounting' 30138055 = 1865932 :=
  read (n := 30138055) (b10 (1961877,1863233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_107 : Nat.primeCounting' 30141079 = 1866099 :=
  read (n := 30141079) (b10 (1963389,1863400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_108 : Nat.primeCounting' 30143751 = 1866274 :=
  read (n := 30143751) (b10 (1964725,1863575) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_109 : Nat.primeCounting' 30146551 = 1866444 :=
  read (n := 30146551) (b10 (1966125,1863745) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_110 : Nat.primeCounting' 30149271 = 1866609 :=
  read (n := 30149271) (b10 (1967485,1863910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_111 : Nat.primeCounting' 30151911 = 1866753 :=
  read (n := 30151911) (b10 (1968805,1864054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_112 : Nat.primeCounting' 30154215 = 1866882 :=
  read (n := 30154215) (b10 (1969957,1864183) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_113 : Nat.primeCounting' 30156279 = 1866998 :=
  read (n := 30156279) (b10 (1970989,1864299) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_114 : Nat.primeCounting' 30158135 = 1867117 :=
  read (n := 30158135) (b10 (1971917,1864418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_115 : Nat.primeCounting' 30160039 = 1867220 :=
  read (n := 30160039) (b10 (1972869,1864521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_116 : Nat.primeCounting' 30161687 = 1867306 :=
  read (n := 30161687) (b10 (1973693,1864607) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_117 : Nat.primeCounting' 30163063 = 1867382 :=
  read (n := 30163063) (b10 (1974381,1864683) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_118 : Nat.primeCounting' 30164279 = 1867449 :=
  read (n := 30164279) (b10 (1974989,1864750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_119 : Nat.primeCounting' 30165351 = 1867505 :=
  read (n := 30165351) (b10 (1975525,1864806) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_120 : Nat.primeCounting' 30166247 = 1867553 :=
  read (n := 30166247) (b10 (1975973,1864854) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_121 : Nat.primeCounting' 30167015 = 1867600 :=
  read (n := 30167015) (b10 (1976357,1864901) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_122 : Nat.primeCounting' 30167767 = 1867645 :=
  read (n := 30167767) (b10 (1976733,1864946) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_123 : Nat.primeCounting' 30168487 = 1867684 :=
  read (n := 30168487) (b10 (1977093,1864985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_124 : Nat.primeCounting' 30169111 = 1867711 :=
  read (n := 30169111) (b10 (1977405,1865012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_125 : Nat.primeCounting' 30169543 = 1867743 :=
  read (n := 30169543) (b10 (1977621,1865044) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_126 : Nat.primeCounting' 30170055 = 1867776 :=
  read (n := 30170055) (b10 (1977877,1865077) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_127 : Nat.primeCounting' 30170583 = 1867807 :=
  read (n := 30170583) (b10 (1978141,1865108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_128 : Nat.primeCounting' 30171079 = 1867834 :=
  read (n := 30171079) (b10 (1978389,1865135) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_129 : Nat.primeCounting' 30171511 = 1867861 :=
  read (n := 30171511) (b10 (1978605,1865162) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_130 : Nat.primeCounting' 30171943 = 1867886 :=
  read (n := 30171943) (b10 (1978821,1865187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_131 : Nat.primeCounting' 30172343 = 1867914 :=
  read (n := 30172343) (b10 (1979021,1865215) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_132 : Nat.primeCounting' 30172791 = 1867944 :=
  read (n := 30172791) (b10 (1979245,1865245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_133 : Nat.primeCounting' 30173271 = 1867961 :=
  read (n := 30173271) (b10 (1979485,1865262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_134 : Nat.primeCounting' 30173543 = 1867976 :=
  read (n := 30173543) (b10 (1979621,1865277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_135 : Nat.primeCounting' 30173783 = 1867994 :=
  read (n := 30173783) (b10 (1979741,1865295) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_136 : Nat.primeCounting' 30174071 = 1868014 :=
  read (n := 30174071) (b10 (1979885,1865315) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_137 : Nat.primeCounting' 30174391 = 1868033 :=
  read (n := 30174391) (b10 (1980045,1865334) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_138 : Nat.primeCounting' 30174695 = 1868052 :=
  read (n := 30174695) (b10 (1980197,1865353) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_139 : Nat.primeCounting' 30174999 = 1868066 :=
  read (n := 30174999) (b10 (1980349,1865367) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_140 : Nat.primeCounting' 30175223 = 1868079 :=
  read (n := 30175223) (b10 (1980461,1865380) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_141 : Nat.primeCounting' 30175431 = 1868091 :=
  read (n := 30175431) (b10 (1980565,1865392) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_142 : Nat.primeCounting' 30175623 = 1868099 :=
  read (n := 30175623) (b10 (1980661,1865400) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_143 : Nat.primeCounting' 30175751 = 1868107 :=
  read (n := 30175751) (b10 (1980725,1865408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_144 : Nat.primeCounting' 30175879 = 1868115 :=
  read (n := 30175879) (b10 (1980789,1865416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_145 : Nat.primeCounting' 30176007 = 1868124 :=
  read (n := 30176007) (b10 (1980853,1865425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_146 : Nat.primeCounting' 30176151 = 1868135 :=
  read (n := 30176151) (b10 (1980925,1865436) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_147 : Nat.primeCounting' 30176327 = 1868142 :=
  read (n := 30176327) (b10 (1981013,1865443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_148 : Nat.primeCounting' 30176439 = 1868152 :=
  read (n := 30176439) (b10 (1981069,1865453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_149 : Nat.primeCounting' 30176599 = 1868164 :=
  read (n := 30176599) (b10 (1981149,1865465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_150 : Nat.primeCounting' 30176791 = 1868176 :=
  read (n := 30176791) (b10 (1981245,1865477) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_151 : Nat.primeCounting' 30176983 = 1868183 :=
  read (n := 30176983) (b10 (1981341,1865484) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_152 : Nat.primeCounting' 30177095 = 1868190 :=
  read (n := 30177095) (b10 (1981397,1865491) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_153 : Nat.primeCounting' 30177207 = 1868195 :=
  read (n := 30177207) (b10 (1981453,1865496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_154 : Nat.primeCounting' 30177287 = 1868201 :=
  read (n := 30177287) (b10 (1981493,1865502) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_155 : Nat.primeCounting' 30177383 = 1868205 :=
  read (n := 30177383) (b10 (1981541,1865506) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_156 : Nat.primeCounting' 30177447 = 1868209 :=
  read (n := 30177447) (b10 (1981573,1865510) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_157 : Nat.primeCounting' 30177511 = 1868217 :=
  read (n := 30177511) (b10 (1981605,1865518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_158 : Nat.primeCounting' 30177639 = 1868227 :=
  read (n := 30177639) (b10 (1981669,1865528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_159 : Nat.primeCounting' 30177799 = 1868236 :=
  read (n := 30177799) (b10 (1981749,1865537) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_160 : Nat.primeCounting' 30177943 = 1868244 :=
  read (n := 30177943) (b10 (1981821,1865545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_161 : Nat.primeCounting' 30178071 = 1868252 :=
  read (n := 30178071) (b10 (1981885,1865553) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_162 : Nat.primeCounting' 30178199 = 1868255 :=
  read (n := 30178199) (b10 (1981949,1865556) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_163 : Nat.primeCounting' 30178247 = 1868257 :=
  read (n := 30178247) (b10 (1981973,1865558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_164 : Nat.primeCounting' 30178279 = 1868259 :=
  read (n := 30178279) (b10 (1981989,1865560) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_165 : Nat.primeCounting' 30178311 = 1868261 :=
  read (n := 30178311) (b10 (1982005,1865562) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_166 : Nat.primeCounting' 30178343 = 1868263 :=
  read (n := 30178343) (b10 (1982021,1865564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_167 : Nat.primeCounting' 30178375 = 1868265 :=
  read (n := 30178375) (b10 (1982037,1865566) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_168 : Nat.primeCounting' 30178407 = 1868267 :=
  read (n := 30178407) (b10 (1982053,1865568) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_169 : Nat.primeCounting' 30178439 = 1868270 :=
  read (n := 30178439) (b10 (1982069,1865571) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_170 : Nat.primeCounting' 30178487 = 1868275 :=
  read (n := 30178487) (b10 (1982093,1865576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_171 : Nat.primeCounting' 30178567 = 1868280 :=
  read (n := 30178567) (b10 (1982133,1865581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_172 : Nat.primeCounting' 30178647 = 1868285 :=
  read (n := 30178647) (b10 (1982173,1865586) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_173 : Nat.primeCounting' 30178727 = 1868291 :=
  read (n := 30178727) (b10 (1982213,1865592) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_174 : Nat.primeCounting' 30178823 = 1868298 :=
  read (n := 30178823) (b10 (1982261,1865599) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_175 : Nat.primeCounting' 30178935 = 1868304 :=
  read (n := 30178935) (b10 (1982317,1865605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_176 : Nat.primeCounting' 30179031 = 1868308 :=
  read (n := 30179031) (b10 (1982365,1865609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_177 : Nat.primeCounting' 30179095 = 1868310 :=
  read (n := 30179095) (b10 (1982397,1865611) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_178 : Nat.primeCounting' 30179127 = 1868312 :=
  read (n := 30179127) (b10 (1982413,1865613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_179 : Nat.primeCounting' 30179159 = 1868315 :=
  read (n := 30179159) (b10 (1982429,1865616) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_180 : Nat.primeCounting' 30179207 = 1868318 :=
  read (n := 30179207) (b10 (1982453,1865619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_181 : Nat.primeCounting' 30179255 = 1868319 :=
  read (n := 30179255) (b10 (1982477,1865620) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_182 : Nat.primeCounting' 30179271 = 1868320 :=
  read (n := 30179271) (b10 (1982485,1865621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q16_183 : Nat.primeCounting' 30179287 = 1868321 :=
  read (n := 30179287) (b10 (1982493,1865622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_1 : Nat.primeCounting' 1608332 = 121733 :=
  read (n := 1608332) (b1 (279880,119034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_2 : Nat.primeCounting' 3677793 = 261913 :=
  read (n := 3677793) (b2 (790324,259214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_3 : Nat.primeCounting' 6060853 = 416750 :=
  read (n := 6060853) (b3 (933282,414051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_4 : Nat.primeCounting' 8693082 = 583282 :=
  read (n := 8693082) (b4 (1200825,580583) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_5 : Nat.primeCounting' 11524126 = 758755 :=
  read (n := 11524126) (b5 (1043489,756056) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_6 : Nat.primeCounting' 14507167 = 940896 :=
  read (n := 14507167) (b6 (962151,938197) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_7 : Nat.primeCounting' 17603564 = 1127602 :=
  read (n := 17603564) (b7 (413206,1124903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_8 : Nat.primeCounting' 20777566 = 1316807 :=
  read (n := 20777566) (b7 (2000207,1314108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_9 : Nat.primeCounting' 23994051 = 1506768 :=
  read (n := 23994051) (b8 (1511305,1504069) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_10 : Nat.primeCounting' 27223388 = 1696124 :=
  read (n := 27223388) (b10 (504544,1693425) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_11 : Nat.primeCounting' 30442440 = 1883590 :=
  read (n := 30442440) (b11 (16926,1880891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_12 : Nat.primeCounting' 33629362 = 2067989 :=
  read (n := 33629362) (b12 (1086101,2065290) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_13 : Nat.primeCounting' 36764145 = 2248156 :=
  read (n := 36764145) (b13 (556348,2245457) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_14 : Nat.primeCounting' 39826984 = 2423822 :=
  read (n := 39826984) (b14 (1039196,2421123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_15 : Nat.primeCounting' 42813306 = 2594009 :=
  read (n := 42813306) (b15 (435213,2591310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_16 : Nat.primeCounting' 45706485 = 2758409 :=
  read (n := 45706485) (b16 (833230,2755710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_17 : Nat.primeCounting' 48501285 = 2916416 :=
  read (n := 48501285) (b17 (133486,2913717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_18 : Nat.primeCounting' 51187404 = 3068008 :=
  read (n := 51187404) (b17 (1476546,3065309) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_19 : Nat.primeCounting' 53764468 = 3212961 :=
  read (n := 53764468) (b18 (1192220,3210262) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_20 : Nat.primeCounting' 56228669 = 3351244 :=
  read (n := 56228669) (b19 (327176,3348545) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_21 : Nat.primeCounting' 58579480 = 3482787 :=
  read (n := 58579480) (b19 (1502582,3480088) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_22 : Nat.primeCounting' 60815711 = 3607697 :=
  read (n := 60815711) (b20 (1047839,3604998) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_23 : Nat.primeCounting' 62939181 = 3725933 :=
  read (n := 62939181) (b21 (12430,3723234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_24 : Nat.primeCounting' 64949193 = 3837732 :=
  read (n := 64949193) (b21 (1017436,3835033) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_25 : Nat.primeCounting' 66849776 = 3943412 :=
  read (n := 66849776) (b21 (1967728,3940713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_26 : Nat.primeCounting' 68646336 = 4043089 :=
  read (n := 68646336) (b22 (768864,4040390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_27 : Nat.primeCounting' 70340845 = 4136941 :=
  read (n := 70340845) (b22 (1616118,4134242) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_28 : Nat.primeCounting' 71936329 = 4225195 :=
  read (n := 71936329) (b23 (316716,4222496) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_29 : Nat.primeCounting' 73436647 = 4308103 :=
  read (n := 73436647) (b23 (1066875,4305404) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_30 : Nat.primeCounting' 74846083 = 4385824 :=
  read (n := 74846083) (b23 (1771593,4383125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_31 : Nat.primeCounting' 76167340 = 4458810 :=
  read (n := 76167340) (b24 (335078,4456111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_32 : Nat.primeCounting' 77408102 = 4527013 :=
  read (n := 77408102) (b24 (955459,4524314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_33 : Nat.primeCounting' 78567553 = 4590687 :=
  read (n := 78567553) (b24 (1535184,4587988) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_34 : Nat.primeCounting' 79650011 = 4650219 :=
  read (n := 79650011) (b24 (2076413,4647520) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_35 : Nat.primeCounting' 80662055 = 4705779 :=
  read (n := 80662055) (b25 (485291,4703080) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_36 : Nat.primeCounting' 81606575 = 4757809 :=
  read (n := 81606575) (b25 (957551,4755110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_37 : Nat.primeCounting' 82491085 = 4806301 :=
  read (n := 82491085) (b25 (1399806,4803602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_38 : Nat.primeCounting' 83315449 = 4851492 :=
  read (n := 83315449) (b25 (1811988,4848793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_39 : Nat.primeCounting' 84083696 = 4893648 :=
  read (n := 84083696) (b26 (98968,4890949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_40 : Nat.primeCounting' 84800348 = 4932846 :=
  read (n := 84800348) (b26 (457294,4930147) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_41 : Nat.primeCounting' 85466714 = 4969294 :=
  read (n := 85466714) (b27 (266191,4966595) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_42 : Nat.primeCounting' 86086330 = 5003257 :=
  read (n := 86086330) (b27 (575999,5000558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_43 : Nat.primeCounting' 86663701 = 5034801 :=
  read (n := 86663701) (b27 (864684,5032102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_44 : Nat.primeCounting' 87199949 = 5064118 :=
  read (n := 87199949) (b27 (1132808,5061419) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_45 : Nat.primeCounting' 87698338 = 5091317 :=
  read (n := 87698338) (b27 (1382003,5088618) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_46 : Nat.primeCounting' 88160721 = 5116637 :=
  read (n := 88160721) (b27 (1613194,5113938) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_47 : Nat.primeCounting' 88591161 = 5140102 :=
  read (n := 88591161) (b27 (1828414,5137403) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_48 : Nat.primeCounting' 88990066 = 5162022 :=
  read (n := 88990066) (b27 (2027867,5159323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_49 : Nat.primeCounting' 89362706 = 5182383 :=
  read (n := 89362706) (b28 (117043,5179684) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_50 : Nat.primeCounting' 89708843 = 5201132 :=
  read (n := 89708843) (b28 (290111,5198433) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_51 : Nat.primeCounting' 90027576 = 5218491 :=
  read (n := 90027576) (b28 (449478,5215792) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_52 : Nat.primeCounting' 90322679 = 5234691 :=
  read (n := 90322679) (b28 (597029,5231992) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_53 : Nat.primeCounting' 90598079 = 5249719 :=
  read (n := 90598079) (b28 (734729,5247020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_54 : Nat.primeCounting' 90853555 = 5263649 :=
  read (n := 90853555) (b28 (862467,5260950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_55 : Nat.primeCounting' 91090365 = 5276592 :=
  read (n := 91090365) (b28 (980872,5273893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_56 : Nat.primeCounting' 91310396 = 5288704 :=
  read (n := 91310396) (b28 (1090888,5286005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_57 : Nat.primeCounting' 91516300 = 5299853 :=
  read (n := 91516300) (b28 (1193840,5297154) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_58 : Nat.primeCounting' 91705833 = 5310245 :=
  read (n := 91705833) (b28 (1288606,5307546) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_59 : Nat.primeCounting' 91882497 = 5319799 :=
  read (n := 91882497) (b28 (1376938,5317100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_60 : Nat.primeCounting' 92044915 = 5328670 :=
  read (n := 92044915) (b28 (1458147,5325971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_61 : Nat.primeCounting' 92195722 = 5336905 :=
  read (n := 92195722) (b28 (1533551,5334206) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_62 : Nat.primeCounting' 92335717 = 5344499 :=
  read (n := 92335717) (b28 (1603548,5341800) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_63 : Nat.primeCounting' 92464815 = 5351544 :=
  read (n := 92464815) (b28 (1668097,5348845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_64 : Nat.primeCounting' 92584580 = 5358067 :=
  read (n := 92584580) (b28 (1727980,5355368) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_65 : Nat.primeCounting' 92695471 = 5364136 :=
  read (n := 92695471) (b28 (1783425,5361437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_66 : Nat.primeCounting' 92798644 = 5369760 :=
  read (n := 92798644) (b28 (1835012,5367061) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_67 : Nat.primeCounting' 92894252 = 5375000 :=
  read (n := 92894252) (b28 (1882816,5372301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_68 : Nat.primeCounting' 92983332 = 5379808 :=
  read (n := 92983332) (b28 (1927356,5377109) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_69 : Nat.primeCounting' 93065068 = 5384193 :=
  read (n := 93065068) (b28 (1968224,5381494) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_70 : Nat.primeCounting' 93139613 = 5388225 :=
  read (n := 93139613) (b28 (2005496,5385526) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_71 : Nat.primeCounting' 93208157 = 5392022 :=
  read (n := 93208157) (b28 (2039768,5389323) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_72 : Nat.primeCounting' 93272706 = 5395519 :=
  read (n := 93272706) (b28 (2072043,5392820) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_73 : Nat.primeCounting' 93332155 = 5398753 :=
  read (n := 93332155) (b29 (4623,5396054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_74 : Nat.primeCounting' 93387133 = 5401786 :=
  read (n := 93387133) (b29 (32112,5399087) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_75 : Nat.primeCounting' 93438694 = 5404559 :=
  read (n := 93438694) (b29 (57893,5401860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_76 : Nat.primeCounting' 93485835 = 5407173 :=
  read (n := 93485835) (b29 (81463,5404474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_77 : Nat.primeCounting' 93530273 = 5409582 :=
  read (n := 93530273) (b29 (103682,5406883) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_78 : Nat.primeCounting' 93571226 = 5411797 :=
  read (n := 93571226) (b29 (124159,5409098) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_79 : Nat.primeCounting' 93608881 = 5413816 :=
  read (n := 93608881) (b29 (142986,5411117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_80 : Nat.primeCounting' 93643204 = 5415700 :=
  read (n := 93643204) (b29 (160148,5413001) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_81 : Nat.primeCounting' 93675232 = 5417439 :=
  read (n := 93675232) (b29 (176162,5414740) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_82 : Nat.primeCounting' 93704795 = 5419011 :=
  read (n := 93704795) (b29 (190943,5416312) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_83 : Nat.primeCounting' 93731519 = 5420470 :=
  read (n := 93731519) (b29 (204305,5417771) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_84 : Nat.primeCounting' 93756322 = 5421832 :=
  read (n := 93756322) (b29 (216707,5419133) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_85 : Nat.primeCounting' 93779476 = 5423072 :=
  read (n := 93779476) (b29 (228284,5420373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_86 : Nat.primeCounting' 93800556 = 5424192 :=
  read (n := 93800556) (b29 (238824,5421493) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_87 : Nat.primeCounting' 93819596 = 5425276 :=
  read (n := 93819596) (b29 (248344,5422577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_88 : Nat.primeCounting' 93838024 = 5426269 :=
  read (n := 93838024) (b29 (257558,5423570) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_89 : Nat.primeCounting' 93854905 = 5427186 :=
  read (n := 93854905) (b29 (265998,5424487) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_90 : Nat.primeCounting' 93870494 = 5428032 :=
  read (n := 93870494) (b29 (273793,5425333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_91 : Nat.primeCounting' 93884876 = 5428830 :=
  read (n := 93884876) (b29 (280984,5426131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_92 : Nat.primeCounting' 93898442 = 5429588 :=
  read (n := 93898442) (b29 (287767,5426889) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_93 : Nat.primeCounting' 93911328 = 5430295 :=
  read (n := 93911328) (b29 (294210,5427596) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_94 : Nat.primeCounting' 93923347 = 5430966 :=
  read (n := 93923347) (b29 (300219,5428267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_95 : Nat.primeCounting' 93934754 = 5431593 :=
  read (n := 93934754) (b29 (305923,5428894) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_96 : Nat.primeCounting' 93945413 = 5432158 :=
  read (n := 93945413) (b29 (311252,5429459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_97 : Nat.primeCounting' 93955018 = 5432662 :=
  read (n := 93955018) (b29 (316055,5429963) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_98 : Nat.primeCounting' 93963586 = 5433152 :=
  read (n := 93963586) (b29 (320339,5430453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_99 : Nat.primeCounting' 93971916 = 5433595 :=
  read (n := 93971916) (b29 (324504,5430896) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_100 : Nat.primeCounting' 93979447 = 5434000 :=
  read (n := 93979447) (b29 (328269,5431301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_101 : Nat.primeCounting' 93986332 = 5434367 :=
  read (n := 93986332) (b29 (331712,5431668) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_102 : Nat.primeCounting' 93992571 = 5434712 :=
  read (n := 93992571) (b29 (334831,5432013) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_103 : Nat.primeCounting' 93998436 = 5435021 :=
  read (n := 93998436) (b29 (337764,5432322) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_104 : Nat.primeCounting' 94003689 = 5435321 :=
  read (n := 94003689) (b29 (340390,5432622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_105 : Nat.primeCounting' 94008789 = 5435597 :=
  read (n := 94008789) (b29 (342940,5432898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_106 : Nat.primeCounting' 94013481 = 5435837 :=
  read (n := 94013481) (b29 (345286,5433138) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_107 : Nat.primeCounting' 94017561 = 5436068 :=
  read (n := 94017561) (b29 (347326,5433369) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_108 : Nat.primeCounting' 94021488 = 5436287 :=
  read (n := 94021488) (b29 (349290,5433588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_109 : Nat.primeCounting' 94025211 = 5436518 :=
  read (n := 94025211) (b29 (351151,5433819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_110 : Nat.primeCounting' 94029138 = 5436744 :=
  read (n := 94029138) (b29 (353115,5434045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_111 : Nat.primeCounting' 94032980 = 5436955 :=
  read (n := 94032980) (b29 (355036,5434256) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_112 : Nat.primeCounting' 94036567 = 5437159 :=
  read (n := 94036567) (b29 (356829,5434460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_113 : Nat.primeCounting' 94040035 = 5437346 :=
  read (n := 94040035) (b29 (358563,5434647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_114 : Nat.primeCounting' 94043214 = 5437512 :=
  read (n := 94043214) (b29 (360153,5434813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_115 : Nat.primeCounting' 94046036 = 5437664 :=
  read (n := 94046036) (b29 (361564,5434965) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_116 : Nat.primeCounting' 94048620 = 5437810 :=
  read (n := 94048620) (b29 (362856,5435111) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_117 : Nat.primeCounting' 94051102 = 5437931 :=
  read (n := 94051102) (b29 (364097,5435232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_118 : Nat.primeCounting' 94053159 = 5438051 :=
  read (n := 94053159) (b29 (365125,5435352) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_119 : Nat.primeCounting' 94055199 = 5438165 :=
  read (n := 94055199) (b29 (366145,5435466) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_120 : Nat.primeCounting' 94057137 = 5438275 :=
  read (n := 94057137) (b29 (367114,5435576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_121 : Nat.primeCounting' 94059007 = 5438379 :=
  read (n := 94059007) (b29 (368049,5435680) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_122 : Nat.primeCounting' 94060775 = 5438488 :=
  read (n := 94060775) (b29 (368933,5435789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_123 : Nat.primeCounting' 94062628 = 5438597 :=
  read (n := 94062628) (b29 (369860,5435898) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_124 : Nat.primeCounting' 94064481 = 5438696 :=
  read (n := 94064481) (b29 (370786,5435997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_125 : Nat.primeCounting' 94066164 = 5438782 :=
  read (n := 94066164) (b29 (371628,5436083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_126 : Nat.primeCounting' 94067626 = 5438863 :=
  read (n := 94067626) (b29 (372359,5436164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_127 : Nat.primeCounting' 94069003 = 5438944 :=
  read (n := 94069003) (b29 (373047,5436245) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_128 : Nat.primeCounting' 94070380 = 5439025 :=
  read (n := 94070380) (b29 (373736,5436326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_129 : Nat.primeCounting' 94071757 = 5439097 :=
  read (n := 94071757) (b29 (374424,5436398) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_130 : Nat.primeCounting' 94072981 = 5439155 :=
  read (n := 94072981) (b29 (375036,5436456) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_131 : Nat.primeCounting' 94073967 = 5439217 :=
  read (n := 94073967) (b29 (375529,5436518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_132 : Nat.primeCounting' 94075021 = 5439276 :=
  read (n := 94075021) (b29 (376056,5436577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_133 : Nat.primeCounting' 94076024 = 5439321 :=
  read (n := 94076024) (b29 (376558,5436622) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_134 : Nat.primeCounting' 94076789 = 5439363 :=
  read (n := 94076789) (b29 (376940,5436664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_135 : Nat.primeCounting' 94077503 = 5439412 :=
  read (n := 94077503) (b29 (377297,5436713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_136 : Nat.primeCounting' 94078336 = 5439461 :=
  read (n := 94078336) (b29 (377714,5436762) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_137 : Nat.primeCounting' 94079169 = 5439502 :=
  read (n := 94079169) (b29 (378130,5436803) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_138 : Nat.primeCounting' 94079866 = 5439536 :=
  read (n := 94079866) (b29 (378479,5436837) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_139 : Nat.primeCounting' 94080444 = 5439568 :=
  read (n := 94080444) (b29 (378768,5436869) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_140 : Nat.primeCounting' 94080988 = 5439605 :=
  read (n := 94080988) (b29 (379040,5436906) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_141 : Nat.primeCounting' 94081617 = 5439642 :=
  read (n := 94081617) (b29 (379354,5436943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_142 : Nat.primeCounting' 94082246 = 5439671 :=
  read (n := 94082246) (b29 (379669,5436972) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_143 : Nat.primeCounting' 94082739 = 5439696 :=
  read (n := 94082739) (b29 (379915,5436997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_144 : Nat.primeCounting' 94083164 = 5439719 :=
  read (n := 94083164) (b29 (380128,5437020) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_145 : Nat.primeCounting' 94083555 = 5439733 :=
  read (n := 94083555) (b29 (380323,5437034) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_146 : Nat.primeCounting' 94083793 = 5439746 :=
  read (n := 94083793) (b29 (380442,5437047) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_147 : Nat.primeCounting' 94084014 = 5439757 :=
  read (n := 94084014) (b29 (380553,5437058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_148 : Nat.primeCounting' 94084201 = 5439766 :=
  read (n := 94084201) (b29 (380646,5437067) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_149 : Nat.primeCounting' 94084354 = 5439777 :=
  read (n := 94084354) (b29 (380723,5437078) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_150 : Nat.primeCounting' 94084541 = 5439784 :=
  read (n := 94084541) (b29 (380816,5437085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_151 : Nat.primeCounting' 94084660 = 5439788 :=
  read (n := 94084660) (b29 (380876,5437089) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_152 : Nat.primeCounting' 94084728 = 5439791 :=
  read (n := 94084728) (b29 (380910,5437092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_153 : Nat.primeCounting' 94084779 = 5439793 :=
  read (n := 94084779) (b29 (380935,5437094) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_154 : Nat.primeCounting' 94084813 = 5439795 :=
  read (n := 94084813) (b29 (380952,5437096) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_155 : Nat.primeCounting' 94084847 = 5439796 :=
  read (n := 94084847) (b29 (380969,5437097) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_156 : Nat.primeCounting' 94084864 = 5439798 :=
  read (n := 94084864) (b29 (380978,5437099) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_157 : Nat.primeCounting' 94084898 = 5439801 :=
  read (n := 94084898) (b29 (380995,5437102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_158 : Nat.primeCounting' 94084949 = 5439805 :=
  read (n := 94084949) (b29 (381020,5437106) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_159 : Nat.primeCounting' 94085017 = 5439807 :=
  read (n := 94085017) (b29 (381054,5437108) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_160 : Nat.primeCounting' 94085051 = 5439809 :=
  read (n := 94085051) (b29 (381071,5437110) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_161 : Nat.primeCounting' 94085085 = 5439814 :=
  read (n := 94085085) (b29 (381088,5437115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_162 : Nat.primeCounting' 94085170 = 5439818 :=
  read (n := 94085170) (b29 (381131,5437119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_163 : Nat.primeCounting' 94085238 = 5439821 :=
  read (n := 94085238) (b29 (381165,5437122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_164 : Nat.primeCounting' 94085289 = 5439822 :=
  read (n := 94085289) (b29 (381190,5437123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_165 : Nat.primeCounting' 94085306 = 5439824 :=
  read (n := 94085306) (b29 (381199,5437125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_166 : Nat.primeCounting' 94085340 = 5439827 :=
  read (n := 94085340) (b29 (381216,5437128) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_167 : Nat.primeCounting' 94085391 = 5439828 :=
  read (n := 94085391) (b29 (381241,5437129) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_168 : Nat.primeCounting' 94085408 = 5439829 :=
  read (n := 94085408) (b29 (381250,5437130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q17_169 : Nat.primeCounting' 94085425 = 5439830 :=
  read (n := 94085425) (b29 (381258,5437131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_1 : Nat.primeCounting' 2930497 = 212158 :=
  read (n := 2930497) (b2 (416676,209459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_2 : Nat.primeCounting' 6749341 = 460670 :=
  read (n := 6749341) (b4 (228954,457971) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_3 : Nat.primeCounting' 11222557 = 740257 :=
  read (n := 11222557) (b5 (892704,737558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_4 : Nat.primeCounting' 16255123 = 1046462 :=
  read (n := 16255123) (b6 (1836129,1043763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_5 : Nat.primeCounting' 21766813 = 1375413 :=
  read (n := 21766813) (b8 (397686,1372714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_6 : Nat.primeCounting' 27687931 = 1723214 :=
  read (n := 27687931) (b10 (736815,1720515) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_7 : Nat.primeCounting' 33948349 = 2086431 :=
  read (n := 33948349) (b12 (1245594,2083732) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_8 : Nat.primeCounting' 40486255 = 2461462 :=
  read (n := 40486255) (b14 (1368831,2458763) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_9 : Nat.primeCounting' 47236813 = 2845060 :=
  read (n := 47236813) (b16 (1598394,2842361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_10 : Nat.primeCounting' 54141577 = 3234147 :=
  read (n := 54141577) (b18 (1380774,3231448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_11 : Nat.primeCounting' 61145143 = 3626088 :=
  read (n := 61145143) (b20 (1212555,3623389) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_12 : Nat.primeCounting' 68200081 = 4018399 :=
  read (n := 68200081) (b22 (545736,4015700) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_13 : Nat.primeCounting' 75261679 = 4408771 :=
  read (n := 75261679) (b23 (1979391,4406072) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_14 : Nat.primeCounting' 82288375 = 4795173 :=
  read (n := 82288375) (b25 (1298451,4792474) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_15 : Nat.primeCounting' 89243611 = 5175893 :=
  read (n := 89243611) (b28 (57495,5173194) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_16 : Nat.primeCounting' 96096571 = 5549398 :=
  read (n := 96096571) (b30 (862545,5546699) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_17 : Nat.primeCounting' 102819661 = 5914512 :=
  read (n := 102819661) (b32 (29802,5911813) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_18 : Nat.primeCounting' 109391713 = 6270330 :=
  read (n := 109391713) (b34 (170112,6267631) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_19 : Nat.primeCounting' 115796437 = 6615540 :=
  read (n := 115796437) (b36 (226758,6612841) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_20 : Nat.primeCounting' 122010217 = 6949592 :=
  read (n := 122010217) (b37 (1236504,6946893) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_21 : Nat.primeCounting' 128023153 = 7272283 :=
  read (n := 128023153) (b39 (572970,7269584) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_22 : Nat.primeCounting' 133831591 = 7582964 :=
  read (n := 133831591) (b40 (1380045,7580265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_23 : Nat.primeCounting' 139423849 = 7881420 :=
  read (n := 139423849) (b42 (506172,7878721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_24 : Nat.primeCounting' 144796057 = 8167803 :=
  read (n := 144796057) (b43 (1095132,8165104) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_25 : Nat.primeCounting' 149950951 = 8441844 :=
  read (n := 149950951) (b44 (1575435,8439145) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_26 : Nat.primeCounting' 154883689 = 8703394 :=
  read (n := 154883689) (b45 (1944660,8700695) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_27 : Nat.primeCounting' 159591589 = 8952789 :=
  read (n := 159591589) (b47 (104322,8950090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_28 : Nat.primeCounting' 164080699 = 9190409 :=
  read (n := 164080699) (b48 (251733,9187710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_29 : Nat.primeCounting' 168357859 = 9416324 :=
  read (n := 168357859) (b49 (293169,9413625) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_30 : Nat.primeCounting' 172424329 = 9631078 :=
  read (n := 172424329) (b50 (229260,9628379) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_31 : Nat.primeCounting' 176289901 = 9834818 :=
  read (n := 176289901) (b51 (64902,9832119) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_32 : Nat.primeCounting' 179957221 = 10028100 :=
  read (n := 179957221) (b52 (1374276,10025401) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_33 : Nat.primeCounting' 183436297 = 10210544 :=
  read (n := 183436297) (b53 (1016670,10207845) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_34 : Nat.primeCounting' 186720289 = 10383386 :=
  read (n := 186720289) (b54 (561522,10380687) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_35 : Nat.primeCounting' 189831445 = 10546566 :=
  read (n := 189831445) (b55 (19956,10543867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_36 : Nat.primeCounting' 192768685 = 10700407 :=
  read (n := 192768685) (b56 (964290,10697708) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_37 : Nat.primeCounting' 195537823 = 10845641 :=
  read (n := 195537823) (b57 (251715,10842942) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_38 : Nat.primeCounting' 198152035 = 10982164 :=
  read (n := 198152035) (b57 (1558821,10979465) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_39 : Nat.primeCounting' 200609449 = 11110891 :=
  read (n := 200609449) (b58 (690384,11108192) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_40 : Nat.primeCounting' 202926535 = 11231964 :=
  read (n := 202926535) (b58 (1848927,11229265) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_41 : Nat.primeCounting' 205105849 = 11345967 :=
  read (n := 205105849) (b59 (841440,11343268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_42 : Nat.primeCounting' 207157903 = 11453128 :=
  read (n := 207157903) (b60 (818895,11450429) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_43 : Nat.primeCounting' 209086801 = 11553758 :=
  read (n := 209086801) (b60 (1783344,11551059) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_44 : Nat.primeCounting' 210898141 = 11648355 :=
  read (n := 210898141) (b61 (591870,11645656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_45 : Nat.primeCounting' 212600887 = 11737172 :=
  read (n := 212600887) (b61 (1443243,11734473) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_46 : Nat.primeCounting' 214199593 = 11820419 :=
  read (n := 214199593) (b62 (145452,11817720) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_47 : Nat.primeCounting' 215698039 = 11898675 :=
  read (n := 215698039) (b62 (894675,11895976) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_48 : Nat.primeCounting' 217106647 = 11971928 :=
  read (n := 217106647) (b62 (1598979,11969229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_49 : Nat.primeCounting' 218425201 = 12040611 :=
  read (n := 218425201) (b63 (161112,12037912) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_50 : Nat.primeCounting' 219661495 = 12104939 :=
  read (n := 219661495) (b63 (779259,12102240) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_51 : Nat.primeCounting' 220819399 = 12165040 :=
  read (n := 220819399) (b64 (309639,12162341) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_52 : Nat.primeCounting' 221901217 = 12221412 :=
  read (n := 221901217) (b64 (850548,12218713) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_53 : Nat.primeCounting' 222915913 = 12274276 :=
  read (n := 222915913) (b64 (1357896,12271577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_54 : Nat.primeCounting' 223867465 = 12323950 :=
  read (n := 223867465) (b64 (1833672,12321251) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_55 : Nat.primeCounting' 224761597 = 12370452 :=
  read (n := 224761597) (b65 (183594,12367753) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_56 : Nat.primeCounting' 225598633 = 12413859 :=
  read (n := 225598633) (b65 (602112,12411160) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_57 : Nat.primeCounting' 226379959 = 12454514 :=
  read (n := 226379959) (b65 (992775,12451815) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_58 : Nat.primeCounting' 227111749 = 12492601 :=
  read (n := 227111749) (b65 (1358670,12489902) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_59 : Nat.primeCounting' 227797315 = 12528093 :=
  read (n := 227797315) (b65 (1701453,12525394) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_60 : Nat.primeCounting' 228436171 = 12561275 :=
  read (n := 228436171) (b65 (2020881,12558576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_61 : Nat.primeCounting' 229033447 = 12592411 :=
  read (n := 229033447) (b66 (222375,12589712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_62 : Nat.primeCounting' 229593895 = 12621406 :=
  read (n := 229593895) (b66 (502599,12618707) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_63 : Nat.primeCounting' 230115805 = 12648615 :=
  read (n := 230115805) (b66 (763554,12645916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_64 : Nat.primeCounting' 230605567 = 12674045 :=
  read (n := 230605567) (b66 (1008435,12671346) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_65 : Nat.primeCounting' 231063307 = 12697872 :=
  read (n := 231063307) (b66 (1237305,12695173) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_66 : Nat.primeCounting' 231492193 = 12720227 :=
  read (n := 231492193) (b66 (1451748,12717528) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_67 : Nat.primeCounting' 231894583 = 12741071 :=
  read (n := 231894583) (b66 (1652943,12738372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_68 : Nat.primeCounting' 232269775 = 12760517 :=
  read (n := 232269775) (b66 (1840539,12757818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_69 : Nat.primeCounting' 232619803 = 12778607 :=
  read (n := 232619803) (b66 (2015553,12775908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_70 : Nat.primeCounting' 232945423 = 12795599 :=
  read (n := 232945423) (b67 (81219,12792900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_71 : Nat.primeCounting' 233251279 = 12811351 :=
  read (n := 233251279) (b67 (234147,12808652) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_72 : Nat.primeCounting' 233534815 = 12825987 :=
  read (n := 233534815) (b67 (375915,12823288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_73 : Nat.primeCounting' 233798263 = 12839649 :=
  read (n := 233798263) (b67 (507639,12836950) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_74 : Nat.primeCounting' 234044179 = 12852293 :=
  read (n := 234044179) (b67 (630597,12849594) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_75 : Nat.primeCounting' 234271771 = 12864140 :=
  read (n := 234271771) (b67 (744393,12861441) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_76 : Nat.primeCounting' 234485017 = 12875158 :=
  read (n := 234485017) (b67 (851016,12872459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_77 : Nat.primeCounting' 234683341 = 12885447 :=
  read (n := 234683341) (b67 (950178,12882748) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_78 : Nat.primeCounting' 234868543 = 12895230 :=
  read (n := 234868543) (b67 (1042779,12892531) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_79 : Nat.primeCounting' 235044637 = 12904346 :=
  read (n := 235044637) (b67 (1130826,12901647) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_80 : Nat.primeCounting' 235208725 = 12912843 :=
  read (n := 235208725) (b67 (1212870,12910144) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_81 : Nat.primeCounting' 235361671 = 12920870 :=
  read (n := 235361671) (b67 (1289343,12918171) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_82 : Nat.primeCounting' 235506157 = 12928328 :=
  read (n := 235506157) (b67 (1361586,12925629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_83 : Nat.primeCounting' 235640401 = 12935339 :=
  read (n := 235640401) (b67 (1428708,12932640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_84 : Nat.primeCounting' 235766599 = 12941804 :=
  read (n := 235766599) (b67 (1491807,12939105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_85 : Nat.primeCounting' 235882969 = 12947826 :=
  read (n := 235882969) (b67 (1549992,12945127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_86 : Nat.primeCounting' 235991365 = 12953442 :=
  read (n := 235991365) (b68 (31332,12950743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_87 : Nat.primeCounting' 236092453 = 12958716 :=
  read (n := 236092453) (b68 (81876,12956017) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_88 : Nat.primeCounting' 236187385 = 12963696 :=
  read (n := 236187385) (b68 (129342,12960997) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_89 : Nat.primeCounting' 236277025 = 12968339 :=
  read (n := 236277025) (b68 (174162,12965640) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_90 : Nat.primeCounting' 236360599 = 12972685 :=
  read (n := 236360599) (b68 (215949,12969986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_91 : Nat.primeCounting' 236438827 = 12976704 :=
  read (n := 236438827) (b68 (255063,12974005) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_92 : Nat.primeCounting' 236511169 = 12980411 :=
  read (n := 236511169) (b68 (291234,12977712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_93 : Nat.primeCounting' 236577895 = 12983932 :=
  read (n := 236577895) (b68 (324597,12981233) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_94 : Nat.primeCounting' 236641273 = 12987224 :=
  read (n := 236641273) (b68 (356286,12984525) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_95 : Nat.primeCounting' 236700529 = 12990260 :=
  read (n := 236700529) (b68 (385914,12987561) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_96 : Nat.primeCounting' 236755177 = 12993084 :=
  read (n := 236755177) (b68 (413238,12990385) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_97 : Nat.primeCounting' 236806009 = 12995744 :=
  read (n := 236806009) (b68 (438654,12993045) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_98 : Nat.primeCounting' 236853889 = 12998263 :=
  read (n := 236853889) (b68 (462594,12995564) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_99 : Nat.primeCounting' 236899231 = 13000609 :=
  read (n := 236899231) (b68 (485265,12997910) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_100 : Nat.primeCounting' 236941459 = 13002813 :=
  read (n := 236941459) (b68 (506379,13000114) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_101 : Nat.primeCounting' 236981131 = 13004927 :=
  read (n := 236981131) (b68 (526215,13002228) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_102 : Nat.primeCounting' 237019183 = 13006886 :=
  read (n := 237019183) (b68 (545241,13004187) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_103 : Nat.primeCounting' 237054445 = 13008737 :=
  read (n := 237054445) (b68 (562872,13006038) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_104 : Nat.primeCounting' 237087763 = 13010442 :=
  read (n := 237087763) (b68 (579531,13007743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_105 : Nat.primeCounting' 237118453 = 13012023 :=
  read (n := 237118453) (b68 (594876,13009324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_106 : Nat.primeCounting' 237146911 = 13013525 :=
  read (n := 237146911) (b68 (609105,13010826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_107 : Nat.primeCounting' 237173947 = 13014928 :=
  read (n := 237173947) (b68 (622623,13012229) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_108 : Nat.primeCounting' 237199201 = 13016249 :=
  read (n := 237199201) (b68 (635250,13013550) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_109 : Nat.primeCounting' 237222979 = 13017493 :=
  read (n := 237222979) (b68 (647139,13014794) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_110 : Nat.primeCounting' 237245371 = 13018672 :=
  read (n := 237245371) (b68 (658335,13015973) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_111 : Nat.primeCounting' 237266593 = 13019751 :=
  read (n := 237266593) (b68 (668946,13017052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_112 : Nat.primeCounting' 237286015 = 13020754 :=
  read (n := 237286015) (b68 (678657,13018055) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_113 : Nat.primeCounting' 237304069 = 13021685 :=
  read (n := 237304069) (b68 (687684,13018986) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_114 : Nat.primeCounting' 237320827 = 13022551 :=
  read (n := 237320827) (b68 (696063,13019852) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_115 : Nat.primeCounting' 237336415 = 13023359 :=
  read (n := 237336415) (b68 (703857,13020660) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_116 : Nat.primeCounting' 237350959 = 13024125 :=
  read (n := 237350959) (b68 (711129,13021426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_117 : Nat.primeCounting' 237364747 = 13024856 :=
  read (n := 237364747) (b68 (718023,13022157) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_118 : Nat.primeCounting' 237377905 = 13025497 :=
  read (n := 237377905) (b68 (724602,13022798) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_119 : Nat.primeCounting' 237389443 = 13026104 :=
  read (n := 237389443) (b68 (730371,13023405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_120 : Nat.primeCounting' 237400369 = 13026680 :=
  read (n := 237400369) (b68 (735834,13023981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_121 : Nat.primeCounting' 237410737 = 13027239 :=
  read (n := 237410737) (b68 (741018,13024540) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_122 : Nat.primeCounting' 237420799 = 13027753 :=
  read (n := 237420799) (b68 (746049,13025054) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_123 : Nat.primeCounting' 237430051 = 13028229 :=
  read (n := 237430051) (b68 (750675,13025530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_124 : Nat.primeCounting' 237438619 = 13028682 :=
  read (n := 237438619) (b68 (754959,13025983) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_125 : Nat.primeCounting' 237446773 = 13029086 :=
  read (n := 237446773) (b68 (759036,13026387) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_126 : Nat.primeCounting' 237454045 = 13029454 :=
  read (n := 237454045) (b68 (762672,13026755) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_127 : Nat.primeCounting' 237460669 = 13029801 :=
  read (n := 237460669) (b68 (765984,13027102) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_128 : Nat.primeCounting' 237466915 = 13030117 :=
  read (n := 237466915) (b68 (769107,13027418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_129 : Nat.primeCounting' 237472603 = 13030416 :=
  read (n := 237472603) (b68 (771951,13027717) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_130 : Nat.primeCounting' 237477985 = 13030695 :=
  read (n := 237477985) (b68 (774642,13027996) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_131 : Nat.primeCounting' 237483007 = 13030938 :=
  read (n := 237483007) (b68 (777153,13028239) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_132 : Nat.primeCounting' 237487381 = 13031174 :=
  read (n := 237487381) (b68 (779340,13028475) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_133 : Nat.primeCounting' 237491629 = 13031410 :=
  read (n := 237491629) (b68 (781464,13028711) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_134 : Nat.primeCounting' 237495877 = 13031627 :=
  read (n := 237495877) (b68 (783588,13028928) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_135 : Nat.primeCounting' 237499783 = 13031819 :=
  read (n := 237499783) (b68 (785541,13029120) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_136 : Nat.primeCounting' 237503239 = 13032000 :=
  read (n := 237503239) (b68 (787269,13029301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_137 : Nat.primeCounting' 237506497 = 13032169 :=
  read (n := 237506497) (b68 (788898,13029470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_138 : Nat.primeCounting' 237509539 = 13032334 :=
  read (n := 237509539) (b68 (790419,13029635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_139 : Nat.primeCounting' 237512509 = 13032484 :=
  read (n := 237512509) (b68 (791904,13029785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_140 : Nat.primeCounting' 237515209 = 13032635 :=
  read (n := 237515209) (b68 (793254,13029936) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_141 : Nat.primeCounting' 237517927 = 13032782 :=
  read (n := 237517927) (b68 (794613,13030083) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_142 : Nat.primeCounting' 237520573 = 13032926 :=
  read (n := 237520573) (b68 (795936,13030227) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_143 : Nat.primeCounting' 237523165 = 13033060 :=
  read (n := 237523165) (b68 (797232,13030361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_144 : Nat.primeCounting' 237525577 = 13033179 :=
  read (n := 237525577) (b68 (798438,13030480) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_145 : Nat.primeCounting' 237527719 = 13033289 :=
  read (n := 237527719) (b68 (799509,13030590) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_146 : Nat.primeCounting' 237529699 = 13033393 :=
  read (n := 237529699) (b68 (800499,13030694) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_147 : Nat.primeCounting' 237531571 = 13033498 :=
  read (n := 237531571) (b68 (801435,13030799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_148 : Nat.primeCounting' 237533461 = 13033596 :=
  read (n := 237533461) (b68 (802380,13030897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_149 : Nat.primeCounting' 237535225 = 13033694 :=
  read (n := 237535225) (b68 (803262,13030995) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_150 : Nat.primeCounting' 237536989 = 13033785 :=
  read (n := 237536989) (b68 (804144,13031086) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_151 : Nat.primeCounting' 237538627 = 13033871 :=
  read (n := 237538627) (b68 (804963,13031172) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_152 : Nat.primeCounting' 237540175 = 13033962 :=
  read (n := 237540175) (b68 (805737,13031263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_153 : Nat.primeCounting' 237541813 = 13034050 :=
  read (n := 237541813) (b68 (806556,13031351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_154 : Nat.primeCounting' 237543397 = 13034136 :=
  read (n := 237543397) (b68 (807348,13031437) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_155 : Nat.primeCounting' 237544945 = 13034217 :=
  read (n := 237544945) (b68 (808122,13031518) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_156 : Nat.primeCounting' 237546403 = 13034284 :=
  read (n := 237546403) (b68 (808851,13031585) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_157 : Nat.primeCounting' 237547609 = 13034354 :=
  read (n := 237547609) (b68 (809454,13031655) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_158 : Nat.primeCounting' 237548869 = 13034420 :=
  read (n := 237548869) (b68 (810084,13031721) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_159 : Nat.primeCounting' 237550057 = 13034482 :=
  read (n := 237550057) (b68 (810678,13031783) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_160 : Nat.primeCounting' 237551173 = 13034543 :=
  read (n := 237551173) (b68 (811236,13031844) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_161 : Nat.primeCounting' 237552271 = 13034599 :=
  read (n := 237552271) (b68 (811785,13031900) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_162 : Nat.primeCounting' 237553279 = 13034657 :=
  read (n := 237553279) (b68 (812289,13031958) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_163 : Nat.primeCounting' 237554323 = 13034711 :=
  read (n := 237554323) (b68 (812811,13032012) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_164 : Nat.primeCounting' 237555295 = 13034757 :=
  read (n := 237555295) (b68 (813297,13032058) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_165 : Nat.primeCounting' 237556123 = 13034799 :=
  read (n := 237556123) (b68 (813711,13032100) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_166 : Nat.primeCounting' 237556879 = 13034826 :=
  read (n := 237556879) (b68 (814089,13032127) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_167 : Nat.primeCounting' 237557365 = 13034851 :=
  read (n := 237557365) (b68 (814332,13032152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_168 : Nat.primeCounting' 237557815 = 13034881 :=
  read (n := 237557815) (b68 (814557,13032182) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_169 : Nat.primeCounting' 237558355 = 13034903 :=
  read (n := 237558355) (b68 (814827,13032204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_170 : Nat.primeCounting' 237558751 = 13034919 :=
  read (n := 237558751) (b68 (815025,13032220) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_171 : Nat.primeCounting' 237559039 = 13034933 :=
  read (n := 237559039) (b68 (815169,13032234) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_172 : Nat.primeCounting' 237559291 = 13034947 :=
  read (n := 237559291) (b68 (815295,13032248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_173 : Nat.primeCounting' 237559543 = 13034959 :=
  read (n := 237559543) (b68 (815421,13032260) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_174 : Nat.primeCounting' 237559759 = 13034969 :=
  read (n := 237559759) (b68 (815529,13032270) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_175 : Nat.primeCounting' 237559939 = 13034975 :=
  read (n := 237559939) (b68 (815619,13032276) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_176 : Nat.primeCounting' 237560047 = 13034979 :=
  read (n := 237560047) (b68 (815673,13032280) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_177 : Nat.primeCounting' 237560119 = 13034982 :=
  read (n := 237560119) (b68 (815709,13032283) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_178 : Nat.primeCounting' 237560173 = 13034987 :=
  read (n := 237560173) (b68 (815736,13032288) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_179 : Nat.primeCounting' 237560263 = 13034990 :=
  read (n := 237560263) (b68 (815781,13032291) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_180 : Nat.primeCounting' 237560317 = 13034993 :=
  read (n := 237560317) (b68 (815808,13032294) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_181 : Nat.primeCounting' 237560371 = 13034997 :=
  read (n := 237560371) (b68 (815835,13032298) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_182 : Nat.primeCounting' 237560443 = 13035000 :=
  read (n := 237560443) (b68 (815871,13032301) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_183 : Nat.primeCounting' 237560497 = 13035002 :=
  read (n := 237560497) (b68 (815898,13032303) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_184 : Nat.primeCounting' 237560533 = 13035004 :=
  read (n := 237560533) (b68 (815916,13032305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_185 : Nat.primeCounting' 237560569 = 13035006 :=
  read (n := 237560569) (b68 (815934,13032307) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_186 : Nat.primeCounting' 237560605 = 13035009 :=
  read (n := 237560605) (b68 (815952,13032310) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_187 : Nat.primeCounting' 237560659 = 13035013 :=
  read (n := 237560659) (b68 (815979,13032314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_188 : Nat.primeCounting' 237560731 = 13035015 :=
  read (n := 237560731) (b68 (816015,13032316) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_189 : Nat.primeCounting' 237560767 = 13035017 :=
  read (n := 237560767) (b68 (816033,13032318) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_190 : Nat.primeCounting' 237560803 = 13035020 :=
  read (n := 237560803) (b68 (816051,13032321) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_191 : Nat.primeCounting' 237560857 = 13035023 :=
  read (n := 237560857) (b68 (816078,13032324) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_192 : Nat.primeCounting' 237560911 = 13035029 :=
  read (n := 237560911) (b68 (816105,13032330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_193 : Nat.primeCounting' 237561019 = 13035032 :=
  read (n := 237561019) (b68 (816159,13032333) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_194 : Nat.primeCounting' 237561073 = 13035036 :=
  read (n := 237561073) (b68 (816186,13032337) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_195 : Nat.primeCounting' 237561145 = 13035041 :=
  read (n := 237561145) (b68 (816222,13032342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_196 : Nat.primeCounting' 237561235 = 13035050 :=
  read (n := 237561235) (b68 (816267,13032351) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_197 : Nat.primeCounting' 237561397 = 13035060 :=
  read (n := 237561397) (b68 (816348,13032361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_198 : Nat.primeCounting' 237561577 = 13035071 :=
  read (n := 237561577) (b68 (816438,13032372) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_199 : Nat.primeCounting' 237561775 = 13035082 :=
  read (n := 237561775) (b68 (816537,13032383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_200 : Nat.primeCounting' 237561973 = 13035089 :=
  read (n := 237561973) (b68 (816636,13032390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_201 : Nat.primeCounting' 237562099 = 13035096 :=
  read (n := 237562099) (b68 (816699,13032397) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_202 : Nat.primeCounting' 237562225 = 13035104 :=
  read (n := 237562225) (b68 (816762,13032405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_203 : Nat.primeCounting' 237562369 = 13035114 :=
  read (n := 237562369) (b68 (816834,13032415) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_204 : Nat.primeCounting' 237562549 = 13035125 :=
  read (n := 237562549) (b68 (816924,13032426) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_205 : Nat.primeCounting' 237562747 = 13035138 :=
  read (n := 237562747) (b68 (817023,13032439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_206 : Nat.primeCounting' 237562981 = 13035152 :=
  read (n := 237562981) (b68 (817140,13032453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_207 : Nat.primeCounting' 237563233 = 13035163 :=
  read (n := 237563233) (b68 (817266,13032464) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_208 : Nat.primeCounting' 237563431 = 13035181 :=
  read (n := 237563431) (b68 (817365,13032482) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_209 : Nat.primeCounting' 237563755 = 13035203 :=
  read (n := 237563755) (b68 (817527,13032504) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_210 : Nat.primeCounting' 237564151 = 13035220 :=
  read (n := 237564151) (b68 (817725,13032521) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_211 : Nat.primeCounting' 237564457 = 13035235 :=
  read (n := 237564457) (b68 (817878,13032536) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_212 : Nat.primeCounting' 237564727 = 13035253 :=
  read (n := 237564727) (b68 (818013,13032554) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_213 : Nat.primeCounting' 237565051 = 13035271 :=
  read (n := 237565051) (b68 (818175,13032572) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_214 : Nat.primeCounting' 237565375 = 13035287 :=
  read (n := 237565375) (b68 (818337,13032588) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_215 : Nat.primeCounting' 237565663 = 13035308 :=
  read (n := 237565663) (b68 (818481,13032609) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_216 : Nat.primeCounting' 237566041 = 13035332 :=
  read (n := 237566041) (b68 (818670,13032633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_217 : Nat.primeCounting' 237566473 = 13035363 :=
  read (n := 237566473) (b68 (818886,13032664) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_218 : Nat.primeCounting' 237567031 = 13035389 :=
  read (n := 237567031) (b68 (819165,13032690) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_219 : Nat.primeCounting' 237567499 = 13035413 :=
  read (n := 237567499) (b68 (819399,13032714) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_220 : Nat.primeCounting' 237567931 = 13035430 :=
  read (n := 237567931) (b68 (819615,13032731) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_221 : Nat.primeCounting' 237568237 = 13035445 :=
  read (n := 237568237) (b68 (819768,13032746) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_222 : Nat.primeCounting' 237568507 = 13035457 :=
  read (n := 237568507) (b68 (819903,13032758) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_223 : Nat.primeCounting' 237568723 = 13035473 :=
  read (n := 237568723) (b68 (820011,13032774) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_224 : Nat.primeCounting' 237569011 = 13035483 :=
  read (n := 237569011) (b68 (820155,13032784) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_225 : Nat.primeCounting' 237569191 = 13035498 :=
  read (n := 237569191) (b68 (820245,13032799) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_226 : Nat.primeCounting' 237569461 = 13035517 :=
  read (n := 237569461) (b68 (820380,13032818) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_227 : Nat.primeCounting' 237569803 = 13035532 :=
  read (n := 237569803) (b68 (820551,13032833) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_228 : Nat.primeCounting' 237570073 = 13035546 :=
  read (n := 237570073) (b68 (820686,13032847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_229 : Nat.primeCounting' 237570325 = 13035566 :=
  read (n := 237570325) (b68 (820812,13032867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_230 : Nat.primeCounting' 237570685 = 13035583 :=
  read (n := 237570685) (b68 (820992,13032884) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_231 : Nat.primeCounting' 237570991 = 13035596 :=
  read (n := 237570991) (b68 (821145,13032897) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_232 : Nat.primeCounting' 237571225 = 13035607 :=
  read (n := 237571225) (b68 (821262,13032908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_233 : Nat.primeCounting' 237571423 = 13035614 :=
  read (n := 237571423) (b68 (821361,13032915) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q18_234 : Nat.primeCounting' 237571549 = 13035616 :=
  read (n := 237571549) (b68 (821424,13032917) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_1 : Nat.primeCounting' 4252662 = 299762 :=
  read (n := 4252662) (b3 (29187,297063) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_2 : Nat.primeCounting' 9948140 = 661409 :=
  read (n := 9948140) (b5 (255496,658710) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_3 : Nat.primeCounting' 16819433 = 1080449 :=
  read (n := 16819433) (b7 (21140,1077750) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_4 : Nat.primeCounting' 24781193 = 1553167 :=
  read (n := 24781193) (b8 (1904876,1550468) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_5 : Nat.primeCounting' 33762835 = 2075725 :=
  read (n := 33762835) (b12 (1152837,2073026) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_6 : Nat.primeCounting' 43691437 = 2643824 :=
  read (n := 43691437) (b15 (874278,2641125) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_7 : Nat.primeCounting' 54485318 = 3253329 :=
  read (n := 54485318) (b18 (1552645,3250630) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_8 : Nat.primeCounting' 66065913 = 3899841 :=
  read (n := 66065913) (b21 (1575796,3897142) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_9 : Nat.primeCounting' 78349641 = 4578710 :=
  read (n := 78349641) (b24 (1426228,4576011) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_10 : Nat.primeCounting' 91248152 = 5285242 :=
  read (n := 91248152) (b28 (1059766,5282543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_11 : Nat.primeCounting' 104672260 = 6014967 :=
  read (n := 104672260) (b32 (956102,6012268) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_12 : Nat.primeCounting' 118537035 = 6763130 :=
  read (n := 118537035) (b36 (1597057,6760431) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_13 : Nat.primeCounting' 132752132 = 7525340 :=
  read (n := 132752132) (b40 (840316,7522641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_14 : Nat.primeCounting' 147234122 = 8297559 :=
  read (n := 147234122) (b44 (217021,8294860) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_15 : Nat.primeCounting' 161906283 = 9075280 :=
  read (n := 161906283) (b47 (1261669,9072581) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_16 : Nat.primeCounting' 176682982 = 9855484 :=
  read (n := 176682982) (b51 (261443,9852785) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_17 : Nat.primeCounting' 191506858 = 10634313 :=
  read (n := 191506858) (b56 (333377,10631614) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_18 : Nat.primeCounting' 206304609 = 11408566 :=
  read (n := 206304609) (b60 (392248,11405867) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_19 : Nat.primeCounting' 221015416 = 12175327 :=
  read (n := 221015416) (b64 (407648,12172628) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_20 : Nat.primeCounting' 235583875 = 12932411 :=
  read (n := 235583875) (b67 (1400445,12929712) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_21 : Nat.primeCounting' 249968471 = 13677714 :=
  read (n := 249968471) (b71 (728453,13675015) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_22 : Nat.primeCounting' 264129228 = 14408830 :=
  read (n := 264129228) (b74 (2041686,14406131) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_23 : Nat.primeCounting' 278020432 = 15124318 :=
  read (n := 278020432) (b78 (598712,15121619) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_24 : Nat.primeCounting' 291614704 = 15822332 :=
  read (n := 291614704) (b81 (1104416,15819633) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_25 : Nat.primeCounting' 304876970 = 16502082 :=
  read (n := 304876970) (b85 (919831,16499383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_26 : Nat.primeCounting' 317792220 = 17162633 :=
  read (n := 317792220) (b88 (1086024,17159934) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_27 : Nat.primeCounting' 330342689 = 17802763 :=
  read (n := 330342689) (b92 (545540,17800064) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_28 : Nat.primeCounting' 342505159 = 18422341 :=
  read (n := 342505159) (b95 (1383915,18419642) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_29 : Nat.primeCounting' 354277141 = 19020822 :=
  read (n := 354277141) (b98 (978474,19018123) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_30 : Nat.primeCounting' 365648280 = 19597848 :=
  read (n := 365648280) (b101 (1421184,19595149) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_31 : Nat.primeCounting' 376611774 = 20153525 :=
  read (n := 376611774) (b104 (611499,20150826) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_32 : Nat.primeCounting' 387169637 = 20688089 :=
  read (n := 387169637) (b107 (123284,20685390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_33 : Nat.primeCounting' 397326353 = 21201147 :=
  read (n := 397326353) (b109 (1007354,21198448) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_34 : Nat.primeCounting' 407074455 = 21693350 :=
  read (n := 407074455) (b112 (114259,21690651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_35 : Nat.primeCounting' 416426312 = 22164709 :=
  read (n := 416426312) (b114 (595900,22162010) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_36 : Nat.primeCounting' 425382133 = 22615749 :=
  read (n := 425382133) (b116 (879522,22613050) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_37 : Nat.primeCounting' 433951893 = 23046538 :=
  read (n := 433951893) (b118 (970114,23043839) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_38 : Nat.primeCounting' 442136884 = 23458127 :=
  read (n := 442136884) (b120 (868322,23455428) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_39 : Nat.primeCounting' 449957075 = 23850869 :=
  read (n := 449957075) (b122 (584129,23848170) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_40 : Nat.primeCounting' 457419173 = 24225229 :=
  read (n := 457419173) (b124 (120890,24222530) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_41 : Nat.primeCounting' 464532013 = 24581784 :=
  read (n := 464532013) (b126 (1055880,24579085) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_42 : Nat.primeCounting' 471306558 = 24921257 :=
  read (n := 471306558) (b128 (248865,24918558) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_43 : Nat.primeCounting' 477756545 = 25243930 :=
  read (n := 477756545) (b129 (1376714,25241231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_44 : Nat.primeCounting' 483887332 = 25550752 :=
  read (n := 483887332) (b131 (247820,25548053) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_45 : Nat.primeCounting' 489716950 = 25842137 :=
  read (n := 489716950) (b133 (541199,25839438) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_46 : Nat.primeCounting' 495253265 = 26118831 :=
  read (n := 495253265) (b134 (1212212,26116132) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_47 : Nat.primeCounting' 500510451 = 26381366 :=
  read (n := 500510451) (b135 (1743661,26378667) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_48 : Nat.primeCounting' 505498616 = 26629804 :=
  read (n := 505498616) (b137 (43456,26627105) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_49 : Nat.primeCounting' 510218938 = 26865144 :=
  read (n := 510218938) (b138 (1355045,26862445) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_50 : Nat.primeCounting' 514690398 = 27087750 :=
  read (n := 514690398) (b139 (1493631,27085051) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_51 : Nat.primeCounting' 518919912 = 27298778 :=
  read (n := 518919912) (b140 (1511244,27296079) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_52 : Nat.primeCounting' 522929444 = 27498471 :=
  read (n := 522929444) (b141 (1418866,27495772) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_53 : Nat.primeCounting' 526723611 = 27687463 :=
  read (n := 526723611) (b142 (1218805,27684764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_54 : Nat.primeCounting' 530314459 = 27866422 :=
  read (n := 530314459) (b143 (917085,27863723) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_55 : Nat.primeCounting' 533714680 = 28035501 :=
  read (n := 533714680) (b144 (1568624,28032802) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_56 : Nat.primeCounting' 536927181 = 28195572 :=
  read (n := 536927181) (b145 (1077730,28192873) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_57 : Nat.primeCounting' 539968530 = 28346839 :=
  read (n := 539968530) (b146 (501261,28344140) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_58 : Nat.primeCounting' 542842603 = 28489579 :=
  read (n := 542842603) (b146 (1938297,28486880) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_59 : Nat.primeCounting' 545554663 = 28624202 :=
  read (n := 545554663) (b147 (1197183,28621503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_60 : Nat.primeCounting' 548112500 = 28751492 :=
  read (n := 548112500) (b148 (378958,28748793) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_61 : Nat.primeCounting' 550531010 = 28871851 :=
  read (n := 550531010) (b148 (1588213,28869152) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_62 : Nat.primeCounting' 552817831 = 28985650 :=
  read (n := 552817831) (b149 (634479,28982951) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_63 : Nat.primeCounting' 554980012 = 29092973 :=
  read (n := 554980012) (b150 (142712,29090274) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_64 : Nat.primeCounting' 557019149 = 29194199 :=
  read (n := 557019149) (b150 (1162280,29191500) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_65 : Nat.primeCounting' 558942443 = 29289789 :=
  read (n := 558942443) (b151 (26783,29287090) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_66 : Nat.primeCounting' 560758653 = 29379878 :=
  read (n := 560758653) (b151 (934888,29377179) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_67 : Nat.primeCounting' 562470344 = 29464888 :=
  read (n := 562470344) (b151 (1790734,29462189) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_68 : Nat.primeCounting' 564085534 = 29545025 :=
  read (n := 564085534) (b152 (501185,29542326) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_69 : Nat.primeCounting' 565608137 = 29620466 :=
  read (n := 565608137) (b152 (1262486,29617767) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_70 : Nat.primeCounting' 567041516 = 29691619 :=
  read (n := 567041516) (b152 (1979176,29688920) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_71 : Nat.primeCounting' 568393423 = 29758692 :=
  read (n := 568393423) (b153 (557985,29755993) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_72 : Nat.primeCounting' 569667810 = 29821917 :=
  read (n := 569667810) (b153 (1195179,29819218) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_73 : Nat.primeCounting' 570869085 = 29881328 :=
  read (n := 570869085) (b153 (1795816,29878629) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_74 : Nat.primeCounting' 571997894 = 29937302 :=
  read (n := 571997894) (b154 (263077,29934603) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_75 : Nat.primeCounting' 573061400 = 29990161 :=
  read (n := 573061400) (b154 (794830,29987462) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_76 : Nat.primeCounting' 574065721 = 30039995 :=
  read (n := 574065721) (b154 (1296990,30037296) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_77 : Nat.primeCounting' 575012567 = 30086937 :=
  read (n := 575012567) (b154 (1770413,30084238) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_78 : Nat.primeCounting' 575904465 = 30131082 :=
  read (n := 575904465) (b155 (119218,30128383) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_79 : Nat.primeCounting' 576743220 = 30172759 :=
  read (n := 576743220) (b155 (538596,30170060) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_80 : Nat.primeCounting' 577535083 = 30211988 :=
  read (n := 577535083) (b155 (934527,30209289) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_81 : Nat.primeCounting' 578280434 = 30248850 :=
  read (n := 578280434) (b155 (1307203,30246151) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_82 : Nat.primeCounting' 578980812 = 30283549 :=
  read (n := 578980812) (b156 (84534,30280850) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_83 : Nat.primeCounting' 579640093 = 30316350 :=
  read (n := 579640093) (b156 (414174,30313651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_84 : Nat.primeCounting' 580263312 = 30347157 :=
  read (n := 580263312) (b156 (725784,30344458) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_85 : Nat.primeCounting' 580848645 = 30376276 :=
  read (n := 580848645) (b156 (1018450,30373577) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_86 : Nat.primeCounting' 581401906 = 30403507 :=
  read (n := 581401906) (b156 (1295081,30400808) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_87 : Nat.primeCounting' 581919295 = 30429232 :=
  read (n := 581919295) (b156 (1553775,30426533) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_88 : Nat.primeCounting' 582408070 = 30453463 :=
  read (n := 582408070) (b156 (1798163,30450764) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_89 : Nat.primeCounting' 582868459 = 30476350 :=
  read (n := 582868459) (b156 (2028357,30473651) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_90 : Nat.primeCounting' 583303312 = 30497903 :=
  read (n := 583303312) (b157 (148640,30495204) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_91 : Nat.primeCounting' 583712819 = 30518344 :=
  read (n := 583712819) (b157 (353393,30515645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_92 : Nat.primeCounting' 584101198 = 30537488 :=
  read (n := 584101198) (b157 (547583,30534789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_93 : Nat.primeCounting' 584464934 = 30555391 :=
  read (n := 584464934) (b157 (729451,30552692) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_94 : Nat.primeCounting' 584805091 = 30572340 :=
  read (n := 584805091) (b157 (899529,30569641) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_95 : Nat.primeCounting' 585127122 = 30588171 :=
  read (n := 585127122) (b157 (1060545,30585472) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_96 : Nat.primeCounting' 585427911 = 30603037 :=
  read (n := 585427911) (b157 (1210939,30600338) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_97 : Nat.primeCounting' 585710365 = 30617158 :=
  read (n := 585710365) (b157 (1352166,30614459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_98 : Nat.primeCounting' 585978664 = 30630334 :=
  read (n := 585978664) (b157 (1486316,30627635) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_99 : Nat.primeCounting' 586229008 = 30642651 :=
  read (n := 586229008) (b157 (1611488,30639952) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_100 : Nat.primeCounting' 586463031 = 30654240 :=
  read (n := 586463031) (b157 (1728499,30651541) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_101 : Nat.primeCounting' 586683222 = 30665262 :=
  read (n := 586683222) (b157 (1838595,30662563) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_102 : Nat.primeCounting' 586892640 = 30675615 :=
  read (n := 586892640) (b157 (1943304,30672916) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_103 : Nat.primeCounting' 587089347 = 30685320 :=
  read (n := 587089347) (b157 (2041657,30682621) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_104 : Nat.primeCounting' 587273742 = 30694397 :=
  read (n := 587273742) (b158 (36711,30691698) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_105 : Nat.primeCounting' 587446205 = 30702991 :=
  read (n := 587446205) (b158 (122942,30700292) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_106 : Nat.primeCounting' 587609491 = 30711116 :=
  read (n := 587609491) (b158 (204585,30708417) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_107 : Nat.primeCounting' 587763866 = 30718699 :=
  read (n := 587763866) (b158 (281773,30716000) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_108 : Nat.primeCounting' 587907943 = 30725858 :=
  read (n := 587907943) (b158 (353811,30723159) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_109 : Nat.primeCounting' 588043964 = 30732489 :=
  read (n := 588043964) (b158 (421822,30729790) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_110 : Nat.primeCounting' 588169953 = 30738741 :=
  read (n := 588169953) (b158 (484816,30736042) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_111 : Nat.primeCounting' 588288741 = 30744604 :=
  read (n := 588288741) (b158 (544210,30741905) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_112 : Nat.primeCounting' 588400138 = 30750134 :=
  read (n := 588400138) (b158 (599909,30747435) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_113 : Nat.primeCounting' 588505208 = 30755347 :=
  read (n := 588505208) (b158 (652444,30752648) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_114 : Nat.primeCounting' 588604255 = 30760158 :=
  read (n := 588604255) (b158 (701967,30757459) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_115 : Nat.primeCounting' 588695664 = 30764642 :=
  read (n := 588695664) (b158 (747672,30761943) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_116 : Nat.primeCounting' 588780860 = 30768857 :=
  read (n := 588780860) (b158 (790270,30766158) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_117 : Nat.primeCounting' 588860945 = 30772845 :=
  read (n := 588860945) (b158 (830312,30770146) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_118 : Nat.primeCounting' 588936717 = 30776648 :=
  read (n := 588936717) (b158 (868198,30773949) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_119 : Nat.primeCounting' 589008974 = 30780275 :=
  read (n := 589008974) (b158 (904327,30777576) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_120 : Nat.primeCounting' 589077887 = 30783684 :=
  read (n := 589077887) (b158 (938783,30780985) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_121 : Nat.primeCounting' 589142658 = 30786912 :=
  read (n := 589142658) (b158 (971169,30784213) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_122 : Nat.primeCounting' 589203990 = 30790005 :=
  read (n := 589203990) (b158 (1001835,30787306) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_123 : Nat.primeCounting' 589262757 = 30792931 :=
  read (n := 589262757) (b158 (1031218,30790232) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_124 : Nat.primeCounting' 589318351 = 30795688 :=
  read (n := 589318351) (b158 (1059015,30792989) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_125 : Nat.primeCounting' 589370734 = 30798242 :=
  read (n := 589370734) (b158 (1085207,30795543) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_126 : Nat.primeCounting' 589419260 = 30800678 :=
  read (n := 589419260) (b158 (1109470,30797979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_127 : Nat.primeCounting' 589465544 = 30802981 :=
  read (n := 589465544) (b158 (1132612,30800282) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_128 : Nat.primeCounting' 589509301 = 30805129 :=
  read (n := 589509301) (b158 (1154490,30802430) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_129 : Nat.primeCounting' 589550113 = 30807142 :=
  read (n := 589550113) (b158 (1174896,30804443) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_130 : Nat.primeCounting' 589588360 = 30809072 :=
  read (n := 589588360) (b158 (1194020,30806373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_131 : Nat.primeCounting' 589625030 = 30810849 :=
  read (n := 589625030) (b158 (1212355,30808150) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_132 : Nat.primeCounting' 589658793 = 30812526 :=
  read (n := 589658793) (b158 (1229236,30809827) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_133 : Nat.primeCounting' 589690656 = 30814112 :=
  read (n := 589690656) (b158 (1245168,30811413) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_134 : Nat.primeCounting' 589720790 = 30815612 :=
  read (n := 589720790) (b158 (1260235,30812913) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_135 : Nat.primeCounting' 589749290 = 30817013 :=
  read (n := 589749290) (b158 (1274485,30814314) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_136 : Nat.primeCounting' 589775909 = 30818355 :=
  read (n := 589775909) (b158 (1287794,30815656) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_137 : Nat.primeCounting' 589801407 = 30819603 :=
  read (n := 589801407) (b158 (1300543,30816904) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_138 : Nat.primeCounting' 589825119 = 30820816 :=
  read (n := 589825119) (b158 (1312399,30818117) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_139 : Nat.primeCounting' 589848166 = 30821966 :=
  read (n := 589848166) (b158 (1323923,30819267) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_140 : Nat.primeCounting' 589870016 = 30823072 :=
  read (n := 589870016) (b158 (1334848,30820373) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_141 : Nat.primeCounting' 589891030 = 30824117 :=
  read (n := 589891030) (b158 (1345355,30821418) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_142 : Nat.primeCounting' 589910885 = 30825104 :=
  read (n := 589910885) (b158 (1355282,30822405) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_143 : Nat.primeCounting' 589929638 = 30826029 :=
  read (n := 589929638) (b158 (1364659,30823330) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_144 : Nat.primeCounting' 589947213 = 30826918 :=
  read (n := 589947213) (b158 (1373446,30824219) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_145 : Nat.primeCounting' 589964104 = 30827728 :=
  read (n := 589964104) (b158 (1381892,30825029) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_146 : Nat.primeCounting' 589979494 = 30828518 :=
  read (n := 589979494) (b158 (1389587,30825819) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_147 : Nat.primeCounting' 589994504 = 30829264 :=
  read (n := 589994504) (b158 (1397092,30826565) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_148 : Nat.primeCounting' 590008678 = 30830004 :=
  read (n := 590008678) (b158 (1404179,30827305) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_149 : Nat.primeCounting' 590022738 = 30830676 :=
  read (n := 590022738) (b158 (1411209,30827977) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_150 : Nat.primeCounting' 590035506 = 30831303 :=
  read (n := 590035506) (b158 (1417593,30828604) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_151 : Nat.primeCounting' 590047419 = 30831879 :=
  read (n := 590047419) (b158 (1423549,30829180) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_152 : Nat.primeCounting' 590058363 = 30832426 :=
  read (n := 590058363) (b158 (1429021,30829727) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_153 : Nat.primeCounting' 590068756 = 30832947 :=
  read (n := 590068756) (b158 (1434218,30830248) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_154 : Nat.primeCounting' 590078655 = 30833442 :=
  read (n := 590078655) (b158 (1439167,30830743) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_155 : Nat.primeCounting' 590088060 = 30833913 :=
  read (n := 590088060) (b158 (1443870,30831214) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_156 : Nat.primeCounting' 590097009 = 30834362 :=
  read (n := 590097009) (b158 (1448344,30831663) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_157 : Nat.primeCounting' 590105540 = 30834751 :=
  read (n := 590105540) (b158 (1452610,30832052) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_158 : Nat.primeCounting' 590112931 = 30835113 :=
  read (n := 590112931) (b158 (1456305,30832414) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_159 : Nat.primeCounting' 590119809 = 30835476 :=
  read (n := 590119809) (b158 (1459744,30832777) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_160 : Nat.primeCounting' 590126706 = 30835800 :=
  read (n := 590126706) (b158 (1463193,30833101) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_161 : Nat.primeCounting' 590132862 = 30836110 :=
  read (n := 590132862) (b158 (1466271,30833411) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_162 : Nat.primeCounting' 590138752 = 30836402 :=
  read (n := 590138752) (b158 (1469216,30833703) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_163 : Nat.primeCounting' 590144300 = 30836678 :=
  read (n := 590144300) (b158 (1471990,30833979) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_164 : Nat.primeCounting' 590149544 = 30836924 :=
  read (n := 590149544) (b158 (1474612,30834225) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_165 : Nat.primeCounting' 590154218 = 30837159 :=
  read (n := 590154218) (b158 (1476949,30834460) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_166 : Nat.primeCounting' 590158683 = 30837381 :=
  read (n := 590158683) (b158 (1479181,30834682) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_167 : Nat.primeCounting' 590162901 = 30837602 :=
  read (n := 590162901) (b158 (1481290,30834903) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_168 : Nat.primeCounting' 590167100 = 30837814 :=
  read (n := 590167100) (b158 (1483390,30835115) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_169 : Nat.primeCounting' 590171128 = 30838010 :=
  read (n := 590171128) (b158 (1485404,30835311) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_170 : Nat.primeCounting' 590174852 = 30838202 :=
  read (n := 590174852) (b158 (1487266,30835503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_171 : Nat.primeCounting' 590178500 = 30838374 :=
  read (n := 590178500) (b158 (1489090,30835675) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_172 : Nat.primeCounting' 590181768 = 30838531 :=
  read (n := 590181768) (b158 (1490724,30835832) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_173 : Nat.primeCounting' 590184751 = 30838680 :=
  read (n := 590184751) (b158 (1492215,30835981) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_174 : Nat.primeCounting' 590187582 = 30838821 :=
  read (n := 590187582) (b158 (1493631,30836122) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_175 : Nat.primeCounting' 590190261 = 30838962 :=
  read (n := 590190261) (b158 (1494970,30836263) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_176 : Nat.primeCounting' 590192940 = 30839092 :=
  read (n := 590192940) (b158 (1496310,30836393) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_177 : Nat.primeCounting' 590195410 = 30839210 :=
  read (n := 590195410) (b158 (1497545,30836511) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_178 : Nat.primeCounting' 590197652 = 30839312 :=
  read (n := 590197652) (b158 (1498666,30836613) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_179 : Nat.primeCounting' 590199590 = 30839404 :=
  read (n := 590199590) (b158 (1499635,30836705) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_180 : Nat.primeCounting' 590201338 = 30839496 :=
  read (n := 590201338) (b158 (1500509,30836797) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_181 : Nat.primeCounting' 590203086 = 30839590 :=
  read (n := 590203086) (b158 (1501383,30836891) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_182 : Nat.primeCounting' 590204872 = 30839681 :=
  read (n := 590204872) (b158 (1502276,30836982) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_183 : Nat.primeCounting' 590206601 = 30839773 :=
  read (n := 590206601) (b158 (1503140,30837074) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_184 : Nat.primeCounting' 590208349 = 30839863 :=
  read (n := 590208349) (b158 (1504014,30837164) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_185 : Nat.primeCounting' 590210059 = 30839952 :=
  read (n := 590210059) (b158 (1504869,30837253) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_186 : Nat.primeCounting' 590211750 = 30840038 :=
  read (n := 590211750) (b158 (1505715,30837339) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_187 : Nat.primeCounting' 590213384 = 30840115 :=
  read (n := 590213384) (b158 (1506532,30837416) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_188 : Nat.primeCounting' 590214847 = 30840189 :=
  read (n := 590214847) (b158 (1507263,30837490) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_189 : Nat.primeCounting' 590216253 = 30840268 :=
  read (n := 590216253) (b158 (1507966,30837569) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_190 : Nat.primeCounting' 590217754 = 30840344 :=
  read (n := 590217754) (b158 (1508717,30837645) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_191 : Nat.primeCounting' 590219198 = 30840417 :=
  read (n := 590219198) (b158 (1509439,30837718) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_192 : Nat.primeCounting' 590220585 = 30840488 :=
  read (n := 590220585) (b158 (1510132,30837789) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_193 : Nat.primeCounting' 590221934 = 30840546 :=
  read (n := 590221934) (b158 (1510807,30837847) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_194 : Nat.primeCounting' 590223036 = 30840607 :=
  read (n := 590223036) (b158 (1511358,30837908) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_195 : Nat.primeCounting' 590224195 = 30840658 :=
  read (n := 590224195) (b158 (1511937,30837959) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_196 : Nat.primeCounting' 590225164 = 30840701 :=
  read (n := 590225164) (b158 (1512422,30838002) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_197 : Nat.primeCounting' 590225981 = 30840745 :=
  read (n := 590225981) (b158 (1512830,30838046) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_198 : Nat.primeCounting' 590226817 = 30840791 :=
  read (n := 590226817) (b158 (1513248,30838092) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_199 : Nat.primeCounting' 590227691 = 30840829 :=
  read (n := 590227691) (b158 (1513685,30838130) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_200 : Nat.primeCounting' 590228413 = 30840867 :=
  read (n := 590228413) (b158 (1514046,30838168) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_201 : Nat.primeCounting' 590229135 = 30840901 :=
  read (n := 590229135) (b158 (1514407,30838202) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_202 : Nat.primeCounting' 590229781 = 30840930 :=
  read (n := 590229781) (b158 (1514730,30838231) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_203 : Nat.primeCounting' 590230332 = 30840953 :=
  read (n := 590230332) (b158 (1515006,30838254) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_204 : Nat.primeCounting' 590230769 = 30840976 :=
  read (n := 590230769) (b158 (1515224,30838277) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_205 : Nat.primeCounting' 590231206 = 30840999 :=
  read (n := 590231206) (b158 (1515443,30838300) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_206 : Nat.primeCounting' 590231643 = 30841018 :=
  read (n := 590231643) (b158 (1515661,30838319) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_207 : Nat.primeCounting' 590232004 = 30841041 :=
  read (n := 590232004) (b158 (1515842,30838342) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_208 : Nat.primeCounting' 590232441 = 30841060 :=
  read (n := 590232441) (b158 (1516060,30838361) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_209 : Nat.primeCounting' 590232802 = 30841074 :=
  read (n := 590232802) (b158 (1516241,30838375) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_210 : Nat.primeCounting' 590233068 = 30841089 :=
  read (n := 590233068) (b158 (1516374,30838390) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_211 : Nat.primeCounting' 590233353 = 30841107 :=
  read (n := 590233353) (b158 (1516516,30838408) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_212 : Nat.primeCounting' 590233695 = 30841121 :=
  read (n := 590233695) (b158 (1516687,30838422) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_213 : Nat.primeCounting' 590233961 = 30841138 :=
  read (n := 590233961) (b158 (1516820,30838439) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_214 : Nat.primeCounting' 590234284 = 30841152 :=
  read (n := 590234284) (b158 (1516982,30838453) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_215 : Nat.primeCounting' 590234550 = 30841169 :=
  read (n := 590234550) (b158 (1517115,30838470) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_216 : Nat.primeCounting' 590234873 = 30841184 :=
  read (n := 590234873) (b158 (1517276,30838485) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_217 : Nat.primeCounting' 590235158 = 30841202 :=
  read (n := 590235158) (b158 (1517419,30838503) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_218 : Nat.primeCounting' 590235500 = 30841221 :=
  read (n := 590235500) (b158 (1517590,30838522) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_219 : Nat.primeCounting' 590235861 = 30841234 :=
  read (n := 590235861) (b158 (1517770,30838535) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_220 : Nat.primeCounting' 590236108 = 30841243 :=
  read (n := 590236108) (b158 (1517894,30838544) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_221 : Nat.primeCounting' 590236279 = 30841251 :=
  read (n := 590236279) (b158 (1517979,30838552) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_222 : Nat.primeCounting' 590236431 = 30841258 :=
  read (n := 590236431) (b158 (1518055,30838559) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_223 : Nat.primeCounting' 590236564 = 30841266 :=
  read (n := 590236564) (b158 (1518122,30838567) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_224 : Nat.primeCounting' 590236716 = 30841279 :=
  read (n := 590236716) (b158 (1518198,30838580) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_225 : Nat.primeCounting' 590236963 = 30841288 :=
  read (n := 590236963) (b158 (1518321,30838589) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_226 : Nat.primeCounting' 590237134 = 30841297 :=
  read (n := 590237134) (b158 (1518407,30838598) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_227 : Nat.primeCounting' 590237305 = 30841301 :=
  read (n := 590237305) (b158 (1518492,30838602) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_228 : Nat.primeCounting' 590237381 = 30841304 :=
  read (n := 590237381) (b158 (1518530,30838605) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_229 : Nat.primeCounting' 590237438 = 30841307 :=
  read (n := 590237438) (b158 (1518559,30838608) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_230 : Nat.primeCounting' 590237495 = 30841309 :=
  read (n := 590237495) (b158 (1518587,30838610) (by decide)) (by decide)

set_option maxRecDepth 250000 in
theorem q19_231 : Nat.primeCounting' 590237533 = 30841310 :=
  read (n := 590237533) (b158 (1518606,30838611) (by decide)) (by decide)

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
