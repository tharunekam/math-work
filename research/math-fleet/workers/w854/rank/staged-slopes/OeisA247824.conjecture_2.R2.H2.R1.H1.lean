import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting

/-!
A single sequence of 769 strict prime-rank lower bounds proves the four registered slopes. Increasing the slope at each terminal preserves all earlier lower bounds. The numerical sieve uses the two cutoffs of the stock-accepted single-slope proof. The segmented sieve and popcount are due to @tushargupta-hy. The computation specializes @tharunekam's checked slopes 16/17 proof for @Wrosoly's reduction of the counterexample of Khai-Hoan Nguyen-Dang.
-/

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerRank {start base : ℕ} {queries : List (ℕ × ℕ)} (arg n t f : ℕ)
    (anchor : Fc 15430 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 15430 ≤ arg := by decide) (upper : arg - 1 < 15430^2 := by decide)
    (count : f + 1802 - 1 = n := by decide) : n ≤ Nat.primeCounting' arg :=
  (point (arg := arg) (n := n) t f anchor ok row index pos lower upper count).ge


private def runEnd (start : ℕ) : List ℕ → ℕ
  | [] => start
  | _ :: tail => runEnd (start+262144) tail

private def runCount (base : ℕ) : List ℕ → ℕ
  | [] => base
  | next :: tail => runCount next tail

private def runChecks (start base : ℕ) : List ℕ → Bool
  | [] => true
  | next :: tail => validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail

private theorem certifiedRun {start base : ℕ} (stops : List ℕ) (anchor : Fc 15430 start = base)
    (checked : runChecks start base stops = true) : Fc 15430 (runEnd start stops) = runCount base stops := by
  induction stops generalizing start base with
  | nil => exact anchor
  | cons next tail ih =>
    change (validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail) = true at checked
    rw [Bool.and_eq_true] at checked
    have first : Checked start base [(262144,next)] := checked.1
    have nextBound : Fc 15430 (start+262144) = next :=
      boundary anchor first (List.mem_cons_self ..) rfl
    exact ih nextBound checked.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block0 : PLift (Checked 0 0 [(143083,23130),(262144,41589)]) := ⟨by decide +kernel⟩
theorem boundary1 : Fc 15430 262144 = 41589 := boundary boundary0 block0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block1 : PLift (Checked 262144 41589 [(80387,53637),(262144,80224)]) := ⟨by decide +kernel⟩
theorem boundary2 : Fc 15430 524288 = 80224 := boundary boundary1 block1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block2 : PLift (Checked 524288 80224 [(62299,89190),(262144,117467)]) := ⟨by decide +kernel⟩
theorem boundary3 : Fc 15430 786432 = 117467 := boundary boundary2 block2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block3 : PLift (Checked 786432 117467 [(84579,129238),(262144,153810)]) := ⟨by decide +kernel⟩
theorem boundary4 : Fc 15430 1048576 = 153810 := boundary boundary3 block3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block4 : PLift (Checked 1048576 153810 [(142819,173320),(262144,189507)]) := ⟨by decide +kernel⟩
theorem boundary5 : Fc 15430 1310720 = 189507 := boundary boundary4 block4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block5 : PLift (Checked 1310720 189507 [(233331,220903),(262144,224748)]) := ⟨by decide +kernel⟩
theorem boundary6 : Fc 15430 1572864 = 224748 := boundary boundary5 block5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun6 : PLift (runChecks 1572864 224748 [259577] = true) := ⟨by decide +kernel⟩
theorem boundary7 : Fc 15430 1835008 = 259577 := certifiedRun [259577] boundary6 blockRun6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block7 : PLift (Checked 1835008 259577 [(89707,271485),(262144,294146)]) := ⟨by decide +kernel⟩
theorem boundary8 : Fc 15430 2097152 = 294146 := boundary boundary7 block7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block8 : PLift (Checked 2097152 294146 [(232219,324445),(262144,328376)]) := ⟨by decide +kernel⟩
theorem boundary9 : Fc 15430 2359296 = 328376 := boundary boundary8 block8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun9 : PLift (runChecks 2359296 328376 [362394] = true) := ⟨by decide +kernel⟩
theorem boundary10 : Fc 15430 2621440 = 362394 := certifiedRun [362394] boundary9 blockRun9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block10 : PLift (Checked 2621440 362394 [(131611,379395),(262144,396105)]) := ⟨by decide +kernel⟩
theorem boundary11 : Fc 15430 2883584 = 396105 := boundary boundary10 block10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun11 : PLift (runChecks 2883584 396105 [429701] = true) := ⟨by decide +kernel⟩
theorem boundary12 : Fc 15430 3145728 = 429701 := certifiedRun [429701] boundary11 blockRun11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block12 : PLift (Checked 3145728 429701 [(46923,435677),(262144,463080)]) := ⟨by decide +kernel⟩
theorem boundary13 : Fc 15430 3407872 = 463080 := boundary boundary12 block12.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block13 : PLift (Checked 3407872 463080 [(235035,492958),(262144,496376)]) := ⟨by decide +kernel⟩
theorem boundary14 : Fc 15430 3670016 = 496376 := boundary boundary13 block13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun14 : PLift (runChecks 3670016 496376 [529451] = true) := ⟨by decide +kernel⟩
theorem boundary15 : Fc 15430 3932160 = 529451 := certifiedRun [529451] boundary14 blockRun14.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block15 : PLift (Checked 3932160 529451 [(168995,550659),(262144,562362)]) := ⟨by decide +kernel⟩
theorem boundary16 : Fc 15430 4194304 = 562362 := boundary boundary15 block15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun16 : PLift (runChecks 4194304 562362 [595215] = true) := ⟨by decide +kernel⟩
theorem boundary17 : Fc 15430 4456448 = 595215 := certifiedRun [595215] boundary16 blockRun16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block17 : PLift (Checked 4456448 595215 [(106315,608440),(262144,627885)]) := ⟨by decide +kernel⟩
theorem boundary18 : Fc 15430 4718592 = 627885 := boundary boundary17 block17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun18 : PLift (runChecks 4718592 627885 [660425] = true) := ⟨by decide +kernel⟩
theorem boundary19 : Fc 15430 4980736 = 660425 := certifiedRun [660425] boundary18 blockRun18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block19 : PLift (Checked 4980736 660425 [(44275,665910),(262144,692915)]) := ⟨by decide +kernel⟩
theorem boundary20 : Fc 15430 5242880 = 692915 := boundary boundary19 block19.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block20 : PLift (Checked 5242880 692915 [(241891,722855),(262144,725327)]) := ⟨by decide +kernel⟩
theorem boundary21 : Fc 15430 5505024 = 725327 := boundary boundary20 block20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun21 : PLift (runChecks 5505024 725327 [757600] = true) := ⟨by decide +kernel⟩
theorem boundary22 : Fc 15430 5767168 = 757600 := certifiedRun [757600] boundary21 blockRun21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block22 : PLift (Checked 5767168 757600 [(173163,778930),(262144,789851)]) := ⟨by decide +kernel⟩
theorem boundary23 : Fc 15430 6029312 = 789851 := boundary boundary22 block22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun23 : PLift (runChecks 6029312 789851 [821948] = true) := ⟨by decide +kernel⟩
theorem boundary24 : Fc 15430 6291456 = 821948 := certifiedRun [821948] boundary23 blockRun23.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block24 : PLift (Checked 6291456 821948 [(97475,833939),(262144,853931)]) := ⟨by decide +kernel⟩
theorem boundary25 : Fc 15430 6553600 = 853931 := boundary boundary24 block24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun25 : PLift (runChecks 6553600 853931 [885841] = true) := ⟨by decide +kernel⟩
theorem boundary26 : Fc 15430 6815744 = 885841 := certifiedRun [885841] boundary25 blockRun25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block26 : PLift (Checked 6815744 885841 [(13259,887465),(262144,917751)]) := ⟨by decide +kernel⟩
theorem boundary27 : Fc 15430 7077888 = 917751 := boundary boundary26 block26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block27 : PLift (Checked 7077888 917751 [(179323,939532),(262144,949550)]) := ⟨by decide +kernel⟩
theorem boundary28 : Fc 15430 7340032 = 949550 := boundary boundary27 block27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun28 : PLift (runChecks 7340032 949550 [981228] = true) := ⟨by decide +kernel⟩
theorem boundary29 : Fc 15430 7602176 = 981228 := certifiedRun [981228] boundary28 blockRun28.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block29 : PLift (Checked 7602176 981228 [(71571,989920),(262144,1012932)]) := ⟨by decide +kernel⟩
theorem boundary30 : Fc 15430 7864320 = 1012932 := boundary boundary29 block29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block30 : PLift (Checked 7864320 1012932 [(212531,1038553),(262144,1044523)]) := ⟨by decide +kernel⟩
theorem boundary31 : Fc 15430 8126464 = 1044523 := boundary boundary30 block30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun31 : PLift (runChecks 8126464 1044523 [1076070] = true) := ⟨by decide +kernel⟩
theorem boundary32 : Fc 15430 8388608 = 1076070 := certifiedRun [1076070] boundary31 blockRun31.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block32 : PLift (Checked 8388608 1076070 [(77307,1085353),(262144,1107575)]) := ⟨by decide +kernel⟩
theorem boundary33 : Fc 15430 8650752 = 1107575 := boundary boundary32 block32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block33 : PLift (Checked 8650752 1107575 [(189563,1130390),(262144,1139078)]) := ⟨by decide +kernel⟩
theorem boundary34 : Fc 15430 8912896 = 1139078 := boundary boundary33 block33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun34 : PLift (runChecks 8912896 1139078 [1170466] = true) := ⟨by decide +kernel⟩
theorem boundary35 : Fc 15430 9175040 = 1170466 := certifiedRun [1170466] boundary34 blockRun34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block35 : PLift (Checked 9175040 1170466 [(25571,1173489),(262144,1201768)]) := ⟨by decide +kernel⟩
theorem boundary36 : Fc 15430 9437184 = 1201768 := boundary boundary35 block35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block36 : PLift (Checked 9437184 1201768 [(108219,1214650),(262144,1232997)]) := ⟨by decide +kernel⟩
theorem boundary37 : Fc 15430 9699328 = 1232997 := boundary boundary36 block36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block37 : PLift (Checked 9699328 1232997 [(175363,1253839),(262144,1264210)]) := ⟨by decide +kernel⟩
theorem boundary38 : Fc 15430 9961472 = 1264210 := boundary boundary37 block37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block38 : PLift (Checked 9961472 1264210 [(226731,1291162),(262144,1295305)]) := ⟨by decide +kernel⟩
theorem boundary39 : Fc 15430 10223616 = 1295305 := boundary boundary38 block38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun39 : PLift (runChecks 10223616 1295305 [1326429] = true) := ⟨by decide +kernel⟩
theorem boundary40 : Fc 15430 10485760 = 1326429 := certifiedRun [1326429] boundary39 blockRun39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block40 : PLift (Checked 10485760 1326429 [(1027,1326557),(262144,1357581)]) := ⟨by decide +kernel⟩
theorem boundary41 : Fc 15430 10747904 = 1357581 := boundary boundary40 block40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block41 : PLift (Checked 10747904 1357581 [(22043,1360138),(262144,1388638)]) := ⟨by decide +kernel⟩
theorem boundary42 : Fc 15430 11010048 = 1388638 := boundary boundary41 block41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block42 : PLift (Checked 11010048 1388638 [(28547,1392046),(262144,1419483)]) := ⟨by decide +kernel⟩
theorem boundary43 : Fc 15430 11272192 = 1419483 := boundary boundary42 block42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block43 : PLift (Checked 11272192 1419483 [(21667,1422087),(261995,1450496),(262144,1450512)]) := ⟨by decide +kernel⟩
theorem boundary44 : Fc 15430 11534336 = 1450512 := boundary boundary43 block43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block44 : PLift (Checked 11534336 1450512 [(227123,1477256),(262144,1481372)]) := ⟨by decide +kernel⟩
theorem boundary45 : Fc 15430 11796480 = 1481372 := boundary boundary44 block44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block45 : PLift (Checked 11796480 1481372 [(179059,1502447),(262144,1512221)]) := ⟨by decide +kernel⟩
theorem boundary46 : Fc 15430 12058624 = 1512221 := boundary boundary45 block45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block46 : PLift (Checked 12058624 1512221 [(118443,1526212),(262144,1543077)]) := ⟨by decide +kernel⟩
theorem boundary47 : Fc 15430 12320768 = 1543077 := boundary boundary46 block46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block47 : PLift (Checked 12320768 1543077 [(46419,1548606),(225571,1569580),(262144,1573860)]) := ⟨by decide +kernel⟩
theorem boundary48 : Fc 15430 12582912 = 1573860 := boundary boundary47 block47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block48 : PLift (Checked 12582912 1573860 [(131219,1589139),(262144,1604509)]) := ⟨by decide +kernel⟩
theorem boundary49 : Fc 15430 12845056 = 1604509 := boundary boundary48 block48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block49 : PLift (Checked 12845056 1604509 [(25547,1607508),(172499,1624767),(262144,1635253)]) := ⟨by decide +kernel⟩
theorem boundary50 : Fc 15430 13107200 = 1635253 := boundary boundary49 block49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block50 : PLift (Checked 13107200 1635253 [(48427,1640898),(177475,1656089),(262144,1665975)]) := ⟨by decide +kernel⟩
theorem boundary51 : Fc 15430 13369344 = 1665975 := boundary boundary50 block50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block51 : PLift (Checked 13369344 1665975 [(36859,1670245),(150107,1683520),(256307,1695946),(262144,1696615)]) := ⟨by decide +kernel⟩
theorem boundary52 : Fc 15430 13631488 = 1696615 := boundary boundary51 block51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block52 : PLift (Checked 13631488 1696615 [(93571,1707546),(186371,1718407),(262144,1727239)]) := ⟨by decide +kernel⟩
theorem boundary53 : Fc 15430 13893632 = 1727239 := boundary boundary52 block52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block53 : PLift (Checked 13893632 1727239 [(11115,1728535),(92139,1737998),(167843,1746795),(238219,1755014),(262144,1757850)]) := ⟨by decide +kernel⟩
theorem boundary54 : Fc 15430 14155776 = 1757850 := boundary boundary53 block53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block54 : PLift (Checked 14155776 1757850 [(41827,1762692),(103251,1769873),(160699,1776572),(214291,1782800),(262144,1788307)]) := ⟨by decide +kernel⟩
theorem boundary55 : Fc 15430 14417920 = 1788307 := boundary boundary54 block54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block55 : PLift (Checked 14417920 1788307 [(1971,1788539),(47883,1793919),(90923,1798903),(130795,1803522),(167747,1807788),(201875,1811721),(233339,1815439),(262144,1818844)]) := ⟨by decide +kernel⟩
theorem boundary56 : Fc 15430 14680064 = 1818844 := boundary boundary55 block55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block56 : PLift (Checked 14680064 1818844 [(939,1818956),(29075,1822185),(54907,1825138),(78531,1827892),(100563,1830456),(121075,1832855),(140267,1835076),(158035,1837158),(174691,1839106),(190275,1840958),(205091,1842607),(218283,1844128),(230451,1845529),(241659,1846835),(252107,1848094),(262144,1849279)]) := ⟨by decide +kernel⟩
theorem boundary57 : Fc 15430 14942208 = 1849279 := boundary boundary56 block56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block57 : PLift (Checked 14942208 1849279 [(35,1849282),(9539,1850400),(18483,1851433),(26747,1852407),(34539,1853350),(42083,1854211),(48971,1855009),(55355,1855772),(61459,1856492),(67219,1857181),(72731,1857819),(77835,1858410),(82563,1858963),(86987,1859470),(91043,1859949),(94875,1860393),(98427,1860821),(101851,1861244),(105235,1861632),(108339,1861982),(111139,1862295),(113643,1862583),(115947,1862836),(117971,1863090),(120003,1863311),(121771,1863527),(123499,1863739),(125195,1863942),(126819,1864131),(128331,1864298),(129667,1864473),(131067,1864643),(132427,1864808),(133747,1864952),(134899,1865081),(135931,1865197),(136859,1865316),(137811,1865419),(138635,1865505),(139323,1865581),(139931,1865648),(140467,1865704),(140915,1865752),(141299,1865799),(141675,1865844),(142035,1865883),(142347,1865910),(142563,1865942),(142819,1865975),(143083,1866006),(143331,1866033),(143547,1866060),(143763,1866085),(143963,1866113),(144187,1866143),(144427,1866160),(144563,1866175),(144683,1866193),(144827,1866213),(144987,1866232),(145139,1866251),(145291,1866265),(145403,1866278),(145507,1866290),(145603,1866298),(145667,1866306),(145731,1866314),(145795,1866323),(145867,1866334),(145955,1866341),(146011,1866351),(146091,1866363),(146187,1866375),(146283,1866382),(146339,1866389),(146395,1866394),(146435,1866400),(146483,1866404),(146515,1866408),(146547,1866416),(146611,1866426),(146691,1866435),(146763,1866443),(146827,1866451),(146891,1866454),(146915,1866456),(146931,1866458),(146947,1866460),(146963,1866462),(146979,1866464),(146995,1866466),(147011,1866469),(147035,1866474),(147075,1866479),(147115,1866484),(147155,1866490),(147203,1866497),(147259,1866503),(147307,1866507),(147339,1866509),(147355,1866511),(147371,1866514),(147395,1866517),(147419,1866518),(147427,1866519),(147435,1866520),(262144,1879919)]) := ⟨by decide +kernel⟩
theorem boundary58 : Fc 15430 15204352 = 1879919 := boundary boundary57 block57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun58 : PLift (runChecks 15204352 1879919 [1910353,1940583,1970940,2001290,2031598] = true) := ⟨by decide +kernel⟩
theorem boundary63 : Fc 15430 16515072 = 2031598 := certifiedRun [1910353,1940583,1970940,2001290,2031598] boundary58 blockRun58.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block63 : PLift (Checked 16515072 2031598 [(169822,2051237),(262144,2061888)]) := ⟨by decide +kernel⟩
theorem boundary64 : Fc 15430 16777216 = 2061888 := boundary boundary63 block63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun64 : PLift (runChecks 16777216 2061888 [2092061,2122171,2152251,2182454,2212554] = true) := ⟨by decide +kernel⟩
theorem boundary69 : Fc 15430 18087936 = 2212554 := certifiedRun [2092061,2122171,2152251,2182454,2212554] boundary64 blockRun64.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block69 : PLift (Checked 18087936 2212554 [(167053,2231802),(262144,2242680)]) := ⟨by decide +kernel⟩
theorem boundary70 : Fc 15430 18350080 = 2242680 := boundary boundary69 block69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun70 : PLift (runChecks 18350080 2242680 [2272782,2302854,2332917,2362988,2393089] = true) := ⟨by decide +kernel⟩
theorem boundary75 : Fc 15430 19660800 = 2393089 := certifiedRun [2272782,2302854,2332917,2362988,2393089] boundary70 blockRun70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block75 : PLift (Checked 19660800 2393089 [(128991,2407862),(262144,2423106)]) := ⟨by decide +kernel⟩
theorem boundary76 : Fc 15430 19922944 = 2423106 := boundary boundary75 block75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun76 : PLift (runChecks 19922944 2423106 [2453057,2482974,2512793,2542600,2572496] = true) := ⟨by decide +kernel⟩
theorem boundary81 : Fc 15430 21233664 = 2572496 := certifiedRun [2453057,2482974,2512793,2542600,2572496] boundary76 blockRun76.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block81 : PLift (Checked 21233664 2572496 [(52637,2578497),(262144,2602252)]) := ⟨by decide +kernel⟩
theorem boundary82 : Fc 15430 21495808 = 2602252 := boundary boundary81 block81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun82 : PLift (runChecks 21495808 2602252 [2632104,2661854,2691592,2721461] = true) := ⟨by decide +kernel⟩
theorem boundary86 : Fc 15430 22544384 = 2721461 := certifiedRun [2632104,2661854,2691592,2721461] boundary82 blockRun82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block86 : PLift (Checked 22544384 2721461 [(192315,2743409),(262144,2751323)]) := ⟨by decide +kernel⟩
theorem boundary87 : Fc 15430 22806528 = 2751323 := boundary boundary86 block86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun87 : PLift (runChecks 22806528 2751323 [2781004,2810708,2840390,2869969,2899506] = true) := ⟨by decide +kernel⟩
theorem boundary92 : Fc 15430 24117248 = 2899506 := certifiedRun [2781004,2810708,2840390,2869969,2899506] boundary87 blockRun87.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block92 : PLift (Checked 24117248 2899506 [(21203,2901928),(262144,2929082)]) := ⟨by decide +kernel⟩
theorem boundary93 : Fc 15430 24379392 = 2929082 := boundary boundary92 block92.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun93 : PLift (runChecks 24379392 2929082 [2958737,2988434,3018014,3047624] = true) := ⟨by decide +kernel⟩
theorem boundary97 : Fc 15430 25427968 = 3047624 := certifiedRun [2958737,2988434,3018014,3047624] boundary93 blockRun93.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block97 : PLift (Checked 25427968 3047624 [(57894,3054082),(262144,3077101)]) := ⟨by decide +kernel⟩
theorem boundary98 : Fc 15430 25690112 = 3077101 := boundary boundary97 block97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun98 : PLift (runChecks 25690112 3077101 [3106669,3136111,3165610,3195076] = true) := ⟨by decide +kernel⟩
theorem boundary102 : Fc 15430 26738688 = 3195076 := certifiedRun [3106669,3136111,3165610,3195076] boundary98 blockRun98.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block102 : PLift (Checked 26738688 3195076 [(40483,3199586),(262144,3224488)]) := ⟨by decide +kernel⟩
theorem boundary103 : Fc 15430 27000832 = 3224488 := boundary boundary102 block102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun103 : PLift (runChecks 27000832 3224488 [3253801,3283230,3312606] = true) := ⟨by decide +kernel⟩
theorem boundary106 : Fc 15430 27787264 = 3312606 := certifiedRun [3253801,3283230,3312606] boundary103 blockRun103.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block106 : PLift (Checked 27787264 3312606 [(228691,3338304),(262144,3342084)]) := ⟨by decide +kernel⟩
theorem boundary107 : Fc 15430 28049408 = 3342084 := boundary boundary106 block106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun107 : PLift (runChecks 28049408 3342084 [3371442,3400903,3430278,3459502] = true) := ⟨by decide +kernel⟩
theorem boundary111 : Fc 15430 29097984 = 3459502 := certifiedRun [3371442,3400903,3430278,3459502] boundary107 blockRun107.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block111 : PLift (Checked 29097984 3459502 [(97074,3470387),(262144,3488853)]) := ⟨by decide +kernel⟩
theorem boundary112 : Fc 15430 29360128 = 3488853 := boundary boundary111 block111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun112 : PLift (runChecks 29360128 3488853 [3518115,3547386,3576635] = true) := ⟨by decide +kernel⟩
theorem boundary115 : Fc 15430 30146560 = 3576635 := certifiedRun [3518115,3547386,3576635] boundary112 blockRun112.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block115 : PLift (Checked 30146560 3576635 [(171204,3595824),(262144,3605990)]) := ⟨by decide +kernel⟩
theorem boundary116 : Fc 15430 30408704 = 3605990 := boundary boundary115 block115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun116 : PLift (runChecks 30408704 3605990 [3635139,3664332,3693595] = true) := ⟨by decide +kernel⟩
theorem boundary119 : Fc 15430 31195136 = 3693595 := certifiedRun [3635139,3664332,3693595] boundary116 blockRun116.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block119 : PLift (Checked 31195136 3693595 [(188842,3714584),(262144,3722777)]) := ⟨by decide +kernel⟩
theorem boundary120 : Fc 15430 31457280 = 3722777 := boundary boundary119 block119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun120 : PLift (runChecks 31457280 3722777 [3751955,3781239,3810377] = true) := ⟨by decide +kernel⟩
theorem boundary123 : Fc 15430 32243712 = 3810377 := certifiedRun [3751955,3781239,3810377] boundary120 blockRun120.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block123 : PLift (Checked 32243712 3810377 [(149726,3826894),(262144,3839394)]) := ⟨by decide +kernel⟩
theorem boundary124 : Fc 15430 32505856 = 3839394 := boundary boundary123 block123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun124 : PLift (runChecks 32505856 3839394 [3868565,3897708,3926897] = true) := ⟨by decide +kernel⟩
theorem boundary127 : Fc 15430 33292288 = 3926897 := certifiedRun [3868565,3897708,3926897] boundary124 blockRun124.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block127 : PLift (Checked 33292288 3926897 [(55785,3933163),(262144,3956008)]) := ⟨by decide +kernel⟩
theorem boundary128 : Fc 15430 33554432 = 3956008 := boundary boundary127 block127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun128 : PLift (runChecks 33554432 3956008 [3985141,4014242] = true) := ⟨by decide +kernel⟩
theorem boundary130 : Fc 15430 34078720 = 4014242 := certifiedRun [3985141,4014242] boundary128 blockRun128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block130 : PLift (Checked 34078720 4014242 [(172640,4033381),(262144,4043260)]) := ⟨by decide +kernel⟩
theorem boundary131 : Fc 15430 34340864 = 4043260 := boundary boundary130 block130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun131 : PLift (runChecks 34340864 4043260 [4072242,4101401] = true) := ⟨by decide +kernel⟩
theorem boundary133 : Fc 15430 34865152 = 4101401 := certifiedRun [4072242,4101401] boundary131 blockRun131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block133 : PLift (Checked 34865152 4101401 [(238061,4127673),(262144,4130357)]) := ⟨by decide +kernel⟩
theorem boundary134 : Fc 15430 35127296 = 4130357 := boundary boundary133 block133.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun134 : PLift (runChecks 35127296 4130357 [4159347,4188350] = true) := ⟨by decide +kernel⟩
theorem boundary136 : Fc 15430 35651584 = 4188350 := certifiedRun [4159347,4188350] boundary134 blockRun134.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block136 : PLift (Checked 35651584 4188350 [(253111,4216320),(262144,4217348)]) := ⟨by decide +kernel⟩
theorem boundary137 : Fc 15430 35913728 = 4217348 := boundary boundary136 block136.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun137 : PLift (runChecks 35913728 4217348 [4246468,4275385] = true) := ⟨by decide +kernel⟩
theorem boundary139 : Fc 15430 36438016 = 4275385 := certifiedRun [4246468,4275385] boundary137 blockRun137.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block139 : PLift (Checked 36438016 4275385 [(220178,4299692),(262144,4304338)]) := ⟨by decide +kernel⟩
theorem boundary140 : Fc 15430 36700160 = 4304338 := boundary boundary139 block139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun140 : PLift (runChecks 36700160 4304338 [4333310,4362143] = true) := ⟨by decide +kernel⟩
theorem boundary142 : Fc 15430 37224448 = 4362143 := certifiedRun [4333310,4362143] boundary140 blockRun140.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block142 : PLift (Checked 37224448 4362143 [(142408,4377808),(262144,4391039)]) := ⟨by decide +kernel⟩
theorem boundary143 : Fc 15430 37486592 = 4391039 := boundary boundary142 block142.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun143 : PLift (runChecks 37486592 4391039 [4420017,4449021] = true) := ⟨by decide +kernel⟩
theorem boundary145 : Fc 15430 38010880 = 4449021 := certifiedRun [4420017,4449021] boundary143 blockRun143.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block145 : PLift (Checked 38010880 4449021 [(19962,4451197),(262144,4477779)]) := ⟨by decide +kernel⟩
theorem boundary146 : Fc 15430 38273024 = 4477779 := boundary boundary145 block145.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun146 : PLift (runChecks 38273024 4477779 [4506604] = true) := ⟨by decide +kernel⟩
theorem boundary147 : Fc 15430 38535168 = 4506604 := certifiedRun [4506604] boundary146 blockRun146.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block147 : PLift (Checked 38535168 4506604 [(119481,4519777),(262144,4535475)]) := ⟨by decide +kernel⟩
theorem boundary148 : Fc 15430 38797312 = 4535475 := boundary boundary147 block147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun148 : PLift (runChecks 38797312 4535475 [4564306] = true) := ⟨by decide +kernel⟩
theorem boundary149 : Fc 15430 39059456 = 4564306 := certifiedRun [4564306] boundary148 blockRun148.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block149 : PLift (Checked 39059456 4564306 [(178123,4583773),(262144,4593032)]) := ⟨by decide +kernel⟩
theorem boundary150 : Fc 15430 39321600 = 4593032 := boundary boundary149 block149.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun150 : PLift (runChecks 39321600 4593032 [4621884] = true) := ⟨by decide +kernel⟩
theorem boundary151 : Fc 15430 39583744 = 4621884 := certifiedRun [4621884] boundary150 blockRun150.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block151 : PLift (Checked 39583744 4621884 [(197801,4643606),(262144,4650687)]) := ⟨by decide +kernel⟩
theorem boundary152 : Fc 15430 39845888 = 4650687 := boundary boundary151 block151.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun152 : PLift (runChecks 39845888 4650687 [4679393] = true) := ⟨by decide +kernel⟩
theorem boundary153 : Fc 15430 40108032 = 4679393 := certifiedRun [4679393] boundary152 blockRun152.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block153 : PLift (Checked 40108032 4679393 [(182093,4699495),(262144,4708260)]) := ⟨by decide +kernel⟩
theorem boundary154 : Fc 15430 40370176 = 4708260 := boundary boundary153 block153.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun154 : PLift (runChecks 40370176 4708260 [4737277] = true) := ⟨by decide +kernel⟩
theorem boundary155 : Fc 15430 40632320 = 4737277 := certifiedRun [4737277] boundary154 blockRun154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block155 : PLift (Checked 40632320 4737277 [(132862,4751834),(262144,4766003)]) := ⟨by decide +kernel⟩
theorem boundary156 : Fc 15430 40894464 = 4766003 := boundary boundary155 block155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun156 : PLift (runChecks 40894464 4766003 [4794724] = true) := ⟨by decide +kernel⟩
theorem boundary157 : Fc 15430 41156608 = 4794724 := certifiedRun [4794724] boundary156 blockRun156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block157 : PLift (Checked 41156608 4794724 [(53455,4800611),(262144,4823577)]) := ⟨by decide +kernel⟩
theorem boundary158 : Fc 15430 41418752 = 4823577 := boundary boundary157 block157.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block158 : PLift (Checked 41418752 4823577 [(205916,4846061),(262144,4852229)]) := ⟨by decide +kernel⟩
theorem boundary159 : Fc 15430 41680896 = 4852229 := boundary boundary158 block158.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun159 : PLift (runChecks 41680896 4852229 [4881005] = true) := ⟨by decide +kernel⟩
theorem boundary160 : Fc 15430 41943040 = 4881005 := certifiedRun [4881005] boundary159 blockRun159.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block160 : PLift (Checked 41943040 4881005 [(67953,4888532),(262144,4909668)]) := ⟨by decide +kernel⟩
theorem boundary161 : Fc 15430 42205184 = 4909668 := boundary boundary160 block160.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block161 : PLift (Checked 42205184 4909668 [(166812,4927941),(262144,4938314)]) := ⟨by decide +kernel⟩
theorem boundary162 : Fc 15430 42467328 = 4938314 := boundary boundary161 block161.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block162 : PLift (Checked 42467328 4938314 [(239645,4964586),(262144,4967062)]) := ⟨by decide +kernel⟩
theorem boundary163 : Fc 15430 42729472 = 4967062 := boundary boundary162 block162.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun163 : PLift (runChecks 42729472 4967062 [4995763] = true) := ⟨by decide +kernel⟩
theorem boundary164 : Fc 15430 42991616 = 4995763 := certifiedRun [4995763] boundary163 blockRun163.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block164 : PLift (Checked 42991616 4995763 [(26839,4998682),(262144,5024442)]) := ⟨by decide +kernel⟩
theorem boundary165 : Fc 15430 43253760 = 5024442 := boundary boundary164 block164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block165 : PLift (Checked 43253760 5024442 [(54511,5030401),(262144,5053159)]) := ⟨by decide +kernel⟩
theorem boundary166 : Fc 15430 43515904 = 5053159 := boundary boundary165 block165.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block166 : PLift (Checked 43515904 5053159 [(61979,5059894),(262144,5081768)]) := ⟨by decide +kernel⟩
theorem boundary167 : Fc 15430 43778048 = 5081768 := boundary boundary166 block166.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block167 : PLift (Checked 43778048 5081768 [(50525,5087295),(262144,5110477)]) := ⟨by decide +kernel⟩
theorem boundary168 : Fc 15430 44040192 = 5110477 := boundary boundary167 block167.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block168 : PLift (Checked 44040192 5110477 [(21290,5112808),(238150,5136439),(262144,5139057)]) := ⟨by decide +kernel⟩
theorem boundary169 : Fc 15430 44302336 = 5139057 := boundary boundary168 block168.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block169 : PLift (Checked 44302336 5139057 [(176870,5158487),(262144,5167784)]) := ⟨by decide +kernel⟩
theorem boundary170 : Fc 15430 44564480 = 5167784 := boundary boundary169 block169.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block170 : PLift (Checked 44564480 5167784 [(102134,5179007),(262144,5196331)]) := ⟨by decide +kernel⟩
theorem boundary171 : Fc 15430 44826624 = 5196331 := boundary boundary170 block170.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block171 : PLift (Checked 44826624 5196331 [(14410,5197896),(174966,5215328),(262144,5224935)]) := ⟨by decide +kernel⟩
theorem boundary172 : Fc 15430 45088768 = 5224935 := boundary boundary171 block171.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block172 : PLift (Checked 45088768 5224935 [(60994,5231614),(199425,5246745),(262144,5253570)]) := ⟨by decide +kernel⟩
theorem boundary173 : Fc 15430 45350912 = 5253570 := boundary boundary172 block172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block173 : PLift (Checked 45350912 5253570 [(65895,5260778),(185175,5273792),(262144,5282235)]) := ⟨by decide +kernel⟩
theorem boundary174 : Fc 15430 45613056 = 5282235 := boundary boundary173 block173.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block174 : PLift (Checked 45613056 5282235 [(33650,5285944),(136942,5297190),(232533,5307642),(262144,5310880)]) := ⟨by decide +kernel⟩
theorem boundary175 : Fc 15430 45875200 = 5310880 := boundary boundary174 block174.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block175 : PLift (Checked 45875200 5310880 [(59231,5317260),(140984,5326176),(216770,5334452),(262144,5339395)]) := ⟨by decide +kernel⟩
theorem boundary176 : Fc 15430 46137344 = 5339395 := boundary boundary175 block175.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block176 : PLift (Checked 46137344 5339395 [(24972,5342106),(90031,5349185),(150203,5355750),(206005,5361840),(257770,5367502),(262144,5367981)]) := ⟨by decide +kernel⟩
theorem boundary177 : Fc 15430 46399488 = 5367981 := boundary boundary176 block176.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block177 : PLift (Checked 46399488 5367981 [(43753,5372771),(88540,5377622),(129773,5382036),(167292,5386109),(201913,5389922),(234323,5393442),(262144,5396443)]) := ⟨by decide +kernel⟩
theorem boundary178 : Fc 15430 46661632 = 5396443 := boundary boundary177 block177.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block178 : PLift (Checked 46661632 5396443 [(2099,5396690),(29707,5399744),(55666,5402533),(79373,5405153),(101643,5407598),(122425,5409817),(141287,5411850),(158567,5413739),(174624,5415493),(189533,5417079),(203014,5418553),(215543,5419916),(227128,5421168),(237770,5422293),(247333,5423379),(256564,5424382),(262144,5424986)]) := ⟨by decide +kernel⟩
theorem boundary179 : Fc 15430 46923776 = 5424986 := boundary boundary178 block178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block179 : PLift (Checked 46923776 5424986 [(2945,5425311),(10842,5426162),(18075,5426965),(24901,5427728),(31386,5428442),(37455,5429112),(43150,5429742),(48505,5430318),(53401,5430823),(57694,5431312),(61850,5431762),(65675,5432166),(69109,5432539),(72280,5432883),(75204,5433195),(77856,5433498),(80431,5433776),(82794,5434024),(84902,5434254),(86857,5434473),(88719,5434701),(90657,5434927),(92578,5435138),(94371,5435345),(96131,5435528),(97686,5435698),(99131,5435856),(100474,5436003),(101724,5436126),(102769,5436246),(103789,5436359),(104750,5436470),(105693,5436574),(106577,5436682),(107495,5436793),(108439,5436894),(109297,5436980),(110028,5437062),(110725,5437143),(111414,5437224),(112102,5437296),(112714,5437354),(113207,5437416),(113734,5437475),(114236,5437520),(114618,5437562),(114975,5437611),(115392,5437660),(115808,5437701),(116157,5437735),(116446,5437767),(116718,5437804),(117032,5437841),(117347,5437870),(117593,5437895),(117806,5437918),(118001,5437932),(118120,5437945),(118231,5437956),(118324,5437965),(118401,5437976),(118494,5437983),(118554,5437987),(118588,5437990),(118613,5437992),(118630,5437994),(118647,5437995),(118656,5437997),(118673,5438000),(118698,5438004),(118732,5438006),(118749,5438008),(118766,5438013),(118809,5438017),(118843,5438020),(118868,5438021),(118877,5438023),(118894,5438026),(118919,5438027),(118928,5438028),(118936,5438029),(262144,5453578)]) := ⟨by decide +kernel⟩
theorem boundary180 : Fc 15430 47185920 = 5453578 := boundary boundary179 block179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun180 : PLift (runChecks 47185920 5453578 [5482235,5510802,5539352,5567827,5596380,5624904,5653419,5681951] = true) := ⟨by decide +kernel⟩
theorem boundary188 : Fc 15430 49283072 = 5681951 := certifiedRun [5482235,5510802,5539352,5567827,5596380,5624904,5653419,5681951] boundary180 blockRun180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun188 : PLift (runChecks 49283072 5681951 [5710324,5738749,5767224,5795605] = true) := ⟨by decide +kernel⟩
theorem boundary192 : Fc 15430 50331648 = 5795605 := certifiedRun [5710324,5738749,5767224,5795605] boundary188 blockRun188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block192 : PLift (Checked 50331648 5795605 [(92070,5805511),(262144,5824052)]) := ⟨by decide +kernel⟩
theorem boundary193 : Fc 15430 50593792 = 5824052 := boundary boundary192 block192.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun193 : PLift (runChecks 50593792 5824052 [5852507,5881006,5909549,5937890,5966292,5994842,6023208,6051595] = true) := ⟨by decide +kernel⟩
theorem boundary201 : Fc 15430 52690944 = 6051595 := certifiedRun [5852507,5881006,5909549,5937890,5966292,5994842,6023208,6051595] boundary193 blockRun193.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun201 : PLift (runChecks 52690944 6051595 [6079928,6108231,6136558] = true) := ⟨by decide +kernel⟩
theorem boundary204 : Fc 15430 53477376 = 6136558 := certifiedRun [6079928,6108231,6136558] boundary201 blockRun201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block204 : PLift (Checked 53477376 6136558 [(253680,6164137),(262144,6165049)]) := ⟨by decide +kernel⟩
theorem boundary205 : Fc 15430 53739520 = 6165049 := boundary boundary204 block204.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun205 : PLift (runChecks 53739520 6165049 [6193345,6221896,6250182,6278592,6307034,6335120,6363436,6391595] = true) := ⟨by decide +kernel⟩
theorem boundary213 : Fc 15430 55836672 = 6391595 := certifiedRun [6193345,6221896,6250182,6278592,6307034,6335120,6363436,6391595] boundary205 blockRun205.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun213 : PLift (runChecks 55836672 6391595 [6420068,6448253,6476591,6504726] = true) := ⟨by decide +kernel⟩
theorem boundary217 : Fc 15430 56885248 = 6504726 := certifiedRun [6420068,6448253,6476591,6504726] boundary213 blockRun213.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block217 : PLift (Checked 56885248 6504726 [(73442,6512613),(262144,6532956)]) := ⟨by decide +kernel⟩
theorem boundary218 : Fc 15430 57147392 = 6532956 := boundary boundary217 block217.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun218 : PLift (runChecks 57147392 6532956 [6561110,6589346,6617550,6645944,6674112,6702294,6730562,6758754] = true) := ⟨by decide +kernel⟩
theorem boundary226 : Fc 15430 59244544 = 6758754 := certifiedRun [6561110,6589346,6617550,6645944,6674112,6702294,6730562,6758754] boundary218 blockRun218.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun226 : PLift (runChecks 59244544 6758754 [6786832,6814948,6843239] = true) := ⟨by decide +kernel⟩
theorem boundary229 : Fc 15430 60030976 = 6843239 := certifiedRun [6786832,6814948,6843239] boundary226 blockRun226.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block229 : PLift (Checked 60030976 6843239 [(63998,6850107),(262144,6871301)]) := ⟨by decide +kernel⟩
theorem boundary230 : Fc 15430 60293120 = 6871301 := boundary boundary229 block229.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun230 : PLift (runChecks 60293120 6871301 [6899498,6927626,6955783,6983822,7012006,7040222,7068429,7096575] = true) := ⟨by decide +kernel⟩
theorem boundary238 : Fc 15430 62390272 = 7096575 := certifiedRun [6899498,6927626,6955783,6983822,7012006,7040222,7068429,7096575] boundary230 blockRun230.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun238 : PLift (runChecks 62390272 7096575 [7124693,7152831] = true) := ⟨by decide +kernel⟩
theorem boundary240 : Fc 15430 62914560 = 7152831 := certifiedRun [7124693,7152831] boundary238 blockRun238.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block240 : PLift (Checked 62914560 7152831 [(217860,7176208),(262144,7180982)]) := ⟨by decide +kernel⟩
theorem boundary241 : Fc 15430 63176704 = 7180982 := boundary boundary240 block240.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun241 : PLift (runChecks 63176704 7180982 [7209076,7237140,7265207,7293292,7321547,7349675,7377613,7405567] = true) := ⟨by decide +kernel⟩
theorem boundary249 : Fc 15430 65273856 = 7405567 := certifiedRun [7209076,7237140,7265207,7293292,7321547,7349675,7377613,7405567] boundary241 blockRun241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun249 : PLift (runChecks 65273856 7405567 [7433796,7461793,7489781] = true) := ⟨by decide +kernel⟩
theorem boundary252 : Fc 15430 66060288 = 7489781 := certifiedRun [7433796,7461793,7489781] boundary249 blockRun249.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block252 : PLift (Checked 66060288 7489781 [(7041,7490515),(262144,7517807)]) := ⟨by decide +kernel⟩
theorem boundary253 : Fc 15430 66322432 = 7517807 := boundary boundary252 block252.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun253 : PLift (runChecks 66322432 7517807 [7545897,7573784,7601752,7629826,7657903,7685773,7713684,7741842] = true) := ⟨by decide +kernel⟩
theorem boundary261 : Fc 15430 68419584 = 7741842 := certifiedRun [7545897,7573784,7601752,7629826,7657903,7685773,7713684,7741842] boundary253 blockRun253.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun261 : PLift (runChecks 68419584 7741842 [7769766] = true) := ⟨by decide +kernel⟩
theorem boundary262 : Fc 15430 68681728 = 7769766 := certifiedRun [7769766] boundary261 blockRun261.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block262 : PLift (Checked 68681728 7769766 [(214364,7792709),(262144,7797741)]) := ⟨by decide +kernel⟩
theorem boundary263 : Fc 15430 68943872 = 7797741 := boundary boundary262 block262.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun263 : PLift (runChecks 68943872 7797741 [7825615,7853585,7881572,7909602,7937462,7965283,7993223,8021249] = true) := ⟨by decide +kernel⟩
theorem boundary271 : Fc 15430 71041024 = 8021249 := certifiedRun [7825615,7853585,7881572,7909602,7937462,7965283,7993223,8021249] boundary263 blockRun263.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun271 : PLift (runChecks 71041024 8021249 [8049232,8077242] = true) := ⟨by decide +kernel⟩
theorem boundary273 : Fc 15430 71565312 = 8077242 := certifiedRun [8049232,8077242] boundary271 blockRun271.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block273 : PLift (Checked 71565312 8077242 [(50526,8082588),(262144,8105212)]) := ⟨by decide +kernel⟩
theorem boundary274 : Fc 15430 71827456 = 8105212 := boundary boundary273 block273.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun274 : PLift (runChecks 71827456 8105212 [8133165,8161133,8188825,8216798,8244761,8272627,8300529,8328370] = true) := ⟨by decide +kernel⟩
theorem boundary282 : Fc 15430 73924608 = 8328370 := certifiedRun [8133165,8161133,8188825,8216798,8244761,8272627,8300529,8328370] boundary274 blockRun274.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun282 : PLift (runChecks 73924608 8328370 [8356239] = true) := ⟨by decide +kernel⟩
theorem boundary283 : Fc 15430 74186752 = 8356239 := certifiedRun [8356239] boundary282 blockRun282.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block283 : PLift (Checked 74186752 8356239 [(37997,8360256),(262144,8384135)]) := ⟨by decide +kernel⟩
theorem boundary284 : Fc 15430 74448896 = 8384135 := boundary boundary283 block283.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun284 : PLift (runChecks 74448896 8384135 [8411922,8439779,8467566,8495320,8523152,8550934,8578607,8606576] = true) := ⟨by decide +kernel⟩
theorem boundary292 : Fc 15430 76546048 = 8606576 := certifiedRun [8411922,8439779,8467566,8495320,8523152,8550934,8578607,8606576] boundary284 blockRun284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block292 : PLift (Checked 76546048 8606576 [(177713,8625397),(262144,8634360)]) := ⟨by decide +kernel⟩
theorem boundary293 : Fc 15430 76808192 = 8634360 := boundary boundary292 block292.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun293 : PLift (runChecks 76808192 8634360 [8662180,8690057,8717823,8745645,8773450,8801268,8829048,8856791] = true) := ⟨by decide +kernel⟩
theorem boundary301 : Fc 15430 78905344 = 8856791 := certifiedRun [8662180,8690057,8717823,8745645,8773450,8801268,8829048,8856791] boundary293 blockRun293.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block301 : PLift (Checked 78905344 8856791 [(204686,8878488),(262144,8884557)]) := ⟨by decide +kernel⟩
theorem boundary302 : Fc 15430 79167488 = 8884557 := boundary boundary301 block301.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun302 : PLift (runChecks 79167488 8884557 [8912165,8939999,8967769,8995520,9023431,9050999,9078693,9106420] = true) := ⟨by decide +kernel⟩
theorem boundary310 : Fc 15430 81264640 = 9106420 := certifiedRun [8912165,8939999,8967769,8995520,9023431,9050999,9078693,9106420] boundary302 blockRun302.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block310 : PLift (Checked 81264640 9106420 [(123209,9119424),(262144,9134172)]) := ⟨by decide +kernel⟩
theorem boundary311 : Fc 15430 81526784 = 9134172 := boundary boundary310 block310.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun311 : PLift (runChecks 81526784 9134172 [9162030,9189749,9217470,9245107,9272655,9300346,9328168] = true) := ⟨by decide +kernel⟩
theorem boundary318 : Fc 15430 83361792 = 9328168 := certifiedRun [9162030,9189749,9217470,9245107,9272655,9300346,9328168] boundary311 blockRun311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block318 : PLift (Checked 83361792 9328168 [(194481,9348714),(262144,9355886)]) := ⟨by decide +kernel⟩
theorem boundary319 : Fc 15430 83623936 = 9355886 := boundary boundary318 block318.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun319 : PLift (runChecks 83623936 9355886 [9383599,9411264,9438930,9466651,9494420,9522131,9549691] = true) := ⟨by decide +kernel⟩
theorem boundary326 : Fc 15430 85458944 = 9549691 := certifiedRun [9383599,9411264,9438930,9466651,9494420,9522131,9549691] boundary319 blockRun319.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block326 : PLift (Checked 85458944 9549691 [(160939,9566816),(262144,9577512)]) := ⟨by decide +kernel⟩
theorem boundary327 : Fc 15430 85721088 = 9577512 := boundary boundary326 block326.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun327 : PLift (runChecks 85721088 9577512 [9605142,9632780,9660402,9688130,9715772,9743325,9770879] = true) := ⟨by decide +kernel⟩
theorem boundary334 : Fc 15430 87556096 = 9770879 := certifiedRun [9605142,9632780,9660402,9688130,9715772,9743325,9770879] boundary327 blockRun327.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block334 : PLift (Checked 87556096 9770879 [(26705,9773689),(262144,9798615)]) := ⟨by decide +kernel⟩
theorem boundary335 : Fc 15430 87818240 = 9798615 := boundary boundary334 block334.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun335 : PLift (runChecks 87818240 9798615 [9826228,9853798,9881556,9909116,9936882,9964330] = true) := ⟨by decide +kernel⟩
theorem boundary341 : Fc 15430 89391104 = 9964330 := certifiedRun [9826228,9853798,9881556,9909116,9936882,9964330] boundary335 blockRun335.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block341 : PLift (Checked 89391104 9964330 [(53554,9970019),(262144,9991935)]) := ⟨by decide +kernel⟩
theorem boundary342 : Fc 15430 89653248 = 9991935 := boundary boundary341 block341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun342 : PLift (runChecks 89653248 9991935 [10019714,10047236,10074683,10102173,10129696] = true) := ⟨by decide +kernel⟩
theorem boundary347 : Fc 15430 90963968 = 10129696 := certifiedRun [10019714,10047236,10074683,10102173,10129696] boundary342 blockRun342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block347 : PLift (Checked 90963968 10129696 [(247660,10155640),(262144,10157141)]) := ⟨by decide +kernel⟩
theorem boundary348 : Fc 15430 91226112 = 10157141 := boundary boundary347 block347.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun348 : PLift (runChecks 91226112 10157141 [10184574,10212138,10239759,10267410,10294992,10322621] = true) := ⟨by decide +kernel⟩
theorem boundary354 : Fc 15430 92798976 = 10322621 := certifiedRun [10184574,10212138,10239759,10267410,10294992,10322621] boundary348 blockRun348.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block354 : PLift (Checked 92798976 10322621 [(83241,10331328),(262144,10350134)]) := ⟨by decide +kernel⟩
theorem boundary355 : Fc 15430 93061120 = 10350134 := boundary boundary354 block354.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun355 : PLift (runChecks 93061120 10350134 [10377688,10405174,10432713,10460261,10487679] = true) := ⟨by decide +kernel⟩
theorem boundary360 : Fc 15430 94371840 = 10487679 := certifiedRun [10377688,10405174,10432713,10460261,10487679] boundary355 blockRun355.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block360 : PLift (Checked 94371840 10487679 [(91569,10497299),(262144,10515269)]) := ⟨by decide +kernel⟩
theorem boundary361 : Fc 15430 94633984 = 10515269 := boundary boundary360 block360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun361 : PLift (runChecks 94633984 10515269 [10542707,10570290,10597718,10625108,10652429] = true) := ⟨by decide +kernel⟩
theorem boundary366 : Fc 15430 95944704 = 10652429 := certifiedRun [10542707,10570290,10597718,10625108,10652429] boundary361 blockRun361.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block366 : PLift (Checked 95944704 10652429 [(12444,10653739),(262144,10679955)]) := ⟨by decide +kernel⟩
theorem boundary367 : Fc 15430 96206848 = 10679955 := boundary boundary366 block366.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun367 : PLift (runChecks 96206848 10679955 [10707474,10734885,10762537,10790050] = true) := ⟨by decide +kernel⟩
theorem boundary371 : Fc 15430 97255424 = 10790050 := certifiedRun [10707474,10734885,10762537,10790050] boundary367 blockRun367.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block371 : PLift (Checked 97255424 10790050 [(109684,10801514),(262144,10817625)]) := ⟨by decide +kernel⟩
theorem boundary372 : Fc 15430 97517568 = 10817625 := boundary boundary371 block371.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun372 : PLift (runChecks 97517568 10817625 [10845003,10872485,10899790,10927200] = true) := ⟨by decide +kernel⟩
theorem boundary376 : Fc 15430 98566144 = 10927200 := certifiedRun [10845003,10872485,10899790,10927200] boundary372 blockRun372.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block376 : PLift (Checked 98566144 10927200 [(128939,10940723),(262144,10954546)]) := ⟨by decide +kernel⟩
theorem boundary377 : Fc 15430 98828288 = 10954546 := boundary boundary376 block376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun377 : PLift (runChecks 98828288 10954546 [10981834,11009434,11036754,11064206] = true) := ⟨by decide +kernel⟩
theorem boundary381 : Fc 15430 99876864 = 11064206 := certifiedRun [10981834,11009434,11036754,11064206] boundary377 blockRun377.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block381 : PLift (Checked 99876864 11064206 [(71100,11071621),(262144,11091820)]) := ⟨by decide +kernel⟩
theorem boundary382 : Fc 15430 100139008 = 11091820 := boundary boundary381 block381.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun382 : PLift (runChecks 100139008 11091820 [11119164,11146579,11173991] = true) := ⟨by decide +kernel⟩
theorem boundary385 : Fc 15430 100925440 = 11173991 := certifiedRun [11119164,11146579,11173991] boundary382 blockRun382.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block385 : PLift (Checked 100925440 11173991 [(200606,11194981),(262144,11201432)]) := ⟨by decide +kernel⟩
theorem boundary386 : Fc 15430 101187584 = 11201432 := boundary boundary385 block385.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun386 : PLift (runChecks 101187584 11201432 [11228788,11256254,11283643,11311015] = true) := ⟨by decide +kernel⟩
theorem boundary390 : Fc 15430 102236160 = 11311015 := certifiedRun [11228788,11256254,11283643,11311015] boundary386 blockRun386.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block390 : PLift (Checked 102236160 11311015 [(126,11311029),(262144,11338479)]) := ⟨by decide +kernel⟩
theorem boundary391 : Fc 15430 102498304 = 11338479 := boundary boundary390 block390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun391 : PLift (runChecks 102498304 11338479 [11365851,11393187] = true) := ⟨by decide +kernel⟩
theorem boundary393 : Fc 15430 103022592 = 11393187 := certifiedRun [11365851,11393187] boundary391 blockRun391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block393 : PLift (Checked 103022592 11393187 [(258126,11420160),(262144,11420586)]) := ⟨by decide +kernel⟩
theorem boundary394 : Fc 15430 103284736 = 11420586 := boundary boundary393 block393.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun394 : PLift (runChecks 103284736 11420586 [11447988,11475437,11502793] = true) := ⟨by decide +kernel⟩
theorem boundary397 : Fc 15430 104071168 = 11502793 := certifiedRun [11447988,11475437,11502793] boundary394 blockRun394.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block397 : PLift (Checked 104071168 11502793 [(191729,11522710),(262144,11530086)]) := ⟨by decide +kernel⟩
theorem boundary398 : Fc 15430 104333312 = 11530086 := boundary boundary397 block397.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun398 : PLift (runChecks 104333312 11530086 [11557422,11584957,11612284] = true) := ⟨by decide +kernel⟩
theorem boundary401 : Fc 15430 105119744 = 11612284 := certifiedRun [11557422,11584957,11612284] boundary398 blockRun398.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block401 : PLift (Checked 105119744 11612284 [(66103,11619179),(262144,11639542)]) := ⟨by decide +kernel⟩
theorem boundary402 : Fc 15430 105381888 = 11639542 := boundary boundary401 block401.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun402 : PLift (runChecks 105381888 11639542 [11666904,11694301] = true) := ⟨by decide +kernel⟩
theorem boundary404 : Fc 15430 105906176 = 11694301 := certifiedRun [11666904,11694301] boundary402 blockRun402.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block404 : PLift (Checked 105906176 11694301 [(147892,11709678),(262144,11721605)]) := ⟨by decide +kernel⟩
theorem boundary405 : Fc 15430 106168320 = 11721605 := boundary boundary404 block404.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun405 : PLift (runChecks 106168320 11721605 [11748854,11776287] = true) := ⟨by decide +kernel⟩
theorem boundary407 : Fc 15430 106692608 = 11776287 := certifiedRun [11748854,11776287] boundary405 blockRun405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block407 : PLift (Checked 106692608 11776287 [(175951,11794504),(262144,11803471)]) := ⟨by decide +kernel⟩
theorem boundary408 : Fc 15430 106954752 = 11803471 := boundary boundary407 block407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun408 : PLift (runChecks 106954752 11803471 [11830775,11858282] = true) := ⟨by decide +kernel⟩
theorem boundary410 : Fc 15430 107479040 = 11858282 := certifiedRun [11830775,11858282] boundary408 blockRun408.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block410 : PLift (Checked 107479040 11858282 [(152953,11874286),(262144,11885642)]) := ⟨by decide +kernel⟩
theorem boundary411 : Fc 15430 107741184 = 11885642 := boundary boundary410 block410.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun411 : PLift (runChecks 107741184 11885642 [11912933,11940276] = true) := ⟨by decide +kernel⟩
theorem boundary413 : Fc 15430 108265472 = 11940276 := certifiedRun [11912933,11940276] boundary411 blockRun411.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block413 : PLift (Checked 108265472 11940276 [(84559,11949021),(262144,11967465)]) := ⟨by decide +kernel⟩
theorem boundary414 : Fc 15430 108527616 = 11967465 := boundary boundary413 block413.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun414 : PLift (runChecks 108527616 11967465 [11994820] = true) := ⟨by decide +kernel⟩
theorem boundary415 : Fc 15430 108789760 = 11994820 := certifiedRun [11994820] boundary414 blockRun414.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block415 : PLift (Checked 108789760 11994820 [(232886,12018987),(262144,12022089)]) := ⟨by decide +kernel⟩
theorem boundary416 : Fc 15430 109051904 = 12022089 := boundary boundary415 block415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun416 : PLift (runChecks 109051904 12022089 [12049350,12076678] = true) := ⟨by decide +kernel⟩
theorem boundary418 : Fc 15430 109576192 = 12076678 := certifiedRun [12049350,12076678] boundary416 blockRun416.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block418 : PLift (Checked 109576192 12076678 [(76148,12084636),(262144,12103958)]) := ⟨by decide +kernel⟩
theorem boundary419 : Fc 15430 109838336 = 12103958 := boundary boundary418 block418.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun419 : PLift (runChecks 109838336 12103958 [12131198] = true) := ⟨by decide +kernel⟩
theorem boundary420 : Fc 15430 110100480 = 12131198 := certifiedRun [12131198] boundary419 blockRun419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block420 : PLift (Checked 110100480 12131198 [(142701,12145971),(262144,12158424)]) := ⟨by decide +kernel⟩
theorem boundary421 : Fc 15430 110362624 = 12158424 := boundary boundary420 block420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun421 : PLift (runChecks 110362624 12158424 [12185723] = true) := ⟨by decide +kernel⟩
theorem boundary422 : Fc 15430 110624768 = 12185723 := certifiedRun [12185723] boundary421 blockRun421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block422 : PLift (Checked 110624768 12185723 [(170428,12203423),(262144,12212990)]) := ⟨by decide +kernel⟩
theorem boundary423 : Fc 15430 110886912 = 12212990 := boundary boundary422 block422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun423 : PLift (runChecks 110886912 12212990 [12240390] = true) := ⟨by decide +kernel⟩
theorem boundary424 : Fc 15430 111149056 = 12240390 := certifiedRun [12240390] boundary423 blockRun423.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block424 : PLift (Checked 111149056 12240390 [(163208,12257357),(262144,12267636)]) := ⟨by decide +kernel⟩
theorem boundary425 : Fc 15430 111411200 = 12267636 := boundary boundary424 block424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun425 : PLift (runChecks 111411200 12267636 [12295030] = true) := ⟨by decide +kernel⟩
theorem boundary426 : Fc 15430 111673344 = 12295030 := certifiedRun [12295030] boundary425 blockRun425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block426 : PLift (Checked 111673344 12295030 [(124326,12308095),(262144,12322329)]) := ⟨by decide +kernel⟩
theorem boundary427 : Fc 15430 111935488 = 12322329 := boundary boundary426 block426.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun427 : PLift (runChecks 111935488 12322329 [12349693] = true) := ⟨by decide +kernel⟩
theorem boundary428 : Fc 15430 112197632 = 12349693 := certifiedRun [12349693] boundary427 blockRun427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block428 : PLift (Checked 112197632 12349693 [(56680,12355560),(262144,12376836)]) := ⟨by decide +kernel⟩
theorem boundary429 : Fc 15430 112459776 = 12376836 := boundary boundary428 block428.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block429 : PLift (Checked 112459776 12376836 [(221721,12399879),(262144,12404042)]) := ⟨by decide +kernel⟩
theorem boundary430 : Fc 15430 112721920 = 12404042 := boundary boundary429 block429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun430 : PLift (runChecks 112721920 12404042 [12431290] = true) := ⟨by decide +kernel⟩
theorem boundary431 : Fc 15430 112984064 = 12431290 := certifiedRun [12431290] boundary430 blockRun430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block431 : PLift (Checked 112984064 12431290 [(96304,12441349),(262144,12458576)]) := ⟨by decide +kernel⟩
theorem boundary432 : Fc 15430 113246208 = 12458576 := boundary boundary431 block431.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block432 : PLift (Checked 113246208 12458576 [(207390,12480178),(262144,12485830)]) := ⟨by decide +kernel⟩
theorem boundary433 : Fc 15430 113508352 = 12485830 := boundary boundary432 block432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun433 : PLift (runChecks 113508352 12485830 [12513087] = true) := ⟨by decide +kernel⟩
theorem boundary434 : Fc 15430 113770496 = 12513087 := certifiedRun [12513087] boundary433 blockRun433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block434 : PLift (Checked 113770496 12513087 [(32563,12516447),(262144,12540113)]) := ⟨by decide +kernel⟩
theorem boundary435 : Fc 15430 114032640 = 12540113 := boundary boundary434 block434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block435 : PLift (Checked 114032640 12540113 [(96840,12550276),(262144,12567430)]) := ⟨by decide +kernel⟩
theorem boundary436 : Fc 15430 114294784 = 12567430 := boundary boundary435 block435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block436 : PLift (Checked 114294784 12567430 [(139157,12581934),(262144,12594767)]) := ⟨by decide +kernel⟩
theorem boundary437 : Fc 15430 114556928 = 12594767 := boundary boundary436 block436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block437 : PLift (Checked 114556928 12594767 [(161935,12611507),(262144,12621856)]) := ⟨by decide +kernel⟩
theorem boundary438 : Fc 15430 114819072 = 12621856 := boundary boundary437 block437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block438 : PLift (Checked 114819072 12621856 [(165948,12639190),(262144,12649193)]) := ⟨by decide +kernel⟩
theorem boundary439 : Fc 15430 115081216 = 12649193 := boundary boundary438 block438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block439 : PLift (Checked 115081216 12649193 [(152951,12665091),(262144,12676505)]) := ⟨by decide +kernel⟩
theorem boundary440 : Fc 15430 115343360 = 12676505 := boundary boundary439 block439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block440 : PLift (Checked 115343360 12676505 [(123916,12689399),(262144,12703738)]) := ⟨by decide +kernel⟩
theorem boundary441 : Fc 15430 115605504 = 12703738 := boundary boundary440 block440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block441 : PLift (Checked 115605504 12703738 [(80544,12712141),(262144,12731021)]) := ⟨by decide +kernel⟩
theorem boundary442 : Fc 15430 115867648 = 12731021 := boundary boundary441 block441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block442 : PLift (Checked 115867648 12731021 [(23078,12733378),(214211,12753241),(262144,12758182)]) := ⟨by decide +kernel⟩
theorem boundary443 : Fc 15430 116129792 = 12758182 := boundary boundary442 block442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block443 : PLift (Checked 116129792 12758182 [(130834,12771712),(262144,12785363)]) := ⟨by decide +kernel⟩
theorem boundary444 : Fc 15430 116391936 = 12785363 := boundary boundary443 block443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block444 : PLift (Checked 116391936 12785363 [(34929,12788991),(190440,12805093),(262144,12812452)]) := ⟨by decide +kernel⟩
theorem boundary445 : Fc 15430 116654080 = 12812452 := boundary boundary444 block444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block445 : PLift (Checked 116654080 12812452 [(73214,12820019),(207548,12833939),(262144,12839570)]) := ⟨by decide +kernel⟩
theorem boundary446 : Fc 15430 116916224 = 12839570 := boundary boundary445 block445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block446 : PLift (Checked 116916224 12839570 [(70684,12846820),(186613,12858914),(262144,12866704)]) := ⟨by decide +kernel⟩
theorem boundary447 : Fc 15430 117178368 = 12866704 := boundary boundary446 block446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block447 : PLift (Checked 117178368 12866704 [(33315,12870195),(134844,12880701),(229398,12890592),(262144,12894054)]) := ⟨by decide +kernel⟩
theorem boundary448 : Fc 15430 117440512 = 12894054 := boundary boundary447 block447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block448 : PLift (Checked 117440512 12894054 [(56273,12899886),(139919,12908565),(218030,12916757),(262144,12921333)]) := ⟨by decide +kernel⟩
theorem boundary449 : Fc 15430 117702656 = 12921333 := boundary boundary448 block448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block449 : PLift (Checked 117702656 12921333 [(29614,12924399),(98392,12931566),(162895,12938165),(222286,12944307),(262144,12948440)]) := ⟨by decide +kernel⟩
theorem boundary450 : Fc 15430 117964800 = 12948440 := boundary boundary449 block449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block450 : PLift (Checked 117964800 12948440 [(15420,12950060),(67197,12955465),(115842,12960488),(161049,12965246),(203871,12969692),(243885,12973804),(262144,12975657)]) := ⟨by decide +kernel⟩
theorem boundary451 : Fc 15430 118226944 = 12975657 := boundary boundary450 block450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block451 : PLift (Checked 118226944 12975657 [(18749,12977631),(53192,12981190),(85223,12984550),(115463,12987666),(143507,12990555),(169508,12993276),(193997,12995847),(217136,12998227),(238556,13000455),(258608,13002609),(262144,13002980)]) := ⟨by decide +kernel⟩
theorem boundary452 : Fc 15430 118489088 = 13002980 := boundary boundary451 block451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block452 : PLift (Checked 118489088 13002980 [(15850,13004613),(33886,13006469),(50590,13008226),(66403,13009845),(80974,13011372),(94717,13012798),(107551,13014136),(119593,13015385),(130834,13016583),(141616,13017692),(151597,13018725),(160894,13019673),(169426,13020561),(177418,13021380),(184789,13022137),(191602,13022894),(198415,13023578),(204571,13024190),(210079,13024782),(215407,13025343),(220456,13025863),(225136,13026352),(229537,13026801),(233578,13027210),(237259,13027589),(240670,13027946),(243883,13028275),(246844,13028583),(249616,13028869),(252190,13029113),(254386,13029345),(256474,13029586),(258643,13029807),(260632,13030002),(262144,13030161)]) := ⟨by decide +kernel⟩
theorem boundary453 : Fc 15430 118751232 = 13030161 := boundary boundary452 block452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block453 : PLift (Checked 118751232 13030161 [(243,13030183),(1872,13030354),(3411,13030520),(4905,13030670),(6255,13030823),(7632,13030969),(8946,13031117),(10278,13031256),(11529,13031375),(12600,13031483),(13572,13031590),(14535,13031696),(15489,13031793),(16362,13031889),(17226,13031982),(18063,13032069),(18846,13032160),(19665,13032249),(20466,13032335),(21240,13032416),(21969,13032483),(22572,13032553),(23202,13032619),(23796,13032681),(24354,13032742),(24903,13032798),(25407,13032856),(25929,13032910),(26415,13032956),(26829,13032998),(27207,13033025),(27450,13033050),(27675,13033080),(27945,13033102),(28143,13033118),(28287,13033132),(28413,13033146),(28539,13033158),(28647,13033168),(28737,13033174),(28791,13033178),(28827,13033181),(28854,13033186),(28899,13033189),(28926,13033192),(28953,13033196),(28989,13033199),(29016,13033201),(29034,13033203),(29052,13033205),(29070,13033208),(29097,13033212),(29133,13033214),(29151,13033216),(29169,13033219),(29196,13033222),(29223,13033228),(29277,13033231),(29304,13033235),(29340,13033240),(29385,13033249),(29466,13033259),(29556,13033270),(29655,13033281),(29754,13033288),(29817,13033295),(29880,13033303),(29952,13033313),(30042,13033324),(30141,13033337),(30258,13033351),(30384,13033362),(30483,13033380),(30645,13033402),(30843,13033419),(30996,13033434),(31131,13033452),(31293,13033470),(31455,13033486),(31599,13033507),(31788,13033531),(32004,13033562),(32283,13033588),(32517,13033612),(32733,13033629),(32886,13033644),(33021,13033656),(33129,13033672),(33273,13033682),(33363,13033697),(33498,13033716),(33669,13033731),(33804,13033745),(33930,13033765),(34110,13033782),(34263,13033795),(34380,13033806),(34479,13033813),(34542,13033815),(262144,13057513)]) := ⟨by decide +kernel⟩
theorem boundary454 : Fc 15430 119013376 = 13057513 := boundary boundary453 block453.down

open W854.Forward
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts16 : AllRanks (requirements 16 1 values16) :=
  ⟨lowerRank 286167 24931 143083 23130 boundary0 block0.down,
   lowerRank 685063 55438 80387 53637 boundary1 block1.down,
   lowerRank 1173175 90991 62299 89190 boundary2 block2.down,
   lowerRank 1742023 131039 84579 129238 boundary3 block3.down,
   lowerRank 2382791 175121 142819 173320 boundary4 block4.down,
   lowerRank 3088103 222704 233331 220903 boundary5 block5.down,
   lowerRank 3849431 273286 89707 271485 boundary7 block7.down,
   lowerRank 4658743 326246 232219 324445 boundary8 block8.down,
   lowerRank 5506103 381196 131611 379395 boundary10 block10.down,
   lowerRank 6385303 437478 46923 435677 boundary12 block12.down,
   lowerRank 7285815 494759 235035 492958 boundary13 block13.down,
   lowerRank 8202311 552460 168995 550659 boundary15 block15.down,
   lowerRank 9125527 610241 106315 608440 boundary17 block17.down,
   lowerRank 10050023 667711 44275 665910 boundary19 block19.down,
   lowerRank 10969543 724656 241891 722855 boundary20 block20.down,
   lowerRank 11880663 780731 173163 778930 boundary22 block22.down,
   lowerRank 12777863 835740 97475 833939 boundary24 block24.down,
   lowerRank 13658007 889266 13259 887465 boundary26 block26.down,
   lowerRank 14514423 941333 179323 939532 boundary27 block27.down,
   lowerRank 15347495 991721 71571 989920 boundary29 block29.down,
   lowerRank 16153703 1040354 212531 1038553 boundary30 block30.down,
   lowerRank 16931831 1087154 77307 1085353 boundary32 block32.down,
   lowerRank 17680631 1132191 189563 1130390 boundary33 block33.down,
   lowerRank 18401223 1175290 25571 1173489 boundary35 block35.down,
   lowerRank 19090807 1216451 108219 1214650 boundary36 block36.down,
   lowerRank 19749383 1255640 175363 1253839 boundary37 block37.down,
   lowerRank 20376407 1292963 226731 1291162 boundary38 block38.down,
   lowerRank 20973575 1328358 1027 1326557 boundary40 block40.down,
   lowerRank 21539895 1361939 22043 1360138 boundary41 block41.down,
   lowerRank 22077191 1393847 28547 1392046 boundary42 block42.down,
   lowerRank 22587719 1423888 21667 1422087 boundary43 block43.down,
   lowerRank 23068375 1452297 261995 1450496 boundary43 block43.down,
   lowerRank 23522919 1479057 227123 1477256 boundary44 block44.down,
   lowerRank 23951079 1504248 179059 1502447 boundary45 block45.down,
   lowerRank 24354135 1528013 118443 1526212 boundary46 block46.down,
   lowerRank 24734375 1550407 46419 1548606 boundary47 block47.down,
   lowerRank 25092679 1571381 225571 1569580 boundary47 block47.down,
   lowerRank 25428263 1590940 131219 1589139 boundary48 block48.down,
   lowerRank 25741207 1609309 25547 1607508 boundary49 block49.down,
   lowerRank 26035111 1626568 172499 1624767 boundary49 block49.down,
   lowerRank 26311255 1642699 48427 1640898 boundary50 block50.down,
   lowerRank 26569351 1657890 177475 1656089 boundary50 block50.down,
   lowerRank 26812407 1672046 36859 1670245 boundary51 block51.down,
   lowerRank 27038903 1685321 150107 1683520 boundary51 block51.down,
   lowerRank 27251303 1697747 256307 1695946 boundary51 block51.down,
   lowerRank 27450119 1709347 93571 1707546 boundary52 block52.down,
   lowerRank 27635719 1720208 186371 1718407 boundary52 block52.down,
   lowerRank 27809495 1730336 11115 1728535 boundary53 block53.down,
   lowerRank 27971543 1739799 92139 1737998 boundary53 block53.down,
   lowerRank 28122951 1748596 167843 1746795 boundary53 block53.down,
   lowerRank 28263703 1756815 238219 1755014 boundary53 block53.down,
   lowerRank 28395207 1764493 41827 1762692 boundary54 block54.down,
   lowerRank 28518055 1771674 103251 1769873 boundary54 block54.down,
   lowerRank 28632951 1778373 160699 1776572 boundary54 block54.down,
   lowerRank 28740135 1784601 214291 1782800 boundary54 block54.down,
   lowerRank 28839783 1790340 1971 1788539 boundary55 block55.down,
   lowerRank 28931607 1795720 47883 1793919 boundary55 block55.down,
   lowerRank 29017687 1800704 90923 1798903 boundary55 block55.down,
   lowerRank 29097431 1805323 130795 1803522 boundary55 block55.down,
   lowerRank 29171335 1809589 167747 1807788 boundary55 block55.down,
   lowerRank 29239591 1813522 201875 1811721 boundary55 block55.down,
   lowerRank 29302519 1817240 233339 1815439 boundary55 block55.down,
   lowerRank 29362007 1820757 939 1818956 boundary56 block56.down,
   lowerRank 29418279 1823986 29075 1822185 boundary56 block56.down,
   lowerRank 29469943 1826939 54907 1825138 boundary56 block56.down,
   lowerRank 29517191 1829693 78531 1827892 boundary56 block56.down,
   lowerRank 29561255 1832257 100563 1830456 boundary56 block56.down,
   lowerRank 29602279 1834656 121075 1832855 boundary56 block56.down,
   lowerRank 29640663 1836877 140267 1835076 boundary56 block56.down,
   lowerRank 29676199 1838959 158035 1837158 boundary56 block56.down,
   lowerRank 29709511 1840907 174691 1839106 boundary56 block56.down,
   lowerRank 29740679 1842759 190275 1840958 boundary56 block56.down,
   lowerRank 29770311 1844408 205091 1842607 boundary56 block56.down,
   lowerRank 29796695 1845929 218283 1844128 boundary56 block56.down,
   lowerRank 29821031 1847330 230451 1845529 boundary56 block56.down,
   lowerRank 29843447 1848636 241659 1846835 boundary56 block56.down,
   lowerRank 29864343 1849895 252107 1848094 boundary56 block56.down,
   lowerRank 29884487 1851083 35 1849282 boundary57 block57.down,
   lowerRank 29903495 1852201 9539 1850400 boundary57 block57.down,
   lowerRank 29921383 1853234 18483 1851433 boundary57 block57.down,
   lowerRank 29937911 1854208 26747 1852407 boundary57 block57.down,
   lowerRank 29953495 1855151 34539 1853350 boundary57 block57.down,
   lowerRank 29968583 1856012 42083 1854211 boundary57 block57.down,
   lowerRank 29982359 1856810 48971 1855009 boundary57 block57.down,
   lowerRank 29995127 1857573 55355 1855772 boundary57 block57.down,
   lowerRank 30007335 1858293 61459 1856492 boundary57 block57.down,
   lowerRank 30018855 1858982 67219 1857181 boundary57 block57.down,
   lowerRank 30029879 1859620 72731 1857819 boundary57 block57.down,
   lowerRank 30040087 1860211 77835 1858410 boundary57 block57.down,
   lowerRank 30049543 1860764 82563 1858963 boundary57 block57.down,
   lowerRank 30058391 1861271 86987 1859470 boundary57 block57.down,
   lowerRank 30066503 1861750 91043 1859949 boundary57 block57.down,
   lowerRank 30074167 1862194 94875 1860393 boundary57 block57.down,
   lowerRank 30081271 1862622 98427 1860821 boundary57 block57.down,
   lowerRank 30088119 1863045 101851 1861244 boundary57 block57.down,
   lowerRank 30094887 1863433 105235 1861632 boundary57 block57.down,
   lowerRank 30101095 1863783 108339 1861982 boundary57 block57.down,
   lowerRank 30106695 1864096 111139 1862295 boundary57 block57.down,
   lowerRank 30111703 1864384 113643 1862583 boundary57 block57.down,
   lowerRank 30116311 1864637 115947 1862836 boundary57 block57.down,
   lowerRank 30120359 1864891 117971 1863090 boundary57 block57.down,
   lowerRank 30124423 1865112 120003 1863311 boundary57 block57.down,
   lowerRank 30127959 1865328 121771 1863527 boundary57 block57.down,
   lowerRank 30131415 1865540 123499 1863739 boundary57 block57.down,
   lowerRank 30134807 1865743 125195 1863942 boundary57 block57.down,
   lowerRank 30138055 1865932 126819 1864131 boundary57 block57.down,
   lowerRank 30141079 1866099 128331 1864298 boundary57 block57.down,
   lowerRank 30143751 1866274 129667 1864473 boundary57 block57.down,
   lowerRank 30146551 1866444 131067 1864643 boundary57 block57.down,
   lowerRank 30149271 1866609 132427 1864808 boundary57 block57.down,
   lowerRank 30151911 1866753 133747 1864952 boundary57 block57.down,
   lowerRank 30154215 1866882 134899 1865081 boundary57 block57.down,
   lowerRank 30156279 1866998 135931 1865197 boundary57 block57.down,
   lowerRank 30158135 1867117 136859 1865316 boundary57 block57.down,
   lowerRank 30160039 1867220 137811 1865419 boundary57 block57.down,
   lowerRank 30161687 1867306 138635 1865505 boundary57 block57.down,
   lowerRank 30163063 1867382 139323 1865581 boundary57 block57.down,
   lowerRank 30164279 1867449 139931 1865648 boundary57 block57.down,
   lowerRank 30165351 1867505 140467 1865704 boundary57 block57.down,
   lowerRank 30166247 1867553 140915 1865752 boundary57 block57.down,
   lowerRank 30167015 1867600 141299 1865799 boundary57 block57.down,
   lowerRank 30167767 1867645 141675 1865844 boundary57 block57.down,
   lowerRank 30168487 1867684 142035 1865883 boundary57 block57.down,
   lowerRank 30169111 1867711 142347 1865910 boundary57 block57.down,
   lowerRank 30169543 1867743 142563 1865942 boundary57 block57.down,
   lowerRank 30170055 1867776 142819 1865975 boundary57 block57.down,
   lowerRank 30170583 1867807 143083 1866006 boundary57 block57.down,
   lowerRank 30171079 1867834 143331 1866033 boundary57 block57.down,
   lowerRank 30171511 1867861 143547 1866060 boundary57 block57.down,
   lowerRank 30171943 1867886 143763 1866085 boundary57 block57.down,
   lowerRank 30172343 1867914 143963 1866113 boundary57 block57.down,
   lowerRank 30172791 1867944 144187 1866143 boundary57 block57.down,
   lowerRank 30173271 1867961 144427 1866160 boundary57 block57.down,
   lowerRank 30173543 1867976 144563 1866175 boundary57 block57.down,
   lowerRank 30173783 1867994 144683 1866193 boundary57 block57.down,
   lowerRank 30174071 1868014 144827 1866213 boundary57 block57.down,
   lowerRank 30174391 1868033 144987 1866232 boundary57 block57.down,
   lowerRank 30174695 1868052 145139 1866251 boundary57 block57.down,
   lowerRank 30174999 1868066 145291 1866265 boundary57 block57.down,
   lowerRank 30175223 1868079 145403 1866278 boundary57 block57.down,
   lowerRank 30175431 1868091 145507 1866290 boundary57 block57.down,
   lowerRank 30175623 1868099 145603 1866298 boundary57 block57.down,
   lowerRank 30175751 1868107 145667 1866306 boundary57 block57.down,
   lowerRank 30175879 1868115 145731 1866314 boundary57 block57.down,
   lowerRank 30176007 1868124 145795 1866323 boundary57 block57.down,
   lowerRank 30176151 1868135 145867 1866334 boundary57 block57.down,
   lowerRank 30176327 1868142 145955 1866341 boundary57 block57.down,
   lowerRank 30176439 1868152 146011 1866351 boundary57 block57.down,
   lowerRank 30176599 1868164 146091 1866363 boundary57 block57.down,
   lowerRank 30176791 1868176 146187 1866375 boundary57 block57.down,
   lowerRank 30176983 1868183 146283 1866382 boundary57 block57.down,
   lowerRank 30177095 1868190 146339 1866389 boundary57 block57.down,
   lowerRank 30177207 1868195 146395 1866394 boundary57 block57.down,
   lowerRank 30177287 1868201 146435 1866400 boundary57 block57.down,
   lowerRank 30177383 1868205 146483 1866404 boundary57 block57.down,
   lowerRank 30177447 1868209 146515 1866408 boundary57 block57.down,
   lowerRank 30177511 1868217 146547 1866416 boundary57 block57.down,
   lowerRank 30177639 1868227 146611 1866426 boundary57 block57.down,
   lowerRank 30177799 1868236 146691 1866435 boundary57 block57.down,
   lowerRank 30177943 1868244 146763 1866443 boundary57 block57.down,
   lowerRank 30178071 1868252 146827 1866451 boundary57 block57.down,
   lowerRank 30178199 1868255 146891 1866454 boundary57 block57.down,
   lowerRank 30178247 1868257 146915 1866456 boundary57 block57.down,
   lowerRank 30178279 1868259 146931 1866458 boundary57 block57.down,
   lowerRank 30178311 1868261 146947 1866460 boundary57 block57.down,
   lowerRank 30178343 1868263 146963 1866462 boundary57 block57.down,
   lowerRank 30178375 1868265 146979 1866464 boundary57 block57.down,
   lowerRank 30178407 1868267 146995 1866466 boundary57 block57.down,
   lowerRank 30178439 1868270 147011 1866469 boundary57 block57.down,
   lowerRank 30178487 1868275 147035 1866474 boundary57 block57.down,
   lowerRank 30178567 1868280 147075 1866479 boundary57 block57.down,
   lowerRank 30178647 1868285 147115 1866484 boundary57 block57.down,
   lowerRank 30178727 1868291 147155 1866490 boundary57 block57.down,
   lowerRank 30178823 1868298 147203 1866497 boundary57 block57.down,
   lowerRank 30178935 1868304 147259 1866503 boundary57 block57.down,
   lowerRank 30179031 1868308 147307 1866507 boundary57 block57.down,
   lowerRank 30179095 1868310 147339 1866509 boundary57 block57.down,
   lowerRank 30179127 1868312 147355 1866511 boundary57 block57.down,
   lowerRank 30179159 1868315 147371 1866514 boundary57 block57.down,
   lowerRank 30179207 1868318 147395 1866517 boundary57 block57.down,
   lowerRank 30179255 1868319 147419 1866518 boundary57 block57.down,
   lowerRank 30179271 1868320 147427 1866519 boundary57 block57.down,
   lowerRank 30179287 1868321 147435 1866520 boundary57 block57.down, trivial⟩

open W854.Forward
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values17 : List ℕ := [2053039,2233604,2409664,2580299,2745211,2903730,3055884,3201388,3340106,3472189,3597626,3716386,3828696,3934965,4035183,4129475,4218122,4301494,4379610,4452999,4521579,4585575,4645408,4701297,4753636,4802413,4847863,4890334,4929743,4966388,5000484,5032203,5061696,5089097,5114610,5138241,5160289,5180809,5199698,5217130,5233416,5248547,5262580,5275594,5287746,5298992,5309444,5319062,5327978,5336254,5343908,5350987,5357552,5363642,5369304,5374573,5379424,5383838,5387911,5391724,5395244,5398492,5401546,5404335,5406955,5409400,5411619,5413652,5415541,5417295,5418881,5420355,5421718,5422970,5424095,5425181,5426184,5427113,5427964,5428767,5429530,5430244,5430914,5431544,5432120,5432625,5433114,5433564,5433968,5434341,5434685,5434997,5435300,5435578,5435826,5436056,5436275,5436503,5436729,5436940,5437147,5437330,5437500,5437658,5437805,5437928,5438048,5438161,5438272,5438376,5438484,5438595,5438696,5438782,5438864,5438945,5439026,5439098,5439156,5439218,5439277,5439322,5439364,5439413,5439462,5439503,5439537,5439569,5439606,5439643,5439672,5439697,5439720,5439734,5439747,5439758,5439767,5439778,5439785,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439810,5439815,5439819,5439822,5439823,5439825,5439828,5439829,5439830,5439831]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts17 : AllRanks (requirements 17 1868322 values17) :=
  ⟨lowerRank 33369789 2053038 169822 2051237 boundary63 block63.down,
   lowerRank 36509978 2233603 167053 2231802 boundary69 block69.down,
   lowerRank 39579583 2409663 128991 2407862 boundary75 block75.down,
   lowerRank 42572603 2580298 52637 2578497 boundary81 block81.down,
   lowerRank 45473398 2745210 192315 2743409 boundary86 block86.down,
   lowerRank 48276902 2903729 21203 2901928 boundary92 block92.down,
   lowerRank 50971725 3055883 57894 3054082 boundary97 block97.down,
   lowerRank 53558343 3201387 40483 3199586 boundary102 block102.down,
   lowerRank 56031911 3340105 228691 3338304 boundary106 block106.down,
   lowerRank 58390117 3472188 97074 3470387 boundary111 block111.down,
   lowerRank 60635528 3597625 171204 3595824 boundary115 block115.down,
   lowerRank 62767957 3716385 188842 3714584 boundary119 block119.down,
   lowerRank 64786877 3828695 149726 3826894 boundary123 block123.down,
   lowerRank 66696147 3934964 55785 3933163 boundary127 block127.down,
   lowerRank 68502720 4035182 172640 4033381 boundary130 block130.down,
   lowerRank 70206426 4129474 238061 4127673 boundary133 block133.down,
   lowerRank 71809390 4218121 253111 4216320 boundary136 block136.down,
   lowerRank 73316389 4301493 220178 4299692 boundary139 block139.down,
   lowerRank 74733713 4379609 142408 4377808 boundary142 block142.down,
   lowerRank 76061685 4452998 19962 4451197 boundary145 block145.down,
   lowerRank 77309298 4521578 119481 4519777 boundary147 block147.down,
   lowerRank 78475158 4585574 178123 4583773 boundary149 block149.down,
   lowerRank 79563090 4645407 197801 4643606 boundary151 block151.down,
   lowerRank 80580251 4701296 182093 4699495 boundary153 block153.down,
   lowerRank 81530364 4753635 132862 4751834 boundary155 block155.down,
   lowerRank 82420127 4802412 53455 4800611 boundary157 block157.down,
   lowerRank 83249336 4847862 205916 4846061 boundary158 block158.down,
   lowerRank 84021986 4890333 67953 4888532 boundary160 block160.down,
   lowerRank 84743993 4929742 166812 4927941 boundary161 block161.down,
   lowerRank 85413946 4966387 239645 4964586 boundary162 block162.down,
   lowerRank 86036911 5000483 26839 4998682 boundary164 block164.down,
   lowerRank 86616543 5032202 54511 5030401 boundary165 block165.down,
   lowerRank 87155766 5061695 61979 5059894 boundary166 block166.down,
   lowerRank 87657147 5089096 50525 5087295 boundary167 block167.down,
   lowerRank 88122964 5114609 21290 5112808 boundary168 block168.down,
   lowerRank 88556685 5138240 238150 5136439 boundary168 block168.down,
   lowerRank 88958412 5160288 176870 5158487 boundary169 block169.down,
   lowerRank 89333228 5180808 102134 5179007 boundary170 block170.down,
   lowerRank 89682068 5199697 14410 5197896 boundary171 block171.down,
   lowerRank 90003181 5217129 174966 5215328 boundary171 block171.down,
   lowerRank 90299525 5233415 60994 5231614 boundary172 block172.down,
   lowerRank 90576387 5248546 199425 5246745 boundary172 block172.down,
   lowerRank 90833614 5262579 65895 5260778 boundary173 block173.down,
   lowerRank 91072175 5275593 185175 5273792 boundary173 block173.down,
   lowerRank 91293413 5287745 33650 5285944 boundary174 block174.down,
   lowerRank 91499997 5298991 136942 5297190 boundary174 block174.down,
   lowerRank 91691179 5309443 232533 5307642 boundary174 block174.down,
   lowerRank 91868863 5319061 59231 5317260 boundary175 block175.down,
   lowerRank 92032369 5327977 140984 5326176 boundary175 block175.down,
   lowerRank 92183941 5336253 216770 5334452 boundary175 block175.down,
   lowerRank 92324633 5343907 24972 5342106 boundary176 block176.down,
   lowerRank 92454751 5350986 90031 5349185 boundary176 block176.down,
   lowerRank 92575094 5357551 150203 5355750 boundary176 block176.down,
   lowerRank 92686699 5363641 206005 5361840 boundary176 block176.down,
   lowerRank 92790229 5369303 257770 5367502 boundary176 block176.down,
   lowerRank 92886483 5374572 43753 5372771 boundary177 block177.down,
   lowerRank 92976056 5379423 88540 5377622 boundary177 block177.down,
   lowerRank 93058523 5383837 129773 5382036 boundary177 block177.down,
   lowerRank 93133561 5387910 167292 5386109 boundary177 block177.down,
   lowerRank 93202802 5391723 201913 5389922 boundary177 block177.down,
   lowerRank 93267623 5395243 234323 5393442 boundary177 block177.down,
   lowerRank 93327463 5398491 2099 5396690 boundary178 block178.down,
   lowerRank 93382679 5401545 29707 5399744 boundary178 block178.down,
   lowerRank 93434597 5404334 55666 5402533 boundary178 block178.down,
   lowerRank 93482010 5406954 79373 5405153 boundary178 block178.down,
   lowerRank 93526550 5409399 101643 5407598 boundary178 block178.down,
   lowerRank 93568115 5411618 122425 5409817 boundary178 block178.down,
   lowerRank 93605838 5413651 141287 5411850 boundary178 block178.down,
   lowerRank 93640399 5415540 158567 5413739 boundary178 block178.down,
   lowerRank 93672512 5417294 174624 5415493 boundary178 block178.down,
   lowerRank 93702330 5418880 189533 5417079 boundary178 block178.down,
   lowerRank 93729292 5420354 203014 5418553 boundary178 block178.down,
   lowerRank 93754350 5421717 215543 5419916 boundary178 block178.down,
   lowerRank 93777521 5422969 227128 5421168 boundary178 block178.down,
   lowerRank 93798805 5424094 237770 5422293 boundary178 block178.down,
   lowerRank 93817930 5425180 247333 5423379 boundary178 block178.down,
   lowerRank 93836392 5426183 256564 5424382 boundary178 block178.down,
   lowerRank 93853443 5427112 2945 5425311 boundary179 block179.down,
   lowerRank 93869236 5427963 10842 5426162 boundary179 block179.down,
   lowerRank 93883703 5428766 18075 5426965 boundary179 block179.down,
   lowerRank 93897354 5429529 24901 5427728 boundary179 block179.down,
   lowerRank 93910325 5430243 31386 5428442 boundary179 block179.down,
   lowerRank 93922463 5430913 37455 5429112 boundary179 block179.down,
   lowerRank 93933853 5431543 43150 5429742 boundary179 block179.down,
   lowerRank 93944563 5432119 48505 5430318 boundary179 block179.down,
   lowerRank 93954355 5432624 53401 5430823 boundary179 block179.down,
   lowerRank 93962940 5433113 57694 5431312 boundary179 block179.down,
   lowerRank 93971253 5433563 61850 5431762 boundary179 block179.down,
   lowerRank 93978903 5433967 65675 5432166 boundary179 block179.down,
   lowerRank 93985771 5434340 69109 5432539 boundary179 block179.down,
   lowerRank 93992112 5434684 72280 5432883 boundary179 block179.down,
   lowerRank 93997960 5434996 75204 5433195 boundary179 block179.down,
   lowerRank 94003264 5435299 77856 5433498 boundary179 block179.down,
   lowerRank 94008415 5435577 80431 5433776 boundary179 block179.down,
   lowerRank 94013141 5435825 82794 5434024 boundary179 block179.down,
   lowerRank 94017357 5436055 84902 5434254 boundary179 block179.down,
   lowerRank 94021267 5436274 86857 5434473 boundary179 block179.down,
   lowerRank 94024990 5436502 88719 5434701 boundary179 block179.down,
   lowerRank 94028866 5436728 90657 5434927 boundary179 block179.down,
   lowerRank 94032708 5436939 92578 5435138 boundary179 block179.down,
   lowerRank 94036295 5437146 94371 5435345 boundary179 block179.down,
   lowerRank 94039814 5437329 96131 5435528 boundary179 block179.down,
   lowerRank 94042925 5437499 97686 5435698 boundary179 block179.down,
   lowerRank 94045815 5437657 99131 5435856 boundary179 block179.down,
   lowerRank 94048501 5437804 100474 5436003 boundary179 block179.down,
   lowerRank 94051000 5437927 101724 5436126 boundary179 block179.down,
   lowerRank 94053091 5438047 102769 5436246 boundary179 block179.down,
   lowerRank 94055131 5438160 103789 5436359 boundary179 block179.down,
   lowerRank 94057052 5438271 104750 5436470 boundary179 block179.down,
   lowerRank 94058939 5438375 105693 5436574 boundary179 block179.down,
   lowerRank 94060707 5438483 106577 5436682 boundary179 block179.down,
   lowerRank 94062543 5438594 107495 5436793 boundary179 block179.down,
   lowerRank 94064430 5438695 108439 5436894 boundary179 block179.down,
   lowerRank 94066147 5438781 109297 5436980 boundary179 block179.down,
   lowerRank 94067609 5438863 110028 5437062 boundary179 block179.down,
   lowerRank 94069003 5438944 110725 5437143 boundary179 block179.down,
   lowerRank 94070380 5439025 111414 5437224 boundary179 block179.down,
   lowerRank 94071757 5439097 112102 5437296 boundary179 block179.down,
   lowerRank 94072981 5439155 112714 5437354 boundary179 block179.down,
   lowerRank 94073967 5439217 113207 5437416 boundary179 block179.down,
   lowerRank 94075021 5439276 113734 5437475 boundary179 block179.down,
   lowerRank 94076024 5439321 114236 5437520 boundary179 block179.down,
   lowerRank 94076789 5439363 114618 5437562 boundary179 block179.down,
   lowerRank 94077503 5439412 114975 5437611 boundary179 block179.down,
   lowerRank 94078336 5439461 115392 5437660 boundary179 block179.down,
   lowerRank 94079169 5439502 115808 5437701 boundary179 block179.down,
   lowerRank 94079866 5439536 116157 5437735 boundary179 block179.down,
   lowerRank 94080444 5439568 116446 5437767 boundary179 block179.down,
   lowerRank 94080988 5439605 116718 5437804 boundary179 block179.down,
   lowerRank 94081617 5439642 117032 5437841 boundary179 block179.down,
   lowerRank 94082246 5439671 117347 5437870 boundary179 block179.down,
   lowerRank 94082739 5439696 117593 5437895 boundary179 block179.down,
   lowerRank 94083164 5439719 117806 5437918 boundary179 block179.down,
   lowerRank 94083555 5439733 118001 5437932 boundary179 block179.down,
   lowerRank 94083793 5439746 118120 5437945 boundary179 block179.down,
   lowerRank 94084014 5439757 118231 5437956 boundary179 block179.down,
   lowerRank 94084201 5439766 118324 5437965 boundary179 block179.down,
   lowerRank 94084354 5439777 118401 5437976 boundary179 block179.down,
   lowerRank 94084541 5439784 118494 5437983 boundary179 block179.down,
   lowerRank 94084660 5439788 118554 5437987 boundary179 block179.down,
   lowerRank 94084728 5439791 118588 5437990 boundary179 block179.down,
   lowerRank 94084779 5439793 118613 5437992 boundary179 block179.down,
   lowerRank 94084813 5439795 118630 5437994 boundary179 block179.down,
   lowerRank 94084847 5439796 118647 5437995 boundary179 block179.down,
   lowerRank 94084864 5439798 118656 5437997 boundary179 block179.down,
   lowerRank 94084898 5439801 118673 5438000 boundary179 block179.down,
   lowerRank 94084949 5439805 118698 5438004 boundary179 block179.down,
   lowerRank 94085017 5439807 118732 5438006 boundary179 block179.down,
   lowerRank 94085051 5439809 118749 5438008 boundary179 block179.down,
   lowerRank 94085085 5439814 118766 5438013 boundary179 block179.down,
   lowerRank 94085170 5439818 118809 5438017 boundary179 block179.down,
   lowerRank 94085238 5439821 118843 5438020 boundary179 block179.down,
   lowerRank 94085289 5439822 118868 5438021 boundary179 block179.down,
   lowerRank 94085306 5439824 118877 5438023 boundary179 block179.down,
   lowerRank 94085340 5439827 118894 5438026 boundary179 block179.down,
   lowerRank 94085391 5439828 118919 5438027 boundary179 block179.down,
   lowerRank 94085408 5439829 118928 5438028 boundary179 block179.down,
   lowerRank 94085425 5439830 118936 5438029 boundary179 block179.down, trivial⟩

open W854.Forward
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values18 : List ℕ := [5807313,6165939,6514415,6851909,7178010,7492317,7794511,8084390,8362058,8627199,8880290,9121226,9350516,9568618,9775491,9971821,10157442,10333130,10499101,10655541,10803316,10942525,11073423,11196783,11312831,11421962,11524512,11620981,11711480,11796306,11876088,11950823,12020789,12086438,12147773,12205225,12259159,12309897,12357362,12401681,12443151,12481980,12518249,12552078,12583736,12613309,12640992,12666893,12691201,12713943,12735180,12755043,12773514,12790793,12806895,12821821,12835741,12848622,12860716,12871997,12882503,12892394,12901688,12910367,12918559,12926201,12933368,12939967,12946109,12951862,12957267,12962290,12967048,12971494,12975606,12979433,12982992,12986352,12989468,12992357,12995078,12997649,13000029,13002257,13004411,13006415,13008271,13010028,13011647,13013174,13014600,13015938,13017187,13018385,13019494,13020527,13021475,13022363,13023182,13023939,13024696,13025380,13025992,13026584,13027145,13027665,13028154,13028603,13029012,13029391,13029748,13030077,13030385,13030671,13030915,13031147,13031388,13031609,13031804,13031985,13032156,13032322,13032472,13032625,13032771,13032919,13033058,13033177,13033285,13033392,13033498,13033595,13033691,13033784,13033871,13033962,13034051,13034137,13034218,13034285,13034355,13034421,13034483,13034544,13034600,13034658,13034712,13034758,13034800,13034827,13034852,13034882,13034904,13034920,13034934,13034948,13034960,13034970,13034976,13034980,13034983,13034988,13034991,13034994,13034998,13035001,13035003,13035005,13035007,13035010,13035014,13035016,13035018,13035021,13035024,13035030,13035033,13035037,13035042,13035051,13035061,13035072,13035083,13035090,13035097,13035105,13035115,13035126,13035139,13035153,13035164,13035182,13035204,13035221,13035236,13035254,13035272,13035288,13035309,13035333,13035364,13035390,13035414,13035431,13035446,13035458,13035474,13035484,13035499,13035518,13035533,13035547,13035567,13035584,13035597,13035608,13035615,13035617]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts18 : AllRanks (requirements 18 5439831 values18) :=
  ⟨lowerRank 100847437 5807312 92070 5805511 boundary192 block192.down,
   lowerRank 107462113 6165938 253680 6164137 boundary204 block204.down,
   lowerRank 113917381 6514414 73442 6512613 boundary217 block217.down,
   lowerRank 120189949 6851908 63998 6850107 boundary229 block229.down,
   lowerRank 126264841 7178009 217860 7176208 boundary240 block240.down,
   lowerRank 132134659 7492316 7041 7490515 boundary252 block252.down,
   lowerRank 137792185 7794510 214364 7792709 boundary262 block262.down,
   lowerRank 143231677 8084389 50526 8082588 boundary273 block273.down,
   lowerRank 148449499 8362057 37997 8360256 boundary283 block283.down,
   lowerRank 153447523 8627198 177713 8625397 boundary292 block292.down,
   lowerRank 158220061 8880289 204686 8878488 boundary301 block301.down,
   lowerRank 162775699 9121225 123209 9119424 boundary310 block310.down,
   lowerRank 167112547 9350515 194481 9348714 boundary318 block318.down,
   lowerRank 171239767 9568617 160939 9566816 boundary326 block326.down,
   lowerRank 175165603 9775490 26705 9773689 boundary334 block334.down,
   lowerRank 178889317 9971820 53554 9970019 boundary341 block341.down,
   lowerRank 182423257 10157441 247660 10155640 boundary347 block347.down,
   lowerRank 185764435 10333129 83241 10331328 boundary354 block354.down,
   lowerRank 188926819 10499100 91569 10497299 boundary360 block360.down,
   lowerRank 191914297 10655540 12444 10653739 boundary366 block366.down,
   lowerRank 194730217 10803315 109684 10801514 boundary371 block371.down,
   lowerRank 197390167 10942524 128939 10940723 boundary376 block376.down,
   lowerRank 199895929 11073422 71100 11071621 boundary381 block381.down,
   lowerRank 202252093 11196782 200606 11194981 boundary385 block385.down,
   lowerRank 204472573 11312830 126 11311029 boundary390 block390.down,
   lowerRank 206561437 11421961 258126 11420160 boundary393 block393.down,
   lowerRank 208525795 11524511 191729 11522710 boundary397 block397.down,
   lowerRank 210371695 11620980 66103 11619179 boundary401 block401.down,
   lowerRank 212108137 11711479 147892 11709678 boundary404 block404.down,
   lowerRank 213737119 11796305 175951 11794504 boundary407 block407.down,
   lowerRank 215263987 11876087 152953 11874286 boundary410 block410.down,
   lowerRank 216700063 11950822 84559 11949021 boundary413 block413.down,
   lowerRank 218045293 12020788 232886 12018987 boundary415 block415.down,
   lowerRank 219304681 12086437 76148 12084636 boundary418 block418.down,
   lowerRank 220486363 12147772 142701 12145971 boundary420 block420.down,
   lowerRank 221590393 12205224 170428 12203423 boundary422 block422.down,
   lowerRank 222624529 12259158 163208 12257357 boundary424 block424.down,
   lowerRank 223595341 12309896 124326 12308095 boundary426 block426.down,
   lowerRank 224508625 12357361 56680 12355560 boundary428 block428.down,
   lowerRank 225362995 12401680 221721 12399879 boundary429 block429.down,
   lowerRank 226160737 12443150 96304 12441349 boundary431 block431.down,
   lowerRank 226907197 12481979 207390 12480178 boundary432 block432.down,
   lowerRank 227606119 12518248 32563 12516447 boundary434 block434.down,
   lowerRank 228258961 12552077 96840 12550276 boundary435 block435.down,
   lowerRank 228867883 12583735 139157 12581934 boundary436 block436.down,
   lowerRank 229437727 12613308 161935 12611507 boundary437 block437.down,
   lowerRank 229970041 12640991 165948 12639190 boundary438 block438.down,
   lowerRank 230468335 12666892 152951 12665091 boundary439 block439.down,
   lowerRank 230934553 12691200 123916 12689399 boundary440 block440.down,
   lowerRank 231372097 12713942 80544 12712141 boundary441 block441.down,
   lowerRank 231781453 12735179 23078 12733378 boundary442 block442.down,
   lowerRank 232163719 12755042 214211 12753241 boundary442 block442.down,
   lowerRank 232521253 12773513 130834 12771712 boundary443 block443.down,
   lowerRank 232853731 12790792 34929 12788991 boundary444 block444.down,
   lowerRank 233164753 12806894 190440 12805093 boundary444 block444.down,
   lowerRank 233454589 12821820 73214 12820019 boundary445 block445.down,
   lowerRank 233723257 12835740 207548 12833939 boundary445 block445.down,
   lowerRank 233973817 12848621 70684 12846820 boundary446 block446.down,
   lowerRank 234205675 12860715 186613 12858914 boundary446 block446.down,
   lowerRank 234423367 12871996 33315 12870195 boundary447 block447.down,
   lowerRank 234626425 12882502 134844 12880701 boundary447 block447.down,
   lowerRank 234815533 12892393 229398 12890592 boundary447 block447.down,
   lowerRank 234993571 12901687 56273 12899886 boundary448 block448.down,
   lowerRank 235160863 12910366 139919 12908565 boundary448 block448.down,
   lowerRank 235317085 12918558 218030 12916757 boundary448 block448.down,
   lowerRank 235464541 12926200 29614 12924399 boundary449 block449.down,
   lowerRank 235602097 12933367 98392 12931566 boundary449 block449.down,
   lowerRank 235731103 12939966 162895 12938165 boundary449 block449.down,
   lowerRank 235849885 12946108 222286 12944307 boundary449 block449.down,
   lowerRank 235960441 12951861 15420 12950060 boundary450 block450.down,
   lowerRank 236063995 12957266 67197 12955465 boundary450 block450.down,
   lowerRank 236161285 12962289 115842 12960488 boundary450 block450.down,
   lowerRank 236251699 12967047 161049 12965246 boundary450 block450.down,
   lowerRank 236337343 12971493 203871 12969692 boundary450 block450.down,
   lowerRank 236417371 12975605 243885 12973804 boundary450 block450.down,
   lowerRank 236491387 12979432 18749 12977631 boundary451 block451.down,
   lowerRank 236560273 12982991 53192 12981190 boundary451 block451.down,
   lowerRank 236624335 12986351 85223 12984550 boundary451 block451.down,
   lowerRank 236684815 12989467 115463 12987666 boundary451 block451.down,
   lowerRank 236740903 12992356 143507 12990555 boundary451 block451.down,
   lowerRank 236792905 12995077 169508 12993276 boundary451 block451.down,
   lowerRank 236841883 12997648 193997 12995847 boundary451 block451.down,
   lowerRank 236888161 13000028 217136 12998227 boundary451 block451.down,
   lowerRank 236931001 13002256 238556 13000455 boundary451 block451.down,
   lowerRank 236971105 13004410 258608 13002609 boundary451 block451.down,
   lowerRank 237009877 13006414 15850 13004613 boundary452 block452.down,
   lowerRank 237045949 13008270 33886 13006469 boundary452 block452.down,
   lowerRank 237079357 13010027 50590 13008226 boundary452 block452.down,
   lowerRank 237110983 13011646 66403 13009845 boundary452 block452.down,
   lowerRank 237140125 13013173 80974 13011372 boundary452 block452.down,
   lowerRank 237167611 13014599 94717 13012798 boundary452 block452.down,
   lowerRank 237193279 13015937 107551 13014136 boundary452 block452.down,
   lowerRank 237217363 13017186 119593 13015385 boundary452 block452.down,
   lowerRank 237239845 13018384 130834 13016583 boundary452 block452.down,
   lowerRank 237261409 13019493 141616 13017692 boundary452 block452.down,
   lowerRank 237281371 13020526 151597 13018725 boundary452 block452.down,
   lowerRank 237299965 13021474 160894 13019673 boundary452 block452.down,
   lowerRank 237317029 13022362 169426 13020561 boundary452 block452.down,
   lowerRank 237333013 13023181 177418 13021380 boundary452 block452.down,
   lowerRank 237347755 13023938 184789 13022137 boundary452 block452.down,
   lowerRank 237361381 13024695 191602 13022894 boundary452 block452.down,
   lowerRank 237375007 13025379 198415 13023578 boundary452 block452.down,
   lowerRank 237387319 13025991 204571 13024190 boundary452 block452.down,
   lowerRank 237398335 13026583 210079 13024782 boundary452 block452.down,
   lowerRank 237408991 13027144 215407 13025343 boundary452 block452.down,
   lowerRank 237419089 13027664 220456 13025863 boundary452 block452.down,
   lowerRank 237428449 13028153 225136 13026352 boundary452 block452.down,
   lowerRank 237437251 13028602 229537 13026801 boundary452 block452.down,
   lowerRank 237445333 13029011 233578 13027210 boundary452 block452.down,
   lowerRank 237452695 13029390 237259 13027589 boundary452 block452.down,
   lowerRank 237459517 13029747 240670 13027946 boundary452 block452.down,
   lowerRank 237465943 13030076 243883 13028275 boundary452 block452.down,
   lowerRank 237471865 13030384 246844 13028583 boundary452 block452.down,
   lowerRank 237477409 13030670 249616 13028869 boundary452 block452.down,
   lowerRank 237482557 13030914 252190 13029113 boundary452 block452.down,
   lowerRank 237486949 13031146 254386 13029345 boundary452 block452.down,
   lowerRank 237491125 13031387 256474 13029586 boundary452 block452.down,
   lowerRank 237495463 13031608 258643 13029807 boundary452 block452.down,
   lowerRank 237499441 13031803 260632 13030002 boundary452 block452.down,
   lowerRank 237502951 13031984 243 13030183 boundary453 block453.down,
   lowerRank 237506209 13032155 1872 13030354 boundary453 block453.down,
   lowerRank 237509287 13032321 3411 13030520 boundary453 block453.down,
   lowerRank 237512275 13032471 4905 13030670 boundary453 block453.down,
   lowerRank 237514975 13032624 6255 13030823 boundary453 block453.down,
   lowerRank 237517729 13032770 7632 13030969 boundary453 block453.down,
   lowerRank 237520357 13032918 8946 13031117 boundary453 block453.down,
   lowerRank 237523021 13033057 10278 13031256 boundary453 block453.down,
   lowerRank 237525523 13033176 11529 13031375 boundary453 block453.down,
   lowerRank 237527665 13033284 12600 13031483 boundary453 block453.down,
   lowerRank 237529609 13033391 13572 13031590 boundary453 block453.down,
   lowerRank 237531535 13033497 14535 13031696 boundary453 block453.down,
   lowerRank 237533443 13033594 15489 13031793 boundary453 block453.down,
   lowerRank 237535189 13033690 16362 13031889 boundary453 block453.down,
   lowerRank 237536917 13033783 17226 13031982 boundary453 block453.down,
   lowerRank 237538591 13033870 18063 13032069 boundary453 block453.down,
   lowerRank 237540157 13033961 18846 13032160 boundary453 block453.down,
   lowerRank 237541795 13034050 19665 13032249 boundary453 block453.down,
   lowerRank 237543397 13034136 20466 13032335 boundary453 block453.down,
   lowerRank 237544945 13034217 21240 13032416 boundary453 block453.down,
   lowerRank 237546403 13034284 21969 13032483 boundary453 block453.down,
   lowerRank 237547609 13034354 22572 13032553 boundary453 block453.down,
   lowerRank 237548869 13034420 23202 13032619 boundary453 block453.down,
   lowerRank 237550057 13034482 23796 13032681 boundary453 block453.down,
   lowerRank 237551173 13034543 24354 13032742 boundary453 block453.down,
   lowerRank 237552271 13034599 24903 13032798 boundary453 block453.down,
   lowerRank 237553279 13034657 25407 13032856 boundary453 block453.down,
   lowerRank 237554323 13034711 25929 13032910 boundary453 block453.down,
   lowerRank 237555295 13034757 26415 13032956 boundary453 block453.down,
   lowerRank 237556123 13034799 26829 13032998 boundary453 block453.down,
   lowerRank 237556879 13034826 27207 13033025 boundary453 block453.down,
   lowerRank 237557365 13034851 27450 13033050 boundary453 block453.down,
   lowerRank 237557815 13034881 27675 13033080 boundary453 block453.down,
   lowerRank 237558355 13034903 27945 13033102 boundary453 block453.down,
   lowerRank 237558751 13034919 28143 13033118 boundary453 block453.down,
   lowerRank 237559039 13034933 28287 13033132 boundary453 block453.down,
   lowerRank 237559291 13034947 28413 13033146 boundary453 block453.down,
   lowerRank 237559543 13034959 28539 13033158 boundary453 block453.down,
   lowerRank 237559759 13034969 28647 13033168 boundary453 block453.down,
   lowerRank 237559939 13034975 28737 13033174 boundary453 block453.down,
   lowerRank 237560047 13034979 28791 13033178 boundary453 block453.down,
   lowerRank 237560119 13034982 28827 13033181 boundary453 block453.down,
   lowerRank 237560173 13034987 28854 13033186 boundary453 block453.down,
   lowerRank 237560263 13034990 28899 13033189 boundary453 block453.down,
   lowerRank 237560317 13034993 28926 13033192 boundary453 block453.down,
   lowerRank 237560371 13034997 28953 13033196 boundary453 block453.down,
   lowerRank 237560443 13035000 28989 13033199 boundary453 block453.down,
   lowerRank 237560497 13035002 29016 13033201 boundary453 block453.down,
   lowerRank 237560533 13035004 29034 13033203 boundary453 block453.down,
   lowerRank 237560569 13035006 29052 13033205 boundary453 block453.down,
   lowerRank 237560605 13035009 29070 13033208 boundary453 block453.down,
   lowerRank 237560659 13035013 29097 13033212 boundary453 block453.down,
   lowerRank 237560731 13035015 29133 13033214 boundary453 block453.down,
   lowerRank 237560767 13035017 29151 13033216 boundary453 block453.down,
   lowerRank 237560803 13035020 29169 13033219 boundary453 block453.down,
   lowerRank 237560857 13035023 29196 13033222 boundary453 block453.down,
   lowerRank 237560911 13035029 29223 13033228 boundary453 block453.down,
   lowerRank 237561019 13035032 29277 13033231 boundary453 block453.down,
   lowerRank 237561073 13035036 29304 13033235 boundary453 block453.down,
   lowerRank 237561145 13035041 29340 13033240 boundary453 block453.down,
   lowerRank 237561235 13035050 29385 13033249 boundary453 block453.down,
   lowerRank 237561397 13035060 29466 13033259 boundary453 block453.down,
   lowerRank 237561577 13035071 29556 13033270 boundary453 block453.down,
   lowerRank 237561775 13035082 29655 13033281 boundary453 block453.down,
   lowerRank 237561973 13035089 29754 13033288 boundary453 block453.down,
   lowerRank 237562099 13035096 29817 13033295 boundary453 block453.down,
   lowerRank 237562225 13035104 29880 13033303 boundary453 block453.down,
   lowerRank 237562369 13035114 29952 13033313 boundary453 block453.down,
   lowerRank 237562549 13035125 30042 13033324 boundary453 block453.down,
   lowerRank 237562747 13035138 30141 13033337 boundary453 block453.down,
   lowerRank 237562981 13035152 30258 13033351 boundary453 block453.down,
   lowerRank 237563233 13035163 30384 13033362 boundary453 block453.down,
   lowerRank 237563431 13035181 30483 13033380 boundary453 block453.down,
   lowerRank 237563755 13035203 30645 13033402 boundary453 block453.down,
   lowerRank 237564151 13035220 30843 13033419 boundary453 block453.down,
   lowerRank 237564457 13035235 30996 13033434 boundary453 block453.down,
   lowerRank 237564727 13035253 31131 13033452 boundary453 block453.down,
   lowerRank 237565051 13035271 31293 13033470 boundary453 block453.down,
   lowerRank 237565375 13035287 31455 13033486 boundary453 block453.down,
   lowerRank 237565663 13035308 31599 13033507 boundary453 block453.down,
   lowerRank 237566041 13035332 31788 13033531 boundary453 block453.down,
   lowerRank 237566473 13035363 32004 13033562 boundary453 block453.down,
   lowerRank 237567031 13035389 32283 13033588 boundary453 block453.down,
   lowerRank 237567499 13035413 32517 13033612 boundary453 block453.down,
   lowerRank 237567931 13035430 32733 13033629 boundary453 block453.down,
   lowerRank 237568237 13035445 32886 13033644 boundary453 block453.down,
   lowerRank 237568507 13035457 33021 13033656 boundary453 block453.down,
   lowerRank 237568723 13035473 33129 13033672 boundary453 block453.down,
   lowerRank 237569011 13035483 33273 13033682 boundary453 block453.down,
   lowerRank 237569191 13035498 33363 13033697 boundary453 block453.down,
   lowerRank 237569461 13035517 33498 13033716 boundary453 block453.down,
   lowerRank 237569803 13035532 33669 13033731 boundary453 block453.down,
   lowerRank 237570073 13035546 33804 13033745 boundary453 block453.down,
   lowerRank 237570325 13035566 33930 13033765 boundary453 block453.down,
   lowerRank 237570685 13035583 34110 13033782 boundary453 block453.down,
   lowerRank 237570991 13035596 34263 13033795 boundary453 block453.down,
   lowerRank 237571225 13035607 34380 13033806 boundary453 block453.down,
   lowerRank 237571423 13035614 34479 13033813 boundary453 block453.down,
   lowerRank 237571549 13035616 34542 13033815 boundary453 block453.down, trivial⟩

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lowerRank {start base : ℕ} {queries : List (ℕ × ℕ)} (arg n t f : ℕ)
    (anchor : Fc 24299 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 24299 ≤ arg := by decide) (upper : arg - 1 < 24299^2 := by decide)
    (count : f + 2700 - 1 = n := by decide) : n ≤ Nat.primeCounting' arg :=
  (point (arg := arg) (n := n) t f anchor ok row index pos lower upper count).ge


private def runEnd (start : ℕ) : List ℕ → ℕ
  | [] => start
  | _ :: tail => runEnd (start+262144) tail

private def runCount (base : ℕ) : List ℕ → ℕ
  | [] => base
  | next :: tail => runCount next tail

private def runChecks (start base : ℕ) : List ℕ → Bool
  | [] => true
  | next :: tail => validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail

private theorem certifiedRun {start base : ℕ} (stops : List ℕ) (anchor : Fc 24299 start = base)
    (checked : runChecks start base stops = true) : Fc 24299 (runEnd start stops) = runCount base stops := by
  induction stops generalizing start base with
  | nil => exact anchor
  | cons next tail ih =>
    change (validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail) = true at checked
    rw [Bool.and_eq_true] at checked
    have first : Checked start base [(262144,next)] := checked.1
    have nextBound : Fc 24299 (start+262144) = next :=
      boundary anchor first (List.mem_cons_self ..) rfl
    exact ih nextBound checked.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun0 : PLift (runChecks 119013376 13056615 [13083829,13110952,13138139,13165316,13192619,13219802,13246881,13274019] = true) := ⟨by decide +kernel⟩
theorem boundary8 : Fc 24299 121110528 = 13274019 := certifiedRun [13083829,13110952,13138139,13165316,13192619,13219802,13246881,13274019] boundary0 blockRun0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun8 : PLift (runChecks 121110528 13274019 [13301009,13328218,13355270,13382387,13409776,13436984,13464093,13491086] = true) := ⟨by decide +kernel⟩
theorem boundary16 : Fc 24299 123207680 = 13491086 := certifiedRun [13301009,13328218,13355270,13382387,13409776,13436984,13464093,13491086] boundary8 blockRun8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun16 : PLift (runChecks 123207680 13491086 [13518277,13545382,13572447,13599667,13626772,13653946,13680992,13708152] = true) := ⟨by decide +kernel⟩
theorem boundary24 : Fc 24299 125304832 = 13708152 := certifiedRun [13518277,13545382,13572447,13599667,13626772,13653946,13680992,13708152] boundary16 blockRun16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun24 : PLift (runChecks 125304832 13708152 [13735305,13762474] = true) := ⟨by decide +kernel⟩
theorem boundary26 : Fc 24299 125829120 = 13762474 := certifiedRun [13735305,13762474] boundary24 blockRun24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block26 : PLift (Checked 125829120 13762474 [(135563,13776319),(262144,13789462)]) := ⟨by decide +kernel⟩
theorem boundary27 : Fc 24299 126091264 = 13789462 := boundary boundary26 block26.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun27 : PLift (runChecks 126091264 13789462 [13816523,13843573,13870672,13897803,13924953,13951990,13979208,14006214] = true) := ⟨by decide +kernel⟩
theorem boundary35 : Fc 24299 128188416 = 14006214 := certifiedRun [13816523,13843573,13870672,13897803,13924953,13951990,13979208,14006214] boundary27 blockRun27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun35 : PLift (runChecks 128188416 14006214 [14033116,14060297,14087403,14114421,14141517,14168662,14195622,14222638] = true) := ⟨by decide +kernel⟩
theorem boundary43 : Fc 24299 130285568 = 14222638 := certifiedRun [14033116,14060297,14087403,14114421,14141517,14168662,14195622,14222638] boundary35 blockRun35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun43 : PLift (runChecks 130285568 14222638 [14249742,14276875,14303984,14331130,14358165,14384996,14411969,14438943] = true) := ⟨by decide +kernel⟩
theorem boundary51 : Fc 24299 132382720 = 14438943 := certifiedRun [14249742,14276875,14303984,14331130,14358165,14384996,14411969,14438943] boundary43 blockRun43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun51 : PLift (runChecks 132382720 14438943 [14466055,14493299] = true) := ⟨by decide +kernel⟩
theorem boundary53 : Fc 24299 132907008 = 14493299 := certifiedRun [14466055,14493299] boundary51 blockRun51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block53 : PLift (Checked 132907008 14493299 [(119994,14505678),(262144,14520299)]) := ⟨by decide +kernel⟩
theorem boundary54 : Fc 24299 133169152 = 14520299 := boundary boundary53 block53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun54 : PLift (runChecks 133169152 14520299 [14547098,14574111,14601167,14628144,14655245,14682294,14709128,14736119] = true) := ⟨by decide +kernel⟩
theorem boundary62 : Fc 24299 135266304 = 14736119 := certifiedRun [14547098,14574111,14601167,14628144,14655245,14682294,14709128,14736119] boundary54 blockRun54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun62 : PLift (runChecks 135266304 14736119 [14763027,14789875,14816904,14844065,14870933,14897896,14925007,14952116] = true) := ⟨by decide +kernel⟩
theorem boundary70 : Fc 24299 137363456 = 14952116 := certifiedRun [14763027,14789875,14816904,14844065,14870933,14897896,14925007,14952116] boundary62 blockRun62.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun70 : PLift (runChecks 137363456 14952116 [14979037,15006102,15032991,15060051,15086968,15114084,15141005,15167796] = true) := ⟨by decide +kernel⟩
theorem boundary78 : Fc 24299 139460608 = 15167796 := certifiedRun [14979037,15006102,15032991,15060051,15086968,15114084,15141005,15167796] boundary70 blockRun70.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun78 : PLift (runChecks 139460608 15167796 [15194758] = true) := ⟨by decide +kernel⟩
theorem boundary79 : Fc 24299 139722752 = 15194758 := certifiedRun [15194758] boundary78 blockRun78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block79 : PLift (Checked 139722752 15194758 [(233160,15218792),(262144,15221804)]) := ⟨by decide +kernel⟩
theorem boundary80 : Fc 24299 139984896 = 15221804 := boundary boundary79 block79.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun80 : PLift (runChecks 139984896 15221804 [15248801,15275711,15302753,15329679,15356626,15383519,15410478,15437386] = true) := ⟨by decide +kernel⟩
theorem boundary88 : Fc 24299 142082048 = 15437386 := certifiedRun [15248801,15275711,15302753,15329679,15356626,15383519,15410478,15437386] boundary80 blockRun80.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun88 : PLift (runChecks 142082048 15437386 [15464200,15490968,15517959,15544860,15571682,15598749,15625629,15652479] = true) := ⟨by decide +kernel⟩
theorem boundary96 : Fc 24299 144179200 = 15652479 := certifiedRun [15464200,15490968,15517959,15544860,15571682,15598749,15625629,15652479] boundary88 blockRun88.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun96 : PLift (runChecks 144179200 15652479 [15679546,15706379,15733428,15760173,15787082,15813981,15840994,15867920] = true) := ⟨by decide +kernel⟩
theorem boundary104 : Fc 24299 146276352 = 15867920 := certifiedRun [15679546,15706379,15733428,15760173,15787082,15813981,15840994,15867920] boundary96 blockRun96.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun104 : PLift (runChecks 146276352 15867920 [15894808] = true) := ⟨by decide +kernel⟩
theorem boundary105 : Fc 24299 146538496 = 15894808 := certifiedRun [15894808] boundary104 blockRun104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block105 : PLift (Checked 146538496 15894808 [(191999,15914422),(262144,15921639)]) := ⟨by decide +kernel⟩
theorem boundary106 : Fc 24299 146800640 = 15921639 := boundary boundary105 block105.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun106 : PLift (runChecks 146800640 15921639 [15948593,15975552,16002324,16029171,16056072,16082984,16109873,16136686] = true) := ⟨by decide +kernel⟩
theorem boundary114 : Fc 24299 148897792 = 16136686 := certifiedRun [15948593,15975552,16002324,16029171,16056072,16082984,16109873,16136686] boundary106 blockRun106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun114 : PLift (runChecks 148897792 16136686 [16163559,16190346,16217184,16244147,16271011,16297965,16324833,16351676] = true) := ⟨by decide +kernel⟩
theorem boundary122 : Fc 24299 150994944 = 16351676 := certifiedRun [16163559,16190346,16217184,16244147,16271011,16297965,16324833,16351676] boundary114 blockRun114.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun122 : PLift (runChecks 150994944 16351676 [16378467,16405266,16432099,16458763,16485733,16512672,16539488,16566346] = true) := ⟨by decide +kernel⟩
theorem boundary130 : Fc 24299 153092096 = 16566346 := certifiedRun [16378467,16405266,16432099,16458763,16485733,16512672,16539488,16566346] boundary122 blockRun122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block130 : PLift (Checked 153092096 16566346 [(246884,16591572),(262144,16593149)]) := ⟨by decide +kernel⟩
theorem boundary131 : Fc 24299 153354240 = 16593149 := boundary boundary130 block130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun131 : PLift (runChecks 153354240 16593149 [16620056,16646827,16673813,16700723,16727524,16754396,16781171,16807906] = true) := ⟨by decide +kernel⟩
theorem boundary139 : Fc 24299 155451392 = 16807906 := certifiedRun [16620056,16646827,16673813,16700723,16727524,16754396,16781171,16807906] boundary131 blockRun131.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun139 : PLift (runChecks 155451392 16807906 [16834639,16861449,16888347,16915179,16941909,16968758,16995587,17022268] = true) := ⟨by decide +kernel⟩
theorem boundary147 : Fc 24299 157548544 = 17022268 := certifiedRun [16834639,16861449,16888347,16915179,16941909,16968758,16995587,17022268] boundary139 blockRun139.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun147 : PLift (runChecks 157548544 17022268 [17049090,17075838,17102627,17129408,17156188,17183006,17209665,17236328] = true) := ⟨by decide +kernel⟩
theorem boundary155 : Fc 24299 159645696 = 17236328 := certifiedRun [17049090,17075838,17102627,17129408,17156188,17183006,17209665,17236328] boundary147 blockRun147.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block155 : PLift (Checked 159645696 17236328 [(126209,17249214),(262144,17263095)]) := ⟨by decide +kernel⟩
theorem boundary156 : Fc 24299 159907840 = 17263095 := boundary boundary155 block155.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun156 : PLift (runChecks 159907840 17263095 [17289833,17316732,17343441,17370083,17396841,17423613,17450335,17477232] = true) := ⟨by decide +kernel⟩
theorem boundary164 : Fc 24299 162004992 = 17477232 := certifiedRun [17289833,17316732,17343441,17370083,17396841,17423613,17450335,17477232] boundary156 blockRun156.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun164 : PLift (runChecks 162004992 17477232 [17503827,17530664,17557430,17584186,17611018,17637668,17664412,17691199] = true) := ⟨by decide +kernel⟩
theorem boundary172 : Fc 24299 164102144 = 17691199 := certifiedRun [17503827,17530664,17557430,17584186,17611018,17637668,17664412,17691199] boundary164 blockRun164.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun172 : PLift (runChecks 164102144 17691199 [17717837,17744541,17771445,17797996,17824650,17851423,17878117] = true) := ⟨by decide +kernel⟩
theorem boundary179 : Fc 24299 165937152 = 17878117 := certifiedRun [17717837,17744541,17771445,17797996,17824650,17851423,17878117] boundary172 blockRun172.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block179 : PLift (Checked 165937152 17878117 [(82352,17886443),(262144,17904748)]) := ⟨by decide +kernel⟩
theorem boundary180 : Fc 24299 166199296 = 17904748 := boundary boundary179 block179.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun180 : PLift (runChecks 166199296 17904748 [17931666,17958262,17984992,18011657,18038478,18065229,18091792,18118527] = true) := ⟨by decide +kernel⟩
theorem boundary188 : Fc 24299 168296448 = 18118527 := certifiedRun [17931666,17958262,17984992,18011657,18038478,18065229,18091792,18118527] boundary180 blockRun180.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun188 : PLift (runChecks 168296448 18118527 [18145171,18171935,18198524,18225169,18251992,18278633,18305400,18332159] = true) := ⟨by decide +kernel⟩
theorem boundary196 : Fc 24299 170393600 = 18332159 := certifiedRun [18145171,18171935,18198524,18225169,18251992,18278633,18305400,18332159] boundary188 blockRun188.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun196 : PLift (runChecks 170393600 18332159 [18358781,18385578,18412272,18438824,18465508,18492283] = true) := ⟨by decide +kernel⟩
theorem boundary202 : Fc 24299 171966464 = 18492283 := certifiedRun [18358781,18385578,18412272,18438824,18465508,18492283] boundary196 blockRun196.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block202 : PLift (Checked 171966464 18492283 [(106716,18503116),(262144,18519085)]) := ⟨by decide +kernel⟩
theorem boundary203 : Fc 24299 172228608 = 18519085 := boundary boundary202 block202.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun203 : PLift (runChecks 172228608 18519085 [18545676,18572239,18598986,18625682,18652289,18678884,18705448,18732002] = true) := ⟨by decide +kernel⟩
theorem boundary211 : Fc 24299 174325760 = 18732002 := certifiedRun [18545676,18572239,18598986,18625682,18652289,18678884,18705448,18732002] boundary203 blockRun203.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun211 : PLift (runChecks 174325760 18732002 [18758719,18785478,18812233,18838813,18865519,18892045,18918608,18945365] = true) := ⟨by decide +kernel⟩
theorem boundary219 : Fc 24299 176422912 = 18945365 := certifiedRun [18758719,18785478,18812233,18838813,18865519,18892045,18918608,18945365] boundary211 blockRun211.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun219 : PLift (runChecks 176422912 18945365 [18971999,18998630,19025325,19051906,19078586] = true) := ⟨by decide +kernel⟩
theorem boundary224 : Fc 24299 177733632 = 19078586 := certifiedRun [18971999,18998630,19025325,19051906,19078586] boundary219 blockRun219.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block224 : PLift (Checked 177733632 19078586 [(197941,19098645),(262144,19105180)]) := ⟨by decide +kernel⟩
theorem boundary225 : Fc 24299 177995776 = 19105180 := boundary boundary224 block224.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun225 : PLift (runChecks 177995776 19105180 [19131813,19158382,19185006,19211650,19238188,19264916,19291424,19317848] = true) := ⟨by decide +kernel⟩
theorem boundary233 : Fc 24299 180092928 = 19317848 := certifiedRun [19131813,19158382,19185006,19211650,19238188,19264916,19291424,19317848] boundary225 blockRun225.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun233 : PLift (runChecks 180092928 19317848 [19344376,19371041,19397742,19424327,19450835,19477611,19504184,19530750] = true) := ⟨by decide +kernel⟩
theorem boundary241 : Fc 24299 182190080 = 19530750 := certifiedRun [19344376,19371041,19397742,19424327,19450835,19477611,19504184,19530750] boundary233 blockRun233.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun241 : PLift (runChecks 182190080 19530750 [19557222,19583953,19610510,19637224,19663820] = true) := ⟨by decide +kernel⟩
theorem boundary246 : Fc 24299 183500800 = 19663820 := certifiedRun [19557222,19583953,19610510,19637224,19663820] boundary241 blockRun241.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block246 : PLift (Checked 183500800 19663820 [(88299,19672767),(262144,19690429)]) := ⟨by decide +kernel⟩
theorem boundary247 : Fc 24299 183762944 = 19690429 := boundary boundary246 block246.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun247 : PLift (runChecks 183762944 19690429 [19717026,19743496,19770047,19796553,19823119,19849665,19876138,19902633] = true) := ⟨by decide +kernel⟩
theorem boundary255 : Fc 24299 185860096 = 19902633 := certifiedRun [19717026,19743496,19770047,19796553,19823119,19849665,19876138,19902633] boundary247 blockRun247.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun255 : PLift (runChecks 185860096 19902633 [19929314,19955787,19982301,20008984,20035491,20062206,20088877,20115456] = true) := ⟨by decide +kernel⟩
theorem boundary263 : Fc 24299 187957248 = 20115456 := certifiedRun [19929314,19955787,19982301,20008984,20035491,20062206,20088877,20115456] boundary255 blockRun255.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun263 : PLift (runChecks 187957248 20115456 [20142008,20168673,20195204,20221912] = true) := ⟨by decide +kernel⟩
theorem boundary267 : Fc 24299 189005824 = 20221912 := certifiedRun [20142008,20168673,20195204,20221912] boundary263 blockRun263.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block267 : PLift (Checked 189005824 20221912 [(37434,20225767),(262144,20248588)]) := ⟨by decide +kernel⟩
theorem boundary268 : Fc 24299 189267968 = 20248588 := boundary boundary267 block267.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun268 : PLift (runChecks 189267968 20248588 [20275092,20301616,20328207,20354865,20381432,20407978,20434415,20461021] = true) := ⟨by decide +kernel⟩
theorem boundary276 : Fc 24299 191365120 = 20461021 := certifiedRun [20275092,20301616,20328207,20354865,20381432,20407978,20434415,20461021] boundary268 blockRun268.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun276 : PLift (runChecks 191365120 20461021 [20487570,20514070,20540582,20567029,20593526,20619987,20646421,20672956] = true) := ⟨by decide +kernel⟩
theorem boundary284 : Fc 24299 193462272 = 20672956 := certifiedRun [20487570,20514070,20540582,20567029,20593526,20619987,20646421,20672956] boundary276 blockRun276.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun284 : PLift (runChecks 193462272 20672956 [20699560,20726104,20752621] = true) := ⟨by decide +kernel⟩
theorem boundary287 : Fc 24299 194248704 = 20752621 := certifiedRun [20699560,20726104,20752621] boundary284 blockRun284.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block287 : PLift (Checked 194248704 20752621 [(48054,20757509),(262144,20779048)]) := ⟨by decide +kernel⟩
theorem boundary288 : Fc 24299 194510848 = 20779048 := boundary boundary287 block287.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun288 : PLift (runChecks 194510848 20779048 [20805608,20832014,20858397,20884907,20911423,20938029,20964606,20990918] = true) := ⟨by decide +kernel⟩
theorem boundary296 : Fc 24299 196608000 = 20990918 := certifiedRun [20805608,20832014,20858397,20884907,20911423,20938029,20964606,20990918] boundary288 blockRun288.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun296 : PLift (runChecks 196608000 20990918 [21017369,21043955,21070317,21097029,21123399,21149704,21176196,21202685] = true) := ⟨by decide +kernel⟩
theorem boundary304 : Fc 24299 198705152 = 21202685 := certifiedRun [21017369,21043955,21070317,21097029,21123399,21149704,21176196,21202685] boundary296 blockRun296.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun304 : PLift (runChecks 198705152 21202685 [21229275,21255759] = true) := ⟨by decide +kernel⟩
theorem boundary306 : Fc 24299 199229440 = 21255759 := certifiedRun [21229275,21255759] boundary304 blockRun304.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block306 : PLift (Checked 199229440 21255759 [(118867,21267696),(262144,21282092)]) := ⟨by decide +kernel⟩
theorem boundary307 : Fc 24299 199491584 = 21282092 := boundary boundary306 block306.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun307 : PLift (runChecks 199491584 21282092 [21308551,21335228,21361600,21388050,21414453,21441017,21467426,21493896] = true) := ⟨by decide +kernel⟩
theorem boundary315 : Fc 24299 201588736 = 21493896 := certifiedRun [21308551,21335228,21361600,21388050,21414453,21441017,21467426,21493896] boundary307 blockRun307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun315 : PLift (runChecks 201588736 21493896 [21520424,21546883,21573273,21599774,21626217,21652823,21679098,21705628] = true) := ⟨by decide +kernel⟩
theorem boundary323 : Fc 24299 203685888 = 21705628 := certifiedRun [21520424,21546883,21573273,21599774,21626217,21652823,21679098,21705628] boundary315 blockRun315.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun323 : PLift (runChecks 203685888 21705628 [21732019] = true) := ⟨by decide +kernel⟩
theorem boundary324 : Fc 24299 203948032 = 21732019 := certifiedRun [21732019] boundary323 blockRun323.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block324 : PLift (Checked 203948032 21732019 [(247051,21756878),(262144,21758413)]) := ⟨by decide +kernel⟩
theorem boundary325 : Fc 24299 204210176 = 21758413 := boundary boundary324 block324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun325 : PLift (runChecks 204210176 21758413 [21784865,21811162,21837682,21864088,21890594,21917026,21943453,21969802] = true) := ⟨by decide +kernel⟩
theorem boundary333 : Fc 24299 206307328 = 21969802 := certifiedRun [21784865,21811162,21837682,21864088,21890594,21917026,21943453,21969802] boundary325 blockRun325.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun333 : PLift (runChecks 206307328 21969802 [21996316,22022713,22049184,22075631,22102082,22128429,22154850,22181336] = true) := ⟨by decide +kernel⟩
theorem boundary341 : Fc 24299 208404480 = 22181336 := certifiedRun [21996316,22022713,22049184,22075631,22102082,22128429,22154850,22181336] boundary333 blockRun333.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun341 : PLift (runChecks 208404480 22181336 [22207802] = true) := ⟨by decide +kernel⟩
theorem boundary342 : Fc 24299 208666624 = 22207802 := certifiedRun [22207802] boundary341 blockRun341.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block342 : PLift (Checked 208666624 22207802 [(175688,22225521),(262144,22234182)]) := ⟨by decide +kernel⟩
theorem boundary343 : Fc 24299 208928768 = 22234182 := boundary boundary342 block342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun343 : PLift (runChecks 208928768 22234182 [22260547,22286934,22313219,22339562,22365878,22392343,22418755,22445265] = true) := ⟨by decide +kernel⟩
theorem boundary351 : Fc 24299 211025920 = 22445265 := certifiedRun [22260547,22286934,22313219,22339562,22365878,22392343,22418755,22445265] boundary343 blockRun343.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun351 : PLift (runChecks 211025920 22445265 [22471575,22497992,22524466,22550755,22577374,22603762,22630259,22656631] = true) := ⟨by decide +kernel⟩
theorem boundary359 : Fc 24299 213123072 = 22656631 := certifiedRun [22471575,22497992,22524466,22550755,22577374,22603762,22630259,22656631] boundary351 blockRun351.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block359 : PLift (Checked 213123072 22656631 [(171349,22673783),(262144,22682941)]) := ⟨by decide +kernel⟩
theorem boundary360 : Fc 24299 213385216 = 22682941 := boundary boundary359 block359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun360 : PLift (runChecks 213385216 22682941 [22709218,22735639,22762061,22788451,22814721,22841114,22867487,22893889] = true) := ⟨by decide +kernel⟩
theorem boundary368 : Fc 24299 215482368 = 22893889 := certifiedRun [22709218,22735639,22762061,22788451,22814721,22841114,22867487,22893889] boundary360 blockRun360.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun368 : PLift (runChecks 215482368 22893889 [22920203,22946554,22972863,22999192,23025416,23051836,23078404] = true) := ⟨by decide +kernel⟩
theorem boundary375 : Fc 24299 217317376 = 23078404 := certifiedRun [22920203,22946554,22972863,22999192,23025416,23051836,23078404] boundary368 blockRun368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block375 : PLift (Checked 217317376 23078404 [(235534,23101996),(262144,23104650)]) := ⟨by decide +kernel⟩
theorem boundary376 : Fc 24299 217579520 = 23104650 := boundary boundary375 block375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun376 : PLift (runChecks 217579520 23104650 [23130999,23157260,23183695,23209990,23236439,23262688,23289138,23315418] = true) := ⟨by decide +kernel⟩
theorem boundary384 : Fc 24299 219676672 = 23315418 := certifiedRun [23130999,23157260,23183695,23209990,23236439,23262688,23289138,23315418] boundary376 blockRun376.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun384 : PLift (runChecks 219676672 23315418 [23341822,23368047,23394555,23420928,23447230,23473616,23500102] = true) := ⟨by decide +kernel⟩
theorem boundary391 : Fc 24299 221511680 = 23500102 := certifiedRun [23341822,23368047,23394555,23420928,23447230,23473616,23500102] boundary384 blockRun384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block391 : PLift (Checked 221511680 23500102 [(109253,23511079),(262144,23526522)]) := ⟨by decide +kernel⟩
theorem boundary392 : Fc 24299 221773824 = 23526522 := boundary boundary391 block391.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun392 : PLift (runChecks 221773824 23526522 [23552702,23579070,23605352,23631609,23657915,23684307,23710525,23737016] = true) := ⟨by decide +kernel⟩
theorem boundary400 : Fc 24299 223870976 = 23737016 := certifiedRun [23552702,23579070,23605352,23631609,23657915,23684307,23710525,23737016] boundary392 blockRun392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun400 : PLift (runChecks 223870976 23737016 [23763327,23789557,23815892,23842272,23868430,23894761] = true) := ⟨by decide +kernel⟩
theorem boundary406 : Fc 24299 225443840 = 23894761 := certifiedRun [23763327,23789557,23815892,23842272,23868430,23894761] boundary400 blockRun400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block406 : PLift (Checked 225443840 23894761 [(63382,23901207),(262144,23921162)]) := ⟨by decide +kernel⟩
theorem boundary407 : Fc 24299 225705984 = 23921162 := boundary boundary406 block406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun407 : PLift (runChecks 225705984 23921162 [23947457,23973741,24000007,24026276,24052695,24078927,24105191,24131580] = true) := ⟨by decide +kernel⟩
theorem boundary415 : Fc 24299 227803136 = 24131580 := certifiedRun [23947457,23973741,24000007,24026276,24052695,24078927,24105191,24131580] boundary407 blockRun407.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun415 : PLift (runChecks 227803136 24131580 [24157938,24184416,24210584,24236814,24263064] = true) := ⟨by decide +kernel⟩
theorem boundary420 : Fc 24299 229113856 = 24263064 := certifiedRun [24157938,24184416,24210584,24236814,24263064] boundary415 blockRun415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block420 : PLift (Checked 229113856 24263064 [(99582,24272983),(262144,24289322)]) := ⟨by decide +kernel⟩
theorem boundary421 : Fc 24299 229376000 = 24289322 := boundary boundary420 block420.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun421 : PLift (runChecks 229376000 24289322 [24315613,24341876,24368111,24394424,24420672,24446934,24473182,24499588] = true) := ⟨by decide +kernel⟩
theorem boundary429 : Fc 24299 231473152 = 24499588 := certifiedRun [24315613,24341876,24368111,24394424,24420672,24446934,24473182,24499588] boundary421 blockRun421.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun429 : PLift (runChecks 231473152 24499588 [24525888,24552253,24578461,24604715] = true) := ⟨by decide +kernel⟩
theorem boundary433 : Fc 24299 232521728 = 24604715 := certifiedRun [24525888,24552253,24578461,24604715] boundary429 blockRun429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block433 : PLift (Checked 232521728 24604715 [(223582,24627086),(262144,24630940)]) := ⟨by decide +kernel⟩
theorem boundary434 : Fc 24299 232783872 = 24630940 := boundary boundary433 block433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun434 : PLift (runChecks 232783872 24630940 [24657283,24683598,24709838,24736182,24762461,24788739,24814889,24841112] = true) := ⟨by decide +kernel⟩
theorem boundary442 : Fc 24299 234881024 = 24841112 := certifiedRun [24657283,24683598,24709838,24736182,24762461,24788739,24814889,24841112] boundary434 blockRun434.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun442 : PLift (runChecks 234881024 24841112 [24867430,24893691,24919973,24946207] = true) := ⟨by decide +kernel⟩
theorem boundary446 : Fc 24299 235929600 = 24946207 := certifiedRun [24867430,24893691,24919973,24946207] boundary442 blockRun442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block446 : PLift (Checked 235929600 24946207 [(179688,24964243),(262144,24972427)]) := ⟨by decide +kernel⟩
theorem boundary447 : Fc 24299 236191744 = 24972427 := boundary boundary446 block446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun447 : PLift (runChecks 236191744 24972427 [24998607,25024865,25050975,25077195,25103388,25129480,25155852,25182110] = true) := ⟨by decide +kernel⟩
theorem boundary455 : Fc 24299 238288896 = 25182110 := certifiedRun [24998607,25024865,25050975,25077195,25103388,25129480,25155852,25182110] boundary447 blockRun447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun455 : PLift (runChecks 238288896 25182110 [25208377,25234641,25261034] = true) := ⟨by decide +kernel⟩
theorem boundary458 : Fc 24299 239075328 = 25261034 := certifiedRun [25208377,25234641,25261034] boundary455 blockRun455.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block458 : PLift (Checked 239075328 25261034 [(236952,25284713),(262144,25287207)]) := ⟨by decide +kernel⟩
theorem boundary459 : Fc 24299 239337472 = 25287207 := boundary boundary458 block458.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun459 : PLift (runChecks 239337472 25287207 [25313551,25339888,25366188,25392289,25418569,25444753,25470942,25497122] = true) := ⟨by decide +kernel⟩
theorem boundary467 : Fc 24299 241434624 = 25497122 := certifiedRun [25313551,25339888,25366188,25392289,25418569,25444753,25470942,25497122] boundary459 blockRun459.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun467 : PLift (runChecks 241434624 25497122 [25523388,25549554,25575869] = true) := ⟨by decide +kernel⟩
theorem boundary470 : Fc 24299 242221056 = 25575869 := certifiedRun [25523388,25549554,25575869] boundary467 blockRun467.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block470 : PLift (Checked 242221056 25575869 [(135689,25589415),(262144,25602027)]) := ⟨by decide +kernel⟩
theorem boundary471 : Fc 24299 242483200 = 25602027 := boundary boundary470 block470.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun471 : PLift (runChecks 242483200 25602027 [25628262,25654529,25680729,25706832,25733064,25759273,25785419,25811591] = true) := ⟨by decide +kernel⟩
theorem boundary479 : Fc 24299 244580352 = 25811591 := certifiedRun [25628262,25654529,25680729,25706832,25733064,25759273,25785419,25811591] boundary471 blockRun471.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun479 : PLift (runChecks 244580352 25811591 [25837816,25864161] = true) := ⟨by decide +kernel⟩
theorem boundary481 : Fc 24299 245104640 = 25864161 := certifiedRun [25837816,25864161] boundary479 blockRun479.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block481 : PLift (Checked 245104640 25864161 [(146774,25878765),(262144,25890298)]) := ⟨by decide +kernel⟩
theorem boundary482 : Fc 24299 245366784 = 25890298 := boundary boundary481 block481.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun482 : PLift (runChecks 245366784 25890298 [25916526,25942675,25968937,25995054,26021206,26047447,26073615,26099798] = true) := ⟨by decide +kernel⟩
theorem boundary490 : Fc 24299 247463936 = 26099798 := certifiedRun [25916526,25942675,25968937,25995054,26021206,26047447,26073615,26099798] boundary482 blockRun482.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun490 : PLift (runChecks 247463936 26099798 [26126116,26152354] = true) := ⟨by decide +kernel⟩
theorem boundary492 : Fc 24299 247988224 = 26152354 := certifiedRun [26126116,26152354] boundary490 blockRun490.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block492 : PLift (Checked 247988224 26152354 [(12015,26153554),(262144,26178507)]) := ⟨by decide +kernel⟩
theorem boundary493 : Fc 24299 248250368 = 26178507 := boundary boundary492 block492.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun493 : PLift (runChecks 248250368 26178507 [26204695,26230957,26257037,26283302,26309352,26335581,26361602,26387880] = true) := ⟨by decide +kernel⟩
theorem boundary501 : Fc 24299 250347520 = 26387880 := certifiedRun [26204695,26230957,26257037,26283302,26309352,26335581,26361602,26387880] boundary493 blockRun493.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun501 : PLift (runChecks 250347520 26387880 [26413971] = true) := ⟨by decide +kernel⟩
theorem boundary502 : Fc 24299 250609664 = 26413971 := certifiedRun [26413971] boundary501 blockRun501.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block502 : PLift (Checked 250609664 26413971 [(1070,26414070),(262144,26439928)]) := ⟨by decide +kernel⟩
theorem boundary503 : Fc 24299 250871808 = 26439928 := boundary boundary502 block502.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun503 : PLift (runChecks 250871808 26439928 [26466117,26492212,26518322,26544602,26570684,26596786,26622803,26648991] = true) := ⟨by decide +kernel⟩
theorem boundary511 : Fc 24299 252968960 = 26648991 := certifiedRun [26466117,26492212,26518322,26544602,26570684,26596786,26622803,26648991] boundary503 blockRun503.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block511 : PLift (Checked 252968960 26648991 [(116676,26660685),(262144,26675194)]) := ⟨by decide +kernel⟩
theorem boundary512 : Fc 24299 253231104 = 26675194 := boundary boundary511 block511.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun512 : PLift (runChecks 253231104 26675194 [26701385,26727414,26753589,26779755,26805908,26832168,26858140,26884254] = true) := ⟨by decide +kernel⟩
theorem boundary520 : Fc 24299 255328256 = 26884254 := certifiedRun [26701385,26727414,26753589,26779755,26805908,26832168,26858140,26884254] boundary512 blockRun512.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block520 : PLift (Checked 255328256 26884254 [(100223,26894137),(262144,26910169)]) := ⟨by decide +kernel⟩
theorem boundary521 : Fc 24299 255590400 = 26910169 := boundary boundary520 block520.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun521 : PLift (runChecks 255590400 26910169 [26936285,26962521,26988715,27014811,27040931,27066944,27093048] = true) := ⟨by decide +kernel⟩
theorem boundary528 : Fc 24299 257425408 = 27093048 := certifiedRun [26936285,26962521,26988715,27014811,27040931,27066944,27093048] boundary521 blockRun521.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block528 : PLift (Checked 257425408 27093048 [(220865,27115014),(262144,27119153)]) := ⟨by decide +kernel⟩
theorem boundary529 : Fc 24299 257687552 = 27119153 := boundary boundary528 block528.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun529 : PLift (runChecks 257687552 27119153 [27145251,27171499,27197726,27223884,27250104,27276202,27302348] = true) := ⟨by decide +kernel⟩
theorem boundary536 : Fc 24299 259522560 = 27302348 := certifiedRun [27145251,27171499,27197726,27223884,27250104,27276202,27302348] boundary529 blockRun529.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block536 : PLift (Checked 259522560 27302348 [(222044,27324475),(262144,27328490)]) := ⟨by decide +kernel⟩
theorem boundary537 : Fc 24299 259784704 = 27328490 := boundary boundary536 block536.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun537 : PLift (runChecks 259784704 27328490 [27354660,27380684,27406721,27432811,27458939,27485079,27511288] = true) := ⟨by decide +kernel⟩
theorem boundary544 : Fc 24299 261619712 = 27511288 := certifiedRun [27354660,27380684,27406721,27432811,27458939,27485079,27511288] boundary537 blockRun537.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block544 : PLift (Checked 261619712 27511288 [(114772,27522776),(262144,27537335)]) := ⟨by decide +kernel⟩
theorem boundary545 : Fc 24299 261881856 = 27537335 := boundary boundary544 block544.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun545 : PLift (runChecks 261881856 27537335 [27563447,27589571,27615716,27641682,27667820,27694046] = true) := ⟨by decide +kernel⟩
theorem boundary551 : Fc 24299 263454720 = 27694046 := certifiedRun [27563447,27589571,27615716,27641682,27667820,27694046] boundary545 blockRun545.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block551 : PLift (Checked 263454720 27694046 [(163623,27710246),(262144,27720146)]) := ⟨by decide +kernel⟩
theorem boundary552 : Fc 24299 263716864 = 27720146 := boundary boundary551 block551.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun552 : PLift (runChecks 263716864 27720146 [27746287,27772459,27798567,27824598,27850861,27876901] = true) := ⟨by decide +kernel⟩
theorem boundary558 : Fc 24299 265289728 = 27876901 := certifiedRun [27746287,27772459,27798567,27824598,27850861,27876901] boundary552 blockRun552.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block558 : PLift (Checked 265289728 27876901 [(109580,27887712),(262144,27902869)]) := ⟨by decide +kernel⟩
theorem boundary559 : Fc 24299 265551872 = 27902869 := boundary boundary558 block558.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun559 : PLift (runChecks 265551872 27902869 [27928973,27955103,27981150,28007280,28033300] = true) := ⟨by decide +kernel⟩
theorem boundary564 : Fc 24299 266862592 = 28033300 := certifiedRun [27928973,27955103,27981150,28007280,28033300] boundary559 blockRun559.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block564 : PLift (Checked 266862592 28033300 [(222643,28055513),(262144,28059398)]) := ⟨by decide +kernel⟩
theorem boundary565 : Fc 24299 267124736 = 28059398 := boundary boundary564 block564.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun565 : PLift (runChecks 267124736 28059398 [28085502,28111741,28137771,28163971,28190051] = true) := ⟨by decide +kernel⟩
theorem boundary570 : Fc 24299 268435456 = 28190051 := certifiedRun [28085502,28111741,28137771,28163971,28190051] boundary565 blockRun565.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block570 : PLift (Checked 268435456 28190051 [(243889,28214366),(262144,28216123)]) := ⟨by decide +kernel⟩
theorem boundary571 : Fc 24299 268697600 = 28216123 := boundary boundary570 block570.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun571 : PLift (runChecks 268697600 28216123 [28242262,28268230,28294287,28320488,28346480] = true) := ⟨by decide +kernel⟩
theorem boundary576 : Fc 24299 270008320 = 28346480 := certifiedRun [28242262,28268230,28294287,28320488,28346480] boundary571 blockRun571.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block576 : PLift (Checked 270008320 28346480 [(180128,28364383),(262144,28372560)]) := ⟨by decide +kernel⟩
theorem boundary577 : Fc 24299 270270464 = 28372560 := boundary boundary576 block576.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun577 : PLift (runChecks 270270464 28372560 [28398697,28424702,28450697,28476711,28502773] = true) := ⟨by decide +kernel⟩
theorem boundary582 : Fc 24299 271581184 = 28502773 := certifiedRun [28398697,28424702,28450697,28476711,28502773] boundary577 blockRun577.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block582 : PLift (Checked 271581184 28502773 [(32426,28505927),(262144,28528756)]) := ⟨by decide +kernel⟩
theorem boundary583 : Fc 24299 271843328 = 28528756 := boundary boundary582 block582.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun583 : PLift (runChecks 271843328 28528756 [28554812,28580766,28606880,28632992] = true) := ⟨by decide +kernel⟩
theorem boundary587 : Fc 24299 272891904 = 28632992 := certifiedRun [28554812,28580766,28606880,28632992] boundary583 blockRun583.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block587 : PLift (Checked 272891904 28632992 [(66374,28639563),(262144,28658998)]) := ⟨by decide +kernel⟩
theorem boundary588 : Fc 24299 273154048 = 28658998 := boundary boundary587 block587.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun588 : PLift (runChecks 273154048 28658998 [28684945,28711194,28737254,28763340] = true) := ⟨by decide +kernel⟩
theorem boundary592 : Fc 24299 274202624 = 28763340 := certifiedRun [28684945,28711194,28737254,28763340] boundary588 blockRun588.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block592 : PLift (Checked 274202624 28763340 [(25196,28765887),(262144,28789393)]) := ⟨by decide +kernel⟩
theorem boundary593 : Fc 24299 274464768 = 28789393 := boundary boundary592 block592.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun593 : PLift (runChecks 274464768 28789393 [28815456,28841572,28867720] = true) := ⟨by decide +kernel⟩
theorem boundary596 : Fc 24299 275251200 = 28867720 := certifiedRun [28815456,28841572,28867720] boundary593 blockRun593.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block596 : PLift (Checked 275251200 28867720 [(176698,28885377),(262144,28893859)]) := ⟨by decide +kernel⟩
theorem boundary597 : Fc 24299 275513344 = 28893859 := boundary boundary596 block596.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun597 : PLift (runChecks 275513344 28893859 [28919875,28945992,28972080,28998242] = true) := ⟨by decide +kernel⟩
theorem boundary601 : Fc 24299 276561920 = 28998242 := certifiedRun [28919875,28945992,28972080,28998242] boundary597 blockRun597.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block601 : PLift (Checked 276561920 28998242 [(1133,28998344),(262144,29024290)]) := ⟨by decide +kernel⟩
theorem boundary602 : Fc 24299 276824064 = 29024290 := boundary boundary601 block601.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun602 : PLift (runChecks 276824064 29024290 [29050328,29076196,29102364] = true) := ⟨by decide +kernel⟩
theorem boundary605 : Fc 24299 277610496 = 29102364 := certifiedRun [29050328,29076196,29102364] boundary602 blockRun602.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block605 : PLift (Checked 277610496 29102364 [(25743,29104943),(262144,29128314)]) := ⟨by decide +kernel⟩
theorem boundary606 : Fc 24299 277872640 = 29128314 := boundary boundary605 block605.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun606 : PLift (runChecks 277872640 29128314 [29154328,29180367] = true) := ⟨by decide +kernel⟩
theorem boundary608 : Fc 24299 278396928 = 29180367 := certifiedRun [29154328,29180367] boundary606 blockRun606.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block608 : PLift (Checked 278396928 29180367 [(252002,29205405),(262144,29206428)]) := ⟨by decide +kernel⟩
theorem boundary609 : Fc 24299 278659072 = 29206428 := boundary boundary608 block608.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun609 : PLift (runChecks 278659072 29206428 [29232368,29258483,29284526] = true) := ⟨by decide +kernel⟩
theorem boundary612 : Fc 24299 279445504 = 29284526 := certifiedRun [29232368,29258483,29284526] boundary609 blockRun609.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block612 : PLift (Checked 279445504 29284526 [(157815,29300099),(262144,29310462)]) := ⟨by decide +kernel⟩
theorem boundary613 : Fc 24299 279707648 = 29310462 := boundary boundary612 block612.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun613 : PLift (runChecks 279707648 29310462 [29336480,29362519,29388517] = true) := ⟨by decide +kernel⟩
theorem boundary616 : Fc 24299 280494080 = 29388517 := certifiedRun [29336480,29362519,29388517] boundary613 blockRun613.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block616 : PLift (Checked 280494080 29388517 [(8832,29389371),(262144,29414419)]) := ⟨by decide +kernel⟩
theorem boundary617 : Fc 24299 280756224 = 29414419 := boundary boundary616 block616.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun617 : PLift (runChecks 280756224 29414419 [29440594,29466708] = true) := ⟨by decide +kernel⟩
theorem boundary619 : Fc 24299 281280512 = 29466708 := certifiedRun [29440594,29466708] boundary617 blockRun617.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block619 : PLift (Checked 281280512 29466708 [(70484,29473681),(262144,29492684)]) := ⟨by decide +kernel⟩
theorem boundary620 : Fc 24299 281542656 = 29492684 := boundary boundary619 block619.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun620 : PLift (runChecks 281542656 29492684 [29518640,29544723] = true) := ⟨by decide +kernel⟩
theorem boundary622 : Fc 24299 282066944 = 29544723 := certifiedRun [29518640,29544723] boundary620 blockRun620.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block622 : PLift (Checked 282066944 29544723 [(84997,29553093),(262144,29570636)]) := ⟨by decide +kernel⟩
theorem boundary623 : Fc 24299 282329088 = 29570636 := boundary boundary622 block622.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun623 : PLift (runChecks 282329088 29570636 [29596712,29622647] = true) := ⟨by decide +kernel⟩
theorem boundary625 : Fc 24299 282853376 = 29622647 := certifiedRun [29596712,29622647] boundary623 blockRun623.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block625 : PLift (Checked 282853376 29622647 [(52979,29627940),(262144,29648694)]) := ⟨by decide +kernel⟩
theorem boundary626 : Fc 24299 283115520 = 29648694 := boundary boundary625 block625.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun626 : PLift (runChecks 283115520 29648694 [29674733] = true) := ⟨by decide +kernel⟩
theorem boundary627 : Fc 24299 283377664 = 29674733 := certifiedRun [29674733] boundary626 blockRun626.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block627 : PLift (Checked 283377664 29674733 [(239737,29698465),(262144,29700675)]) := ⟨by decide +kernel⟩
theorem boundary628 : Fc 24299 283639808 = 29700675 := boundary boundary627 block627.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun628 : PLift (runChecks 283639808 29700675 [29726736,29752806] = true) := ⟨by decide +kernel⟩
theorem boundary630 : Fc 24299 284164096 = 29752806 := certifiedRun [29726736,29752806] boundary628 blockRun628.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block630 : PLift (Checked 284164096 29752806 [(123293,29765027),(262144,29778723)]) := ⟨by decide +kernel⟩
theorem boundary631 : Fc 24299 284426240 = 29778723 := boundary boundary630 block630.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun631 : PLift (runChecks 284426240 29778723 [29804764] = true) := ⟨by decide +kernel⟩
theorem boundary632 : Fc 24299 284688384 = 29804764 := certifiedRun [29804764] boundary631 blockRun631.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block632 : PLift (Checked 284688384 29804764 [(231344,29827687),(262144,29830682)]) := ⟨by decide +kernel⟩
theorem boundary633 : Fc 24299 284950528 = 29830682 := boundary boundary632 block632.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun633 : PLift (runChecks 284950528 29830682 [29856702,29882651] = true) := ⟨by decide +kernel⟩
theorem boundary635 : Fc 24299 285474816 = 29882651 := certifiedRun [29856702,29882651] boundary633 blockRun633.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block635 : PLift (Checked 285474816 29882651 [(40182,29886667),(262144,29908605)]) := ⟨by decide +kernel⟩
theorem boundary636 : Fc 24299 285736960 = 29908605 := boundary boundary635 block635.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun636 : PLift (runChecks 285736960 29908605 [29934614] = true) := ⟨by decide +kernel⟩
theorem boundary637 : Fc 24299 285999104 = 29934614 := certifiedRun [29934614] boundary636 blockRun636.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block637 : PLift (Checked 285999104 29934614 [(76204,29942196),(262144,29960709)]) := ⟨by decide +kernel⟩
theorem boundary638 : Fc 24299 286261248 = 29960709 := boundary boundary637 block637.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun638 : PLift (runChecks 286261248 29960709 [29986734] = true) := ⟨by decide +kernel⟩
theorem boundary639 : Fc 24299 286523392 = 29986734 := certifiedRun [29986734] boundary638 blockRun638.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block639 : PLift (Checked 286523392 29986734 [(79441,29994626),(262144,30012798)]) := ⟨by decide +kernel⟩
theorem boundary640 : Fc 24299 286785536 = 30012798 := boundary boundary639 block639.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun640 : PLift (runChecks 286785536 30012798 [30038743] = true) := ⟨by decide +kernel⟩
theorem boundary641 : Fc 24299 287047680 = 30038743 := certifiedRun [30038743] boundary640 blockRun640.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block641 : PLift (Checked 287047680 30038743 [(53238,30044017),(262144,30064613)]) := ⟨by decide +kernel⟩
theorem boundary642 : Fc 24299 287309824 = 30064613 := boundary boundary641 block641.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block642 : PLift (Checked 287309824 30064613 [(260309,30090542),(262144,30090709)]) := ⟨by decide +kernel⟩
theorem boundary643 : Fc 24299 287571968 = 30090709 := boundary boundary642 block642.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun643 : PLift (runChecks 287571968 30090709 [30116681] = true) := ⟨by decide +kernel⟩
theorem boundary644 : Fc 24299 287834112 = 30116681 := certifiedRun [30116681] boundary643 blockRun643.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block644 : PLift (Checked 287834112 30116681 [(178008,30134303),(262144,30142601)]) := ⟨by decide +kernel⟩
theorem boundary645 : Fc 24299 288096256 = 30142601 := boundary boundary644 block644.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun645 : PLift (runChecks 288096256 30142601 [30168701] = true) := ⟨by decide +kernel⟩
theorem boundary646 : Fc 24299 288358400 = 30168701 := certifiedRun [30168701] boundary645 blockRun645.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block646 : PLift (Checked 288358400 30168701 [(69450,30175660),(262144,30194727)]) := ⟨by decide +kernel⟩
theorem boundary647 : Fc 24299 288620544 = 30194727 := boundary boundary646 block646.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block647 : PLift (Checked 288620544 30194727 [(200197,30214549),(262144,30220718)]) := ⟨by decide +kernel⟩
theorem boundary648 : Fc 24299 288882688 = 30220718 := boundary boundary647 block647.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun648 : PLift (runChecks 288882688 30220718 [30246635] = true) := ⟨by decide +kernel⟩
theorem boundary649 : Fc 24299 289144832 = 30246635 := certifiedRun [30246635] boundary648 blockRun648.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block649 : PLift (Checked 289144832 30246635 [(45355,30251138),(262144,30272568)]) := ⟨by decide +kernel⟩
theorem boundary650 : Fc 24299 289406976 = 30272568 := boundary boundary649 block649.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block650 : PLift (Checked 289406976 30272568 [(130806,30285550),(262144,30298665)]) := ⟨by decide +kernel⟩
theorem boundary651 : Fc 24299 289669120 = 30298665 := boundary boundary650 block650.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block651 : PLift (Checked 289669120 30298665 [(195576,30318035),(262144,30324645)]) := ⟨by decide +kernel⟩
theorem boundary652 : Fc 24299 289931264 = 30324645 := boundary boundary651 block651.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block652 : PLift (Checked 289931264 30324645 [(242040,30348660),(262144,30350612)]) := ⟨by decide +kernel⟩
theorem boundary653 : Fc 24299 290193408 = 30350612 := boundary boundary652 block652.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def blockRun653 : PLift (runChecks 290193408 30350612 [30376631] = true) := ⟨by decide +kernel⟩
theorem boundary654 : Fc 24299 290455552 = 30376631 := certifiedRun [30376631] boundary653 blockRun653.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block654 : PLift (Checked 290455552 30376631 [(8689,30377467),(262144,30402498)]) := ⟨by decide +kernel⟩
theorem boundary655 : Fc 24299 290717696 = 30402498 := boundary boundary654 block654.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block655 : PLift (Checked 290717696 30402498 [(20212,30404500),(262144,30428508)]) := ⟨by decide +kernel⟩
theorem boundary656 : Fc 24299 290979840 = 30428508 := boundary boundary655 block655.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block656 : PLift (Checked 290979840 30428508 [(14881,30429969),(256837,30454006),(262144,30454533)]) := ⟨by decide +kernel⟩
theorem boundary657 : Fc 24299 291241984 = 30454533 := boundary boundary656 block656.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block657 : PLift (Checked 291241984 30454533 [(223044,30476726),(262144,30480639)]) := ⟨by decide +kernel⟩
theorem boundary658 : Fc 24299 291504128 = 30480639 := boundary boundary657 block657.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block658 : PLift (Checked 291504128 30480639 [(176740,30498131),(262144,30506711)]) := ⟨by decide +kernel⟩
theorem boundary659 : Fc 24299 291766272 = 30506711 := boundary boundary658 block658.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block659 : PLift (Checked 291766272 30506711 [(117944,30518374),(262144,30532631)]) := ⟨by decide +kernel⟩
theorem boundary660 : Fc 24299 292028416 = 30532631 := boundary boundary659 block659.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block660 : PLift (Checked 292028416 30532631 [(48108,30537352),(228399,30555131),(262144,30558459)]) := ⟨by decide +kernel⟩
theorem boundary661 : Fc 24299 292290560 = 30558459 := boundary boundary660 block660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block661 : PLift (Checked 292290560 30558459 [(135156,30571848),(262144,30584422)]) := ⟨by decide +kernel⟩
theorem boundary662 : Fc 24299 292552704 = 30584422 := boundary boundary661 block661.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block662 : PLift (Checked 292552704 30584422 [(31823,30587529),(180793,30602318),(262144,30610435)]) := ⟨by decide +kernel⟩
theorem boundary663 : Fc 24299 292814848 = 30610435 := boundary boundary662 block662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block663 : PLift (Checked 292814848 30610435 [(59144,30616324),(192201,30629346),(262144,30636199)]) := ⟨by decide +kernel⟩
theorem boundary664 : Fc 24299 293076992 = 30636199 := boundary boundary663 block663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block664 : PLift (Checked 293076992 30636199 [(53766,30641596),(170141,30653099),(262144,30662321)]) := ⟨by decide +kernel⟩
theorem boundary665 : Fc 24299 293339136 = 30662321 := boundary boundary664 block664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block665 : PLift (Checked 293339136 30662321 [(17276,30664036),(121177,30674284),(218533,30683892),(262144,30688210)]) := ⟨by decide +kernel⟩
theorem boundary666 : Fc 24299 293601280 = 30688210 := boundary boundary665 block665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block666 : PLift (Checked 293601280 30688210 [(47665,30692879),(133042,30701398),(213972,30709435),(262144,30714176)]) := ⟨by decide +kernel⟩
theorem boundary667 : Fc 24299 293863424 = 30714176 := boundary boundary666 block666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block667 : PLift (Checked 293863424 30714176 [(28180,30716984),(99895,30724084),(167345,30730682),(230026,30736865),(262144,30739969)]) := ⟨by decide +kernel⟩
theorem boundary668 : Fc 24299 294125568 = 30739969 := boundary boundary667 block667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block668 : PLift (Checked 294125568 30739969 [(26621,30742698),(82034,30748192),(134227,30753342),(183152,30758108),(228429,30762536),(262144,30765890)]) := ⟨by decide +kernel⟩
theorem boundary669 : Fc 24299 294387712 = 30765890 := boundary boundary668 block668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block669 : PLift (Checked 294387712 30765890 [(8351,30766708),(47985,30770675),(85672,30774443),(121468,30778070),(155924,30781455),(188082,30784642),(218358,30787719),(247590,30790603),(262144,30792023)]) := ⟨by decide +kernel⟩
theorem boundary670 : Fc 24299 294649856 = 30792023 := boundary boundary669 block669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block670 : PLift (Checked 294649856 30792023 [(12844,30793343),(38874,30795881),(62985,30798297),(85937,30800583),(107654,30802726),(128012,30804737),(147117,30806635),(165148,30808386),(181782,30810050),(197590,30811624),(212543,30813108),(226641,30814507),(239932,30815833),(252529,30817061),(262144,30818062)]) := ⟨by decide +kernel⟩
theorem boundary671 : Fc 24299 294912000 = 30818062 := boundary boundary670 block670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def block671 : PLift (Checked 294912000 30818062 [(2051,30818261),(13451,30819410),(24366,30820520),(34911,30821555),(44744,30822532),(54025,30823457),(62813,30824325),(71059,30825135),(78754,30825918),(86192,30826663),(93270,30827387),(100148,30828048),(106427,30828672),(112355,30829238),(117732,30829788),(122957,30830304),(127859,30830792),(132495,30831254),(136884,30831699),(141112,30832083),(144760,30832442),(148170,30832804),(151609,30833126),(154668,30833435),(157604,30833726),(160368,30834002),(162990,30834242),(165270,30834477),(167503,30834698),(169602,30834922),(171730,30835130),(173706,30835328),(175587,30835522),(177430,30835697),(179093,30835853),(180575,30836002),(181990,30836145),(183349,30836282),(184650,30836410),(185866,30836525),(186959,30836626),(187918,30836717),(188783,30836808),(189647,30836901),(190531,30836993),(191405,30837086),(192288,30837175),(193134,30837264),(193979,30837351),(194806,30837428),(195537,30837506),(196278,30837589),(197067,30837666),(197798,30837738),(198482,30837803),(199100,30837863),(199670,30837922),(200230,30837969),(200677,30838016),(201123,30838060),(201541,30838106),(201978,30838148),(202377,30838182),(202700,30838213),(202995,30838242),(203270,30838266),(203498,30838289),(203717,30838313),(203945,30838333),(204135,30838354),(204334,30838369),(204477,30838385),(204629,30838401),(204781,30838418),(204942,30838434),(205094,30838448),(205227,30838462),(205360,30838477),(205503,30838493),(205655,30838511),(205826,30838529),(205997,30838542),(206120,30838551),(206206,30838558),(206272,30838567),(206358,30838580),(206481,30838589),(206567,30838598),(206652,30838602),(206690,30838605),(206719,30838608),(206747,30838610),(206766,30838611),(262144,30844105)]) := ⟨by decide +kernel⟩
theorem boundary672 : Fc 24299 295174144 = 30844105 := boundary boundary671 block671.down

open W854.Forward
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values19 : List ℕ := [13779019,14508378,15221492,15917122,16594272,17251914,17889143,18505816,19101345,19675467,20228467,20760209,21270396,21759578,22228221,22676483,23104696,23513779,23903907,24275683,24629786,24966943,25287413,25592115,25881465,26156254,26416770,26663385,26896837,27117714,27327175,27525476,27712946,27890412,28058213,28217066,28367083,28508627,28642263,28768587,28888077,29001044,29107643,29208105,29302799,29392071,29476381,29555793,29630640,29701165,29767727,29830387,29889367,29944896,29997326,30046717,30093242,30137003,30178360,30217249,30253838,30288250,30320735,30351360,30380167,30407200,30432669,30456706,30479426,30500831,30521074,30540052,30557831,30574548,30590229,30605018,30619024,30632046,30644296,30655799,30666736,30676984,30686592,30695579,30704098,30712135,30719684,30726784,30733382,30739565,30745398,30750892,30756042,30760808,30765236,30769408,30773375,30777143,30780770,30784155,30787342,30790419,30793303,30796043,30798581,30800997,30803283,30805426,30807437,30809335,30811086,30812750,30814324,30815808,30817207,30818533,30819761,30820961,30822110,30823220,30824255,30825232,30826157,30827025,30827835,30828618,30829363,30830087,30830748,30831372,30831938,30832488,30833004,30833492,30833954,30834399,30834783,30835142,30835504,30835826,30836135,30836426,30836702,30836942,30837177,30837398,30837622,30837830,30838028,30838222,30838397,30838553,30838702,30838845,30838982,30839110,30839225,30839326,30839417,30839508,30839601,30839693,30839786,30839875,30839964,30840051,30840128,30840206,30840289,30840366,30840438,30840503,30840563,30840622,30840669,30840716,30840760,30840806,30840848,30840882,30840913,30840942,30840966,30840989,30841013,30841033,30841054,30841069,30841085,30841101,30841118,30841134,30841148,30841162,30841177,30841193,30841211,30841229,30841242,30841251,30841258,30841267,30841280,30841289,30841298,30841302,30841305,30841308,30841310,30841311]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counts19 : AllRanks (requirements 19 13035617 values19) :=
  ⟨lowerRank 251929366 13779018 135563 13776319 boundary26 block26.down,
   lowerRank 266054004 14508377 119994 14505678 boundary53 block53.down,
   lowerRank 279911825 15221491 233160 15218792 boundary79 block79.down,
   lowerRank 293460991 15917121 191999 15914422 boundary105 block105.down,
   lowerRank 306677961 16594271 246884 16591572 boundary130 block130.down,
   lowerRank 319543811 17251913 126209 17249214 boundary155 block155.down,
   lowerRank 332039009 17889142 82352 17886443 boundary179 block179.down,
   lowerRank 344146360 18505815 106716 18503116 boundary202 block202.down,
   lowerRank 355863147 19101344 197941 19098645 boundary224 block224.down,
   lowerRank 367178198 19675466 88299 19672767 boundary246 block246.down,
   lowerRank 378086516 20228466 37434 20225767 boundary267 block267.down,
   lowerRank 388593516 20760208 48054 20757509 boundary287 block287.down,
   lowerRank 398696614 21270395 118867 21267696 boundary306 block306.down,
   lowerRank 408390167 21759577 247051 21756878 boundary324 block324.down,
   lowerRank 417684625 22228220 175688 22225521 boundary342 block342.down,
   lowerRank 426588842 22676482 171349 22673783 boundary359 block359.down,
   lowerRank 435105820 23104695 235534 23101996 boundary375 block375.down,
   lowerRank 443241867 23513778 109253 23511079 boundary391 block391.down,
   lowerRank 451014444 23903906 63382 23901207 boundary406 block406.down,
   lowerRank 458426876 24275682 99582 24272983 boundary420 block420.down,
   lowerRank 465490620 24629785 223582 24627086 boundary433 block433.down,
   lowerRank 472218577 24966942 179688 24964243 boundary446 block446.down,
   lowerRank 478624560 25287412 236952 25284713 boundary458 block458.down,
   lowerRank 484713490 25592114 135689 25589415 boundary470 block470.down,
   lowerRank 490502828 25881464 146774 25878765 boundary481 block481.down,
   lowerRank 496000478 26156253 12015 26153554 boundary492 block492.down,
   lowerRank 501221469 26416769 1070 26414070 boundary502 block502.down,
   lowerRank 506171273 26663384 116676 26660685 boundary511 block511.down,
   lowerRank 510856958 26896836 100223 26894137 boundary520 block520.down,
   lowerRank 515292546 27117713 220865 27115014 boundary528 block528.down,
   lowerRank 519489209 27327174 222044 27324475 boundary536 block536.down,
   lowerRank 523468968 27525475 114772 27522776 boundary544 block544.down,
   lowerRank 527236687 27712945 163623 27710246 boundary551 block551.down,
   lowerRank 530798617 27890411 109580 27887712 boundary558 block558.down,
   lowerRank 534170471 28058212 222643 28055513 boundary564 block564.down,
   lowerRank 537358690 28217065 243889 28214366 boundary570 block570.down,
   lowerRank 540376897 28367082 180128 28364383 boundary576 block576.down,
   lowerRank 543227220 28508626 32426 28505927 boundary582 block582.down,
   lowerRank 545916556 28642262 66374 28639563 boundary587 block587.down,
   lowerRank 548455640 28768586 25196 28765887 boundary592 block592.down,
   lowerRank 550855796 28888076 176698 28885377 boundary596 block596.down,
   lowerRank 553126106 29001043 1133 28998344 boundary601 block601.down,
   lowerRank 555272479 29107642 25743 29104943 boundary605 block605.down,
   lowerRank 557297860 29208104 252002 29205405 boundary608 block608.down,
   lowerRank 559206638 29302798 157815 29300099 boundary612 block612.down,
   lowerRank 561005824 29392070 8832 29389371 boundary616 block616.down,
   lowerRank 562701992 29476380 70484 29473681 boundary619 block619.down,
   lowerRank 564303882 29555792 84997 29553093 boundary622 block622.down,
   lowerRank 565812710 29630639 52979 29627940 boundary625 block625.down,
   lowerRank 567234803 29701164 239737 29698465 boundary627 block627.down,
   lowerRank 568574778 29767726 123293 29765027 boundary630 block630.down,
   lowerRank 569839456 29830386 231344 29827687 boundary632 block632.down,
   lowerRank 571029996 29889366 40182 29886667 boundary635 block635.down,
   lowerRank 572150616 29944895 76204 29942196 boundary637 block637.down,
   lowerRank 573205667 29997325 79441 29994626 boundary639 block639.down,
   lowerRank 574201837 30046716 53238 30044017 boundary641 block641.down,
   lowerRank 575140266 30093241 260309 30090542 boundary642 block642.down,
   lowerRank 576024241 30137002 178008 30134303 boundary644 block644.down,
   lowerRank 576855700 30178359 69450 30175660 boundary646 block646.down,
   lowerRank 577641483 30217248 200197 30214549 boundary647 block647.down,
   lowerRank 578380374 30253837 45355 30251138 boundary649 block649.down,
   lowerRank 579075565 30288249 130806 30285550 boundary650 block650.down,
   lowerRank 579729393 30320734 195576 30318035 boundary651 block651.down,
   lowerRank 580346608 30351359 242040 30348660 boundary652 block652.down,
   lowerRank 580928483 30380166 8689 30377467 boundary654 block654.down,
   lowerRank 581475816 30407199 20212 30404500 boundary655 block655.down,
   lowerRank 581989443 30432668 14881 30429969 boundary656 block656.down,
   lowerRank 582473354 30456705 256837 30454006 boundary656 block656.down,
   lowerRank 582930057 30479425 223044 30476726 boundary657 block657.down,
   lowerRank 583361737 30500830 176740 30498131 boundary658 block658.down,
   lowerRank 583768432 30521073 117944 30518374 boundary659 block659.down,
   lowerRank 584153049 30540051 48108 30537352 boundary660 block660.down,
   lowerRank 584513631 30557830 228399 30555131 boundary660 block660.down,
   lowerRank 584851432 30574547 135156 30571848 boundary661 block661.down,
   lowerRank 585169055 30590228 31823 30587529 boundary662 block662.down,
   lowerRank 585466994 30605017 180793 30602318 boundary662 block662.down,
   lowerRank 585747985 30619023 59144 30616324 boundary663 block663.down,
   lowerRank 586014099 30632045 192201 30629346 boundary663 block663.down,
   lowerRank 586261517 30644295 53766 30641596 boundary664 block664.down,
   lowerRank 586494267 30655798 170141 30653099 boundary664 block664.down,
   lowerRank 586712824 30666735 17276 30664036 boundary665 block665.down,
   lowerRank 586920627 30676983 121177 30674284 boundary665 block665.down,
   lowerRank 587115339 30686591 218533 30683892 boundary665 block665.down,
   lowerRank 587297891 30695578 47665 30692879 boundary666 block666.down,
   lowerRank 587468644 30704097 133042 30701398 boundary666 block666.down,
   lowerRank 587630505 30712134 213972 30709435 boundary666 block666.down,
   lowerRank 587783208 30719683 28180 30716984 boundary667 block667.down,
   lowerRank 587926639 30726783 99895 30724084 boundary667 block667.down,
   lowerRank 588061539 30733381 167345 30730682 boundary667 block667.down,
   lowerRank 588186901 30739564 230026 30736865 boundary667 block667.down,
   lowerRank 588304378 30745397 26621 30742698 boundary668 block668.down,
   lowerRank 588415205 30750891 82034 30748192 boundary668 block668.down,
   lowerRank 588519591 30756041 134227 30753342 boundary668 block668.down,
   lowerRank 588617441 30760807 183152 30758108 boundary668 block668.down,
   lowerRank 588707995 30765235 228429 30762536 boundary668 block668.down,
   lowerRank 588792127 30769407 8351 30766708 boundary669 block669.down,
   lowerRank 588871395 30773374 47985 30770675 boundary669 block669.down,
   lowerRank 588946768 30777142 85672 30774443 boundary669 block669.down,
   lowerRank 589018360 30780769 121468 30778070 boundary669 block669.down,
   lowerRank 589087273 30784154 155924 30781455 boundary669 block669.down,
   lowerRank 589151588 30787341 188082 30784642 boundary669 block669.down,
   lowerRank 589212141 30790418 218358 30787719 boundary669 block669.down,
   lowerRank 589270604 30793302 247590 30790603 boundary669 block669.down,
   lowerRank 589325400 30796042 12844 30793343 boundary670 block670.down,
   lowerRank 589377460 30798580 38874 30795881 boundary670 block670.down,
   lowerRank 589425682 30800996 62985 30798297 boundary670 block670.down,
   lowerRank 589471586 30803282 85937 30800583 boundary670 block670.down,
   lowerRank 589515020 30805425 107654 30802726 boundary670 block670.down,
   lowerRank 589555737 30807436 128012 30804737 boundary670 block670.down,
   lowerRank 589593946 30809334 147117 30806635 boundary670 block670.down,
   lowerRank 589630008 30811085 165148 30808386 boundary670 block670.down,
   lowerRank 589663277 30812749 181782 30810050 boundary670 block670.down,
   lowerRank 589694893 30814323 197590 30811624 boundary670 block670.down,
   lowerRank 589724799 30815807 212543 30813108 boundary670 block670.down,
   lowerRank 589752995 30817206 226641 30814507 boundary670 block670.down,
   lowerRank 589779576 30818532 239932 30815833 boundary670 block670.down,
   lowerRank 589804770 30819760 252529 30817061 boundary670 block670.down,
   lowerRank 589828102 30820960 2051 30818261 boundary671 block671.down,
   lowerRank 589850902 30822109 13451 30819410 boundary671 block671.down,
   lowerRank 589872733 30823219 24366 30820520 boundary671 block671.down,
   lowerRank 589893823 30824254 34911 30821555 boundary671 block671.down,
   lowerRank 589913488 30825231 44744 30822532 boundary671 block671.down,
   lowerRank 589932051 30826156 54025 30823457 boundary671 block671.down,
   lowerRank 589949626 30827024 62813 30824325 boundary671 block671.down,
   lowerRank 589966118 30827834 71059 30825135 boundary671 block671.down,
   lowerRank 589981508 30828617 78754 30825918 boundary671 block671.down,
   lowerRank 589996385 30829362 86192 30826663 boundary671 block671.down,
   lowerRank 590010540 30830086 93270 30827387 boundary671 block671.down,
   lowerRank 590024296 30830747 100148 30828048 boundary671 block671.down,
   lowerRank 590036855 30831371 106427 30828672 boundary671 block671.down,
   lowerRank 590048711 30831937 112355 30829238 boundary671 block671.down,
   lowerRank 590059465 30832487 117732 30829788 boundary671 block671.down,
   lowerRank 590069915 30833003 122957 30830304 boundary671 block671.down,
   lowerRank 590079719 30833491 127859 30830792 boundary671 block671.down,
   lowerRank 590088991 30833953 132495 30831254 boundary671 block671.down,
   lowerRank 590097769 30834398 136884 30831699 boundary671 block671.down,
   lowerRank 590106224 30834782 141112 30832083 boundary671 block671.down,
   lowerRank 590113520 30835141 144760 30832442 boundary671 block671.down,
   lowerRank 590120341 30835503 148170 30832804 boundary671 block671.down,
   lowerRank 590127219 30835825 151609 30833126 boundary671 block671.down,
   lowerRank 590133337 30836134 154668 30833435 boundary671 block671.down,
   lowerRank 590139208 30836425 157604 30833726 boundary671 block671.down,
   lowerRank 590144737 30836701 160368 30834002 boundary671 block671.down,
   lowerRank 590149981 30836941 162990 30834242 boundary671 block671.down,
   lowerRank 590154541 30837176 165270 30834477 boundary671 block671.down,
   lowerRank 590159006 30837397 167503 30834698 boundary671 block671.down,
   lowerRank 590163205 30837621 169602 30834922 boundary671 block671.down,
   lowerRank 590167461 30837829 171730 30835130 boundary671 block671.down,
   lowerRank 590171413 30838027 173706 30835328 boundary671 block671.down,
   lowerRank 590175175 30838221 175587 30835522 boundary671 block671.down,
   lowerRank 590178861 30838396 177430 30835697 boundary671 block671.down,
   lowerRank 590182186 30838552 179093 30835853 boundary671 block671.down,
   lowerRank 590185150 30838701 180575 30836002 boundary671 block671.down,
   lowerRank 590187981 30838844 181990 30836145 boundary671 block671.down,
   lowerRank 590190698 30838981 183349 30836282 boundary671 block671.down,
   lowerRank 590193301 30839109 184650 30836410 boundary671 block671.down,
   lowerRank 590195733 30839224 185866 30836525 boundary671 block671.down,
   lowerRank 590197918 30839325 186959 30836626 boundary671 block671.down,
   lowerRank 590199837 30839416 187918 30836717 boundary671 block671.down,
   lowerRank 590201566 30839507 188783 30836808 boundary671 block671.down,
   lowerRank 590203295 30839600 189647 30836901 boundary671 block671.down,
   lowerRank 590205062 30839692 190531 30836993 boundary671 block671.down,
   lowerRank 590206810 30839785 191405 30837086 boundary671 block671.down,
   lowerRank 590208577 30839874 192288 30837175 boundary671 block671.down,
   lowerRank 590210268 30839963 193134 30837264 boundary671 block671.down,
   lowerRank 590211959 30840050 193979 30837351 boundary671 block671.down,
   lowerRank 590213612 30840127 194806 30837428 boundary671 block671.down,
   lowerRank 590215075 30840205 195537 30837506 boundary671 block671.down,
   lowerRank 590216557 30840288 196278 30837589 boundary671 block671.down,
   lowerRank 590218134 30840365 197067 30837666 boundary671 block671.down,
   lowerRank 590219597 30840437 197798 30837738 boundary671 block671.down,
   lowerRank 590220965 30840502 198482 30837803 boundary671 block671.down,
   lowerRank 590222200 30840562 199100 30837863 boundary671 block671.down,
   lowerRank 590223340 30840621 199670 30837922 boundary671 block671.down,
   lowerRank 590224461 30840668 200230 30837969 boundary671 block671.down,
   lowerRank 590225354 30840715 200677 30838016 boundary671 block671.down,
   lowerRank 590226247 30840759 201123 30838060 boundary671 block671.down,
   lowerRank 590227083 30840805 201541 30838106 boundary671 block671.down,
   lowerRank 590227957 30840847 201978 30838148 boundary671 block671.down,
   lowerRank 590228755 30840881 202377 30838182 boundary671 block671.down,
   lowerRank 590229401 30840912 202700 30838213 boundary671 block671.down,
   lowerRank 590229990 30840941 202995 30838242 boundary671 block671.down,
   lowerRank 590230541 30840965 203270 30838266 boundary671 block671.down,
   lowerRank 590230997 30840988 203498 30838289 boundary671 block671.down,
   lowerRank 590231434 30841012 203717 30838313 boundary671 block671.down,
   lowerRank 590231890 30841032 203945 30838333 boundary671 block671.down,
   lowerRank 590232270 30841053 204135 30838354 boundary671 block671.down,
   lowerRank 590232669 30841068 204334 30838369 boundary671 block671.down,
   lowerRank 590232954 30841084 204477 30838385 boundary671 block671.down,
   lowerRank 590233258 30841100 204629 30838401 boundary671 block671.down,
   lowerRank 590233562 30841117 204781 30838418 boundary671 block671.down,
   lowerRank 590233885 30841133 204942 30838434 boundary671 block671.down,
   lowerRank 590234189 30841147 205094 30838448 boundary671 block671.down,
   lowerRank 590234455 30841161 205227 30838462 boundary671 block671.down,
   lowerRank 590234721 30841176 205360 30838477 boundary671 block671.down,
   lowerRank 590235006 30841192 205503 30838493 boundary671 block671.down,
   lowerRank 590235310 30841210 205655 30838511 boundary671 block671.down,
   lowerRank 590235652 30841228 205826 30838529 boundary671 block671.down,
   lowerRank 590235994 30841241 205997 30838542 boundary671 block671.down,
   lowerRank 590236241 30841250 206120 30838551 boundary671 block671.down,
   lowerRank 590236412 30841257 206206 30838558 boundary671 block671.down,
   lowerRank 590236545 30841266 206272 30838567 boundary671 block671.down,
   lowerRank 590236716 30841279 206358 30838580 boundary671 block671.down,
   lowerRank 590236963 30841288 206481 30838589 boundary671 block671.down,
   lowerRank 590237134 30841297 206567 30838598 boundary671 block671.down,
   lowerRank 590237305 30841301 206652 30838602 boundary671 block671.down,
   lowerRank 590237381 30841304 206690 30838605 boundary671 block671.down,
   lowerRank 590237438 30841307 206719 30838608 boundary671 block671.down,
   lowerRank 590237495 30841309 206747 30838610 boundary671 block671.down,
   lowerRank 590237533 30841310 206766 30838611 boundary671 block671.down, trivial⟩

end W854.LastRank19

namespace W854.CombinedSlopes

open W854.Forward W854.SingleRank18 W854.LastRank19

theorem increasing_slope {i j : ℕ} (h : i ≤ j) (a : ℕ) : step i a ≤ step j a := by
  apply max_le_max le_rfl
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (a + 1322164) h) 20868473))

theorem compare_iterates {i j : ℕ} (h : i ≤ j) (n x : ℕ) :
    (step i)^[n] x ≤ (step j)^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (increasing_slope h _).trans (step_mono j ih)

theorem extend_stage {k start spent finish target : ℕ} (values : List ℕ)
    (prior : start ≤ (step k)^[spent] 1)
    (bounds : AllRanks (requirements k start values))
    (cap : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (duration : values.length + spent = finish) (last : lastFrom start values = target) :
    target ≤ (step k)^[finish] 1 := by
  have along := follow k values prior (fromRanks k values cap (allRanks_sound bounds))
  rw [← Function.iterate_add_apply, duration, last] at along
  exact along

theorem finish_stage {k t m : ℕ} (hit : t ≤ (step k)^[m] 1) (within : m ≤ 850) :
    t ≤ (step k)^[850] 1 := by
  have tail := pad k 1 m (850-m)
  rw [Nat.add_sub_of_le within] at tail
  exact hit.trans tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage16 : 1868322 ≤ (step 16)^[183] 1 :=
  extend_stage values16 (show 1 ≤ (step 16)^[0] 1 from le_rfl) counts16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bound16 : 1868322 ≤ (step 16)^[850] 1 := finish_stage stage16 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage17 : 5439831 ≤ (step 17)^[341] 1 :=
  extend_stage values17 (stage16.trans (compare_iterates (i := 16) (j := 17) (by decide) 183 1)) counts17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bound17 : 5439831 ≤ (step 17)^[850] 1 := finish_stage stage17 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage18 : 13035617 ≤ (step 18)^[559] 1 :=
  extend_stage values18 (stage17.trans (compare_iterates (i := 17) (j := 18) (by decide) 341 1)) counts18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bound18 : 13035617 ≤ (step 18)^[850] 1 := finish_stage stage18 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage19 : 30841311 ≤ (step 19)^[769] 1 :=
  extend_stage values19 (stage18.trans (compare_iterates (i := 18) (j := 19) (by decide) 559 1)) counts19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bound19 : 30841311 ≤ (step 19)^[850] 1 := finish_stage stage19 (by decide)

end W854.CombinedSlopes

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro k lower upper
  rcases (show k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 by omega) with rfl | rfl | rfl | rfl
  · exact W854.CombinedSlopes.bound16
  · exact W854.CombinedSlopes.bound17
  · exact W854.CombinedSlopes.bound18
  · exact W854.CombinedSlopes.bound19
