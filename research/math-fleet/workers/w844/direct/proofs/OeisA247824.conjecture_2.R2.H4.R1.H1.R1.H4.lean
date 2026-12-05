import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

-- Credit: @tharunekam constructed the five absolute prime-count certificates.
-- Prior Lean work: @tushargupta-hy developed the segmented sieve and the
-- modular certificates in #167887, #168753 and #188865. @VestigeClub
-- formalized the reduction to the endpoint bounds in #19510 and #25375.

/-!
Five absolute prime-count bounds at the indices of Khai-Hoan Nguyen-Dang's
counterexample. The segmented sieve and special-leaf identities adapt
@tushargupta-hy's kernel certificates in upstream PRs #167887, #168753
and #188865. This proof recomputes the absolute quotient and special-leaf
states and bounds each prime count to recover its unique representative.
-/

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
open H2Seg
namespace H2Small
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end
section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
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
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end
section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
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
open Finset ArithmeticFunction
open H2Phi
namespace H2Lmo
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
end H2Lmo
end
section
open Finset
open H2Seg H2Small H2Mu H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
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
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
set_option maxRecDepth 100000 in
def pos2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (posMask 31110 175 (primes 31110)) 0 []) = 110425279507818 := by decide +kernel
set_option maxRecDepth 100000 in
def neg2 : lsum (fun n => 30110134441897 / n)
    (enumAcc 15 (negMask 31110 175 (primes 31110)) 0 []) = 110378178410488 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord2 : H2Lmo.Ord (31110+1) 31110 30110134441897 = (47101097330 : ℤ) := by
  rw [ord_eq (primes_ok (y := 31110) (by decide) (by decide)) (s := 175) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos2, neg2]
  decide
end H2TargetOrd
end
section
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
def chunk (T g W u : ℕ) := classSum (Nat.mod T (Nat.pow 2 u)) g W g
theorem chunk_spec {T A S r g W M u : ℕ} (ht : Matches T A S r) (hu : u ≤ S)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    Fc r (A+u) ≡ Fc r A + chunk T g W u [MOD M] := by
  have h := classSum_count (s := T % 2^u) (W := W) hg hm
  have he : cntBits (T % 2^u) (g*2^W) =
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]
      simp [hj, show j < g*2^W by omega]
    · simp [hj]
  rw [he] at h
  have hc : Fc r (A+u) = Fc r A +
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  exact h.symm.add_left _
theorem chunk_clip {T A S r g W M : ℕ} (ht : Matches T A S r)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk T g W (clip A S t) [MOD M] := by
  by_cases h : t < A
  · have hz : chunk T g W 0 ≡ 0 [MOD M] := by
      have h0 := chunk_spec ht (Nat.zero_le S) hS hg hm
      simp only [Nat.add_zero] at h0
      exact Nat.ModEq.add_left_cancel' (Fc r A) (by simpa using h0.symm)
    rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simpa using hz.symm.add_left (Fc r t)
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk_spec ht (min_le_left ..) hS hg hm
end H2Middle
end
section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end
section
open Finset
open H2Seg H2Pop H2Count
namespace H2SegG
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
end H2SegG
end
section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
end
section
open Finset H2Lmo H2Phi ArithmeticFunction
namespace H2PrimeLevels
theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) :
    SFP (fun q => r < q ∧ q < y+1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hm := Nat.minFac_prime h1
    have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
    have hp : n.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self hn h
      nlinarith [Nat.mul_self_lt_mul_self hmin]
    exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega,hny⟩, hp.squarefree, ?_⟩
      intro q hq
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega
theorem inner_primes {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) (x : ℕ) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x/(p*r)) r : ℤ) := by
  classical
  unfold H2Lmo.Inner
  rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬r < 1 by omega])]
  simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, _⟩, hprime⟩ := hp
  rw [if_pos (by nlinarith), moebius_apply_prime hprime]
  ring
theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2)
    (hx : y^3 ≤ x) (hfour : x ≤ r^4) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x/(p*r)) : ℤ) - Nat.primeCounting (r-1)) := by
  rw [inner_primes hr hy hsmall]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p*r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x/(p*r) := (Nat.le_div_iff_mul_le hd).mpr (le_trans
    (show r*(p*r) ≤ y^3 by rw [show y^3 = y*(y*y) by ring]; gcongr) hx)
  have hhigh : x/(p*r) < r^2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r^4 < p*r*r^2 by
      rw [show r^4 = r*r*r^2 by ring]
      gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x/(p*r)+1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hi
  linarith
end H2PrimeLevels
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
open H2Enum H2Glue H2P2 H2SegT H2PackedRank
namespace H2EasyI
theorem list_sum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    (l.map f).sum ≡ (l.map g).sum [MOD M] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def pbits (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (Nat.pow 2 p) ih) L
theorem testBit_pbits (L : List ℕ) (i : ℕ) : (pbits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pbits]
  | cons a t ih =>
    show (2 ^ a ||| pbits t).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
def tt (x r p : ℕ) : ℕ := (x / r / p + 1) / 2
theorem seg_iff {x r p D j : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (1 ≤ tt x r p ∧ (tt x r p - 1) / D = j) ↔
      (x / r / (2 * ((j + 1) * D) + 1) < p ∧ p ≤ x / r / (2 * (j * D) + 1)) := by
  unfold tt
  have e1 := lt_seg (x := x / r) (c := (j + 1) * D + 1) hp (by omega)
  have e2 := le_seg (x := x / r) (c := j * D + 1) hp (by omega)
  rw [show 2 * ((j + 1) * D + 1) - 1 = 2 * ((j + 1) * D) + 1 by ring_nf; omega] at e1
  rw [show 2 * (j * D + 1) - 1 = 2 * (j * D) + 1 by ring_nf; omega] at e2
  rw [← e1, ← e2]
  set t := (x / r / p + 1) / 2
  constructor
  · rintro ⟨h1, h2⟩
    have a := Nat.div_mul_le_self (t - 1) D
    have b := Nat.lt_mul_div_succ (t - 1) hD
    rw [h2] at a b
    have m1 : D * (j + 1) = j * D + D := by ring
    have m2 : (j + 1) * D = j * D + D := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have m2 : (j + 1) * D = j * D + D := by ring
    refine ⟨by omega, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega
def Sset (Re y : ℕ) : Finset ℕ := (Icc Re y).filter Nat.Prime
def Pset (r y : ℕ) : Finset ℕ := (Ioc r y).filter Nat.Prime
def segOf (D x r p : ℕ) : ℕ := (tt x r p - 1) / D
def QI (x y Re ke D M j : ℕ) (v : ℕ × ℕ) : Prop :=
  Fc ke (j * D) ≡ v.1 [MOD M] ∧
  ∑ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) ≡ v.2 [MOD M]
theorem QI_zero (x y Re ke D M : ℕ) : QI x y Re ke D M 0 (0, 0) := by
  constructor
  · simp [Fc]; rfl
  · simp; rfl
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
noncomputable def innerL (x y D dd PB j r : ℕ) : List ℕ :=
  ivalA PB (max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1)) (min (y + 1) (x / r / (2 * (j * D) + 1) + 1))
theorem innerL_spec {x y D dd PB j r : ℕ} (hdd : y + 1 ≤ 2 ^ dd) :
    (innerL x y D dd PB j r).Nodup ∧ ∀ p, p ∈ innerL x y D dd PB j r ↔
      max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1) ≤ p ∧
      p < min (y + 1) (x / r / (2 * (j * D) + 1) + 1) ∧ PB.testBit p = true := by
  unfold innerL
  exact ivalA_spec
noncomputable def stepI (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + atField T g (2 ^ d - 1)) % M,
   (v.2 + lsum (fun r => lsum (fun p => v.1 + atField T g (tt x r p - j * 2 ^ d - 1))
      (innerL x y (2 ^ d) dd PB j r)) (ival PB ra (rb + 1) dd)) % M)
theorem stepI_spec {x y Re ke d g M dd ra rb j : ℕ} {PLe PLy : List ℕ} {v v' : ℕ × ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hPLe : H2Masks.PrimeList (ke - 1) PLe) (hke : 3 ≤ ke)
    (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hRe : Re ≤ ra) (hrb : rb ≤ y) (hy2 : y * y ≤ x)
    (hlo : ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / (2 * ((j + 1) * 2 ^ d) + 1))
    (hhi : ∀ r ∈ Sset Re y, rb < r → x / r / (2 * (j * 2 ^ d) + 1) ≤ r)
    (hQ : QI x y Re ke (2 ^ d) M j v) (h : stepI x y d g M dd ra rb PLe PLy v j = v') :
    QI x y Re ke (2 ^ d) M (j + 1) v' := by
  subst h
  obtain ⟨hb, ha⟩ := hQ
  set D := 2 ^ d with hD
  have hD0 : 0 < D := by positivity
  set T := packed (j * D) d g PLe with hT
  set PB := pbits PLy with hPB
  have hPBb : ∀ i, PB.testBit i = true ↔ i.Prime ∧ i ≤ y := by
    intro i; rw [hPB, testBit_pbits, hPLy.mem]
  have hcp : ∀ r p, 0 < r → 0 < p → 1 ≤ tt x r p → (tt x r p - 1) / D = j →
      Fc ke (tt x r p) ≡ v.1 + atField T g (tt x r p - j * D - 1) [MOD M] := by
    intro r p _ _ h1 h2
    have a := Nat.div_mul_le_self (tt x r p - 1) D
    have b := Nat.lt_mul_div_succ (tt x r p - 1) hD0
    rw [h2] at a b
    have hm : D * (j + 1) = j * D + D := by ring
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe
      (j := tt x r p - j * D - 1) (by omega)
    rw [show j * D + (tt x r p - j * D - 1 + 1) = tt x r p by omega] at hc
    rw [hc]
    exact Nat.ModEq.add_right _ hb
  constructor
  · -- base
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe (j := D - 1) (by omega)
    rw [show j * D + (D - 1 + 1) = (j + 1) * D by rw [Nat.sub_add_cancel hD0]; ring] at hc
    show Fc ke ((j + 1) * D) ≡ (v.1 + atField T g (D - 1)) % M [MOD M]
    rw [hc]
    exact (Nat.ModEq.add_right _ hb).trans (Nat.mod_modEq _ _).symm
  · -- partial sums
    show _ ≡ (v.2 + _) % M [MOD M]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    have hsplit : ∀ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j + 1), Fc ke (tt x r p) =
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) +
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) := by
      intro r _
      rw [← sum_union]
      · congr 1; ext p; simp only [mem_filter, mem_union]
        by_cases hp : p ∈ Pset r y <;> simp [hp]; omega
      · rw [disjoint_filter]; intro p _ h1 h2; omega
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.ModEq.add ha ?_
    have hrs : (Sset Re y).filter (fun r => ra ≤ r ∧ r ≤ rb) = (ival PB ra (rb + 1) dd).toFinset := by
      ext r
      rw [mem_filter, List.mem_toFinset, (ival_spec (by omega)).2, hPBb]
      simp only [Sset, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3, h2⟩
      · rintro ⟨h4, h5, h3, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4, by omega⟩
    have hout : ∀ r ∈ Sset Re y, ¬ (ra ≤ r ∧ r ≤ rb) →
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) = 0 := by
      intro r hr hn
      apply sum_eq_zero
      intro p hp
      exfalso
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩ := hp
      have hr0 : 0 < r := by simp only [Sset, mem_filter] at hr; exact hr.2.pos
      have htt : 1 ≤ tt x r p := by
        unfold tt
        have : 1 ≤ x / r / p := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
        omega
      obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
      rcases not_and_or.mp hn with h | h
      · have := hlo r hr (by omega); omega
      · have := hhi r hr (by omega); omega
    rw [← sum_filter_add_sum_filter_not (Sset Re y) (fun r => ra ≤ r ∧ r ≤ rb)]
    rw [sum_eq_zero (fun r hr => hout r (mem_filter.mp hr).1 (mem_filter.mp hr).2), add_zero, hrs,
      List.sum_toFinset _ (ival_spec (by omega)).1, ← lsum_eq]
    rw [lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := ((ival_spec (by omega)).2 r).mp hr
    rw [hPBb] at hr3
    have hr0 : 0 < r := hr3.1.pos
    have hset : (Pset r y).filter (fun p => segOf D x r p = j) = (innerL x y D dd PB j r).toFinset := by
      ext p
      rw [mem_filter, List.mem_toFinset, (innerL_spec hdd).2, hPBb]
      simp only [Pset, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩
        have htt : 1 ≤ tt x r p := by
          unfold tt
          have : 1 ≤ x / r / p := by
            rw [Nat.div_div_eq_div_mul]
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
          omega
        obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
        exact ⟨max_le (by omega) (by omega), lt_min (by omega) (by omega), hpp, hpy⟩
      · rintro ⟨h1, h2, hpp, hpy⟩
        have a1 := le_of_max_le_left h1; have a2 := le_of_max_le_right h1
        have b1 := lt_of_lt_of_le h2 (min_le_left _ _); have b2 := lt_of_lt_of_le h2 (min_le_right _ _)
        have := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mpr ⟨by omega, by omega⟩
        exact ⟨⟨⟨by omega, hpy⟩, hpp⟩, this.2⟩
    rw [hset, List.sum_toFinset _ (innerL_spec hdd).1, ← lsum_eq, lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := ((innerL_spec hdd).2 p).mp hp
    rw [hPBb] at hp3
    have htt : 1 ≤ tt x r p := by
      unfold tt
      have : 1 ≤ x / r / p := by
        rw [Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hp3.1.pos)).mpr (by nlinarith [hr2, hp3.2])
      omega
    have hseg := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hp3.1.pos hD0).mpr
      ⟨by have := le_of_max_le_right hp1; omega, by have := lt_of_lt_of_le hp2 (min_le_right _ _); omega⟩
    exact hcp r p hr0 hp3.1.pos htt hseg.2
theorem hhi_of {x y Re rb c : ℕ} (h : x / (rb + 1) / c ≤ rb + 1) :
    ∀ r ∈ Sset Re y, rb < r → x / r / c ≤ r := by
  intro r _ hr
  have : x / r / c ≤ x / (rb + 1) / c := Nat.div_le_div_right (Nat.div_le_div_left (by omega) (by omega))
  omega
theorem hlo_of {x y Re ra c : ℕ} (h : ra ≤ Re ∨ (2 ≤ ra ∧ y ≤ x / (ra - 1) / c)) :
    ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / c := by
  intro r hr hra
  simp only [Sset, mem_filter, mem_Icc] at hr
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have : x / (ra - 1) / c ≤ x / r / c :=
      Nat.div_le_div_right (Nat.div_le_div_left (by omega) hr.2.pos)
    omega
theorem QI_final {x y Re ke D M NS : ℕ} {v : ℕ × ℕ} (hQ : QI x y Re ke D M NS v)
    (hall : ∀ r ∈ Sset Re y, ∀ p ∈ Pset r y, segOf D x r p < NS) :
    ∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, Fc ke (tt x r p) ≡ v.2 [MOD M] := by
  have := hQ.2
  rwa [sum_congr rfl (fun r hr => by rw [filter_true_of_mem (hall r hr)])] at this
end H2EasyI
end
section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
def cutCount (B a b g W : ℕ) :=
  classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W g
theorem cutCount_ok {B a b g W M : ℕ} (hb : b-a ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) : cutCount B a b g W ≡ (bits B a b).card [MOD M] := by
  have hh := classSum_count (s := (B >>> a) % 2^(b-a)) (W := W) hg hm
  apply hh.trans
  apply congrArg (fun n => n % M)
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def piece (T B w a b A S g W V : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (chunk T g W S))
    (lsum (fun n => chunk T g W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece_ok {T B w a b A S g W V k M : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece T B w a b A S g W V [MOD M] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk T g W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD M] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk_clip ht hS hg hm _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk T g W S := by
    trans ∑ _n ∈ bits B a u, chunk T g W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk T g W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk T g W _ = _
    rw [hz]
    change classSum (T % 1) g W g = 0
    rw [Nat.mod_one]
    have hz0 (n : ℕ) : classSum 0 g W n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change classSum 0 g W n + ((0 &&& _) >>> n) = 0
        simp [ih]
    exact hz0 g
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk T g W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk T g W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk T g W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  exact (cutCount_ok (B := B) (a := a) (b := u) (by omega) hg hm).symm.mul_right _
end H2MiddleRange
end
section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
noncomputable def increment (x y r A S g W V T P N R : ℕ) : ℤ :=
  (piece T (P &&& R) (x/r) (y/r+1) (y+1) A S g W V : ℤ) -
   piece T (N &&& R) (x/r) (y/r+1) (y+1) A S g W V
theorem level_step {x y r A S g W V T M P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    level x y r (A+S) P N R ≡ level x y r A P N R +
      increment x y r A S g W V T P N R [ZMOD M] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hg hm
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment, signTotal] <;> ring
end H2MiddleTotal
end
section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def sweep (x y A S g W V P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment x y p A S g W V T P N R' else 0
    val + sweep x y A S g W V P N ps (clr A T p (depthOf S p) S) R'
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
theorem sweep_step {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_step (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hg hm
    simp only [total, List.map_cons, List.sum_cons, sweep] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (M:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
end H2MiddleSweep
end
section
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
noncomputable def value (x y Re s A S g W V : ℕ) :=
  sweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem step {x y Re s A S g W V M : ℕ}
    (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    state x y Re s (A+S) ≡ state x y Re s A + value x y Re s A S g W V [ZMOD M] :=
  sweep_step (primes_ok hy0 hy1) hRe hy hS hg hm _ le_rfl
    (covers (primes_ok hy0 hy1) hsort hRe) (initial A S)
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end
section
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
noncomputable def fastSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment x y p A S g W V t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep x y A S g W V P N ps T (prior y a PL) ≡
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_step (P := P) (N := N) (x := x) hPL hb hy hS hg hm (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
end H2MiddlePrune
end
section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace H2MiddleRun
noncomputable def blockValue (x y Re s g V A S W : ℕ) : ℤ :=
  fastSweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run (x y Re s g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue x y Re s g V a S W) (ih (Nat.add a S))) n A
theorem chain {x y Re s g V S W M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run x y Re s g V S W n A [ZMOD M] := by
  induction n generalizing A with
  | zero => simp [run, Int.ModEq]
  | succ n ih =>
    have h := step (x := x) (A := A) (s := s) hy0 hy1 hsort hRe hy hS hg hm
    have hPL := primes_ok hy0 hy1
    have hf : blockValue x y Re s g V A S W ≡ value x y Re s A S g W V [ZMOD M] :=
      fast_ok hPL hRe hy hS hg hm _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' := h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue x y Re s g V A S W + run x y Re s g V S W n (A+S)) [ZMOD M]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H2MiddleRun
end
section
open Finset
open H2Glue H2EasyI
namespace H2Cursor
noncomputable def dropLT (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p t ih => Bool.rec (p :: t) ih (Nat.blt p a)) l
noncomputable def sumLT (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec 0 (Nat.add (f p) ih) (Nat.blt p b)) l
theorem dropLT_eq {a : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → dropLT a l = l.filter (fun p => a ≤ p) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => List ℕ) (p :: t) (dropLT a t) (Nat.blt p a) = _
    by_cases hpa : p < a
    · rw [Nat.blt_eq.mpr hpa, List.filter_cons, if_neg (by simp; omega)]; exact ih ht
    · rw [Bool.eq_false_iff.mpr (fun h' => hpa (Nat.blt_eq.mp h')), List.filter_cons,
        if_pos (by simp; omega)]
      show p :: t = _
      congr 1
      symm; rw [List.filter_eq_self]; intro q hq; have := hp q hq; simp; omega
theorem sumLT_eq {f : ℕ → ℕ} {b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    sumLT f b l = ((l.filter (fun p => p < b)).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add (f p) (sumLT f b t)) (Nat.blt p b) = _
    by_cases hpb : p < b
    · rw [Nat.blt_eq.mpr hpb, List.filter_cons, if_pos (by simp; omega), List.map_cons, List.sum_cons]
      show f p + sumLT f b t = _
      rw [ih ht]
    · rw [Bool.eq_false_iff.mpr (fun h' => hpb (Nat.blt_eq.mp h')), List.filter_cons,
        if_neg (by simp; omega)]
      have : t.filter (fun q => q < b) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      rw [this]; rfl
noncomputable def loopC (L : List ℕ) (A B : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (levels : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun r _ ih cur a0 =>
      let cur' := Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L) (dropLT (A r) cur) (Nat.ble a0 (A r))
      Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) cur')) (ih cur' (A r))) levels
theorem loopC_eq {L : List ℕ} (hL : L.Pairwise (· < ·)) {A B : ℕ → ℕ} {F : ℕ → ℕ → ℕ} :
    ∀ (levels : List ℕ) (a0 : ℕ), loopC L A B F levels (L.filter (fun p => a0 ≤ p)) a0 =
      (levels.map (fun r => ((L.filter (fun p => max (r + 1) (A r) ≤ p ∧ p < B r)).map (F r)).sum)).sum := by
  intro levels
  induction levels with
  | nil => intro _; rfl
  | cons r t ih =>
    intro a0
    have hcur : Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)) = L.filter (fun p => A r ≤ p) := by
      cases h : Nat.ble a0 (A r)
      · exact dropLT_eq hL
      · show dropLT (A r) (L.filter (fun p => a0 ≤ p)) = _
        rw [dropLT_eq (hL.filter _), List.filter_filter]
        have := Nat.le_of_ble_eq_true h
        congr 1; funext p; simp; omega
    show Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)))))
      (loopC L A B F t (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r))) (A r)) = _
    rw [hcur, ih, List.map_cons, List.sum_cons]
    show (_ : ℕ) + _ = _ + _
    congr 1
    rw [dropLT_eq (hL.filter _), sumLT_eq ((hL.filter _).filter _), List.filter_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Nat.add_eq]
    by_cases h1 : p < B r <;> by_cases h2 : r + 1 ≤ p <;> by_cases h3 : A r ≤ p <;> simp [h1, h2, h3] <;> omega
noncomputable def stepC (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := H2PackedRank.packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + H2PackedRank.atField T g (2 ^ d - 1)) % M,
   (v.2 + loopC PLy (fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
      (fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
      (fun r p => v.1 + H2PackedRank.atField T g (tt x r p - j * 2 ^ d - 1))
      (ival PB ra (rb + 1) dd).reverse PLy 0) % M)
theorem lsum_ivalA {PLy : List ℕ} (hnd : PLy.Nodup) {a b : ℕ} (f : ℕ → ℕ) :
    lsum f (ivalA (pbits PLy) a b) = ((PLy.filter (fun p => a ≤ p ∧ p < b)).map f).sum := by
  obtain ⟨h1, h2⟩ := ivalA_spec (B := pbits PLy) (a := a) (b := b)
  rw [lsum_eq, ← List.sum_toFinset f h1, ← List.sum_toFinset f (hnd.filter _)]
  congr 1; ext p
  rw [List.mem_toFinset, List.mem_toFinset, h2, testBit_pbits, List.mem_filter]
  simp only [decide_eq_true_eq]; tauto
theorem stepC_eq {x y d g M dd ra rb : ℕ} {PLe PLy : List ℕ} (hs : PLy.Pairwise (· < ·)) (v : ℕ × ℕ) (j : ℕ) :
    stepC x y d g M dd ra rb PLe PLy v j = stepI x y d g M dd ra rb PLe PLy v j := by
  have hnd : PLy.Nodup := hs.imp (fun h => ne_of_lt h)
  unfold stepC stepI
  dsimp only
  have h0 : PLy.filter (fun p => 0 ≤ p) = PLy := by rw [List.filter_eq_self]; intro p _; simp
  have key := loopC_eq hs (A := fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
    (B := fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
    (F := fun r p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))
    (ival (pbits PLy) ra (rb + 1) dd).reverse 0
  rw [h0] at key
  rw [key, List.map_reverse, List.sum_reverse, lsum_eq]
  have hm : ∀ r, lsum (fun p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g
      (tt x r p - j * 2 ^ d - 1)) (innerL x y (2 ^ d) dd (pbits PLy) j r) =
      ((PLy.filter (fun p => max (r + 1) (x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1) ≤ p ∧
        p < min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))).map (fun p => v.1 +
        H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))).sum := by
    intro r; unfold innerL; rw [lsum_ivalA hnd]
  simp only [hm]
noncomputable def stepCK (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let D := Nat.pow 2 d
  let T := H2PackedRank.packed (Nat.mul j D) d g PLe
  let jD := Nat.mul j D
  let c1 := Nat.add (Nat.mul 2 (Nat.mul (Nat.add j 1) D)) 1
  let c0 := Nat.add (Nat.mul 2 jD) 1
  (Nat.mod (Nat.add v.1 (H2PackedRank.atField T g (Nat.sub D 1))) M,
   Nat.mod (Nat.add v.2 (loopC PLy (fun r => Nat.add (Nat.div (Nat.div x r) c1) 1)
      (fun r => min (Nat.add y 1) (Nat.add (Nat.div (Nat.div x r) c0) 1))
      (fun r p => Nat.add v.1 (H2PackedRank.atField T g
        (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div (Nat.div x r) p) 1) 2) jD) 1)))
      (ival (pbits PLy) ra (Nat.add rb 1) dd).reverse PLy 0)) M)
theorem stepCK_eq (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) :
    stepCK x y d g M dd ra rb PLe PLy v j = stepC x y d g M dd ra rb PLe PLy v j := rfl
def okI (x y Re d : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (Re ≤ e.2.1) && decide (e.2.2 ≤ y) &&
  (decide (e.2.1 ≤ Re) || (decide (2 ≤ e.2.1) &&
    decide (y ≤ x / (e.2.1 - 1) / (2 * ((e.1 + 1) * 2 ^ d) + 1)))) &&
  (decide (e.2.2 = y) || decide (x / (e.2.2 + 1) / (2 * (e.1 * 2 ^ d) + 1) ≤ e.2.2 + 1))
def allOk (x y Re d : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | j0, e :: t => decide (e.1 = j0) && okI x y Re d e && allOk x y Re d (j0 + 1) t
noncomputable def runI (x y d g M dd : ℕ) (PLe PLy : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun v => v)
    (fun e _ ih v => ih (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1)) l
theorem blockI {x y Re ke d g M dd : ℕ} {PLe PLy : List ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hs : PLy.Pairwise (· < ·)) (hPLe : H2Masks.PrimeList (ke - 1) PLe)
    (hke : 3 ≤ ke) (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hy2 : y * y ≤ x) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (j0 : ℕ) (v : ℕ × ℕ), allOk x y Re d j0 l = true →
      QI x y Re ke (2 ^ d) M j0 v → QI x y Re ke (2 ^ d) M (j0 + l.length) (runI x y d g M dd PLe PLy l v) := by
  intro l
  induction l with
  | nil => intro j0 v _ h; exact h
  | cons e t ih =>
    intro j0 v hok hQ
    simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, hk⟩, ht⟩ := hok
    simp only [okI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    have hQ' : QI x y Re ke (2 ^ d) M (j0 + 1) (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1) := by
      rw [stepCK_eq, stepC_eq hs]
      subst he
      have hhi : ∀ r ∈ Sset Re y, e.2.2 < r → x / r / (2 * (e.1 * 2 ^ d) + 1) ≤ r := by
        rcases h4 with h | h
        · intro r hr hlt; simp only [Sset, mem_filter, mem_Icc] at hr; omega
        · exact hhi_of h
      exact stepI_spec hPLy hPLe hke hdg hdd h1 h2 hy2 (hlo_of h3) hhi hQ rfl
    have := ih (j0 + 1) _ ht hQ'
    rw [List.length_cons, show j0 + (t.length + 1) = j0 + 1 + t.length by omega]
    exact this
end H2Cursor
end
section
open Finset
namespace H2Rank
theorem sum_rank (s : Finset ℕ) :
    2 * ∑ p ∈ s, (s.filter (· < p)).card = s.card * (s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 : ((insert a s).filter (· < a)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ p ∈ s, ((insert a s).filter (· < p)).card = (s.filter (· < p)).card := by
      intro p hp
      rw [filter_insert, if_neg (by have := hlt p hp; omega)]
    rw [sum_congr rfl h2, h1, mul_add, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h]
    · cases hc : s.card with
      | zero => omega
      | succ m => simp [Nat.succ_sub_one]; ring
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
theorem sum_pi_sub_one (y K : ℕ) :
    2 * ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      2 * ((Ico (y + 1) K).filter Nat.Prime).card * Nat.primeCounting y +
        ((Ico (y + 1) K).filter Nat.Prime).card * (((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  set s := (Ico (y + 1) K).filter Nat.Prime with hs
  have h : ∀ p ∈ s, Nat.primeCounting (p - 1) = Nat.primeCounting y + (s.filter (· < p)).card := by
    intro p hp
    simp only [hs, mem_filter, mem_Ico] at hp
    rw [pi_sub_one hp.1.1]
    congr 1
    congr 1; ext q; simp only [hs, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h, sum_add_distrib, mul_add, ← sum_rank s, sum_const, smul_eq_mul]
  ring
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
def size31110 : (primes 31110).length = 3350 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi31110 : Nat.primeCounting 31110 = 3350 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size31110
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
def seg1703936 : (238579 + classSum (segTab 1665233 131072 (primes 2399) % 2^38703) 24 13 24) % 16777215 = 243713 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1703936 : Fc 2400 1703936 = 243713 :=
  step (t := 38703) fc1665233 (by decide) (by decide) (by decide) seg1703936
set_option maxRecDepth 100000 in
def seg1835008 : (243713 + classSum (segTab 1703936 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 261022 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1835008 : Fc 2400 1835008 = 261022 :=
  step (t := 131072) fc1703936 (by decide) (by decide) (by decide) seg1835008
set_option maxRecDepth 100000 in
def seg1966080 : (261022 + classSum (segTab 1835008 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 278381 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1966080 : Fc 2400 1966080 = 278381 :=
  step (t := 131072) fc1835008 (by decide) (by decide) (by decide) seg1966080
set_option maxRecDepth 100000 in
def seg2097152 : (278381 + classSum (segTab 1966080 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 295591 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2097152 : Fc 2400 2097152 = 295591 :=
  step (t := 131072) fc1966080 (by decide) (by decide) (by decide) seg2097152
set_option maxRecDepth 100000 in
def seg2228224 : (295591 + classSum (segTab 2097152 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 312729 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2228224 : Fc 2400 2228224 = 312729 :=
  step (t := 131072) fc2097152 (by decide) (by decide) (by decide) seg2228224
set_option maxRecDepth 100000 in
def seg2359296 : (312729 + classSum (segTab 2228224 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 329821 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2359296 : Fc 2400 2359296 = 329821 :=
  step (t := 131072) fc2228224 (by decide) (by decide) (by decide) seg2359296
set_option maxRecDepth 100000 in
def seg2490368 : (329821 + classSum (segTab 2359296 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 346903 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2490368 : Fc 2400 2490368 = 346903 :=
  step (t := 131072) fc2359296 (by decide) (by decide) (by decide) seg2490368
set_option maxRecDepth 100000 in
def seg2621440 : (346903 + classSum (segTab 2490368 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 363839 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2621440 : Fc 2400 2621440 = 363839 :=
  step (t := 131072) fc2490368 (by decide) (by decide) (by decide) seg2621440
set_option maxRecDepth 100000 in
def seg2743635 : (363839 + classSum (segTab 2621440 131072 (primes 2399) % 2^122195) 24 13 24) % 16777215 = 379618 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2743635 : Fc 2400 2743635 = 379618 :=
  step (t := 122195) fc2621440 (by decide) (by decide) (by decide) seg2743635
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi5487270 : Nat.primeCounting 5487270 = 379974 :=
  pi_from_fc (z := 5487270) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc2743635 pi2399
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
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq, FL_eq]; exact sorted31110.filter _
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
end
section
open Finset
namespace H2EasyI
theorem QI_conv {x y Re ke D D' M j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D) (hD' : 0 < D')
    (he : j * D = j' * D') (h : QI x y Re ke D M j v) : QI x y Re ke D' M j' v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨he ▸ h1, ?_⟩
  have hf : ∀ r p, (segOf D x r p < j ↔ segOf D' x r p < j') := by
    intro r p; unfold segOf; rw [Nat.div_lt_iff_lt_mul hD, Nat.div_lt_iff_lt_mul hD', he]
  have hs : ∀ r, (Pset r y).filter (fun p => segOf D x r p < j) =
      (Pset r y).filter (fun p => segOf D' x r p < j') := fun r => filter_congr (fun p _ => hf r p)
  simpa only [hs] using h2
end H2EasyI
end
section
open Finset
open H2EasyI H2Phi H2SegT H2Lmo
namespace H2EasyIFinal
theorem rank_sum (f : ℕ → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, f ((S.filter (fun q => r < q)).card) = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    have h1 : ((insert a s).filter (fun q => a < q)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ r ∈ s, ((insert a s).filter (fun q => r < q)).card = (s.filter (fun q => r < q)).card := by
      intro r hr; rw [filter_insert, if_neg (by have := hlt r hr; omega)]
    rw [sum_congr rfl (fun r hr => by rw [h2 r hr]), ih, h1]
theorem catI {x y Re ke : ℕ} (hRe2 : 2 ≤ Re) (hRey : Re ≤ y) (hsmall : y ≤ Re ^ 2) (hx3 : y ^ 3 ≤ x)
    (hx4 : x ≤ Re ^ 4) (hke : 3 ≤ ke) (hkey : ke ≤ y) (hw : x / Re / Re < ke ^ 2) :
    ∑ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
      ∑ k ∈ range (Sset Re y).card,
        (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y) := by
  have hlev : ∀ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
        ((Pset r y).card : ℤ) * (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    rw [H2PrimeLevels.inner_easy hrp.two_le h2 (le_trans hsmall (Nat.pow_le_pow_left h1 2)) hx3
      (le_trans hx4 (Nat.pow_le_pow_left h1 4))]
    have hterm : ∀ p ∈ Pset r y, (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) =
        (Fc ke (tt x r p) : ℤ) + (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
      intro p hp
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨hrp', hpy⟩, hpp⟩ := hp
      have hwd : x / (p * r) = x / r / p := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlow : ke ≤ x / (p * r) + 1 := by
        have : y ≤ x / (p * r) := (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hrp.pos)).mpr (by
          calc y * (p * r) ≤ y * (y * y) := by gcongr <;> omega
            _ = y ^ 3 := by ring
            _ ≤ x := hx3)
        omega
      have hhigh : x / (p * r) < ke ^ 2 := by
        rw [hwd]
        exact lt_of_le_of_lt (le_trans (Nat.div_le_div_right (Nat.div_le_div_left h1 (by omega)))
          (Nat.div_le_div_left (by omega : Re ≤ p) (by omega))) hw
      have he := phi_easy (by omega : 2 ≤ ke) hhigh hlow
      rw [phi_Fc hke, hwd] at he
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at he'
      unfold tt
      rw [hwd]
      linarith
    show -∑ p ∈ Pset r y, _ = _
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hlev, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  have hrank : ∀ r ∈ Sset Re y, (Pset r y).card = ((Sset Re y).filter (fun q => r < q)).card ∧
      Nat.primeCounting (r - 1) + 1 + (Pset r y).card = Nat.primeCounting y := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    constructor
    · congr 1; ext q; simp only [Pset, Sset, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨by omega, b⟩, c⟩, a⟩
      · rintro ⟨⟨⟨_, b⟩, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    · have h3 := H2Rank.pi_sub_one (y := r) (p := y + 1) (by omega)
      have h4 := H2Rank.pi_sub_one (y := r - 1) (p := r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h3 h4
      rw [show r - 1 + 1 = r by omega] at h4
      have h5' : (Ico r (r + 1)).filter Nat.Prime = {r} := by
        ext q; simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨h, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, hrp⟩
      have h5 : ((Ico r (r + 1)).filter Nat.Prime).card = 1 := by rw [h5']; simp
      have h6 : (Pset r y).card = ((Ico (r + 1) (y + 1)).filter Nat.Prime).card := by
        congr 1; ext q; simp [Pset, mem_Ioc, mem_Ico]
      omega
  have := rank_sum (fun k => (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y))
    (Sset Re y)
  rw [← this]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hc, hp⟩ := hrank r hr
  rw [← hc]
  have : (Nat.primeCounting (r - 1) : ℤ) = Nat.primeCounting y - 1 - (Pset r y).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hp; push_cast at this; linarith
  rw [this]; ring
end H2EasyIFinal
end
section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI2
abbrev C := QI 30110134441897 31110 2343 2400 (2^10) 0
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem adv (d g : ℕ) {a b : ℕ} {u v : ℕ × ℕ} (l : List (ℕ × ℕ × ℕ)) (h : QI 30110134441897 31110 2343 2400 (2^d) 0 a u)
    (hdg : d < g := by decide) (hlen : a+l.length=b := by decide)
    (hok : allOk 30110134441897 31110 2343 d a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 30110134441897 31110 d g 0 15 (filt 2400 FL) (filt 31111 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : QI 30110134441897 31110 2343 2400 (2^d) 0 b v := by
  have hh := blockI (Re := 2343) (ke := 2400) (dd := 15) (g := g)
    (okF (k := 31111) (by decide) (by decide)) (sortedF 31111) (okF (k := 2400) (by decide) (by decide))
    (by decide) hdg (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
theorem cv {D D' j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D := by decide) (hD' : 0 < D' := by decide)
    (he : j * D = j' * D' := by decide) (h : QI 30110134441897 31110 2343 2400 D 0 j v) : QI 30110134441897 31110 2343 2400 D' 0 j' v := QI_conv hD hD' he h
theorem c12_0 : QI 30110134441897 31110 2343 2400 (2^12) 0 0 (0,0) := cv (h := q0)
abbrev q12_4 : QI 30110134441897 31110 2343 2400 (2^12) 0 4 (3156,16777842) := adv 12 13 [(0,31111,31110),(1,31111,31110),(2,31111,31110),(3,29536,31110)] c12_0
theorem c10_16 : QI 30110134441897 31110 2343 2400 (2^10) 0 16 (3156,16777842) := cv (h := q12_4)
abbrev q10_17 : QI 30110134441897 31110 2343 2400 (2^10) 0 17 (3360,80637955) := adv 10 11 [(16,27799,30312)] c10_16
abbrev q10_18 : QI 30110134441897 31110 2343 2400 (2^10) 0 18 (3552,187272236) := adv 10 11 [(17,26255,29407)] q10_17
abbrev q10_19 : QI 30110134441897 31110 2343 2400 (2^10) 0 19 (3742,330264031) := adv 10 11 [(18,24873,28578)] q10_18
abbrev q10_20 : QI 30110134441897 31110 2343 2400 (2^10) 0 20 (3932,500514044) := adv 10 11 [(19,23629,27816)] q10_19
abbrev q10_21 : QI 30110134441897 31110 2343 2400 (2^10) 0 21 (4139,698122142) := adv 10 11 [(20,22504,27112)] q10_20
abbrev q10_22 : QI 30110134441897 31110 2343 2400 (2^10) 0 22 (4322,918864053) := adv 10 11 [(21,21481,26458)] q10_21
abbrev q10_23 : QI 30110134441897 31110 2343 2400 (2^10) 0 23 (4502,1160436531) := adv 10 11 [(22,20547,25850)] q10_22
abbrev q10_24 : QI 30110134441897 31110 2343 2400 (2^10) 0 24 (4695,1418223702) := adv 10 11 [(23,19691,25282)] q10_23
abbrev q10_25 : QI 30110134441897 31110 2343 2400 (2^10) 0 25 (4883,1690869641) := adv 10 11 [(24,18904,24749)] q10_24
abbrev q10_26 : QI 30110134441897 31110 2343 2400 (2^10) 0 26 (5076,1971481059) := adv 10 11 [(25,18177,24249)] q10_25
abbrev q10_27 : QI 30110134441897 31110 2343 2400 (2^10) 0 27 (5260,2263586963) := adv 10 11 [(26,17503,23778)] q10_26
abbrev q10_28 : QI 30110134441897 31110 2343 2400 (2^10) 0 28 (5458,2564950570) := adv 10 11 [(27,16878,23334)] q10_27
abbrev q10_29 : QI 30110134441897 31110 2343 2400 (2^10) 0 29 (5647,2874570528) := adv 10 11 [(28,16296,22913)] q10_28
abbrev q10_30 : QI 30110134441897 31110 2343 2400 (2^10) 0 30 (5823,3187953306) := adv 10 11 [(29,15753,22515)] q10_29
abbrev q10_31 : QI 30110134441897 31110 2343 2400 (2^10) 0 31 (6007,3508368755) := adv 10 11 [(30,15245,22136)] q10_30
abbrev q10_32 : QI 30110134441897 31110 2343 2400 (2^10) 0 32 (6186,3835602100) := adv 10 11 [(31,14769,21776)] q10_31
abbrev q10_33 : QI 30110134441897 31110 2343 2400 (2^10) 0 33 (6378,4167867071) := adv 10 11 [(32,14321,21433)] q10_32
abbrev q10_34 : QI 30110134441897 31110 2343 2400 (2^10) 0 34 (6550,4502020929) := adv 10 11 [(33,13900,21106)] q10_33
abbrev q10_35 : QI 30110134441897 31110 2343 2400 (2^10) 0 35 (6739,4838773606) := adv 10 11 [(34,13503,20794)] q10_34
abbrev q10_36 : QI 30110134441897 31110 2343 2400 (2^10) 0 36 (6925,5177561578) := adv 10 11 [(35,13128,20494)] q10_35
abbrev q10_37 : QI 30110134441897 31110 2343 2400 (2^10) 0 37 (7109,5517793336) := adv 10 11 [(36,12773,20208)] q10_36
abbrev q10_38 : QI 30110134441897 31110 2343 2400 (2^10) 0 38 (7293,5861277885) := adv 10 11 [(37,12437,19933)] q10_37
abbrev q10_39 : QI 30110134441897 31110 2343 2400 (2^10) 0 39 (7468,6207077782) := adv 10 11 [(38,12118,19669)] q10_38
abbrev q10_40 : QI 30110134441897 31110 2343 2400 (2^10) 0 40 (7653,6553853772) := adv 10 11 [(39,11815,19415)] q10_39
abbrev q10_41 : QI 30110134441897 31110 2343 2400 (2^10) 0 41 (7831,6902660313) := adv 10 11 [(40,11527,19171)] q10_40
abbrev q10_42 : QI 30110134441897 31110 2343 2400 (2^10) 0 42 (8007,7250189868) := adv 10 11 [(41,11252,18935)] q10_41
abbrev q10_43 : QI 30110134441897 31110 2343 2400 (2^10) 0 43 (8192,7597161017) := adv 10 11 [(42,10991,18709)] q10_42
abbrev q10_44 : QI 30110134441897 31110 2343 2400 (2^10) 0 44 (8371,7943359333) := adv 10 11 [(43,10741,18490)] q10_43
abbrev q10_45 : QI 30110134441897 31110 2343 2400 (2^10) 0 45 (8543,8289472812) := adv 10 11 [(44,10502,18278)] q10_44
abbrev q10_46 : QI 30110134441897 31110 2343 2400 (2^10) 0 46 (8731,8632923515) := adv 10 11 [(45,10274,18074)] q10_45
abbrev q10_47 : QI 30110134441897 31110 2343 2400 (2^10) 0 47 (8915,8978439298) := adv 10 11 [(46,10055,17877)] q10_46
abbrev q10_48 : QI 30110134441897 31110 2343 2400 (2^10) 0 48 (9083,9322466371) := adv 10 11 [(47,9846,17685)] q10_47
abbrev q10_49 : QI 30110134441897 31110 2343 2400 (2^10) 0 49 (9262,9665823890) := adv 10 11 [(48,9645,17500)] q10_48
abbrev q10_50 : QI 30110134441897 31110 2343 2400 (2^10) 0 50 (9449,10009865475) := adv 10 11 [(49,9452,17321)] q10_49
abbrev q10_51 : QI 30110134441897 31110 2343 2400 (2^10) 0 51 (9615,10352146398) := adv 10 11 [(50,9267,17147)] q10_50
abbrev q10_52 : QI 30110134441897 31110 2343 2400 (2^10) 0 52 (9795,10695603342) := adv 10 11 [(51,9089,16978)] q10_51
abbrev q10_53 : QI 30110134441897 31110 2343 2400 (2^10) 0 53 (9968,11037192034) := adv 10 11 [(52,8917,16814)] q10_52
abbrev q10_54 : QI 30110134441897 31110 2343 2400 (2^10) 0 54 (10143,11377402153) := adv 10 11 [(53,8752,16654)] q10_53
abbrev q10_55 : QI 30110134441897 31110 2343 2400 (2^10) 0 55 (10318,11719604502) := adv 10 11 [(54,8593,16499)] q10_54
abbrev q10_56 : QI 30110134441897 31110 2343 2400 (2^10) 0 56 (10490,12060515332) := adv 10 11 [(55,8439,16349)] q10_55
abbrev q10_57 : QI 30110134441897 31110 2343 2400 (2^10) 0 57 (10665,12397612338) := adv 10 11 [(56,8291,16202)] q10_56
abbrev q10_58 : QI 30110134441897 31110 2343 2400 (2^10) 0 58 (10840,12733961049) := adv 10 11 [(57,8149,16059)] q10_57
abbrev q10_59 : QI 30110134441897 31110 2343 2400 (2^10) 0 59 (11015,13070255689) := adv 10 11 [(58,8010,15920)] q10_58
abbrev q10_60 : QI 30110134441897 31110 2343 2400 (2^10) 0 60 (11198,13403729590) := adv 10 11 [(59,7877,15785)] q10_59
abbrev q10_61 : QI 30110134441897 31110 2343 2400 (2^10) 0 61 (11373,13735978889) := adv 10 11 [(60,7748,15653)] q10_60
abbrev q10_62 : QI 30110134441897 31110 2343 2400 (2^10) 0 62 (11544,14065950636) := adv 10 11 [(61,7623,15524)] q10_61
abbrev q10_63 : QI 30110134441897 31110 2343 2400 (2^10) 0 63 (11723,14396065738) := adv 10 11 [(62,7502,15398)] q10_62
abbrev q10_64 : QI 30110134441897 31110 2343 2400 (2^10) 0 64 (11895,14726889353) := adv 10 11 [(63,7385,15275)] q10_63
abbrev q10_65 : QI 30110134441897 31110 2343 2400 (2^10) 0 65 (12069,15053827426) := adv 10 11 [(64,7271,15156)] q10_64
abbrev q10_66 : QI 30110134441897 31110 2343 2400 (2^10) 0 66 (12233,15379424761) := adv 10 11 [(65,7161,15038)] q10_65
abbrev q10_67 : QI 30110134441897 31110 2343 2400 (2^10) 0 67 (12421,15702905022) := adv 10 11 [(66,7054,14924)] q10_66
abbrev q10_68 : QI 30110134441897 31110 2343 2400 (2^10) 0 68 (12585,16025570105) := adv 10 11 [(67,6950,14812)] q10_67
abbrev q10_69 : QI 30110134441897 31110 2343 2400 (2^10) 0 69 (12769,16345899758) := adv 10 11 [(68,6850,14703)] q10_68
abbrev q10_70 : QI 30110134441897 31110 2343 2400 (2^10) 0 70 (12933,16666139703) := adv 10 11 [(69,6752,14596)] q10_69
abbrev q10_71 : QI 30110134441897 31110 2343 2400 (2^10) 0 71 (13096,16984949437) := adv 10 11 [(70,6657,14491)] q10_70
abbrev q10_72 : QI 30110134441897 31110 2343 2400 (2^10) 0 72 (13275,17301158342) := adv 10 11 [(71,6564,14389)] q10_71
abbrev q10_73 : QI 30110134441897 31110 2343 2400 (2^10) 0 73 (13451,17617793513) := adv 10 11 [(72,6474,14289)] q10_72
abbrev q10_74 : QI 30110134441897 31110 2343 2400 (2^10) 0 74 (13626,17931966284) := adv 10 11 [(73,6387,14191)] q10_73
abbrev q10_75 : QI 30110134441897 31110 2343 2400 (2^10) 0 75 (13803,18243806842) := adv 10 11 [(74,6302,14094)] q10_74
abbrev q10_76 : QI 30110134441897 31110 2343 2400 (2^10) 0 76 (13971,18555193857) := adv 10 11 [(75,6219,14000)] q10_75
abbrev q10_77 : QI 30110134441897 31110 2343 2400 (2^10) 0 77 (14141,18866414386) := adv 10 11 [(76,6138,13908)] q10_76
abbrev q10_78 : QI 30110134441897 31110 2343 2400 (2^10) 0 78 (14306,19175959822) := adv 10 11 [(77,6059,13817)] q10_77
abbrev q10_79 : QI 30110134441897 31110 2343 2400 (2^10) 0 79 (14479,19484535557) := adv 10 11 [(78,5983,13728)] q10_78
abbrev q10_80 : QI 30110134441897 31110 2343 2400 (2^10) 0 80 (14643,19788801529) := adv 10 11 [(79,5908,13641)] q10_79
abbrev q10_81 : QI 30110134441897 31110 2343 2400 (2^10) 0 81 (14811,20092733805) := adv 10 11 [(80,5835,13555)] q10_80
abbrev q10_82 : QI 30110134441897 31110 2343 2400 (2^10) 0 82 (14978,20396592702) := adv 10 11 [(81,5764,13471)] q10_81
abbrev q10_83 : QI 30110134441897 31110 2343 2400 (2^10) 0 83 (15139,20698085441) := adv 10 11 [(82,5694,13389)] q10_82
abbrev q10_84 : QI 30110134441897 31110 2343 2400 (2^10) 0 84 (15314,20998490397) := adv 10 11 [(83,5627,13308)] q10_83
abbrev q10_85 : QI 30110134441897 31110 2343 2400 (2^10) 0 85 (15487,21298618183) := adv 10 11 [(84,5560,13229)] q10_84
abbrev q10_86 : QI 30110134441897 31110 2343 2400 (2^10) 0 86 (15647,21596328583) := adv 10 11 [(85,5496,13151)] q10_85
abbrev q10_87 : QI 30110134441897 31110 2343 2400 (2^10) 0 87 (15817,21892361212) := adv 10 11 [(86,5433,13074)] q10_86
abbrev q10_88 : QI 30110134441897 31110 2343 2400 (2^10) 0 88 (16001,22189872130) := adv 10 11 [(87,5371,12999)] q10_87
abbrev q10_89 : QI 30110134441897 31110 2343 2400 (2^10) 0 89 (16163,22484865455) := adv 10 11 [(88,5310,12925)] q10_88
abbrev q10_90 : QI 30110134441897 31110 2343 2400 (2^10) 0 90 (16334,22778195547) := adv 10 11 [(89,5251,12852)] q10_89
abbrev q10_91 : QI 30110134441897 31110 2343 2400 (2^10) 0 91 (16513,23069737913) := adv 10 11 [(90,5194,12780)] q10_90
abbrev q10_92 : QI 30110134441897 31110 2343 2400 (2^10) 0 92 (16676,23360346080) := adv 10 11 [(91,5137,12710)] q10_91
abbrev q10_93 : QI 30110134441897 31110 2343 2400 (2^10) 0 93 (16844,23648910320) := adv 10 11 [(92,5082,12640)] q10_92
abbrev q10_94 : QI 30110134441897 31110 2343 2400 (2^10) 0 94 (17013,23937140514) := adv 10 11 [(93,5028,12572)] q10_93
abbrev q10_95 : QI 30110134441897 31110 2343 2400 (2^10) 0 95 (17180,24222350946) := adv 10 11 [(94,4975,12505)] q10_94
abbrev q10_96 : QI 30110134441897 31110 2343 2400 (2^10) 0 96 (17348,24507407996) := adv 10 11 [(95,4923,12439)] q10_95
abbrev q10_97 : QI 30110134441897 31110 2343 2400 (2^10) 0 97 (17521,24792615570) := adv 10 11 [(96,4873,12374)] q10_96
abbrev q10_98 : QI 30110134441897 31110 2343 2400 (2^10) 0 98 (17682,25077256858) := adv 10 11 [(97,4823,12310)] q10_97
abbrev q10_99 : QI 30110134441897 31110 2343 2400 (2^10) 0 99 (17849,25358637612) := adv 10 11 [(98,4774,12247)] q10_98
abbrev q10_100 : QI 30110134441897 31110 2343 2400 (2^10) 0 100 (18011,25638246784) := adv 10 11 [(99,4726,12185)] q10_99
abbrev q10_101 : QI 30110134441897 31110 2343 2400 (2^10) 0 101 (18179,25916257604) := adv 10 11 [(100,4680,12124)] q10_100
abbrev q10_102 : QI 30110134441897 31110 2343 2400 (2^10) 0 102 (18354,26195506734) := adv 10 11 [(101,4634,12064)] q10_101
abbrev q10_104 : QI 30110134441897 31110 2343 2400 (2^10) 0 104 (18689,26745071249) := adv 10 11 [(102,4589,12005),(103,4545,11946)] q10_102
abbrev q10_106 : QI 30110134441897 31110 2343 2400 (2^10) 0 106 (19014,27292640072) := adv 10 11 [(104,4501,11889),(105,4459,11832)] q10_104
abbrev q10_108 : QI 30110134441897 31110 2343 2400 (2^10) 0 108 (19353,27835597117) := adv 10 11 [(106,4417,11776),(107,4376,11721)] q10_106
abbrev q10_110 : QI 30110134441897 31110 2343 2400 (2^10) 0 110 (19687,28372418443) := adv 10 11 [(108,4336,11667),(109,4297,11613)] q10_108
abbrev q10_112 : QI 30110134441897 31110 2343 2400 (2^10) 0 112 (20023,28904642781) := adv 10 11 [(110,4258,11560),(111,4220,11508)] q10_110
abbrev q10_114 : QI 30110134441897 31110 2343 2400 (2^10) 0 114 (20353,29432584883) := adv 10 11 [(112,4183,11456),(113,4146,11405)] q10_112
abbrev q10_116 : QI 30110134441897 31110 2343 2400 (2^10) 0 116 (20666,29957024696) := adv 10 11 [(114,4110,11355),(115,4075,11306)] q10_114
abbrev q10_118 : QI 30110134441897 31110 2343 2400 (2^10) 0 118 (21003,30474943838) := adv 10 11 [(116,4040,11257),(117,4005,11209)] q10_116
abbrev q10_120 : QI 30110134441897 31110 2343 2400 (2^10) 0 120 (21339,30989270008) := adv 10 11 [(118,3972,11161),(119,3939,11114)] q10_118
abbrev q10_122 : QI 30110134441897 31110 2343 2400 (2^10) 0 122 (21675,31502450992) := adv 10 11 [(120,3906,11068),(121,3874,11022)] q10_120
abbrev q10_124 : QI 30110134441897 31110 2343 2400 (2^10) 0 124 (22002,32010300046) := adv 10 11 [(122,3843,10977),(123,3812,10932)] q10_122
abbrev q10_126 : QI 30110134441897 31110 2343 2400 (2^10) 0 126 (22322,32514061367) := adv 10 11 [(124,3781,10888),(125,3751,10844)] q10_124
abbrev q10_128 : QI 30110134441897 31110 2343 2400 (2^10) 0 128 (22644,33011139339) := adv 10 11 [(126,3722,10801),(127,3693,10758)] q10_126
abbrev q10_130 : QI 30110134441897 31110 2343 2400 (2^10) 0 130 (22976,33508436997) := adv 10 11 [(128,3664,10716),(129,3636,10675)] q10_128
abbrev q10_132 : QI 30110134441897 31110 2343 2400 (2^10) 0 132 (23316,34001397860) := adv 10 11 [(130,3608,10634),(131,3581,10593)] q10_130
abbrev q10_134 : QI 30110134441897 31110 2343 2400 (2^10) 0 134 (23636,34490558737) := adv 10 11 [(132,3554,10553),(133,3527,10513)] q10_132
abbrev q10_136 : QI 30110134441897 31110 2343 2400 (2^10) 0 136 (23962,34976771079) := adv 10 11 [(134,3501,10474),(135,3475,10435)] q10_134
abbrev q10_139 : QI 30110134441897 31110 2343 2400 (2^10) 0 139 (24456,35700696522) := adv 10 11 [(136,3450,10396),(137,3425,10358),(138,3400,10321)] q10_136
abbrev q10_142 : QI 30110134441897 31110 2343 2400 (2^10) 0 142 (24937,36415634504) := adv 10 11 [(139,3376,10284),(140,3352,10247),(141,3329,10210)] q10_139
abbrev q10_145 : QI 30110134441897 31110 2343 2400 (2^10) 0 145 (25412,37124115079) := adv 10 11 [(142,3305,10174),(143,3282,10139),(144,3260,10103)] q10_142
abbrev q10_148 : QI 30110134441897 31110 2343 2400 (2^10) 0 148 (25892,37824189894) := adv 10 11 [(145,3237,10068),(146,3215,10034),(147,3194,10000)] q10_145
abbrev q10_151 : QI 30110134441897 31110 2343 2400 (2^10) 0 151 (26385,38516656017) := adv 10 11 [(148,3172,9966),(149,3151,9932),(150,3130,9899)] q10_148
abbrev q10_154 : QI 30110134441897 31110 2343 2400 (2^10) 0 154 (26867,39201070097) := adv 10 11 [(151,3110,9866),(152,3089,9834),(153,3069,9802)] q10_151
abbrev q10_157 : QI 30110134441897 31110 2343 2400 (2^10) 0 157 (27374,39874673776) := adv 10 11 [(154,3049,9770),(155,3030,9738),(156,3011,9707)] q10_154
abbrev q10_160 : QI 30110134441897 31110 2343 2400 (2^10) 0 160 (27867,40543255910) := adv 10 11 [(157,2992,9676),(158,2973,9645),(159,2954,9615)] q10_157
abbrev q10_163 : QI 30110134441897 31110 2343 2400 (2^10) 0 163 (28353,41204568958) := adv 10 11 [(160,2936,9585),(161,2918,9555),(162,2900,9525)] q10_160
abbrev q10_166 : QI 30110134441897 31110 2343 2400 (2^10) 0 166 (28825,41857106920) := adv 10 11 [(163,2882,9496),(164,2865,9467),(165,2847,9438)] q10_163
abbrev q10_170 : QI 30110134441897 31110 2343 2400 (2^10) 0 170 (29472,42716447649) := adv 10 11 [(166,2830,9410),(167,2814,9382),(168,2797,9354),(169,2780,9326)] q10_166
abbrev q10_174 : QI 30110134441897 31110 2343 2400 (2^10) 0 174 (30124,43570030659) := adv 10 11 [(170,2764,9299),(171,2748,9271),(172,2732,9244),(173,2717,9218)] q10_170
abbrev q10_178 : QI 30110134441897 31110 2343 2400 (2^10) 0 178 (30751,44413342185) := adv 10 11 [(174,2701,9191),(175,2686,9165),(176,2670,9139),(177,2655,9113)] q10_174
abbrev q10_182 : QI 30110134441897 31110 2343 2400 (2^10) 0 182 (31369,45251098590) := adv 10 11 [(178,2641,9087),(179,2626,9062),(180,2611,9037),(181,2597,9012)] q10_178
abbrev q10_186 : QI 30110134441897 31110 2343 2400 (2^10) 0 186 (32010,46074478983) := adv 10 11 [(182,2583,8987),(183,2569,8962),(184,2555,8938),(185,2541,8914)] q10_182
abbrev q10_190 : QI 30110134441897 31110 2343 2400 (2^10) 0 190 (32639,46889019971) := adv 10 11 [(186,2528,8890),(187,2514,8866),(188,2501,8842),(189,2488,8819)] q10_186
abbrev q10_194 : QI 30110134441897 31110 2343 2400 (2^10) 0 194 (33291,47690990549) := adv 10 11 [(190,2475,8796),(191,2462,8773),(192,2449,8750),(193,2437,8727)] q10_190
abbrev q10_199 : QI 30110134441897 31110 2343 2400 (2^10) 0 199 (34058,48676090145) := adv 10 11 [(194,2424,8704),(195,2412,8682),(196,2399,8660),(197,2387,8638),(198,2375,8616)] q10_194
abbrev q10_204 : QI 30110134441897 31110 2343 2400 (2^10) 0 204 (34857,49648921217) := adv 10 11 [(199,2363,8594),(200,2352,8573),(201,2343,8551),(202,2343,8530),(203,2343,8509)] q10_199
abbrev q10_208 : QI 30110134441897 31110 2343 2400 (2^10) 0 208 (35495,50409789609) := adv 10 11 [(204,2343,8488),(205,2343,8468),(206,2343,8447),(207,2343,8427)] q10_204
theorem c12_52 : QI 30110134441897 31110 2343 2400 (2^12) 0 52 (35495,50409789609) := cv (h := q10_208)
abbrev q12_53 : QI 30110134441897 31110 2343 2400 (2^12) 0 53 (36137,51148644953) := adv 12 13 [(52,2343,8406)] c12_52
abbrev q12_54 : QI 30110134441897 31110 2343 2400 (2^12) 0 54 (36770,51872713397) := adv 12 13 [(53,2343,8327)] q12_53
abbrev q12_55 : QI 30110134441897 31110 2343 2400 (2^12) 0 55 (37401,52574121437) := adv 12 13 [(54,2343,8249)] q12_54
abbrev q12_56 : QI 30110134441897 31110 2343 2400 (2^12) 0 56 (38012,53258283582) := adv 12 13 [(55,2343,8174)] q12_55
abbrev q12_57 : QI 30110134441897 31110 2343 2400 (2^12) 0 57 (38624,53930078377) := adv 12 13 [(56,2343,8101)] q12_56
abbrev q12_58 : QI 30110134441897 31110 2343 2400 (2^12) 0 58 (39271,54582552999) := adv 12 13 [(57,2343,8029)] q12_57
abbrev q12_59 : QI 30110134441897 31110 2343 2400 (2^12) 0 59 (39908,55220400683) := adv 12 13 [(58,2343,7960)] q12_58
abbrev q12_60 : QI 30110134441897 31110 2343 2400 (2^12) 0 60 (40527,55846454357) := adv 12 13 [(59,2343,7892)] q12_59
abbrev q12_62 : QI 30110134441897 31110 2343 2400 (2^12) 0 62 (41776,57049270912) := adv 12 13 [(60,2343,7826),(61,2343,7761)] q12_60
abbrev q12_64 : QI 30110134441897 31110 2343 2400 (2^12) 0 64 (43034,58204690964) := adv 12 13 [(62,2343,7699),(63,2343,7637)] q12_62
abbrev q12_66 : QI 30110134441897 31110 2343 2400 (2^12) 0 66 (44266,59307121500) := adv 12 13 [(64,2343,7577),(65,2343,7519)] q12_64
abbrev q12_68 : QI 30110134441897 31110 2343 2400 (2^12) 0 68 (45502,60367261921) := adv 12 13 [(66,2343,7462),(67,2343,7406)] q12_66
abbrev q12_70 : QI 30110134441897 31110 2343 2400 (2^12) 0 70 (46732,61381027843) := adv 12 13 [(68,2343,7351),(69,2343,7298)] q12_68
abbrev q12_72 : QI 30110134441897 31110 2343 2400 (2^12) 0 72 (47984,62357393895) := adv 12 13 [(70,2343,7245),(71,2343,7194)] q12_70
abbrev q12_75 : QI 30110134441897 31110 2343 2400 (2^12) 0 75 (49829,63746076054) := adv 12 13 [(72,2343,7144),(73,2343,7095),(74,2343,7047)] q12_72
abbrev q12_78 : QI 30110134441897 31110 2343 2400 (2^12) 0 78 (51643,65060961781) := adv 12 13 [(75,2343,7000),(76,2343,6953),(77,2343,6908)] q12_75
abbrev q12_81 : QI 30110134441897 31110 2343 2400 (2^12) 0 81 (53472,66302407558) := adv 12 13 [(78,2343,6864),(79,2343,6820),(80,2343,6777)] q12_78
abbrev q12_85 : QI 30110134441897 31110 2343 2400 (2^12) 0 85 (55921,67857079881) := adv 12 13 [(81,2343,6735),(82,2343,6694),(83,2343,6654),(84,2343,6614)] q12_81
abbrev q12_89 : QI 30110134441897 31110 2343 2400 (2^12) 0 89 (58364,69313481802) := adv 12 13 [(85,2343,6575),(86,2343,6537),(87,2343,6499),(88,2343,6462)] q12_85
abbrev q12_94 : QI 30110134441897 31110 2343 2400 (2^12) 0 94 (61381,71004887174) := adv 12 13 [(89,2343,6425),(90,2343,6390),(91,2343,6354),(92,2343,6320),(93,2343,6286)] q12_89
abbrev q12_100 : QI 30110134441897 31110 2343 2400 (2^12) 0 100 (64992,72866984505) := adv 12 13 [(94,2343,6252),(95,2343,6219),(96,2343,6187),(97,2343,6155),(98,2343,6123),(99,2343,6092)] q12_94
abbrev q12_107 : QI 30110134441897 31110 2343 2400 (2^12) 0 107 (69215,74836495072) := adv 12 13 [(100,2343,6062),(101,2343,6032),(102,2343,6002),(103,2343,5973),(104,2343,5944),(105,2343,5916),(106,2343,5888)] q12_100
abbrev q12_108 : QI 30110134441897 31110 2343 2400 (2^12) 0 108 (69813,75105158897) := adv 12 13 [(107,2343,5860)] q12_107
theorem c13_54 : QI 30110134441897 31110 2343 2400 (2^13) 0 54 (69813,75105158897) := cv (h := q12_108)
abbrev q13_58 : QI 30110134441897 31110 2343 2400 (2^13) 0 58 (74572,77102397888) := adv 13 14 [(54,2343,5833),(55,2343,5779),(56,2343,5728),(57,2343,5677)] c13_54
abbrev q13_63 : QI 30110134441897 31110 2343 2400 (2^13) 0 63 (80488,79321173955) := adv 13 14 [(58,2343,5628),(59,2343,5580),(60,2343,5533),(61,2343,5488),(62,2343,5443)] q13_58
abbrev q13_69 : QI 30110134441897 31110 2343 2400 (2^13) 0 69 (87561,81637131544) := adv 13 14 [(63,2343,5400),(64,2343,5358),(65,2343,5316),(66,2343,5276),(67,2343,5236),(68,2343,5198)] q13_63
abbrev q13_77 : QI 30110134441897 31110 2343 2400 (2^13) 0 77 (96935,84282287594) := adv 13 14 [(69,2343,5160),(70,2343,5123),(71,2343,5087),(72,2343,5051),(73,2343,5016),(74,2343,4982),(75,2343,4949),(76,2343,4916)] q13_69
abbrev q13_85 : QI 30110134441897 31110 2343 2400 (2^13) 0 85 (106209,86512303415) := adv 13 14 [(77,2343,4884),(78,2343,4853),(79,2343,4822),(80,2343,4792),(81,2343,4762),(82,2343,4733),(83,2343,4705),(84,2343,4676)] q13_77
abbrev q13_93 : QI 30110134441897 31110 2343 2400 (2^13) 0 93 (115486,88403037556) := adv 13 14 [(85,2343,4649),(86,2343,4622),(87,2343,4595),(88,2343,4569),(89,2343,4543),(90,2343,4518),(91,2343,4493),(92,2343,4468)] q13_85
abbrev q13_101 : QI 30110134441897 31110 2343 2400 (2^13) 0 101 (124616,90030986833) := adv 13 14 [(93,2343,4444),(94,2343,4421),(95,2343,4397),(96,2343,4374),(97,2343,4352),(98,2343,4329),(99,2343,4308),(100,2343,4286)] q13_93
abbrev q13_109 : QI 30110134441897 31110 2343 2400 (2^13) 0 109 (133729,91442599449) := adv 13 14 [(101,2343,4265),(102,2343,4244),(103,2343,4223),(104,2343,4203),(105,2343,4183),(106,2343,4163),(107,2343,4143),(108,2343,4124)] q13_101
abbrev q13_117 : QI 30110134441897 31110 2343 2400 (2^13) 0 117 (142854,92682612469) := adv 13 14 [(109,2343,4105),(110,2343,4086),(111,2343,4068),(112,2343,4050),(113,2343,4032),(114,2343,4014),(115,2343,3997),(116,2343,3979)] q13_109
abbrev q13_125 : QI 30110134441897 31110 2343 2400 (2^13) 0 125 (151896,93773012064) := adv 13 14 [(117,2343,3962),(118,2343,3945),(119,2343,3929),(120,2343,3912),(121,2343,3896),(122,2343,3880),(123,2343,3864),(124,2343,3849)] q13_117
abbrev q13_133 : QI 30110134441897 31110 2343 2400 (2^13) 0 133 (160905,94724214209) := adv 13 14 [(125,2343,3833),(126,2343,3818),(127,2343,3803),(128,2343,3788),(129,2343,3773),(130,2343,3759),(131,2343,3745),(132,2343,3730)] q13_125
abbrev q13_134 : QI 30110134441897 31110 2343 2400 (2^13) 0 134 (162017,94837714418) := adv 13 14 [(133,2343,3716)] q13_133
theorem c14_67 : QI 30110134441897 31110 2343 2400 (2^14) 0 67 (162017,94837714418) := cv (h := q13_134)
abbrev q14_75 : QI 30110134441897 31110 2343 2400 (2^14) 0 75 (179841,96400544020) := adv 14 15 [(67,2343,3702),(68,2343,3675),(69,2343,3648),(70,2343,3622),(71,2343,3597),(72,2343,3571),(73,2343,3547),(74,2343,3523)] c14_67
abbrev q14_83 : QI 30110134441897 31110 2343 2400 (2^14) 0 83 (197651,97639186163) := adv 14 15 [(75,2343,3499),(76,2343,3476),(77,2343,3454),(78,2343,3431),(79,2343,3409),(80,2343,3388),(81,2343,3367),(82,2343,3347)] q14_75
abbrev q14_91 : QI 30110134441897 31110 2343 2400 (2^14) 0 91 (215238,98627191740) := adv 14 15 [(83,2343,3326),(84,2343,3306),(85,2343,3287),(86,2343,3268),(87,2343,3249),(88,2343,3230),(89,2343,3212),(90,2343,3194)] q14_83
abbrev q14_99 : QI 30110134441897 31110 2343 2400 (2^14) 0 99 (232826,99424413824) := adv 14 15 [(91,2343,3177),(92,2343,3159),(93,2343,3142),(94,2343,3126),(95,2343,3109),(96,2343,3093),(97,2343,3077),(98,2343,3061)] q14_91
abbrev q14_107 : QI 30110134441897 31110 2343 2400 (2^14) 0 107 (250206,100050045860) := adv 14 15 [(99,2343,3046),(100,2343,3030),(101,2343,3015),(102,2343,3000),(103,2343,2986),(104,2343,2971),(105,2343,2957),(106,2343,2943)] q14_99
abbrev q14_115 : QI 30110134441897 31110 2343 2400 (2^14) 0 115 (267552,100533877025) := adv 14 15 [(107,2343,2929),(108,2343,2916),(109,2343,2902),(110,2343,2889),(111,2343,2876),(112,2343,2863),(113,2343,2851),(114,2343,2838)] q14_107
abbrev q14_123 : QI 30110134441897 31110 2343 2400 (2^14) 0 123 (284806,100908475649) := adv 14 15 [(115,2343,2826),(116,2343,2814),(117,2343,2801),(118,2343,2790),(119,2343,2778),(120,2343,2766),(121,2343,2755),(122,2343,2743)] q14_115
abbrev q14_131 : QI 30110134441897 31110 2343 2400 (2^14) 0 131 (301995,101200569904) := adv 14 15 [(123,2343,2732),(124,2343,2721),(125,2343,2710),(126,2343,2700),(127,2343,2689),(128,2343,2678),(129,2343,2668),(130,2343,2658)] q14_123
abbrev q14_139 : QI 30110134441897 31110 2343 2400 (2^14) 0 139 (319137,101418870228) := adv 14 15 [(131,2343,2647),(132,2343,2637),(133,2343,2627),(134,2343,2618),(135,2343,2608),(136,2343,2598),(137,2343,2589),(138,2343,2579)] q14_131
abbrev q14_147 : QI 30110134441897 31110 2343 2400 (2^14) 0 147 (336180,101578372709) := adv 14 15 [(139,2343,2570),(140,2343,2561),(141,2343,2552),(142,2343,2543),(143,2343,2534),(144,2343,2525),(145,2343,2516),(146,2343,2508)] q14_139
abbrev q14_155 : QI 30110134441897 31110 2343 2400 (2^14) 0 155 (353254,101659853171) := adv 14 15 [(147,2343,2499),(148,2343,2491),(149,2343,2482),(150,2343,2474),(151,2343,2466),(152,2343,2458),(153,2343,2450),(154,2343,2442)] q14_147
abbrev q14_163 : QI 30110134441897 31110 2343 2400 (2^14) 0 163 (370208,101709302349) := adv 14 15 [(155,2343,2434),(156,2343,2426),(157,2343,2418),(158,2343,2411),(159,2343,2403),(160,2343,2395),(161,2343,2388),(162,2343,2381)] q14_155
abbrev q14_168 : QI 30110134441897 31110 2343 2400 (2^14) 0 168 (380757,101717506390) := adv 14 15 [(163,2343,2373),(164,2343,2366),(165,2343,2359),(166,2343,2352),(167,2343,2345)] q14_163
theorem qfin : C 2688 (380757,101717506390) := cv (h := q14_168)
end H2EI2
end
section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI2
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size2342 : (primes 2342).length = 347 := by decide +kernel
theorem pi2342 : Nat.primeCounting 2342 = 347 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2342
theorem card_S : (Sset 2343 31110).card = 3003 := by
  have h1 : Sset 2343 31110 = Nat.primesLE 31110 \ Nat.primesLE 2342 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 2342 ⊆ Nat.primesLE 31110 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi31110, pi2342]
theorem catI_exact : (∑ r ∈ Sset 2343 31110, Inner r (31110 + 1) 31110 30110134441897) = (-97253575919 : ℤ) := by
  have hU := QI_final H2EI2.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 30110134441897 / r / p ≤ 30110134441897 / 2343 / 2343 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (30110134441897 / r / p + 1) / 2 ≤ 2742446 := by
      have h2 : 30110134441897 / 2343 / 2343 = 5484892 := by decide
      omega
    omega)
  have hc := catI (x := 30110134441897) (y := 31110) (Re := 2343) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi31110] at hc
  have hq := sq_sum 3003 357 3350
  have hU' := (Int.natCast_modEq_iff (n := 0)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 3003, (k : ℤ) * ((k : ℤ) + 357 + 1 - 3350)) = Q at hc hq
  generalize (∑ r ∈ Sset 2343 31110, ∑ p ∈ Pset r 31110, (Fc 2400 (tt 30110134441897 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI2
end
section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
set_option maxRecDepth 100000 in
def v2P2 : leafSum 30110134441897 31110 175 2 f2 (posMask 31110 175 (primes 31110)) = 2130071573672 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N2 : leafSum 30110134441897 31110 175 2 f2 (negMask 31110 175 (primes 31110)) = 2100768481309 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_2 : Inner 2 (31110+1) 31110 30110134441897 ≡ 29303092363 [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [v2P2, v2N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P3 : leafSum 30110134441897 31110 175 3 f3 (posMask 31110 175 (primes 31110)) = 839147010056 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N3 : leafSum 30110134441897 31110 175 3 f3 (negMask 31110 175 (primes 31110)) = 836658260140 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_3 : Inner 3 (31110+1) 31110 30110134441897 ≡ 2488749916 [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [v2P3, v2N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P5 : leafSum 30110134441897 31110 175 5 f5 (posMask 31110 175 (primes 31110)) = 400871524750 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N5 : leafSum 30110134441897 31110 175 5 f5 (negMask 31110 175 (primes 31110)) = 417337049747 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_5 : Inner 5 (31110+1) 31110 30110134441897 ≡ (-16465524997 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [v2P5, v2N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P7 : leafSum 30110134441897 31110 175 7 f7 (posMask 31110 175 (primes 31110)) = 232818124934 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N7 : leafSum 30110134441897 31110 175 7 f7 (negMask 31110 175 (primes 31110)) = 261284915806 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_7 : Inner 7 (31110+1) 31110 30110134441897 ≡ (-28466790872 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [v2P7, v2N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P11 : leafSum 30110134441897 31110 175 11 f11 (posMask 31110 175 (primes 31110)) = 135317555420 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N11 : leafSum 30110134441897 31110 175 11 f11 (negMask 31110 175 (primes 31110)) = 169784252949 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_11 : Inner 11 (31110+1) 31110 30110134441897 ≡ (-34466697529 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [v2P11, v2N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v2P13 : leafSum 30110134441897 31110 175 13 f13 (posMask 31110 175 (primes 31110)) = 95701765408 := by decide +kernel
set_option maxRecDepth 100000 in
def v2N13 : leafSum 30110134441897 31110 175 13 f13 (negMask 31110 175 (primes 31110)) = 137458830122 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner2_13 : Inner 13 (31110+1) 31110 30110134441897 ≡ (-41757064714 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 30110134441897) (y := 31110) (s := 175) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [v2P13, v2N13] at h
  exact h.trans (by decide)
end H2Levels
end
section
open Finset
namespace H2Phi
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end
section
open Finset
open H2Phi H2Lmo H2Masks H2Enum H2Primes
namespace H2Assemble
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
end
section
open Finset H2TargetOrd H2TargetRank H2Rank H2Assemble H2Lmo
namespace H2Target
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
theorem identity2 : (Nat.primeCounting 30110134441897 : ℤ) + remaining 30110134441897 31110 5487271 = 119285421455 := by
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  have hr := sum_pi_sub_one 31110 5487271
  rw [hn, pi31110] at hr
  have hr' : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime, Nat.primeCounting (p-1)) = 72184320776 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord2, hr', hn]
  change _ + _ + (Nat.primeCounting 5487270 : ℤ) - _ - _ = _
  rw [pi5487270]
  decide
end H2Target
end
section
open Finset H2Lmo H2EasyI H2Levels
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
end H2Finish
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
theorem terms_exact {x k A S kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2)) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => 1 + Nat.primeCounting (x / p))).sum =
      lp.length * (Fc k A + Nat.primeCounting (k - 1)) +
        (lp.map (fun p => cntBits (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) S)).sum := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_exact (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) hPL hkt hcase (by omega)
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    rw [iht, ← he, hf]
    ring
noncomputable def p2stepE (x Y K S M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (ecnt T S)) M,
   walkE T M (List.reverse (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))
     0 0 (Nat.mod (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c))) M))
theorem p2_stepE {x Y K S M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hS : S ≤ 524286)
    (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepE x Y K S M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hmem : ∀ p ∈ ps, s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < s * S + S ∧ x / p < Y ^ 2 ∧
      Y ≤ x / p + 1 := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
    have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
    obtain ⟨hYp, hpK, hidx⟩ := hseg
    have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
    have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
    rw [hidx] at hd1 hd2
    have hpp : p * p ≤ x := by
      have : p ≤ K - 1 := by omega
      nlinarith [Nat.pow_le_pow_left this 2]
    have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
    refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
    have : x / p * p ≤ x := Nat.div_mul_le_self x p
    have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
    by_contra hc'; push Not at hc'
    nlinarith [Nat.mul_le_mul_right p hc']
  have hterms := terms_exact (x := x) (A := s * S) (S := S) hPLt hY hkt hcase ps hmem
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  have hTlt : T < 2 ^ S := segTab_lt _ _ _
  constructor
  · -- base
    have hf := Fc_exact (A := s * S) (S := S) (t := S) (Y := Y) hPLt hkt hcase le_rfl
    rw [Nat.mod_eq_of_lt hTlt, show s * S + S = (s + 1) * S by ring] at hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (ecnt T S)) M : ℕ) : ℤ) [ZMOD M]
    rw [ecnt_spec hTlt hS le_rfl, hf]
    show _ ≡ (((v.1 + cntBits T S) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    push_cast
    exact hb.add_right _
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    have hw := walkE_spec (T := T) (M := M) (N := S) hS
      ((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse) 0 0
      ((v.2 + lsum (fun _ => 1) ps * (v.1 + c)) % M) (by simp [cntBits, Nat.mod_one]) (by omega) (by
        intro a ha
        rw [List.mem_reverse, lmapN_eq, List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        have := hmem p hp
        show (x / p + 1) / 2 - s * S ≤ S
        omega)
    have hsum : (((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse).map
        (fun a => cntBits (T % 2 ^ a) S)).sum =
        (ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum := by
      rw [List.map_reverse, List.sum_reverse, lmapN_eq, List.map_map]; rfl
    rw [hsum] at hw
    have hw' := (Int.natCast_modEq_iff).mpr hw
    refine Int.ModEq.trans ?_ hw'.symm
    have e1 : (ps.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum =
        (((ps.map (fun p => 1 + Nat.primeCounting (x / p))).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e1, hterms, lsum_one]
    have hl := ha.add ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have hr : ((((v.2 + ps.length * (v.1 + c)) % M : ℕ) : ℤ)) ≡
        (v.2 : ℤ) + ps.length * ((v.1 : ℤ) + c) [ZMOD M] := by
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    have key := (hl.add_right ((ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum : ℕ)).trans
      (hr.add_right _).symm
    rw [Nat.cast_add (((v.2 + ps.length * (v.1 + c)) % M)), Nat.cast_add, Nat.cast_mul, ← add_assoc]
    rw [hT] at key
    push_cast at key ⊢
    exact key
theorem blockE {x Y K M c kt kp s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList (kp-1) lp)
    (hkt : 3 ≤ kt) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y) (hK : K ≤ kp^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (p2stepE x Y K 262144 M kp c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj z hz
  apply p2_stepE (kt := kt) ht hkt (by omega) (by decide) (by decide) hp hkp hkpY hK hc hx hxK hz _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
end H1P2E
end
section
open Finset H2P2 H2Blocks H2TargetRank H2Rank H2WheelF H2FL
namespace W844Large4
abbrev C := Q 30110134441897 31111 5487271 262144 0
theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _
private theorem cut : (3350:ℤ) ≡ (Nat.primeCounting 31110 : ℤ) [ZMOD 0] := by rw [pi31110] <;> rfl
theorem advance {a : ℕ} (n t : ℕ) {u v : V} (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 31111 ∨ (t ≤ 31111 ∧ 31111 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 30110134441897 31111 5487271 262144 0 2400 3350 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
def state4 : C 4 (152262,0) := advance 4 31111 state0
def state8 : C 8 (292598,0) := advance 4 2049 state4
def state12 : C 12 (428153,18388094295) := advance 4 2509 state8
def state16 : C 16 (560814,57011961503) := advance 4 2897 state12
def state20 : C 20 (691367,86889270476) := advance 4 3239 state16
def state24 : C 24 (820400,111367363758) := advance 4 3548 state20
def state28 : C 28 (948002,132026867589) := advance 4 3832 state24
def state32 : C 32 (1074522,150004879589) := advance 4 4097 state28
def state36 : C 36 (1200220,165815556518) := advance 4 4345 state32
def state40 : C 40 (1324881,179947703759) := advance 4 4580 state36
def state44 : C 44 (1448964,192770196357) := advance 4 4803 state40
def state48 : C 48 (1572312,204430441961) := advance 4 5017 state44
def state52 : C 52 (1695067,215297570581) := advance 4 5222 state48
def state56 : C 56 (1817296,225238016153) := advance 4 5419 state52
def state60 : C 60 (1939035,234570186625) := advance 4 5609 state56
def state64 : C 64 (2060340,243232864453) := advance 4 5793 state60
def state68 : C 68 (2180906,251428283557) := advance 4 5971 state64
def state72 : C 72 (2301306,259153861559) := advance 4 6145 state68
def state76 : C 76 (2421558,266525546772) := advance 4 6313 state72
def state80 : C 80 (2541052,273448043596) := advance 4 6477 state76
def state84 : C 84 (2660306,280086764495) := advance 4 6637 state80
def state88 : C 88 (2779456,286383810714) := advance 4 6793 state84
def state92 : C 92 (2897958,292318304969) := advance 4 6946 state88
def state96 : C 96 (3016466,298110454196) := advance 4 7095 state92
def state100 : C 100 (3134563,303700291051) := advance 4 7241 state96
def state104 : C 104 (3252253,309014718332) := advance 4 7385 state100
def state108 : C 108 (3369894,314111187687) := advance 4 7525 state104
def state112 : C 112 (3487305,319111402496) := advance 4 7663 state108
def state116 : C 116 (3604442,323874270267) := advance 4 7799 state112
def state120 : C 120 (3721229,328489063366) := advance 4 7932 state116
def state124 : C 124 (3837846,333077624679) := advance 4 8063 state120
def state128 : C 128 (3954460,337301662580) := advance 4 8193 state124
def state132 : C 132 (4070694,341442413945) := advance 4 8320 state128
def state136 : C 136 (4186802,345602260711) := advance 4 8445 state132
def state140 : C 140 (4302790,349573993180) := advance 4 8568 state136
def state144 : C 144 (4418469,353326018133) := advance 4 8689 state140
def state148 : C 148 (4533927,357169613695) := advance 4 8809 state144
def state152 : C 152 (4649139,360739627320) := advance 4 8928 state148
def state156 : C 156 (4764455,364209354920) := advance 4 9044 state152
def state160 : C 160 (4879457,367658155316) := advance 4 9159 state156
def state164 : C 164 (4994215,371071597402) := advance 4 9273 state160
def state168 : C 168 (5108929,374397378166) := advance 4 9386 state164
def state172 : C 172 (5223387,377602334450) := advance 4 9497 state168
def state176 : C 176 (5337847,380761959605) := advance 4 9606 state172
def state180 : C 180 (5452030,383919828955) := advance 4 9715 state176
def state184 : C 184 (5566279,387045120885) := advance 4 9822 state180
def state188 : C 188 (5680403,389920398435) := advance 4 9929 state184
def state192 : C 192 (5794057,392904624329) := advance 4 10034 state188
def state196 : C 196 (5908001,395638350714) := advance 4 10138 state192
def state200 : C 200 (6021660,398383357479) := advance 4 10241 state196
def state204 : C 204 (6135010,401108559601) := advance 4 10342 state200
def state208 : C 208 (6248634,403728964774) := advance 4 10443 state204
def state212 : C 212 (6361888,406346687323) := advance 4 10543 state208
def state216 : C 216 (6475043,409011786844) := advance 4 10642 state212
def state220 : C 220 (6587798,411514009309) := advance 4 10740 state216
def state224 : C 224 (6700746,413940046921) := advance 4 10837 state220
def state228 : C 228 (6813400,416380190412) := advance 4 10934 state224
def state232 : C 232 (6926078,418841006864) := advance 4 11029 state228
def state236 : C 236 (7038674,421230300956) := advance 4 11124 state232
def state240 : C 240 (7151283,423565765493) := advance 4 11218 state236
def state244 : C 244 (7263659,425750109203) := advance 4 11311 state240
def state248 : C 248 (7376065,427895325840) := advance 4 11403 state244
def state252 : C 252 (7488233,430222506359) := advance 4 11495 state248
def state256 : C 256 (7600204,432388553831) := advance 4 11586 state252
def state260 : C 260 (7712136,434548452788) := advance 4 11676 state256
def state264 : C 264 (7824067,436693034221) := advance 4 11765 state260
def state268 : C 268 (7935914,438718831343) := advance 4 11854 state264
def state272 : C 272 (8047684,440725553358) := advance 4 11942 state268
def state276 : C 276 (8159585,442833421357) := advance 4 12030 state272
def state280 : C 280 (8271079,444904411141) := advance 4 12117 state276
def state284 : C 284 (8382587,446778556197) := advance 4 12203 state280
def state288 : C 288 (8493772,448719850334) := advance 4 12289 state284
def state292 : C 292 (8605028,450652921840) := advance 4 12374 state288
def state296 : C 296 (8716275,452454807660) := advance 4 12458 state292
def state300 : C 300 (8827500,454446980352) := advance 4 12542 state296
def state304 : C 304 (8938451,456224688670) := advance 4 12625 state300
def state308 : C 308 (9049451,458006106168) := advance 4 12708 state304
def state312 : C 312 (9160482,459891232522) := advance 4 12790 state308
def state316 : C 316 (9271107,461735347213) := advance 4 12872 state312
def state320 : C 320 (9382051,463415403670) := advance 4 12953 state316
def state324 : C 324 (9492872,465161409877) := advance 4 13034 state320
def state328 : C 328 (9603594,466880207275) := advance 4 13114 state324
def state332 : C 332 (9714224,468551653564) := advance 4 13194 state328
def state336 : C 336 (9824680,470222549983) := advance 4 13273 state332
def state340 : C 340 (9935334,471941903091) := advance 4 13352 state336
def state344 : C 344 (10045688,473501292147) := advance 4 13430 state340
def state348 : C 348 (10155593,475077455686) := advance 4 13508 state344
def state352 : C 352 (10265862,476599641419) := advance 4 13585 state348
def state356 : C 356 (10376140,478168823343) := advance 4 13662 state352
def state360 : C 360 (10486131,479755103609) := advance 4 13739 state356
def state364 : C 364 (10596170,481210169935) := advance 4 13815 state360
def state368 : C 368 (10705926,482701481350) := advance 4 13891 state364
def state372 : C 372 (10816077,484208367944) := advance 4 13966 state368
def state376 : C 376 (10925652,485708986704) := advance 4 14041 state372
def state380 : C 380 (11035206,487279987517) := advance 4 14115 state376
def state384 : C 384 (11145031,488711060091) := advance 4 14189 state380
def state388 : C 388 (11254706,490256639643) := advance 4 14263 state384
def state392 : C 392 (11364303,491682188462) := advance 4 14337 state388
def state396 : C 396 (11473889,493098542703) := advance 4 14409 state392
def state400 : C 400 (11583409,494424540870) := advance 4 14482 state396
def state404 : C 404 (11692753,495739873034) := advance 4 14554 state400
def state408 : C 408 (11801923,497149838891) := advance 4 14626 state404
def state412 : C 412 (11911385,498572794251) := advance 4 14698 state408
def state416 : C 416 (12020541,499925477822) := advance 4 14769 state412
def state420 : C 420 (12129650,501217917045) := advance 4 14840 state416
def state424 : C 424 (12238842,502680236882) := advance 4 14910 state420
def state428 : C 428 (12348145,503983576826) := advance 4 14980 state424
def state432 : C 432 (12457028,505273977140) := advance 4 15050 state428
def state436 : C 436 (12565882,506575463864) := advance 4 15120 state432
def state440 : C 440 (12674957,507774611289) := advance 4 15189 state436
def state444 : C 444 (12783815,509073205128) := advance 4 15258 state440
def state448 : C 448 (12892506,510434502897) := advance 4 15326 state444
def state452 : C 452 (13001432,511664810582) := advance 4 15395 state448
def state456 : C 456 (13110302,512827268801) := advance 4 15463 state452
def state460 : C 460 (13219152,514038483564) := advance 4 15530 state456
def state464 : C 464 (13327568,515273025606) := advance 4 15598 state460
def state468 : C 468 (13436334,516504310825) := advance 4 15665 state464
def state472 : C 472 (13544732,517678146766) := advance 4 15731 state468
def state476 : C 476 (13653296,519024831887) := advance 4 15798 state472
def state480 : C 480 (13761824,520231720254) := advance 4 15864 state476
def state484 : C 484 (13870022,521351319603) := advance 4 15930 state480
def state488 : C 488 (13978558,522493746791) := advance 4 15996 state484
def state492 : C 492 (14086753,523644759617) := advance 4 16061 state488
def state496 : C 496 (14194972,524762468968) := advance 4 16126 state492
def state500 : C 500 (14303334,525873827550) := advance 4 16191 state496
def state504 : C 504 (14411319,527008228106) := advance 4 16256 state500
def state508 : C 508 (14519649,528093672962) := advance 4 16320 state504
def state512 : C 512 (14627494,529186889750) := advance 4 16385 state508
def state516 : C 516 (14735469,530288168418) := advance 4 16448 state512
def state520 : C 520 (14843415,531412577251) := advance 4 16512 state516
def state524 : C 524 (14951466,532351445957) := advance 4 16575 state520
def state528 : C 528 (15059401,533552157011) := advance 4 16639 state524
def state532 : C 532 (15167146,534595317191) := advance 4 16701 state528
def state536 : C 536 (15275061,535508515867) := advance 4 16764 state532
def state540 : C 540 (15382869,536643102121) := advance 4 16827 state536
def state544 : C 544 (15490318,537630979496) := advance 4 16889 state540
def state548 : C 548 (15598099,538672464393) := advance 4 16951 state544
def state552 : C 552 (15705729,539752545512) := advance 4 17012 state548
def state556 : C 556 (15813331,540745436268) := advance 4 17074 state552
def state560 : C 560 (15920989,541602559474) := advance 4 17135 state556
def state564 : C 564 (16028521,542737119236) := advance 4 17196 state560
def state568 : C 568 (16136036,543831153833) := advance 4 17257 state564
def state572 : C 572 (16243497,544738025965) := advance 4 17318 state568
def state576 : C 576 (16351026,545732445767) := advance 4 17378 state572
def state580 : C 580 (16458113,546667763949) := advance 4 17439 state576
def state584 : C 584 (16565696,547724585403) := advance 4 17499 state580
def state588 : C 588 (16673163,548588946180) := advance 4 17558 state584
def state592 : C 592 (16780521,549458722749) := advance 4 17618 state588
def state596 : C 596 (16887697,550418236082) := advance 4 17677 state592
def state600 : C 600 (16994937,551384123713) := advance 4 17737 state596
def state604 : C 604 (17101977,552424444455) := advance 4 17796 state600
def state608 : C 608 (17209015,553351073779) := advance 4 17855 state604
def state612 : C 612 (17316082,554335230957) := advance 4 17913 state608
def state616 : C 616 (17422963,555204202116) := advance 4 17972 state612
def state620 : C 620 (17530014,556218300390) := advance 4 18030 state616
def state624 : C 624 (17637018,557185561647) := advance 4 18088 state620
def state628 : C 628 (17743891,558034836499) := advance 4 18146 state624
def state632 : C 632 (17850773,558942595697) := advance 4 18204 state628
def state636 : C 636 (17957612,559766309204) := advance 4 18261 state632
def state640 : C 640 (18064579,560793105525) := advance 4 18318 state636
def state644 : C 644 (18171285,561717302708) := advance 4 18376 state640
def state648 : C 648 (18277983,562683406038) := advance 4 18433 state644
def state652 : C 652 (18384928,563306715972) := advance 4 18489 state648
def state656 : C 656 (18491633,564265919314) := advance 4 18546 state652
def state660 : C 660 (18598336,565119039884) := advance 4 18602 state656
def state664 : C 664 (18704798,565883804384) := advance 4 18659 state660
def state668 : C 668 (18811583,566840480468) := advance 4 18715 state664
def state672 : C 672 (18917958,567614199730) := advance 4 18771 state668
def state676 : C 676 (19024675,568506063920) := advance 4 18827 state672
def state680 : C 680 (19131163,569269512519) := advance 4 18882 state676
def state684 : C 684 (19237538,570132845459) := advance 4 18938 state680
def state688 : C 688 (19343726,570846708879) := advance 4 18993 state684
def state692 : C 692 (19450185,571719596397) := advance 4 19048 state688
def state696 : C 696 (19556572,572480546529) := advance 4 19103 state692
def state700 : C 700 (19663170,573284575707) := advance 4 19158 state696
def state704 : C 704 (19769397,574171719930) := advance 4 19212 state700
def state708 : C 708 (19875488,574964679489) := advance 4 19267 state704
def state712 : C 712 (19981651,575921457700) := advance 4 19321 state708
def state716 : C 716 (20088227,576682945897) := advance 4 19375 state712
def state720 : C 720 (20194554,577549240121) := advance 4 19430 state716
def state724 : C 724 (20300966,578318893479) := advance 4 19483 state720
def state728 : C 728 (20407328,579051652304) := advance 4 19537 state724
def state732 : C 732 (20513420,579849760498) := advance 4 19591 state728
def state736 : C 736 (20619337,580549273368) := advance 4 19644 state732
def state740 : C 740 (20725454,581335149018) := advance 4 19698 state736
def state744 : C 744 (20831364,582228700731) := advance 4 19751 state740
def state748 : C 748 (20937379,582938905894) := advance 4 19804 state744
def state752 : C 752 (21043305,583673681259) := advance 4 19857 state748
def state756 : C 756 (21149054,584433406137) := advance 4 19909 state752
def state760 : C 760 (21255109,585154613222) := advance 4 19962 state756
def state764 : C 764 (21360950,585943126968) := advance 4 20014 state760
def state768 : C 768 (21466776,586628518263) := advance 4 20067 state764
def state772 : C 772 (21572623,587403206225) := advance 4 20119 state768
def state776 : C 776 (21678448,588225071629) := advance 4 20171 state772
def state780 : C 780 (21784215,588898958565) := advance 4 20223 state776
def state784 : C 784 (21889944,589641436838) := advance 4 20275 state780
def state788 : C 788 (21995666,590366057744) := advance 4 20326 state784
def state792 : C 792 (22101432,591027639020) := advance 4 20378 state788
def state796 : C 796 (22207152,591736738498) := advance 4 20429 state792
def state800 : C 800 (22312569,592560559638) := advance 4 20481 state796
def state804 : C 804 (22418105,593209341190) := advance 4 20532 state800
def state808 : C 808 (22523816,594040680546) := advance 4 20583 state804
def state812 : C 812 (22629609,594785714853) := advance 4 20634 state808
def state816 : C 816 (22734989,595489005108) := advance 4 20684 state812
def state820 : C 820 (22840464,596286778660) := advance 4 20735 state816
def state824 : C 824 (22945904,596927842139) := advance 4 20785 state820
def state828 : C 828 (23051186,597549092223) := advance 4 20836 state824
def state832 : C 832 (23156610,598173051032) := advance 4 20886 state828
def state836 : C 836 (23262038,598869531923) := advance 4 20936 state832
def state840 : C 840 (23367397,599522474405) := advance 4 20986 state836
def state844 : C 844 (23472966,600061357619) := advance 4 21036 state840
def state848 : C 848 (23578420,600814416761) := advance 4 21086 state844
def state852 : C 852 (23683657,601570975929) := advance 4 21136 state848
def state856 : C 856 (23788907,602235811731) := advance 4 21185 state852
def state860 : C 860 (23894111,602927285216) := advance 4 21235 state856
def state864 : C 864 (23999357,603573932279) := advance 4 21284 state860
def state868 : C 868 (24104541,604151126822) := advance 4 21333 state864
def state872 : C 872 (24209934,604755134289) := advance 4 21382 state868
def state876 : C 876 (24314963,605531682984) := advance 4 21431 state872
def state880 : C 880 (24420022,606214007097) := advance 4 21480 state876
def state884 : C 884 (24525238,606899366876) := advance 4 21529 state880
def state888 : C 888 (24630290,607464659038) := advance 4 21578 state884
def state892 : C 892 (24735532,608056972205) := advance 4 21626 state888
def state896 : C 896 (24840462,608602369322) := advance 4 21674 state892
def state900 : C 900 (24945557,609150062046) := advance 4 21723 state896
def state904 : C 904 (25050325,609975047408) := advance 4 21771 state900
def state908 : C 908 (25155202,610703039974) := advance 4 21819 state904
def state912 : C 912 (25260384,611257744895) := advance 4 21867 state908
def state916 : C 916 (25365538,611839964813) := advance 4 21915 state912
def state920 : C 920 (25470292,612450011376) := advance 4 21963 state916
def state924 : C 924 (25575219,612986056807) := advance 4 22011 state920
def state928 : C 928 (25680079,613652329031) := advance 4 22058 state924
def state932 : C 932 (25784769,614270162568) := advance 4 22106 state928
def state936 : C 936 (25889648,614916118342) := advance 4 22153 state932
def state940 : C 940 (25994404,615434952865) := advance 4 22200 state936
def state944 : C 944 (26099148,616008131535) := advance 4 22247 state940
def state948 : C 948 (26204045,616714464528) := advance 4 22295 state944
def state952 : C 952 (26308702,617187291533) := advance 4 22342 state948
def state956 : C 956 (26413321,617820250431) := advance 4 22388 state952
def state960 : C 960 (26517672,618243695719) := advance 4 22435 state956
def state964 : C 964 (26622153,618881473121) := advance 4 22482 state960
def state968 : C 968 (26726764,619601927409) := advance 4 22529 state964
def state972 : C 972 (26831518,620164531892) := advance 4 22575 state968
def state976 : C 976 (26935635,620836483507) := advance 4 22621 state972
def state980 : C 980 (27040281,621349404377) := advance 4 22668 state976
def state984 : C 984 (27144601,621972763234) := advance 4 22714 state980
def state988 : C 988 (27249454,622571358722) := advance 4 22760 state984
def state992 : C 992 (27354010,623144771205) := advance 4 22806 state988
def state996 : C 996 (27458289,623802683209) := advance 4 22852 state992
def state1000 : C 1000 (27562797,624270313528) := advance 4 22898 state996
def state1004 : C 1004 (27667170,624877934094) := advance 4 22944 state1000
def state1008 : C 1008 (27771809,625515492331) := advance 4 22989 state1004
def state1012 : C 1012 (27876251,626183278768) := advance 4 23035 state1008
def state1016 : C 1016 (27980500,626797759177) := advance 4 23080 state1012
def state1020 : C 1020 (28084852,627414368083) := advance 4 23126 state1016
def state1024 : C 1024 (28189401,628005429239) := advance 4 23171 state1020
def state1028 : C 1028 (28293637,628542192404) := advance 4 23216 state1024
def state1032 : C 1032 (28398047,629222571359) := advance 4 23261 state1028
def state1036 : C 1036 (28502123,629763116812) := advance 4 23306 state1032
def state1040 : C 1040 (28606230,630220069434) := advance 4 23351 state1036
def state1044 : C 1044 (28710544,630764550025) := advance 4 23396 state1040
def state1048 : C 1048 (28814806,631253427508) := advance 4 23441 state1044
def state1052 : C 1052 (28919225,631801929112) := advance 4 23486 state1048
def state1056 : C 1056 (29023640,632497290859) := advance 4 23530 state1052
def state1060 : C 1060 (29127664,632991492971) := advance 4 23575 state1056
def state1064 : C 1064 (29231718,633487616364) := advance 4 23619 state1060
def state1068 : C 1068 (29335830,634073383207) := advance 4 23664 state1064
def state1072 : C 1072 (29439944,634661333831) := advance 4 23708 state1068
def state1076 : C 1076 (29544073,635133346061) := advance 4 23752 state1072
def state1080 : C 1080 (29648044,635606960376) := advance 4 23796 state1076
def state1084 : C 1084 (29752156,636200916824) := advance 4 23840 state1080
def state1088 : C 1088 (29856052,636737329558) := advance 4 23884 state1084
def state1092 : C 1092 (29960059,637245723284) := advance 4 23928 state1088
def state1096 : C 1096 (30063963,637725725067) := advance 4 23972 state1092
def state1100 : C 1100 (30168051,638237714703) := advance 4 24015 state1096
def state1104 : C 1104 (30271918,638781707879) := advance 4 24059 state1100
def state1108 : C 1108 (30375981,639297330871) := advance 4 24103 state1104
def state1112 : C 1112 (30479989,639845080542) := advance 4 24146 state1108
def state1116 : C 1116 (30583772,640425280411) := advance 4 24189 state1112
def state1120 : C 1120 (30687560,641037917837) := advance 4 24233 state1116
def state1124 : C 1124 (30791373,641560507923) := advance 4 24276 state1120
def state1128 : C 1128 (30895562,642023247835) := advance 4 24319 state1124
def state1132 : C 1132 (30999204,642518428814) := advance 4 24362 state1128
def state1136 : C 1136 (31103236,642891125377) := advance 4 24405 state1132
def state1140 : C 1140 (31207184,643389579908) := advance 4 24448 state1136
def state1144 : C 1144 (31310734,643920996105) := advance 4 24491 state1140
def state1148 : C 1148 (31414657,644485698687) := advance 4 24534 state1144
def state1152 : C 1152 (31518650,644989200785) := advance 4 24577 state1148
def state1156 : C 1156 (31622182,645525930155) := advance 4 24619 state1152
def state1160 : C 1160 (31725954,646032785850) := advance 4 24662 state1156
def state1164 : C 1164 (31829508,646573097384) := advance 4 24704 state1160
def state1168 : C 1168 (31933202,647083343662) := advance 4 24747 state1164
def state1172 : C 1172 (32036829,647659213750) := advance 4 24789 state1168
def state1176 : C 1176 (32140483,648076477788) := advance 4 24831 state1172
def state1180 : C 1180 (32243860,648623706199) := advance 4 24873 state1176
def state1184 : C 1184 (32347441,649108206374) := advance 4 24915 state1180
def state1188 : C 1188 (32450907,649626514093) := advance 4 24958 state1184
def state1192 : C 1192 (32554623,650081572057) := advance 4 25000 state1188
def state1196 : C 1196 (32658034,650505476562) := advance 4 25041 state1192
def state1200 : C 1200 (32761792,650963452733) := advance 4 25083 state1196
def state1204 : C 1204 (32865181,651521382403) := advance 4 25125 state1200
def state1208 : C 1208 (32968554,652015196769) := advance 4 25167 state1204
def state1212 : C 1212 (33071954,652543555937) := advance 4 25208 state1208
def state1216 : C 1216 (33175692,653040445893) := advance 4 25250 state1212
def state1220 : C 1220 (33278950,653505745260) := advance 4 25291 state1216
def state1224 : C 1224 (33382536,653805664519) := advance 4 25333 state1220
def state1228 : C 1228 (33485761,654307251379) := advance 4 25374 state1224
def state1232 : C 1232 (33589073,654843950949) := advance 4 25416 state1228
def state1236 : C 1236 (33692508,655315007493) := advance 4 25457 state1232
def state1240 : C 1240 (33795908,655719900250) := advance 4 25498 state1236
def state1244 : C 1244 (33899220,656227664012) := advance 4 25539 state1240
def state1248 : C 1248 (34002690,656703054865) := advance 4 25580 state1244
def state1252 : C 1252 (34105837,657009556614) := advance 4 25621 state1248
def state1256 : C 1256 (34209154,657521875890) := advance 4 25662 state1252
def state1260 : C 1260 (34312503,657967345276) := advance 4 25703 state1256
def state1264 : C 1264 (34415944,658345314557) := advance 4 25743 state1260
def state1268 : C 1268 (34519096,658862427125) := advance 4 25784 state1264
def state1272 : C 1272 (34622272,659242704611) := advance 4 25825 state1268
def state1276 : C 1276 (34725400,659624013624) := advance 4 25865 state1272
def state1280 : C 1280 (34828678,660110906232) := advance 4 25906 state1276
def state1284 : C 1284 (34931856,660599282043) := advance 4 25946 state1280
def state1288 : C 1288 (35034834,661054099341) := advance 4 25987 state1284
def state1292 : C 1292 (35137784,661580387906) := advance 4 26027 state1288
def state1296 : C 1296 (35241057,661861899337) := advance 4 26067 state1292
def state1300 : C 1300 (35344047,662391375649) := advance 4 26107 state1296
def state1304 : C 1304 (35446931,662851574963) := advance 4 26148 state1300
def state1308 : C 1308 (35550214,663419508993) := advance 4 26188 state1304
def state1312 : C 1312 (35653419,663811344070) := advance 4 26228 state1308
def state1316 : C 1316 (35756574,664168493192) := advance 4 26268 state1312
def state1320 : C 1320 (35859686,664633931129) := advance 4 26308 state1316
def state1324 : C 1324 (35962626,665064953369) := advance 4 26347 state1320
def state1328 : C 1328 (36065935,665353172511) := advance 4 26387 state1324
def state1332 : C 1332 (36168614,665714390492) := advance 4 26427 state1328
def state1336 : C 1336 (36271609,666112911321) := advance 4 26466 state1332
def state1340 : C 1340 (36374707,666548795734) := advance 4 26506 state1336
def state1344 : C 1344 (36477742,667022379835) := advance 4 26546 state1340
def state1348 : C 1348 (36580507,667533695497) := advance 4 26585 state1344
def state1352 : C 1352 (36683489,667900073189) := advance 4 26625 state1348
def state1356 : C 1356 (36786252,668524509113) := advance 4 26664 state1352
def state1360 : C 1360 (36889278,668929676283) := advance 4 26703 state1356
def state1364 : C 1364 (36991906,669409740597) := advance 4 26742 state1360
def state1368 : C 1368 (37094692,669891331957) := advance 4 26782 state1364
def state1372 : C 1372 (37197596,670448519261) := advance 4 26821 state1368
def state1376 : C 1376 (37300400,670820997650) := advance 4 26860 state1372
def state1380 : C 1380 (37403382,671306712028) := advance 4 26899 state1376
def state1384 : C 1384 (37506220,671793622613) := advance 4 26938 state1380
def state1388 : C 1388 (37609042,672206865833) := advance 4 26977 state1384
def state1392 : C 1392 (37711495,672508210779) := advance 4 27015 state1388
def state1396 : C 1396 (37814206,673150254333) := advance 4 27054 state1392
def state1400 : C 1400 (37916900,673529003655) := advance 4 27093 state1396
def state1404 : C 1404 (38019600,673870718242) := advance 4 27132 state1400
def state1408 : C 1408 (38122239,674403713711) := advance 4 27170 state1404
def state1412 : C 1412 (38225069,674785430851) := advance 4 27209 state1408
def state1416 : C 1416 (38328031,675130059398) := advance 4 27247 state1412
def state1420 : C 1420 (38430479,675552259679) := advance 4 27286 state1416
def state1424 : C 1424 (38532946,675898601628) := advance 4 27324 state1420
def state1428 : C 1428 (38635398,676168810778) := advance 4 27363 state1424
def state1432 : C 1432 (38737981,676633124192) := advance 4 27401 state1428
def state1436 : C 1436 (38840631,676982231760) := advance 4 27439 state1432
def state1440 : C 1440 (38943006,677371151485) := advance 4 27477 state1436
def state1444 : C 1444 (39045903,677878042368) := advance 4 27515 state1440
def state1448 : C 1448 (39148211,678308144856) := advance 4 27554 state1444
def state1452 : C 1452 (39250748,678621773559) := advance 4 27592 state1448
def state1456 : C 1456 (39353423,678975464367) := advance 4 27630 state1452
def state1460 : C 1460 (39455527,679448392016) := advance 4 27667 state1456
def state1464 : C 1464 (39558052,679843571537) := advance 4 27705 state1460
def state1468 : C 1468 (39660737,680279261597) := advance 4 27743 state1464
def state1472 : C 1472 (39763340,680755789559) := advance 4 27781 state1468
def state1476 : C 1476 (39865745,681114262184) := advance 4 27819 state1472
def state1480 : C 1480 (39968130,681473519713) := advance 4 27856 state1476
def state1484 : C 1484 (40070646,681953855787) := advance 4 27894 state1480
def state1488 : C 1488 (40172959,682435326673) := advance 4 27931 state1484
def state1492 : C 1492 (40275451,682716837443) := advance 4 27969 state1488
def state1496 : C 1496 (40378007,682999140972) := advance 4 28006 state1492
def state1500 : C 1500 (40480651,683403520848) := advance 4 28044 state1496
def state1504 : C 1504 (40582740,683849388161) := advance 4 28081 state1500
def state1508 : C 1508 (40685552,684133729851) := advance 4 28119 state1504
def state1512 : C 1512 (40787807,684541196145) := advance 4 28156 state1508
def state1516 : C 1516 (40890054,684827092755) := advance 4 28193 state1512
def state1520 : C 1520 (40992499,685195524544) := advance 4 28230 state1516
def state1524 : C 1524 (41095096,685482880246) := advance 4 28267 state1520
def state1528 : C 1528 (41197085,685853287851) := advance 4 28304 state1524
def state1532 : C 1532 (41299310,686472077258) := advance 4 28341 state1528
def state1536 : C 1536 (41401790,686761560598) := advance 4 28378 state1532
def state1540 : C 1540 (41504278,687217577358) := advance 4 28415 state1536
def state1544 : C 1544 (41606572,687550118190) := advance 4 28452 state1540
def state1548 : C 1548 (41708712,687841698186) := advance 4 28489 state1544
def state1552 : C 1552 (41810815,688217592322) := advance 4 28526 state1548
def state1556 : C 1556 (41913104,688678180288) := advance 4 28563 state1552
def state1560 : C 1560 (42015439,689055848330) := advance 4 28599 state1556
def state1564 : C 1564 (42117480,689518576254) := advance 4 28636 state1560
def state1568 : C 1568 (42219559,689982472422) := advance 4 28673 state1564
def state1572 : C 1572 (42321833,690363003528) := advance 4 28709 state1568
def state1576 : C 1576 (42423806,690829132062) := advance 4 28746 state1572
def state1580 : C 1580 (42525937,691041569363) := advance 4 28782 state1576
def state1584 : C 1584 (42628082,691467374386) := advance 4 28818 state1580
def state1588 : C 1588 (42730113,691766097598) := advance 4 28855 state1584
def state1592 : C 1592 (42832394,692108354867) := advance 4 28891 state1588
def state1596 : C 1596 (42934481,692537238261) := advance 4 28927 state1592
def state1600 : C 1600 (43036581,692967108892) := advance 4 28964 state1596
def state1604 : C 1604 (43138697,693311854978) := advance 4 29000 state1600
def state1608 : C 1608 (43240780,693700533762) := advance 4 29036 state1604
def state1612 : C 1612 (43342816,693787117632) := advance 4 29072 state1608
def state1616 : C 1616 (43444637,694134266616) := advance 4 29108 state1612
def state1620 : C 1620 (43546733,694525566813) := advance 4 29144 state1616
def state1624 : C 1624 (43648717,694917869444) := advance 4 29180 state1620
def state1628 : C 1628 (43750680,695354919941) := advance 4 29216 state1624
def state1632 : C 1632 (43852730,695617722903) := advance 4 29252 state1628
def state1636 : C 1636 (43954571,696012990202) := advance 4 29288 state1632
def state1640 : C 1640 (44056365,696453055475) := advance 4 29323 state1636
def state1644 : C 1644 (44158096,696673712160) := advance 4 29359 state1640
def state1648 : C 1648 (44260087,696983232935) := advance 4 29395 state1644
def state1652 : C 1652 (44362054,697248999482) := advance 4 29430 state1648
def state1656 : C 1656 (44464060,697693071349) := advance 4 29466 state1652
def state1660 : C 1660 (44566007,698093704018) := advance 4 29502 state1656
def state1664 : C 1664 (44667804,698406014577) := advance 4 29537 state1660
def state1668 : C 1668 (44769699,698853101765) := advance 4 29573 state1664
def state1672 : C 1672 (44871379,699211735654) := advance 4 29608 state1668
def state1676 : C 1676 (44973090,699661057639) := advance 4 29643 state1672
def state1680 : C 1680 (45074803,699976167613) := advance 4 29679 state1676
def state1684 : C 1684 (45176786,700382280348) := advance 4 29714 state1680
def state1688 : C 1688 (45278426,700608554900) := advance 4 29749 state1684
def state1692 : C 1692 (45380120,700789867983) := advance 4 29785 state1688
def state1696 : C 1696 (45481959,701198729361) := advance 4 29820 state1692
def state1700 : C 1700 (45583584,701563028604) := advance 4 29855 state1696
def state1704 : C 1704 (45685464,701973701189) := advance 4 29890 state1700
def state1708 : C 1708 (45787033,702248199708) := advance 4 29925 state1704
def state1712 : C 1712 (45888649,702844033843) := advance 4 29960 state1708
def state1716 : C 1716 (45990322,703211628559) := advance 4 29995 state1712
def state1720 : C 1720 (46092207,703533993073) := advance 4 30030 state1716
def state1724 : C 1724 (46193704,703949380294) := advance 4 30065 state1720
def state1728 : C 1728 (46295399,704180532598) := advance 4 30100 state1724
def state1732 : C 1732 (46397269,704551365509) := advance 4 30135 state1728
def state1736 : C 1736 (46499204,704876564523) := advance 4 30169 state1732
def state1740 : C 1740 (46600992,705248997384) := advance 4 30204 state1736
def state1744 : C 1744 (46702605,705715562151) := advance 4 30239 state1740
def state1748 : C 1748 (46804484,705949306209) := advance 4 30274 state1744
def state1752 : C 1752 (46905906,706371084176) := advance 4 30308 state1748
def state1756 : C 1756 (47007742,706699864501) := advance 4 30343 state1752
def state1760 : C 1760 (47109193,706935211891) := advance 4 30377 state1756
def state1764 : C 1764 (47210778,707406932545) := advance 4 30412 state1760
def state1768 : C 1768 (47312382,707737844837) := advance 4 30446 state1764
def state1772 : C 1772 (47413640,708116868814) := advance 4 30481 state1768
def state1776 : C 1776 (47515078,708544142243) := advance 4 30515 state1772
def state1780 : C 1780 (47616733,708877022871) := advance 4 30549 state1776
def state1784 : C 1784 (47718372,709210637549) := advance 4 30584 state1780
def state1788 : C 1788 (47819830,709544922249) := advance 4 30618 state1784
def state1792 : C 1792 (47921222,710071594699) := advance 4 30652 state1788
def state1796 : C 1796 (48022727,710359496367) := advance 4 30686 state1792
def state1800 : C 1800 (48124020,710551753804) := advance 4 30721 state1796
def state1804 : C 1804 (48225541,710840852582) := advance 4 30755 state1800
def state1808 : C 1808 (48327202,711082323706) := advance 4 30789 state1804
def state1812 : C 1812 (48428585,711421015616) := advance 4 30823 state1808
def state1816 : C 1816 (48529900,711760428829) := advance 4 30857 state1812
def state1820 : C 1820 (48631461,712003376147) := advance 4 30891 state1816
def state1824 : C 1824 (48732802,712392820657) := advance 4 30925 state1820
def state1828 : C 1828 (48834344,712539074747) := advance 4 30959 state1824
def state1832 : C 1832 (48936114,712832395551) := advance 4 30992 state1828
def state1836 : C 1836 (49037422,713126250456) := advance 4 31026 state1832
def state1840 : C 1840 (49138884,713666220505) := advance 4 31060 state1836
def state1844 : C 1844 (49240154,714109064366) := advance 4 31094 state1840
def state1846 : C 1846 (49290820,714256870649) := advance 2 31111 state1844
theorem quotient : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime,
    (Nat.primeCounting (30110134441897/p) : ℤ)) = 714256494025 := by
  have h := p2_final state1846 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 30110134441897) hp.1.1 (by decide : 0 < 31111)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (376624+w) % 0 = 714256870649) : w = 714256494025 := by
    simp only [Int.emod_zero] at h
    omega
  exact drop _ h
end W844Large4
end
section
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun H2TargetRank
namespace W844Large4
def PLm : ℕ := 0x2acc00a400ca62c20c60e0608e82aec60824ca820c0846042668e040e8400e8642c0020cc8e806808c4a46e28c26ae2e06484224080882264480c242648ac8a6e0082c4c6c4488e46c4a448a0882a4a244a8e828a644eae280ec44ae60268204c6a20448e22e068ac642e20004a80c20c2864202c844c42486804c84208c600008a04864a20a8cccaa0082820c620240208024a40884e2ea684044422642c880c8e02682260a4e6e206028066c068a08e8a2c2600c626a84cc84a2e20826c00a084462a4c8e002ea6e8a46a4a4e8ec08e6068402e6a04a00622a422a068686422c4e2c2c204204a6c2a4c0680aac048804420808a4268084c4e6ca4c6a6e44ae04a0c2e8a0400c60a6c2a4628868088a4e040e0a84eac82624420242c0a440cc0e800aa642022002ac20800822086c640248446846a844824042884684400c0a02402a0800aa660ac6028248a8642400aac422a460a022ae24068a2a8262c44ce86000cea2e0aa88400062a88ca8026244a208682e86ae46e0284882442402888020e42acc46a0022a64a82000624802020c0080a4c64a022e02a420c0c4484e240a446c04400c0ae448800006e008ecc226282888e6e26a60042e4e2a0080e048ec02ca280c06e0e4684cce446ea808cc26e26804ce20a48c88e0a06402a0020682c0e0426ce2842e860ec2628a2ca80a6a0aca0620c2a08406002242aa24a804c86c22064a2e240024a24426aa4ac204002c02282c248ccc4480e488082a060a2880e0404808000e00c4826868048424a6840a8428e8408c04aa00cc82e8c8c42c6e0684a6a0aa44402826220c208242e8cca04222cc40c2c04cca846208400682c0ac68c4428e4822a068288a884a0044a622e2e42ca6082882c88462c4406e0820ca60066240c8442e208c86e0e028e04c6ca8466c84688c0606202884888688c4ec0a0e860442a40a442060062cc4c8c26020ac802a088040068aacc24e60040848044a2c628062a60aac062a008c660e00c28606e88cc6a80282064484c22804884a0e04c2e4802c6e04080eccee46c048acc228040c68c6ca2c88444622c8a402ea000ec4680c8a86e62020648a648c0c8c20ea4820626c84828ac2aac8e86664020ac6e06a20680e24a6882a662204a6020e0e4c4e84e0ac8c400aa2422222c840404a2c0286024208aca82c4c860aa626c8a0e8ae200e460c664284c6c406200a8804c80c88a8000400e4044a0068a24a884048208800c8422c06866c808ac844460a04440e6062ccc800040a48ae80e04840ac00064a4a6288a8440844064aca6620c448cc6620c8042040c480a0268a8a0ca002e8a02860aa02642488a8c64e20ae40ac448a200a082c008c042220ccaac22ca6c0a4e4808cc6a8460044a82202088e2a662248224020c0c846008880c6848a4c4a4428ac40ca802a60c24a40860cc042482860e86220c6640028c0aa2606a80c88c4e0a04a60088e00860640c08a2a6c0a8e4620c28c02a60e8e084a66c0408aae000880ace288a8840802280226044a2884ca602e06a04448608a066e048a20a0804caa46680c806400426c0a06408244242062a00a00088ec482660848c8ca2c20008ac6480c4c8c64220282c00260848e4020026e464ac002a06e04c0e482c8a024cc4220088aa0a880404440ac448602886068044026000620e264262a68808864c248002a6440aa0a208248c004a640a28240c2cae806e24480c2a40440642ca2088a0662c0620084802aa280c6a0aaa0640444ac4aa8426a006e202008c4668420a8286026a4488a62882820286882ca46a2208426a60204c02a82e004a64c2aa40e04e2a2cc20e42c2ac6aa044240c846440acec202ea08e0602020ce2662480468282c0c8086064260e4cc0a2ec40ec2c0288808600e48e0e4484808e20226c884402288e0a2660a0aa040a80c4ec0288800820280a086086a0200e8e6000c80804e02c068e0e04c8ca008a44e406400e0aa044e8840a640c24c4ea86ea6c868e4c2086a4c44ae482806c208a0800420c4460400086ce4400c06a0c44284068666a80e08040808860c6aa0c2c4a0ca484c82040486e8426aa44288020088a8a2e8ec0c600e88020cc2686888e844aac20ee242a4826e4e0844a2e24ae484e628a64eec822ae4cc2468080e06846a4086002a8682c4660ac8aaee4aa0ccaac0a8a462064c848e04268084e20a0224c008c0e2a460e40c06c0c2c2c0642c882c0a080ce400c8ac2e460c84428020080c864a204ec064a8a8802242044a8ae488e4c0c20420042a44ea4086c2420044224288c4244408024e20c482ac6e82480a806a260a0c462a6aa00600a0c04c20a62cac846482c0e8ece840224cca422a844cc26a0884aac6224480c0060604e4a0c2c02420680cc4c6046a0c6c224e804808e20040e68268a4cae82220ac682664000e242422ac242e400ac08002e8c4ce8a420c8c44820284a884022a06aa2228400ca260064440666aeca0c668000280228a64ae6a0026808ca4caa8cc02020284aa84a060e40c60a6022ea4684868ac04868842206aa8866c4424ce0226e0e084260a20c8482080ec88c44e8e02e802e828a0a20a884aa44460a0c6e0062e480e228a840008602e088066c000042a2a84406ce228a024820282082ca08ac060e64c2c0806a4c2e068ea2028c8040202a8464c648404400282acaa666622040c20602448842c208e840608882e0a0a02046624a808c6a024084262648028c66c6820444c44228c8cc002048286a4404040202aac00a0e0426840824e04c86684806484ec2686c604c4e084c2e42608c84ee2e8286e6c0e8604246002e428ec2002068486a2202c24408a0882a602046a2000840480c0a064e6a2248c4c00842880866e08ac0aa846c000020008824e2c20686866a00c2806c8246244082a06ae4c8a86a008204060a2480820a228a6e024aa080ce24a80aa8c0ea84402260a08e6e22caa406220084086e044aa84a406aa486e462e8acc46c4e0e0464c200040a022e86c40ca6a0242c80228600a2e4c20400446e0802c040ca6c0eaa0e02002c808264c0e2668a0e88a46a8c820e42884c608222cc86884804c0aee4c2e064a24a0a40ccc0ca8866806a0a020804888806ac6ca8000262426046c6648a0864642a202aa6608a4488c2a080420e06200264c24060e040200c4c80e20a8804a8482880e2800260ace20a2c886064e0c4c6c60a0c8a44826884806e0c044ece00c204c08a400442c4a0c2048400220e06c020e84c44a04c8c42a200aa2862400a040a28c46a0cc82c44080cc2a248a0224c6ca6c0a404a8c0a68c4084400486aa448aea0a080e0e2620a0a628040ac200e0082002cc628a460c20222c84a0020084044268a042e46e8a86ce24e0c0a44a46840ea8c688e84a4c0480c84e0602ececa022a2842062a0c0464a462a860224c204c262600ec6e0c6ca00e26a480442ee4680e40288082442a880a868a8a66e800a4220ca402c044cae80a02020a44e84648a0eae644a0c02242ea4480c04a02868c66a04426a0420a4ec404aaeca246448a442c60a8a404822a024ac062a2e428826a20008640688448ee24264a8ee2200ca08402a20a06c640c8a20c40a68eaa2620ac0c8e42aa40c080c80c4a4800a046200200e4a42e6084482a8068c4240e00820ee26062002a664282824642e86c806a6aaeca4262a2048ee4022604cae442042ec420864408042240e24406280aee02408c840208a00888028ac888c2240c064a84c264066a6a220480c288606a60268200a4440a6408480008c00c62c800686a0e0486c0060a6c02c044888822c42a60c20c422600ca46e00828804c0e8a88664248e2a002a0c466848a44682064a20044020a0884c22e28c84e2682844a884c08000662422cc06220a080a6c080c02ce2040c0844022a6860a20022882c06088c08c226ae400a04c0ecca8e6c8286ce20024440462a8ec082c02880e48e28a8864c6428c020c40e2e4ac00008c0288a622e442404e2a4eaae02840646c008a0caa64aa44ecce0606ce8e22e0a8220002844002a628acc404080ec8a406c8c486c828848ac2a2c0c8a0a82420ce442400080c6a0a8c462ec0aa24626040008484800844c04c22020a40c4086c4e0e2c888ac822e2c884e248a2c04e80088cec080aa40a6a6608a464ec482c402ac04a80ee6222ae0ec086e840ae88642cce468222ec0c24208c8604824000600e668c40602642c8680462000c88c042a46a2e048c422a022a4c84a4460c80a444820ccc40242c8a4e26a244e28840000a8026aa0884ca6ca24e804088e802ce6a08488ee0a0ac2480400286c6c40860002860a84082c022cc2484402800aaa2c02c6e802084084e86a8400a62482080a664280ce2226e2a08a0e2a808866e042a4e6082c00460200e080664004864886600268a2ce08080e0e0608cc4040248c84802462a80aaa4ea44acc00a20422ac64000a6446222446226c80804e6440484a4424864ccae622484cc26e82086080606c8a8a260404ac608288ccc2262a4820a20a880cc646aa40c0a2c2202402280204e22022280c080c0408c4804888424c2e0608caa2eaac286c0c084486264a6c642c6a848026e26844e6640c2800a202a84c22860e240e6a048a0426ee0408c06a40e0c4ec20220c882c42e860822e2a0680c280a02846aa2e8888e6c46a440284200cc420806a2ce44e4c0082a4c442a866a200884460a4c028a6c44002446486aa600ae2242284820060ec6828022e480222a0ac024e24888a2644084c2cc640040aca00e088802e602ac2882040080e88280c424a0482c0400a42068662c402040ca04ca0882c860a644e8a022006a02640c06c2600ac82a662a0c086ca4c84c4a4e6608020464aa8c8e880620ceeec602286c220e888e84224a84acce66064c0a860aa4a42c4686062406c8cc062c08884e8a0400a082806a00c80e00e00062000020060206a0e40a8c4c86c8468662acec402022400ea28268e8ac4e0e4a24c0e2c0ca084088400460e82044082caa80e4008288080c6226004ac0e84428ce4e26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x44206e0ac6208428a08e0c0c204c4020e248246c22a68802408204ae0626a0482826e8e00606682e42a42008208840008086acc2e2c060c82a2a0ca8806004400e46820282a2220882042a24c66c4200a8460246088804046a00aa4006884ca82040c8a60c40a84020a408e0aa44608e0c68a4e8242a2a48284e20428a608eee2206868a40e04020446e2c4ce28468a4ce2e4208c6680400802ea22c88882466200cc86c48248000068a8468824824c606042884e28c000a02684408e0c82e64268a8c02220ccc040020884a020200e0086028cc0806a0ec8c442c8408686088c0a082428a84ea4008480e846402ca66c2a864e442082e4a0a0020a004802200c84a24024caee20e080c4a046204a664208a40a4620024c0ca0ca88c2e00aa20e02e64080ce4c68840ca4e428cc68282c0a4aa822806886ca6a860a8682e20c4aca6c0c42e4408a408e444a2408ac26c040acc428a4c44404aa844c4408828a2060ea4004c024064a46e0c064046e408a80ca606800840a00ac0a6442a8a886644c808c422280ec44482420cee8806accce2e4484008a46880cc08c62a2886a04a248a80a2aa20c40a062ecec806e20028c846844608048084ea402084866a068200ec2444a2c0060202a020a80006c622400804ea200a0a4246064a88cc4e64a84c2a06a8800c684020c02c0420c002e4048404e8c4284c62e86e888c44c042e826024c2004c0c2aac80c8a4804842ce2c240acc2428a4022a2620866e644a8c086460a8ca2e42ea0ce22648280ca6a48084a6462c2042c622a04ce0244020422c200a04a484240a8acc6408cc2ce602800200e2c8c02ac2422a024620ca48ae8642840062a2420864c0682846466048e8a48c40800424862064c20620028ae80660a048ea088ac04aa408e0228060ac40aa202040882628260e8084e860a6660402802e46028c2ac42e0a8ce0468820a26248a4c426e04a2448e6060402ca006aac6a2e2a0408c6a0c08c40260c0ec2288408e0c68e0006020066c28c8a2202844ca6620804a2c022a4080ca66a00200a022a44228462ac0862020c022aa288c060ac4008ce00a06a24460004a8882640822c242c200a44e8c02284c6404402406880aa0c4280000cc84e04a0806c48048c0488c60a082a0600a4062a6640c80c8c420acaea0428c486c24e00046820028c440c0224406404aa088e080a8282822680e4446a222e046466eaace0a62a0e4824c04248ea2c622e4262c40a80882664024aaa864aa82e006882006c86aa48640660a2482422ea88484846240aae622a0842080ca28a222088606ea44aa282e4e080444e246e00442440e00cc8ac0224428a04e000e42a020cce4c242ae42eac4c02044284208084a026a60284428ae8806c4e8c46044088c8644a6ca2826a82c264e2862208024aa46028e2446c08c28a42620c22ea0a2c00c060c8c0888e6422c44806806c266220a4c24866620ca28a0a02c64c402844028c62820ac484020c2a4802a8464406a824e4004624468e42c06ccc8a2a0c40a240e80484ea2a28c40a800a840ce444aa0442806a20e02e68880e4602a2c82cac6884ce4ec0620086c80e2202624028ece4420a240a2620288cc0826e88c6a600c8ecc8020a02cac4e008a0e0264204cc222208ac66444426caeaa2e020a68e4228886ca2e08cee8c6008808c0062e448804a2ecc08a2e04c48e64a20ce248260c4ca6202000e80c28280c4ae2aa88424c6624888c0608ec686e44040e2802404c88ca2a028446a400ec808e4a86028862ca448682480a82648460c4cec60624042844ca28c8484caa0ec4640aa040a2400ac048004820ce0a40000844a2a82406282aa40028e400e4088e4c8c00c880a2e8864642a20e6060888c0a22648002e0242ac446a40ea0060e028224e60c2c80064aa648240a0c00a4c44aa442e0a02e4626ce6c644a4c2806048cce0600aae0666e20280e86040aa0624e660a00ae82a20c44c220268a48a620a02040000804860228e484a20a008606e028c44e6e2a8e08a0e2eac082022ca2c84e22a8686860000640e6c0e2e068e204060828422024a06c6aaa4806a400082c266c8e4606040000e2826006c8e224808466060a040c6004a8086c8000a28a4c04a00068084208800060c00822c8062440602280ac40ae44284c2a80c0244000200c02440642088c60222a00eac04a600ca4608a04e62608488e0842a00e2c242a08c26602a4c68202ea2442c0002242a866cae4e268248e80260242442ecc288a8464026200262c6a8acac48000ac682c282e0acca422288a8a22ac80ce026040806826a44c84c0e0c0a0c4040ec8ac422a80ce4842004a82600a0002060c8c8224a44068222c04a40a4400c8a86e0e68a0ca0842282cc8ce06020228e200e08288202e86e60468ac0864060a000684c84086c80aae804ac0c800cac00ea40e4ee40220004420a242a864e860466a6c04484084c2acc24c0ca88aae8080000a2806acc46a44608840046a880e6242004402e86cac4244624a8c0ae00e008cc042802482422a28468cc480446882208a00e8c00a0c6a48640c06a6462a0026282000cc06e402c4464c6422844aa0820c280e688002e0c42068ecc40e80c64e8022ecea40442a8c0204c24cc2642c2cc68246600c8e08220286e00228008204448606eae4e84028a20a2acaa8c4484044880884cae2c28ac8246a408e406aa06264c0a4648cc288c242e428464a26888c8268c42882068a822222c820402e4c8a4c6842aaa4aece40024e4c06a884ae2c202a0288224a884202482808ea220a60280048a406a00402c48002602888ca86c808c6024ea4c06a60484cc2c82e24c42c40e86880ce0e22ca4e264a08084c422282e260c26c68806202c446202aecacee260c80c2c68284804e6202c826c08828a64468000244400ae4ce8e0e0c84e6c600c4400a4a04c4e200a06c446260048aacc0e0c4080c42048e04c662a8480e20040a4ae040a40088402402a802020ca8a24ea6864ac00280ac2004ac8826e0408ce080228e8eaaa00a68c2e062080a0446088cec2666880240c0820c0664080606ce02c26020e608820600626aa0e4002000c884024a48c22222060886604a4c8a6e26244e8420204c8e484a888a8280824c68a82c04c44480e248a2604486cace04886cc8a20228c0cae4ea28266046064ea0622860e0c66e88c42044482428e82082828086422442a6482282e0042a28020c628e02e642aaa8c284628a860ee0c20c02e8202a00a4e22208c4ce640c488aa44a8c4c62200e026022aa6822c44804ccc8202080642e2422c08602e2a86ea604028640024a6c0c0c0c84448c662a40cea06e2ccec020c2488c246c8800a4e688e4acaa4824ca00200204800c00a244aa4282a4040202200a482682e06a0e0e000024a4c0c48ce044a24a8a42884488cc228c80c8c0ea008022020e80c8424228c00a06a086066648a8c4644428446400026c42c8220acc06a20004a4ec60a48a0280a24c04002a0e0c8c2400a82e2e040c4862804aa8804e2ca0802a8040004ca82a2408c2860248e24c44ac840e804008c268048ccc68a48268a60042888420044a404e6a6c0c84a000aa2044c22c084004c0ca4062602c04862e4622c0a4a24e0688cee0e80848c00e2886c4660228caa06e2cc0048688ac80802c2c4080a400806e84040004248448a0600a4888ca2002a8e0c02a48288ae0e2c8a80caa6806c40024aa604aec660ec666e46024422c48a0c8a0622888680404048a6c24428c808e482cc64aa0e088a6a46ea40ee280226c860420aa480ec0a0806c2e222646c002c08c2ce22c88ce242002e4866e2280406680a8a4044c6c0a0a886060a886cc0a084e2a40a0e46a0c008606a0c06048a46222a4cce884a8c02e8c460e4e08266a08c20c6aa2c6a0a4c0808e4c6c8446c2e06260662c48008ee4822a00246002040820c2e8a8a4a840000e6c06426c0a00460248a282422ccc226080802ee6e02c86640c800a4ae2080804004c2ac0a826c2442448200a8020068a80060040244ccea60228ccc40c2400aea6680060ae02208682646224420442a204a46488e00aac0eae46284642288c00640c88c0e2ca64a6a62a2a82ca20ca8c4ae226280a0a002264426c000246804260c0aa066e06002e4640ac40400e2088a0206828e4426a064008c0800402c60028c00660a0200a824c800c28a462248ea64aaa88ae008008e8cc08804846a0c2e806626884804c06a2284c4a4c0a06a4028824e4aa2686022a602824400c048a8046626aac46ac040e46824020c806e266204ac2004820460064a40c22e2aa8482820c28ceec60e060e6c248800ca422e86ce44442240806a4e0ac4a06042ace48c248e4e0882c2400ccc0084c6060442e068804884008e6422e80ece60a6c882c6228866886a8040c2022a6c0c0e0e220ae2e42224a6ac28044e044200a80206608e884400a8ec48aa0c0c8a0cc022a4e2080aa24a4aa0a280224008884a00c002cc68a6682806460402ac842866060222c4884868c44e044e22828048a2604288800ec44acca0c86c8c462e4628ac62a46a0648ca240a0c624400040c48262828a68c020808882042a4e48048288088262864a4ce440a0cc28208ac004e240a8c8004aa60e84a40a0002c648a246c0a0028c68c044284c2c264a44884440264608228028e86a46a00a8e4680c00a2002ae0c4a228840804c6e268286422a8448282aac8a88604004e40c0a8c4a4ce68a008646640086e8c44a40aca04a2644c802e28002282e888424620a6466c00e800c6680aae0e06646a00ca4e2082caec42c88488c2060e8e24a220e04c260e088a0446c8ac80ec0aa0c82c86e024440844a286820202a024a0088640ea8240206064688e000020e84482cc2022404ac4a068402000a882e060e0484ac22828084a402220a88266068044e2ca44646e04aa06a0e40aec8ce66e8e48e8e00808e442222804a860804002aa4c848460446804064220a0848a26080c24e60e268ee28202c8aae640044e0266686466e20888cea4060288c420208000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 2 * ((2^31110 - 1) / 3)
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 30110134441897 31110 A S 46 W 10 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 30110134441897 31110 2343 175 46 10 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 30110134441897 31110 2343 175 46 10 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 30110134441897 31110 2343 175 46 10 A S W) (run 30110134441897 31110 2343 175 46 10 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 30110134441897) (Re := 2343) (s := 175) (V := 10)
    (by decide) (by decide) sorted31110 (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 30110134441897 31110 2343 175 46 10 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 30110134441897 31110 2343 175 46 10 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM {a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m65536 : QM 65536 70355528314003 := advM 32768 10 2 70355528314003 m0
def m131072 : QM 131072 70343403720150 := advM 32768 10 2 70356619583810 m65536
def m196608 : QM 196608 70331545100962 := advM 32768 10 2 70356885558475 m131072
def m262144 : QM 262144 70319918483501 := advM 32768 10 2 70357117560202 m196608
def m327680 : QM 327680 70308794489330 := advM 32768 10 2 70357620183492 m262144
def m393216 : QM 393216 70298218869868 := advM 32768 10 2 70358168558201 m327680
def m458752 : QM 458752 70288189222049 := advM 32768 10 2 70358714529844 m393216
def m524288 : QM 524288 70278672287517 := advM 32768 10 2 70359227243131 m458752
def m589824 : QM 589824 70269555115988 := advM 32768 10 2 70359627006134 m524288
def m655360 : QM 655360 70260859603526 := advM 32768 10 2 70360048665201 m589824
def m720896 : QM 720896 70252503882955 := advM 32768 10 2 70360388457092 m655360
def m786432 : QM 786432 70244460380159 := advM 32768 10 2 70360700674867 m720896
def m851968 : QM 851968 70236713047496 := advM 32768 10 2 70360996845000 m786432
def m917504 : QM 917504 70229231365232 := advM 32768 10 2 70361262495399 m851968
def m983040 : QM 983040 70221986983116 := advM 32768 10 2 70361499795547 m917504
def m1048576 : QM 1048576 70214981261045 := advM 32768 10 2 70361738455592 m983040
def m1310720 : QM 1310720 70188915893344 := advM 65536 11 4 70342678809962 m1048576
def m1572864 : QM 1572864 70165466654895 := advM 65536 11 4 70345294939214 m1310720
def m1835008 : QM 1835008 70144104175520 := advM 65536 11 4 70347381698288 m1572864
def m2097152 : QM 2097152 70124432080616 := advM 65536 11 4 70349072082759 m1835008
def m2359296 : QM 2359296 70106223307170 := advM 65536 11 4 70350535404217 m2097152
def m2621440 : QM 2621440 70089237388858 := advM 65536 11 4 70351758259351 m2359296
def m2883584 : QM 2883584 70073343357601 := advM 65536 11 4 70352850146406 m2621440
def m3145728 : QM 3145728 70058376079583 := advM 65536 11 4 70353776899645 m2883584
def m3407872 : QM 3407872 70044241828966 := advM 65536 11 4 70354609927046 m3145728
def m3670016 : QM 3670016 70030825134064 := advM 65536 11 4 70355327482761 m3407872
def m3932160 : QM 3932160 70018076391214 := advM 65536 11 4 70355995434813 m3670016
def m4194304 : QM 4194304 70005915262745 := advM 65536 11 4 70356583049194 m3932160
def m4456448 : QM 4456448 69994264043458 := advM 65536 11 4 70357092958376 m4194304
def m4718592 : QM 4718592 69983089991485 := advM 65536 11 4 70357570125690 m4456448
def m4980736 : QM 4980736 69972358566100 := advM 65536 11 4 70358012752278 m4718592
def m5242880 : QM 5242880 69962029864903 := advM 65536 11 4 70358415476466 m4980736
def m5505024 : QM 5505024 69952071166704 := advM 65536 11 4 70358785479464 m5242880
def m5767168 : QM 5767168 69942460334029 := advM 65536 11 4 70359133344988 m5505024
def m6029312 : QM 6029312 69933162649235 := advM 65536 11 4 70359446492869 m5767168
def m6291456 : QM 6291456 69924163682251 := advM 65536 11 4 70359745210679 m6029312
def m6553600 : QM 6553600 69915443981914 := advM 65536 11 4 70360024477326 m6291456
def m6815744 : QM 6815744 69906979115082 := advM 65536 11 4 70360279310831 m6553600
def m7077888 : QM 7077888 69898758174278 := advM 65536 11 4 70360523236859 m6815744
def m7340032 : QM 7340032 69890769881282 := advM 65536 11 4 70360755884667 m7077888
def m7602176 : QM 7602176 69882998722459 := advM 65536 11 4 70360973018840 m7340032
def m7864320 : QM 7864320 69875430065932 := advM 65536 11 4 70361175521136 m7602176
def m8126464 : QM 8126464 69868053444926 := advM 65536 11 4 70361367556657 m7864320
def m8388608 : QM 8388608 69860862651191 := advM 65536 11 4 70361553383928 m8126464
def m9437184 : QM 9437184 69833759841165 := advM 131072 12 8 70341641367637 m8388608
def m10485760 : QM 10485760 69808969275975 := advM 131072 12 8 70343953612473 m9437184
def m11534336 : QM 11534336 69786088233359 := advM 131072 12 8 70345863135047 m10485760
def m12582912 : QM 12582912 69764857681695 := advM 131072 12 8 70347513625999 m11534336
def m13631488 : QM 13631488 69745057160273 := advM 131072 12 8 70348943656241 m12582912
def m14680064 : QM 14680064 69726501205861 := advM 131072 12 8 70350188223251 m13631488
def m15728640 : QM 15728640 69709035206391 := advM 131072 12 8 70351278178193 m14680064
def m16777216 : QM 16777216 69692543042606 := advM 131072 12 8 70352252013878 m15728640
def m17825792 : QM 17825792 69676934147139 := advM 131072 12 8 70353135282196 m16777216
def m18874368 : QM 18874368 69662115262730 := advM 131072 12 8 70353925293254 m17825792
def m19922944 : QM 19922944 69648002746482 := advM 131072 12 8 70354631661415 m18874368
def m20971520 : QM 20971520 69634530017036 := advM 131072 12 8 70355271448217 m19922944
def m22020096 : QM 22020096 69621642922330 := advM 131072 12 8 70355857082957 m20971520
def m23068672 : QM 23068672 69609296731767 := advM 131072 12 8 70356397987100 m22020096
def m24117248 : QM 24117248 69597457892501 := advM 131072 12 8 70356905338397 m23068672
def m25165824 : QM 25165824 69586081192074 := advM 131072 12 8 70357367477236 m24117248
def m26214400 : QM 26214400 69575126480385 := advM 131072 12 8 70357789465974 m25165824
def m27262976 : QM 27262976 69564566234776 := advM 131072 12 8 70358183932054 m26214400
def m28311552 : QM 28311552 69554382982194 := advM 131072 12 8 70358560925081 m27262976
def m29360128 : QM 29360128 69544552249107 := advM 131072 12 8 70358913444576 m28311552
def m30408704 : QM 30408704 69535051837302 := advM 131072 12 8 70359243765858 m29360128
def m31457280 : QM 31457280 69525865665833 := advM 131072 12 8 70359558006194 m30408704
def m32505856 : QM 32505856 69516967260746 := advM 131072 12 8 70359845772576 m31457280
def m33554432 : QM 33554432 69508342902864 := advM 131072 12 8 70360119819781 m32505856
def m41943040 : QM 41943040 69447640086733 := advM 524288 14 16 70308041361532 m33554432
def m50331648 : QM 50331648 69398085295353 := advM 524288 14 16 70319189386283 m41943040
def m58720256 : QM 58720256 69356366160576 := advM 524288 14 16 70327025042886 m50331648
def m67108864 : QM 67108864 69320509297871 := advM 524288 14 16 70332887314958 m58720256
def m75497472 : QM 75497472 69289200367575 := advM 524288 14 16 70337435247367 m67108864
def m83886080 : QM 83886080 69261508828156 := advM 524288 14 16 70341052638244 m75497472
def m92274688 : QM 92274688 69236762092349 := advM 524288 14 16 70343997441856 m83886080
def m100663296 : QM 100663296 69214543009174 := advM 524288 14 16 70346525094488 m92274688
def m109051904 : QM 109051904 69194434555864 := advM 524288 14 16 70348635724353 m100663296
def m117440512 : QM 117440512 69176104179814 := advM 524288 14 16 70350413801613 m109051904
def m125829120 : QM 125829120 69159341119147 := advM 524288 14 16 70351981116996 m117440512
def m134217728 : QM 134217728 69143940415717 := advM 524288 14 16 70353343474233 m125829120
def m142606336 : QM 142606336 69129772936429 := advM 524288 14 16 70354576698375 m134217728
def m150994944 : QM 150994944 69116711827910 := advM 524288 14 16 70355683069144 m142606336
def m159383552 : QM 159383552 69104622860095 := advM 524288 14 16 70356655209848 m150994944
def m167772160 : QM 167772160 69093412309645 := advM 524288 14 16 70357533627213 m159383552
def m176160768 : QM 176160768 69082968926097 := advM 524288 14 16 70358300794115 m167772160
def m184549376 : QM 184549376 69073287783957 := advM 524288 14 16 70359063035523 m176160768
def m192937984 : QM 192937984 69064260786738 := advM 524288 14 16 70359717180444 m184549376
def m201326592 : QM 201326592 69055846040486 := advM 524288 14 16 70360329431411 m192937984
def m209715200 : QM 209715200 69047985019134 := advM 524288 14 16 70360883156311 m201326592
def m218103808 : QM 218103808 69040611088529 := advM 524288 14 16 70361370247058 m209715200
def m226492416 : QM 226492416 69033740187814 := advM 524288 14 16 70361873276948 m218103808
def m234881024 : QM 234881024 69027330501141 := advM 524288 14 16 70362334490990 m226492416
def m243269632 : QM 243269632 69021344274558 := advM 524288 14 16 70362757951080 m234881024
def m251658240 : QM 251658240 69015783885917 := advM 524288 14 16 70363183789022 m243269632
def m260046848 : QM 260046848 69010592119791 := advM 524288 14 16 70363552411537 m251658240
def m268435456 : QM 268435456 69005726551359 := advM 524288 14 16 70363878609231 m260046848
def m276824064 : QM 276824064 69001166999963 := advM 524288 14 16 70364184626267 m268435456
def m285212672 : QM 285212672 68996915936670 := advM 524288 14 16 70364493114370 m276824064
def m293601280 : QM 293601280 68992949204052 := advM 524288 14 16 70364777445045 m285212672
def m301989888 : QM 301989888 68989258046402 := advM 524288 14 16 70365053020013 m293601280
def m310378496 : QM 310378496 68985811423788 := advM 524288 14 16 70365297555049 m301989888
def m318767104 : QM 318767104 68982613439779 := advM 524288 14 16 70365546193654 m310378496
def m327155712 : QM 327155712 68979642197246 := advM 524288 14 16 70365772935130 m318767104
def m335544320 : QM 335544320 68976923923545 := advM 524288 14 16 70366025903962 m327155712
def m343932928 : QM 343932928 68974432584557 := advM 524288 14 16 70366252838675 m335544320
def m352321536 : QM 352321536 68972145390517 := advM 524288 14 16 70366456983623 m343932928
def m360710144 : QM 360710144 68970037456264 := advM 524288 14 16 70366636243410 m352321536
def m369098752 : QM 369098752 68968088915324 := advM 524288 14 16 70366795636723 m360710144
def m377487360 : QM 377487360 68966326335222 := advM 524288 14 16 70366981597561 m369098752
def m385875968 : QM 385875968 68964747721799 := advM 524288 14 16 70367165564240 m377487360
def m394264576 : QM 394264576 68963317061199 := advM 524288 14 16 70367313517063 m385875968
def m402653184 : QM 402653184 68962058430239 := advM 524288 14 16 70367485546703 m394264576
def m411041792 : QM 411041792 68960946031209 := advM 524288 14 16 70367631778633 m402653184
def m419430400 : QM 419430400 68959960761131 := advM 524288 14 16 70367758907585 m411041792
def m427819008 : QM 427819008 68959130932064 := advM 524288 14 16 70367914348596 m419430400
def m436207616 : QM 436207616 68958433707433 := advM 524288 14 16 70368046953032 m427819008
def m444596224 : QM 444596224 68957858685660 := advM 524288 14 16 70368169155890 m436207616
def m452984832 : QM 452984832 68957421879022 := advM 524288 14 16 70368307371025 m444596224
def m461373440 : QM 461373440 68957087993756 := advM 524288 14 16 70368410292397 m452984832
def m469762048 : QM 469762048 68956855489211 := advM 524288 14 16 70368511673118 m461373440
def m478150656 : QM 478150656 68956735007803 := advM 524288 14 16 70368623696255 m469762048
def m483917824 : QM 483917824 68956720395337 := advM 524288 14 11 70368729565197 m478150656
theorem middle : H2Finish.mid 30110134441897 31110 2343 % 70368744177663 = 68956720395337 := by
  have h := H2MiddleChain.finish (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175) (d := 15) (A := 483917824) (M := 70368744177663) (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m483917824
end W844Large4
end
section
open Finset H2Lmo H2EasyI H2Levels H2Finish H2Target H2CatI2
namespace W844Large4
theorem spec_res : Spec (31110+1) 31110 30110134441897 % 70368744177663 = 68770102583585 := by
  have hs := (((((inner2_2.add inner2_3).add inner2_5).add inner2_7).add inner2_11).add inner2_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (31110+1) 31110 30110134441897) ≡ (-89364235833 : ℤ) [ZMOD 70368744177663] :=
    (H2Finish.small (fun r => H2Lmo.Inner r (31110+1) 31110 30110134441897)).symm ▸ hs
  rw [H2Finish.parts (x := 30110134441897) (y := 31110) (Re := 2343) (by decide) (by decide), catI_exact]
  have hm := middle
  unfold Int.ModEq at hsm
  omega
theorem endpoint : Nat.primeCounting 30110134441897 = 1003670521508 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity2
  have hb : Nat.primeCounting 30110134441897 ≤ 30110134441897+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844Large4
end
section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
set_option maxRecDepth 100000 in
def pos1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (posMask 22301 148 (primes 22301)) 0 []) = 39543967354768 := by decide +kernel
set_option maxRecDepth 100000 in
def neg1 : lsum (fun n => 11092009835083 / n)
    (enumAcc 15 (negMask 22301 148 (primes 22301)) 0 []) = 39550167198089 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ord1 : H2Lmo.Ord (22301+1) 22301 11092009835083 = (-6199843321 : ℤ) := by
  rw [ord_eq (primes_ok (y := 22301) (by decide) (by decide)) (s := 148) (d := 15)
    (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos1, neg1]
  decide
end H2TargetOrd
end
section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
set_option maxRecDepth 100000 in
def size22301 : (primes 22301).length = 2498 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi22301 : Nat.primeCounting 22301 = 2498 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size22301
set_option maxRecDepth 100000 in
theorem pi3330466 : Nat.primeCounting 3330466 = 238935 :=
  pi_from_fc (z := 3330466) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc1665233 pi2399
end H2TargetRank
end
section
open H2EasyI H2Cursor H2TargetOrd H2WheelF H2FL
namespace H2EI1
abbrev C := QI 11092009835083 22301 1825 2400 (2^10) 0
theorem q0 : C 0 (0,0) := QI_zero _ _ _ _ _ _
theorem adv (d g : ℕ) {a b : ℕ} {u v : ℕ × ℕ} (l : List (ℕ × ℕ × ℕ)) (h : QI 11092009835083 22301 1825 2400 (2^d) 0 a u)
    (hdg : d < g := by decide) (hlen : a+l.length=b := by decide)
    (hok : allOk 11092009835083 22301 1825 d a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 11092009835083 22301 d g 0 15 (filt 2400 FL) (filt 22302 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : QI 11092009835083 22301 1825 2400 (2^d) 0 b v := by
  have hh := blockI (Re := 1825) (ke := 2400) (dd := 15) (g := g)
    (okF (k := 22302) (by decide) (by decide)) (sortedF 22302) (okF (k := 2400) (by decide) (by decide))
    (by decide) hdg (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
theorem cv {D D' j j' : ℕ} {v : ℕ × ℕ} (hD : 0 < D := by decide) (hD' : 0 < D' := by decide)
    (he : j * D = j' * D' := by decide) (h : QI 11092009835083 22301 1825 2400 D 0 j v) : QI 11092009835083 22301 1825 2400 D' 0 j' v := QI_conv hD hD' he h
abbrev q10_12 : QI 11092009835083 22301 1825 2400 (2^10) 0 12 (2369,27236948) := adv 10 11 [(0,22302,22301),(1,22302,22301),(2,22302,22301),(3,22302,22301),(4,22302,22301),(5,22302,22301),(6,22302,22301),(7,22302,22301),(8,22302,22301),(9,22302,22301),(10,22078,22301),(11,20238,22188)] q0
abbrev q10_13 : QI 11092009835083 22301 1825 2400 (2^10) 0 13 (2562,88805247) := adv 10 11 [(12,18681,21243)] q10_12
abbrev q10_14 : QI 11092009835083 22301 1825 2400 (2^10) 0 14 (2768,174721983) := adv 10 11 [(13,17347,20410)] q10_13
abbrev q10_15 : QI 11092009835083 22301 1825 2400 (2^10) 0 15 (2958,282604342) := adv 10 11 [(14,16191,19667)] q10_14
abbrev q10_16 : QI 11092009835083 22301 1825 2400 (2^10) 0 16 (3156,406872996) := adv 10 11 [(15,15179,19000)] q10_15
abbrev q10_17 : QI 11092009835083 22301 1825 2400 (2^10) 0 17 (3360,547820839) := adv 10 11 [(16,14286,18397)] q10_16
abbrev q10_18 : QI 11092009835083 22301 1825 2400 (2^10) 0 18 (3552,699024134) := adv 10 11 [(17,13492,17848)] q10_17
abbrev q10_19 : QI 11092009835083 22301 1825 2400 (2^10) 0 19 (3742,858679072) := adv 10 11 [(18,12782,17345)] q10_18
abbrev q10_20 : QI 11092009835083 22301 1825 2400 (2^10) 0 20 (3932,1027041995) := adv 10 11 [(19,12143,16882)] q10_19
abbrev q10_21 : QI 11092009835083 22301 1825 2400 (2^10) 0 21 (4139,1203072477) := adv 10 11 [(20,11565,16455)] q10_20
abbrev q10_22 : QI 11092009835083 22301 1825 2400 (2^10) 0 22 (4322,1382416654) := adv 10 11 [(21,11039,16058)] q10_21
abbrev q10_23 : QI 11092009835083 22301 1825 2400 (2^10) 0 23 (4502,1564869939) := adv 10 11 [(22,10559,15689)] q10_22
abbrev q10_24 : QI 11092009835083 22301 1825 2400 (2^10) 0 24 (4695,1749427319) := adv 10 11 [(23,10119,15344)] q10_23
abbrev q10_25 : QI 11092009835083 22301 1825 2400 (2^10) 0 25 (4883,1937076852) := adv 10 11 [(24,9715,15021)] q10_24
abbrev q10_26 : QI 11092009835083 22301 1825 2400 (2^10) 0 26 (5076,2127150328) := adv 10 11 [(25,9341,14718)] q10_25
abbrev q10_27 : QI 11092009835083 22301 1825 2400 (2^10) 0 27 (5260,2319851091) := adv 10 11 [(26,8995,14432)] q10_26
abbrev q10_28 : QI 11092009835083 22301 1825 2400 (2^10) 0 28 (5458,2513679763) := adv 10 11 [(27,8674,14162)] q10_27
abbrev q10_29 : QI 11092009835083 22301 1825 2400 (2^10) 0 29 (5647,2710212805) := adv 10 11 [(28,8375,13907)] q10_28
abbrev q10_30 : QI 11092009835083 22301 1825 2400 (2^10) 0 30 (5823,2906258456) := adv 10 11 [(29,8096,13665)] q10_29
abbrev q10_31 : QI 11092009835083 22301 1825 2400 (2^10) 0 31 (6007,3101495271) := adv 10 11 [(30,7835,13435)] q10_30
abbrev q10_32 : QI 11092009835083 22301 1825 2400 (2^10) 0 32 (6186,3296453776) := adv 10 11 [(31,7590,13217)] q10_31
abbrev q10_33 : QI 11092009835083 22301 1825 2400 (2^10) 0 33 (6378,3492690050) := adv 10 11 [(32,7360,13009)] q10_32
abbrev q10_34 : QI 11092009835083 22301 1825 2400 (2^10) 0 34 (6550,3687399536) := adv 10 11 [(33,7143,12810)] q10_33
abbrev q10_35 : QI 11092009835083 22301 1825 2400 (2^10) 0 35 (6739,3881113047) := adv 10 11 [(34,6939,12620)] q10_34
abbrev q10_36 : QI 11092009835083 22301 1825 2400 (2^10) 0 36 (6925,4074898011) := adv 10 11 [(35,6747,12439)] q10_35
abbrev q10_37 : QI 11092009835083 22301 1825 2400 (2^10) 0 37 (7109,4268921906) := adv 10 11 [(36,6564,12265)] q10_36
abbrev q10_38 : QI 11092009835083 22301 1825 2400 (2^10) 0 38 (7293,4460668499) := adv 10 11 [(37,6391,12098)] q10_37
abbrev q10_39 : QI 11092009835083 22301 1825 2400 (2^10) 0 39 (7468,4651702135) := adv 10 11 [(38,6228,11937)] q10_38
abbrev q10_40 : QI 11092009835083 22301 1825 2400 (2^10) 0 40 (7653,4843584165) := adv 10 11 [(39,6072,11783)] q10_39
abbrev q10_41 : QI 11092009835083 22301 1825 2400 (2^10) 0 41 (7831,5034157491) := adv 10 11 [(40,5924,11635)] q10_40
abbrev q10_42 : QI 11092009835083 22301 1825 2400 (2^10) 0 42 (8007,5222679978) := adv 10 11 [(41,5783,11492)] q10_41
abbrev q10_43 : QI 11092009835083 22301 1825 2400 (2^10) 0 43 (8192,5411447019) := adv 10 11 [(42,5648,11355)] q10_42
abbrev q10_44 : QI 11092009835083 22301 1825 2400 (2^10) 0 44 (8371,5598796815) := adv 10 11 [(43,5520,11222)] q10_43
abbrev q10_45 : QI 11092009835083 22301 1825 2400 (2^10) 0 45 (8543,5786459610) := adv 10 11 [(44,5397,11094)] q10_44
abbrev q10_46 : QI 11092009835083 22301 1825 2400 (2^10) 0 46 (8731,5973220550) := adv 10 11 [(45,5280,10970)] q10_45
abbrev q10_47 : QI 11092009835083 22301 1825 2400 (2^10) 0 47 (8915,6157922856) := adv 10 11 [(46,5168,10850)] q10_46
abbrev q10_48 : QI 11092009835083 22301 1825 2400 (2^10) 0 48 (9083,6341552604) := adv 10 11 [(47,5060,10734)] q10_47
abbrev q10_49 : QI 11092009835083 22301 1825 2400 (2^10) 0 49 (9262,6523894713) := adv 10 11 [(48,4957,10621)] q10_48
abbrev q10_50 : QI 11092009835083 22301 1825 2400 (2^10) 0 50 (9449,6705923774) := adv 10 11 [(49,4858,10512)] q10_49
abbrev q10_51 : QI 11092009835083 22301 1825 2400 (2^10) 0 51 (9615,6885903013) := adv 10 11 [(50,4762,10407)] q10_50
abbrev q10_52 : QI 11092009835083 22301 1825 2400 (2^10) 0 52 (9795,7065083582) := adv 10 11 [(51,4671,10304)] q10_51
abbrev q10_53 : QI 11092009835083 22301 1825 2400 (2^10) 0 53 (9968,7243342392) := adv 10 11 [(52,4583,10205)] q10_52
abbrev q10_54 : QI 11092009835083 22301 1825 2400 (2^10) 0 54 (10143,7419340594) := adv 10 11 [(53,4498,10108)] q10_53
abbrev q10_55 : QI 11092009835083 22301 1825 2400 (2^10) 0 55 (10318,7595999454) := adv 10 11 [(54,4416,10014)] q10_54
abbrev q10_56 : QI 11092009835083 22301 1825 2400 (2^10) 0 56 (10490,7769997074) := adv 10 11 [(55,4337,9922)] q10_55
abbrev q10_57 : QI 11092009835083 22301 1825 2400 (2^10) 0 57 (10665,7942755804) := adv 10 11 [(56,4261,9833)] q10_56
abbrev q10_58 : QI 11092009835083 22301 1825 2400 (2^10) 0 58 (10840,8114970319) := adv 10 11 [(57,4188,9747)] q10_57
abbrev q10_59 : QI 11092009835083 22301 1825 2400 (2^10) 0 59 (11015,8285460048) := adv 10 11 [(58,4117,9662)] q10_58
abbrev q10_60 : QI 11092009835083 22301 1825 2400 (2^10) 0 60 (11198,8455660864) := adv 10 11 [(59,4048,9580)] q10_59
abbrev q10_62 : QI 11092009835083 22301 1825 2400 (2^10) 0 62 (11544,8792055173) := adv 10 11 [(60,3982,9500),(61,3918,9422)] q10_60
abbrev q10_64 : QI 11092009835083 22301 1825 2400 (2^10) 0 64 (11895,9126245332) := adv 10 11 [(62,3855,9345),(63,3795,9271)] q10_62
abbrev q10_66 : QI 11092009835083 22301 1825 2400 (2^10) 0 66 (12233,9455441144) := adv 10 11 [(64,3737,9198),(65,3680,9127)] q10_64
abbrev q10_68 : QI 11092009835083 22301 1825 2400 (2^10) 0 68 (12585,9780772018) := adv 10 11 [(66,3625,9058),(67,3572,8990)] q10_66
abbrev q10_70 : QI 11092009835083 22301 1825 2400 (2^10) 0 70 (12933,10103605044) := adv 10 11 [(68,3520,8924),(69,3470,8859)] q10_68
abbrev q10_72 : QI 11092009835083 22301 1825 2400 (2^10) 0 72 (13275,10423357115) := adv 10 11 [(70,3421,8795),(71,3374,8733)] q10_70
abbrev q10_74 : QI 11092009835083 22301 1825 2400 (2^10) 0 74 (13626,10738663327) := adv 10 11 [(72,3327,8672),(73,3282,8612)] q10_72
abbrev q10_76 : QI 11092009835083 22301 1825 2400 (2^10) 0 76 (13971,11050652888) := adv 10 11 [(74,3239,8554),(75,3196,8497)] q10_74
abbrev q10_78 : QI 11092009835083 22301 1825 2400 (2^10) 0 78 (14306,11359218824) := adv 10 11 [(76,3155,8441),(77,3114,8386)] q10_76
abbrev q10_80 : QI 11092009835083 22301 1825 2400 (2^10) 0 80 (14643,11662154394) := adv 10 11 [(78,3075,8332),(79,3036,8279)] q10_78
abbrev q10_83 : QI 11092009835083 22301 1825 2400 (2^10) 0 83 (15139,12107816310) := adv 10 11 [(80,2999,8227),(81,2962,8176),(82,2927,8126)] q10_80
abbrev q10_86 : QI 11092009835083 22301 1825 2400 (2^10) 0 86 (15647,12546197215) := adv 10 11 [(83,2892,8077),(84,2858,8029),(85,2824,7981)] q10_83
abbrev q10_89 : QI 11092009835083 22301 1825 2400 (2^10) 0 89 (16163,12977609992) := adv 10 11 [(86,2792,7935),(87,2760,7889),(88,2729,7844)] q10_86
abbrev q10_92 : QI 11092009835083 22301 1825 2400 (2^10) 0 92 (16676,13406131336) := adv 10 11 [(89,2699,7800),(90,2669,7756),(91,2640,7714)] q10_89
abbrev q10_95 : QI 11092009835083 22301 1825 2400 (2^10) 0 95 (17180,13828218519) := adv 10 11 [(92,2612,7672),(93,2584,7630),(94,2557,7590)] q10_92
abbrev q10_98 : QI 11092009835083 22301 1825 2400 (2^10) 0 98 (17682,14242188111) := adv 10 11 [(95,2530,7550),(96,2504,7510),(97,2479,7471)] q10_95
abbrev q10_102 : QI 11092009835083 22301 1825 2400 (2^10) 0 102 (18354,14781186646) := adv 10 11 [(98,2454,7433),(99,2429,7395),(100,2405,7358),(101,2381,7322)] q10_98
abbrev q10_106 : QI 11092009835083 22301 1825 2400 (2^10) 0 106 (19014,15312316330) := adv 10 11 [(102,2358,7286),(103,2336,7250),(104,2313,7215),(105,2292,7181)] q10_102
abbrev q10_110 : QI 11092009835083 22301 1825 2400 (2^10) 0 110 (19687,15834715650) := adv 10 11 [(106,2270,7147),(107,2249,7114),(108,2229,7081),(109,2208,7048)] q10_106
abbrev q10_114 : QI 11092009835083 22301 1825 2400 (2^10) 0 114 (20353,16345532090) := adv 10 11 [(110,2188,7016),(111,2169,6984),(112,2150,6953),(113,2131,6922)] q10_110
abbrev q10_118 : QI 11092009835083 22301 1825 2400 (2^10) 0 118 (21003,16847019814) := adv 10 11 [(114,2112,6892),(115,2094,6862),(116,2076,6832),(117,2059,6803)] q10_114
abbrev q10_123 : QI 11092009835083 22301 1825 2400 (2^10) 0 123 (21840,17460378188) := adv 10 11 [(118,2041,6774),(119,2024,6745),(120,2008,6717),(121,1991,6689),(122,1975,6662)] q10_118
abbrev q10_128 : QI 11092009835083 22301 1825 2400 (2^10) 0 128 (22644,18062007442) := adv 10 11 [(123,1959,6635),(124,1943,6608),(125,1928,6581),(126,1913,6555),(127,1898,6529)] q10_123
theorem c12_32 : QI 11092009835083 22301 1825 2400 (2^12) 0 32 (22644,18062007442) := cv (h := q10_128)
abbrev q12_33 : QI 11092009835083 22301 1825 2400 (2^12) 0 33 (23316,18534403828) := adv 12 13 [(32,1840,6504)] c12_32
abbrev q12_34 : QI 11092009835083 22301 1825 2400 (2^12) 0 34 (23962,18992199361) := adv 12 13 [(33,1825,6404)] q12_33
abbrev q12_35 : QI 11092009835083 22301 1825 2400 (2^12) 0 35 (24617,19432531357) := adv 12 13 [(34,1825,6310)] q12_34
abbrev q12_36 : QI 11092009835083 22301 1825 2400 (2^12) 0 36 (25251,19854054790) := adv 12 13 [(35,1825,6219)] q12_35
abbrev q12_37 : QI 11092009835083 22301 1825 2400 (2^12) 0 37 (25892,20261737667) := adv 12 13 [(36,1825,6132)] q12_36
abbrev q12_39 : QI 11092009835083 22301 1825 2400 (2^12) 0 39 (27210,21031378284) := adv 12 13 [(37,1825,6048),(38,1825,5968)] q12_37
abbrev q12_41 : QI 11092009835083 22301 1825 2400 (2^12) 0 41 (28509,21751961343) := adv 12 13 [(39,1825,5891),(40,1825,5817)] q12_39
abbrev q12_43 : QI 11092009835083 22301 1825 2400 (2^12) 0 43 (29796,22422557031) := adv 12 13 [(41,1825,5746),(42,1825,5677)] q12_41
abbrev q12_45 : QI 11092009835083 22301 1825 2400 (2^12) 0 45 (31075,23050903150) := adv 12 13 [(43,1825,5610),(44,1825,5546)] q12_43
abbrev q12_48 : QI 11092009835083 22301 1825 2400 (2^12) 0 48 (32979,23922324119) := adv 12 13 [(45,1825,5484),(46,1825,5424),(47,1825,5366)] q12_45
abbrev q12_51 : QI 11092009835083 22301 1825 2400 (2^12) 0 51 (34857,24717742516) := adv 12 13 [(48,1825,5310),(49,1825,5256),(50,1825,5203)] q12_48
abbrev q12_55 : QI 11092009835083 22301 1825 2400 (2^12) 0 55 (37401,25678732546) := adv 12 13 [(51,1825,5152),(52,1825,5102),(53,1825,5053),(54,1825,5006)] q12_51
abbrev q12_60 : QI 11092009835083 22301 1825 2400 (2^12) 0 60 (40527,26744522340) := adv 12 13 [(55,1825,4961),(56,1825,4916),(57,1825,4873),(58,1825,4831),(59,1825,4790)] q12_55
abbrev q12_66 : QI 11092009835083 22301 1825 2400 (2^12) 0 66 (44266,27858979718) := adv 12 13 [(60,1825,4749),(61,1825,4710),(62,1825,4672),(63,1825,4635),(64,1825,4599),(65,1825,4563)] q12_60
abbrev q12_68 : QI 11092009835083 22301 1825 2400 (2^12) 0 68 (45502,28199101246) := adv 12 13 [(66,1825,4528),(67,1825,4494)] q12_66
theorem c13_34 : QI 11092009835083 22301 1825 2400 (2^13) 0 34 (45502,28199101246) := cv (h := q12_68)
abbrev q13_38 : QI 11092009835083 22301 1825 2400 (2^13) 0 38 (50449,29418506773) := adv 13 14 [(34,1825,4461),(35,1825,4397),(36,1825,4336),(37,1825,4277)] c13_34
abbrev q13_44 : QI 11092009835083 22301 1825 2400 (2^13) 0 44 (57740,30906783583) := adv 13 14 [(38,1825,4220),(39,1825,4165),(40,1825,4113),(41,1825,4063),(42,1825,4014),(43,1825,3967)] q13_38
abbrev q13_52 : QI 11092009835083 22301 1825 2400 (2^13) 0 52 (67407,32446634880) := adv 13 14 [(44,1825,3922),(45,1825,3878),(46,1825,3835),(47,1825,3794),(48,1825,3755),(49,1825,3716),(50,1825,3679),(51,1825,3642)] q13_44
abbrev q13_60 : QI 11092009835083 22301 1825 2400 (2^13) 0 60 (76923,33632200668) := adv 13 14 [(52,1825,3607),(53,1825,3573),(54,1825,3540),(55,1825,3507),(56,1825,3476),(57,1825,3445),(58,1825,3415),(59,1825,3386)] q13_52
abbrev q13_68 : QI 11092009835083 22301 1825 2400 (2^13) 0 68 (86400,34563774865) := adv 13 14 [(60,1825,3358),(61,1825,3330),(62,1825,3303),(63,1825,3277),(64,1825,3251),(65,1825,3226),(66,1825,3202),(67,1825,3178)] q13_60
abbrev q13_76 : QI 11092009835083 22301 1825 2400 (2^13) 0 76 (95757,35309880617) := adv 13 14 [(68,1825,3154),(69,1825,3131),(70,1825,3109),(71,1825,3087),(72,1825,3065),(73,1825,3044),(74,1825,3024),(75,1825,3003)] q13_68
abbrev q13_82 : QI 11092009835083 22301 1825 2400 (2^13) 0 82 (102753,35775003958) := adv 13 14 [(76,1825,2984),(77,1825,2964),(78,1825,2945),(79,1825,2926),(80,1825,2908),(81,1825,2890)] q13_76
theorem c14_41 : QI 11092009835083 22301 1825 2400 (2^14) 0 41 (102753,35775003958) := cv (h := q13_82)
abbrev q14_49 : QI 11092009835083 22301 1825 2400 (2^14) 0 49 (121194,36730685470) := adv 14 15 [(41,1825,2872),(42,1825,2838),(43,1825,2805),(44,1825,2773),(45,1825,2742),(46,1825,2712),(47,1825,2683),(48,1825,2655)] c14_41
abbrev q14_57 : QI 11092009835083 22301 1825 2400 (2^14) 0 57 (139446,37376452195) := adv 14 15 [(49,1825,2627),(50,1825,2601),(51,1825,2575),(52,1825,2550),(53,1825,2526),(54,1825,2503),(55,1825,2480),(56,1825,2458)] q14_49
abbrev q14_65 : QI 11092009835083 22301 1825 2400 (2^14) 0 65 (157524,37819459622) := adv 14 15 [(57,1825,2436),(58,1825,2415),(59,1825,2394),(60,1825,2374),(61,1825,2355),(62,1825,2336),(63,1825,2317),(64,1825,2299)] q14_57
abbrev q14_73 : QI 11092009835083 22301 1825 2400 (2^14) 0 73 (175405,38114710041) := adv 14 15 [(65,1825,2281),(66,1825,2264),(67,1825,2247),(68,1825,2230),(69,1825,2214),(70,1825,2198),(71,1825,2182),(72,1825,2167)] q14_65
abbrev q14_81 : QI 11092009835083 22301 1825 2400 (2^14) 0 81 (193184,38307825331) := adv 14 15 [(73,1825,2152),(74,1825,2138),(75,1825,2123),(76,1825,2109),(77,1825,2096),(78,1825,2082),(79,1825,2069),(80,1825,2056)] q14_73
abbrev q14_89 : QI 11092009835083 22301 1825 2400 (2^14) 0 89 (210849,38415602875) := adv 14 15 [(81,1825,2043),(82,1825,2031),(83,1825,2018),(84,1825,2006),(85,1825,1995),(86,1825,1983),(87,1825,1972),(88,1825,1960)] q14_81
abbrev q14_97 : QI 11092009835083 22301 1825 2400 (2^14) 0 97 (228398,38461988143) := adv 14 15 [(89,1825,1949),(90,1825,1938),(91,1825,1928),(92,1825,1917),(93,1825,1907),(94,1825,1897),(95,1825,1887),(96,1825,1877)] q14_89
abbrev q14_102 : QI 11092009835083 22301 1825 2400 (2^14) 0 102 (239369,38466375021) := adv 14 15 [(97,1825,1867),(98,1825,1858),(99,1825,1848),(100,1825,1839),(101,1825,1830)] q14_97
theorem qfin : C 1632 (239369,38466375021) := cv (h := q14_102)
end H2EI1
end
section
open Finset H2EasyI H2EasyIFinal H2TargetOrd H2TargetRank H2Lmo H2SegT
namespace H2CatI1
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
set_option maxRecDepth 100000 in
def size1824 : (primes 1824).length = 281 := by decide +kernel
theorem pi1824 : Nat.primeCounting 1824 = 281 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size1824
theorem card_S : (Sset 1825 22301).card = 2217 := by
  have h1 : Sset 1825 22301 = Nat.primesLE 22301 \ Nat.primesLE 1824 := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE 1824 ⊆ Nat.primesLE 22301 := Nat.primesLE_mono (by decide)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, pi22301, pi1824]
theorem catI_exact : (∑ r ∈ Sset 1825 22301, Inner r (22301 + 1) 22301 11092009835083) = (-36839395577 : ℤ) := by
  have hU := QI_final H2EI1.qfin (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 11092009835083 / r / p ≤ 11092009835083 / 1825 / 1825 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (11092009835083 / r / p + 1) / 2 ≤ 1665154 := by
      have h2 : 11092009835083 / 1825 / 1825 = 3330308 := by decide
      omega
    omega)
  have hc := catI (x := 11092009835083) (y := 22301) (Re := 1825) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [card_S, show (2400 : ℕ) - 1 = 2399 from rfl, pi2399, pi22301] at hc
  have hq := sq_sum 2217 357 2498
  have hU' := (Int.natCast_modEq_iff (n := 0)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 2217, (k : ℤ) * ((k : ℤ) + 357 + 1 - 2498)) = Q at hc hq
  generalize (∑ r ∈ Sset 1825 22301, ∑ p ∈ Pset r 22301, (Fc 2400 (tt 11092009835083 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H2CatI1
end
section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
set_option maxRecDepth 100000 in
def v1P2 : leafSum 11092009835083 22301 148 2 f2 (posMask 22301 148 (primes 22301)) = 777224482725 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N2 : leafSum 11092009835083 22301 148 2 f2 (negMask 22301 148 (primes 22301)) = 780416430091 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_2 : Inner 2 (22301+1) 22301 11092009835083 ≡ (-3191947366 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [v1P2, v1N2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P3 : leafSum 11092009835083 22301 148 3 f3 (posMask 22301 148 (primes 22301)) = 305908348014 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N3 : leafSum 11092009835083 22301 148 3 f3 (negMask 22301 148 (primes 22301)) = 312130305688 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_3 : Inner 3 (22301+1) 22301 11092009835083 ≡ (-6221957674 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [v1P3, v1N3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P5 : leafSum 11092009835083 22301 148 5 f5 (posMask 22301 148 (primes 22301)) = 146390138117 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N5 : leafSum 11092009835083 22301 148 5 f5 (negMask 22301 148 (primes 22301)) = 154914850101 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_5 : Inner 5 (22301+1) 22301 11092009835083 ≡ (-8524711984 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [v1P5, v1N5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P7 : leafSum 11092009835083 22301 148 7 f7 (posMask 22301 148 (primes 22301)) = 83935607814 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N7 : leafSum 11092009835083 22301 148 7 f7 (negMask 22301 148 (primes 22301)) = 98178476116 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_7 : Inner 7 (22301+1) 22301 11092009835083 ≡ (-14242868302 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [v1P7, v1N7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P11 : leafSum 11092009835083 22301 148 11 f11 (posMask 22301 148 (primes 22301)) = 48109583085 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N11 : leafSum 11092009835083 22301 148 11 f11 (negMask 22301 148 (primes 22301)) = 64239195508 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_11 : Inner 11 (22301+1) 22301 11092009835083 ≡ (-16129612423 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [v1P11, v1N11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def v1P13 : leafSum 11092009835083 22301 148 13 f13 (posMask 22301 148 (primes 22301)) = 33640418430 := by decide +kernel
set_option maxRecDepth 100000 in
def v1N13 : leafSum 11092009835083 22301 148 13 f13 (negMask 22301 148 (primes 22301)) = 52345184690 := by decide +kernel
set_option maxRecDepth 100000 in
theorem inner1_13 : Inner 13 (22301+1) 22301 11092009835083 ≡ (-18704766260 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 11092009835083) (y := 22301) (s := 148) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [v1P13, v1N13] at h
  exact h.trans (by decide)
end H2Levels
end
section
open Finset H2TargetOrd H2TargetRank H2Rank H2Assemble H2Lmo
namespace H2Target
theorem identity1 : (Nat.primeCounting 11092009835083 : ℤ) + remaining 11092009835083 22301 3330467 = 22341888068 := by
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  have hr := sum_pi_sub_one 22301 3330467
  rw [hn, pi22301] at hr
  have hr' : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, Nat.primeCounting (p-1)) = 28541728892 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord1, hr', hn]
  change _ + _ + (Nat.primeCounting 3330466 : ℤ) - _ - _ = _
  rw [pi3330466]
  decide
end H2Target
end
section
open Finset H2P2 H2Blocks H2TargetRank H2Rank H2WheelF H2FL
namespace W844Large3
abbrev C := Q 11092009835083 22302 3330467 262144 0
theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _
private theorem cut : (2498:ℤ) ≡ (Nat.primeCounting 22301 : ℤ) [ZMOD 0] := by rw [pi22301] <;> rfl
theorem advance {a : ℕ} (n t : ℕ) {u v : V} (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 22302 ∨ (t ≤ 22302 ∧ 22302 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 11092009835083 22302 3330467 262144 0 2400 2498 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
def state4 : C 4 (153114,0) := advance 4 22302 state0
def state8 : C 8 (293450,12221302035) := advance 4 2049 state4
def state12 : C 12 (429005,33678723148) := advance 4 2509 state8
def state16 : C 16 (561666,48872604937) := advance 4 2897 state12
def state20 : C 20 (692219,60703107803) := advance 4 3239 state16
def state24 : C 24 (821252,70321292633) := advance 4 3548 state20
def state28 : C 28 (948854,78530663240) := advance 4 3832 state24
def state32 : C 32 (1075374,85616721748) := advance 4 4097 state28
def state36 : C 36 (1201072,91854018345) := advance 4 4345 state32
def state40 : C 40 (1325733,97465002566) := advance 4 4580 state36
def state44 : C 44 (1449816,102561449939) := advance 4 4803 state40
def state48 : C 48 (1573164,107198792838) := advance 4 5017 state44
def state52 : C 52 (1695919,111513008912) := advance 4 5222 state48
def state56 : C 56 (1818148,115444828906) := advance 4 5419 state52
def state60 : C 60 (1939887,119097907758) := advance 4 5609 state56
def state64 : C 64 (2061192,122574570916) := advance 4 5793 state60
def state68 : C 68 (2181758,125890608130) := advance 4 5971 state64
def state72 : C 72 (2302158,128950383421) := advance 4 6145 state68
def state76 : C 76 (2422410,131822956452) := advance 4 6313 state72
def state80 : C 80 (2541904,134607956866) := advance 4 6477 state76
def state84 : C 84 (2661158,137198062731) := advance 4 6637 state80
def state88 : C 88 (2780308,139746267912) := advance 4 6793 state84
def state92 : C 92 (2898810,142081740246) := advance 4 6946 state88
def state96 : C 96 (3017318,144413468149) := advance 4 7095 state92
def state100 : C 100 (3135415,146588984025) := advance 4 7241 state96
def state104 : C 104 (3253105,148752060153) := advance 4 7385 state100
def state108 : C 108 (3370746,150790087175) := advance 4 7525 state104
def state112 : C 112 (3488157,152756439498) := advance 4 7663 state108
def state116 : C 116 (3605294,154697792256) := advance 4 7799 state112
def state120 : C 120 (3722081,156560435572) := advance 4 7932 state116
def state124 : C 124 (3838698,158327053079) := advance 4 8063 state120
def state128 : C 128 (3955312,160038632348) := advance 4 8193 state124
def state132 : C 132 (4071546,161665315010) := advance 4 8320 state128
def state136 : C 136 (4187654,163268327103) := advance 4 8445 state132
def state140 : C 140 (4303642,164874440644) := advance 4 8568 state136
def state144 : C 144 (4419321,166436581353) := advance 4 8689 state140
def state148 : C 148 (4534779,167887527911) := advance 4 8809 state144
def state152 : C 152 (4649991,169367264875) := advance 4 8928 state148
def state156 : C 156 (4765307,170790011991) := advance 4 9044 state152
def state160 : C 160 (4880309,172203784670) := advance 4 9159 state156
def state164 : C 164 (4995067,173513088090) := advance 4 9273 state160
def state168 : C 168 (5109781,174842002073) := advance 4 9386 state164
def state172 : C 172 (5224239,176134220634) := advance 4 9497 state168
def state176 : C 176 (5338699,177428698801) := advance 4 9606 state172
def state180 : C 180 (5452882,178664774644) := advance 4 9715 state176
def state184 : C 184 (5567131,179877564527) := advance 4 9822 state180
def state188 : C 188 (5681255,181036765000) := advance 4 9929 state184
def state192 : C 192 (5794909,182179058908) := advance 4 10034 state188
def state196 : C 196 (5908853,183326713418) := advance 4 10138 state192
def state200 : C 200 (6022512,184395085852) := advance 4 10241 state196
def state204 : C 204 (6135862,185489565590) := advance 4 10342 state200
def state208 : C 208 (6249486,186549314883) := advance 4 10443 state204
def state212 : C 212 (6362740,187589963266) := advance 4 10543 state208
def state216 : C 216 (6475895,188617135845) := advance 4 10642 state212
def state220 : C 220 (6588650,189603906693) := advance 4 10740 state216
def state224 : C 224 (6701598,190621026273) := advance 4 10837 state220
def state228 : C 228 (6814252,191608014786) := advance 4 10934 state224
def state232 : C 232 (6926930,192604201643) := advance 4 11029 state228
def state236 : C 236 (7039526,193568376248) := advance 4 11124 state232
def state240 : C 240 (7152135,194476374522) := advance 4 11218 state236
def state244 : C 244 (7264511,195392119116) := advance 4 11311 state240
def state248 : C 248 (7376917,196278208053) := advance 4 11403 state244
def state252 : C 252 (7489085,197155575199) := advance 4 11495 state248
def state256 : C 256 (7601056,197970635801) := advance 4 11586 state252
def state260 : C 260 (7712988,198866599901) := advance 4 11676 state256
def state264 : C 264 (7824919,199783703338) := advance 4 11765 state260
def state268 : C 268 (7936766,200579804668) := advance 4 11854 state264
def state272 : C 272 (8048536,201363096066) := advance 4 11942 state268
def state276 : C 276 (8160437,202221990784) := advance 4 12030 state272
def state280 : C 280 (8271931,203002779001) := advance 4 12117 state276
def state284 : C 284 (8383439,203810763437) := advance 4 12203 state280
def state288 : C 288 (8494624,204595780687) := advance 4 12289 state284
def state292 : C 292 (8605880,205348580878) := advance 4 12374 state288
def state296 : C 296 (8717127,206093686121) := advance 4 12458 state292
def state300 : C 300 (8828352,206909427339) := advance 4 12542 state296
def state304 : C 304 (8939303,207637767750) := advance 4 12625 state300
def state308 : C 308 (9050303,208339643008) := advance 4 12708 state304
def state312 : C 312 (9161334,208995459573) := advance 4 12790 state308
def state316 : C 316 (9271959,209760481473) := advance 4 12872 state312
def state320 : C 320 (9382903,210413184295) := advance 4 12953 state316
def state324 : C 324 (9493724,211158925912) := advance 4 13034 state320
def state328 : C 328 (9604446,211827323123) := advance 4 13114 state324
def state332 : C 332 (9715076,212436163090) := advance 4 13194 state328
def state336 : C 336 (9825532,213178572400) := advance 4 13273 state332
def state340 : C 340 (9936186,213761583906) := advance 4 13352 state336
def state344 : C 344 (10046540,214451131109) := advance 4 13430 state340
def state348 : C 348 (10156445,215026941075) := advance 4 13508 state344
def state352 : C 352 (10266714,215649773792) := advance 4 13585 state348
def state356 : C 356 (10376992,216269291017) := advance 4 13662 state352
def state360 : C 360 (10486983,216926408122) := advance 4 13739 state356
def state364 : C 364 (10597022,217559167472) := advance 4 13815 state360
def state368 : C 368 (10706778,218187719977) := advance 4 13891 state364
def state372 : C 372 (10816929,218844612818) := advance 4 13966 state368
def state376 : C 376 (10926504,219475253673) := advance 4 14041 state372
def state380 : C 380 (11036058,220101407552) := advance 4 14115 state376
def state384 : C 384 (11145883,220667040572) := advance 4 14189 state380
def state388 : C 388 (11255558,221238488833) := advance 4 14263 state384
def state392 : C 392 (11365155,221803875294) := advance 4 14337 state388
def state396 : C 396 (11474741,222374823197) := advance 4 14409 state392
def state400 : C 400 (11584261,222962953344) := advance 4 14482 state396
def state404 : C 404 (11693605,223498341057) := advance 4 14554 state400
def state408 : C 408 (11802775,224038926534) := advance 4 14626 state404
def state412 : C 412 (11912237,224643816593) := advance 4 14698 state408
def state416 : C 416 (12021393,225194323156) := advance 4 14769 state412
def state420 : C 420 (12130502,225665461495) := advance 4 14840 state416
def state424 : C 424 (12239694,226226112420) := advance 4 14910 state420
def state428 : C 428 (12348997,226767139727) := advance 4 14980 state424
def state432 : C 432 (12457880,227350280971) := advance 4 15050 state428
def state436 : C 436 (12566734,227863524881) := advance 4 15120 state432
def state440 : C 440 (12675809,228355731957) := advance 4 15189 state436
def state444 : C 444 (12784667,228877911086) := advance 4 15258 state440
def state448 : C 448 (12893358,229404373482) := advance 4 15326 state444
def state452 : C 452 (13002284,229870666909) := advance 4 15395 state448
def state456 : C 456 (13111154,230380063811) := advance 4 15463 state452
def state460 : C 460 (13220004,230827770246) := advance 4 15530 state456
def state464 : C 464 (13328420,231292422092) := advance 4 15598 state460
def state468 : C 468 (13437186,231747456848) := advance 4 15665 state464
def state472 : C 472 (13545584,232206226452) := advance 4 15731 state468
def state476 : C 476 (13654148,232736737889) := advance 4 15798 state472
def state480 : C 480 (13762676,233175728813) := advance 4 15864 state476
def state484 : C 484 (13870874,233645435255) := advance 4 15930 state480
def state488 : C 488 (13979410,234077071453) := advance 4 15996 state484
def state492 : C 492 (14087605,234470157566) := advance 4 16061 state488
def state496 : C 496 (14195824,234979462078) := advance 4 16126 state492
def state500 : C 500 (14304186,235478433976) := advance 4 16191 state496
def state504 : C 504 (14412171,235966693149) := advance 4 16256 state500
def state508 : C 508 (14520501,236444055936) := advance 4 16320 state504
def state512 : C 512 (14628346,236910375248) := advance 4 16385 state508
def state516 : C 516 (14736321,237394998533) := advance 4 16448 state512
def state520 : C 520 (14844267,237853629781) := advance 4 16512 state516
def state524 : C 524 (14952318,238226215340) := advance 4 16575 state520
def state528 : C 528 (15060253,238616567489) := advance 4 16639 state524
def state532 : C 532 (15167998,239070183500) := advance 4 16701 state528
def state536 : C 536 (15275913,239450746574) := advance 4 16764 state532
def state540 : C 540 (15383721,239910794028) := advance 4 16827 state536
def state544 : C 544 (15491170,240343106601) := advance 4 16889 state540
def state548 : C 548 (15598951,240809659777) := advance 4 16951 state544
def state552 : C 552 (15706581,241138465164) := advance 4 17012 state548
def state556 : C 556 (15814183,241532378585) := advance 4 17074 state552
def state560 : C 560 (15921841,241929199548) := advance 4 17135 state556
def state564 : C 564 (16029373,242312976254) := advance 4 17196 state560
def state568 : C 568 (16136888,242731092372) := advance 4 17257 state564
def state572 : C 572 (16244349,243103564392) := advance 4 17318 state568
def state576 : C 576 (16351878,243559987287) := advance 4 17378 state572
def state580 : C 580 (16458965,244002978138) := advance 4 17439 state576
def state584 : C 584 (16566548,244382866681) := advance 4 17499 state580
def state588 : C 588 (16674015,244765333600) := advance 4 17558 state584
def state592 : C 592 (16781373,245166844851) := advance 4 17618 state588
def state596 : C 596 (16888549,245487005934) := advance 4 17677 state592
def state600 : C 600 (16995789,245859865252) := advance 4 17737 state596
def state604 : C 604 (17102829,246235086621) := advance 4 17796 state600
def state608 : C 608 (17209867,246561156570) := advance 4 17855 state604
def state612 : C 612 (17316934,246958310262) := advance 4 17913 state608
def state616 : C 616 (17423815,247340506337) := advance 4 17972 state612
def state620 : C 620 (17530866,247777484233) := advance 4 18030 state616
def state624 : C 624 (17637870,248041420489) := advance 4 18088 state620
def state628 : C 628 (17744743,248430677955) := advance 4 18146 state624
def state632 : C 632 (17851625,248875734264) := advance 4 18204 state628
def state636 : C 636 (17958464,249251813340) := advance 4 18261 state632
def state640 : C 640 (18065431,249576143294) := advance 4 18318 state636
def state644 : C 644 (18172137,249956513494) := advance 4 18376 state640
def state648 : C 648 (18278835,250302707513) := advance 4 18433 state644
def state652 : C 652 (18385780,250687638847) := advance 4 18489 state648
def state656 : C 656 (18492485,251148628670) := advance 4 18546 state652
def state660 : C 660 (18599188,251538312096) := advance 4 18602 state656
def state664 : C 664 (18705650,251799414747) := advance 4 18659 state660
def state668 : C 668 (18812435,252099586783) := advance 4 18715 state664
def state672 : C 672 (18918810,252458041156) := advance 4 18771 state668
def state676 : C 676 (19025527,252742755526) := advance 4 18827 state672
def state680 : C 680 (19132015,253181650792) := advance 4 18882 state676
def state684 : C 684 (19238390,253507919089) := advance 4 18938 state680
def state688 : C 688 (19344578,253855285726) := advance 4 18993 state684
def state692 : C 692 (19451037,254146258981) := advance 4 19048 state688
def state696 : C 696 (19557424,254458286755) := advance 4 19103 state692
def state700 : C 700 (19664022,254752465698) := advance 4 19158 state696
def state704 : C 704 (19770249,255146830684) := advance 4 19212 state700
def state708 : C 708 (19876340,255364845265) := advance 4 19267 state704
def state712 : C 712 (19982503,255703570185) := advance 4 19321 state708
def state716 : C 716 (20089079,255984205506) := advance 4 19375 state712
def state720 : C 720 (20195406,256306668900) := advance 4 19430 state716
def state724 : C 724 (20301818,256590153305) := advance 4 19483 state720
def state728 : C 728 (20408180,256936091286) := advance 4 19537 state724
def state732 : C 732 (20514272,257222563501) := advance 4 19591 state728
def state736 : C 736 (20620189,257551722465) := advance 4 19644 state732
def state740 : C 740 (20726306,257965410702) := advance 4 19698 state736
def state744 : C 744 (20832216,258297849352) := advance 4 19751 state740
def state748 : C 748 (20938231,258590241923) := advance 4 19804 state744
def state752 : C 752 (21044157,258821113442) := advance 4 19857 state748
def state756 : C 756 (21149906,259137552936) := advance 4 19909 state752
def state760 : C 760 (21255961,259434317145) := advance 4 19962 state756
def state764 : C 764 (21361802,259860464773) := advance 4 20014 state760
def state768 : C 768 (21467628,260095969930) := advance 4 20067 state764
def state772 : C 772 (21573475,260418836956) := advance 4 20119 state768
def state776 : C 776 (21679300,260635228369) := advance 4 20171 state772
def state780 : C 780 (21785067,260852494727) := advance 4 20223 state776
def state784 : C 784 (21890796,261180087809) := advance 4 20275 state780
def state788 : C 788 (21996518,261509348160) := advance 4 20326 state784
def state792 : C 792 (22102284,261818189152) := advance 4 20378 state788
def state796 : C 796 (22208004,262128217895) := advance 4 20429 state792
def state800 : C 800 (22313421,262373123293) := advance 4 20481 state796
def state804 : C 804 (22418957,262686258026) := advance 4 20532 state800
def state808 : C 808 (22524668,262978404719) := advance 4 20583 state804
def state812 : C 812 (22630461,263249208792) := advance 4 20634 state808
def state816 : C 816 (22735841,263589536376) := advance 4 20684 state812
def state820 : C 820 (22841316,263840220135) := advance 4 20735 state816
def state824 : C 824 (22946756,264114940159) := advance 4 20785 state820
def state828 : C 828 (23052038,264459934538) := advance 4 20836 state824
def state832 : C 832 (23157462,264691090285) := advance 4 20886 state828
def state836 : C 836 (23262890,264992922143) := advance 4 20936 state832
def state840 : C 840 (23368249,265226086529) := advance 4 20986 state836
def state844 : C 844 (23473818,265530525409) := advance 4 21036 state840
def state848 : C 848 (23579272,265789413048) := advance 4 21086 state844
def state852 : C 852 (23684509,266049404598) := advance 4 21136 state848
def state856 : C 856 (23789759,266263011031) := advance 4 21185 state852
def state860 : C 860 (23894963,266501392194) := advance 4 21235 state856
def state864 : C 864 (24000209,266716983368) := advance 4 21284 state860
def state868 : C 868 (24105393,266981587256) := advance 4 21333 state864
def state872 : C 872 (24210786,267150576804) := advance 4 21382 state868
def state876 : C 876 (24315815,267393182839) := advance 4 21431 state872
def state880 : C 880 (24420874,267783107621) := advance 4 21480 state876
def state884 : C 884 (24526090,268027779909) := advance 4 21529 state880
def state888 : C 888 (24631142,268371901492) := advance 4 21578 state884
def state892 : C 892 (24736384,268668164637) := advance 4 21626 state888
def state896 : C 896 (24841314,268916158121) := advance 4 21674 state892
def state900 : C 900 (24946409,269264641046) := advance 4 21723 state896
def state904 : C 904 (25051177,269414654644) := advance 4 21771 state900
def state908 : C 908 (25156054,269640645169) := advance 4 21819 state904
def state912 : C 912 (25261236,269892722825) := advance 4 21867 state908
def state916 : C 916 (25366390,270120515597) := advance 4 21915 state912
def state920 : C 920 (25471144,270501868641) := advance 4 21963 state916
def state924 : C 924 (25576071,270731620801) := advance 4 22011 state920
def state928 : C 928 (25680931,270936690043) := advance 4 22058 state924
def state932 : C 932 (25785621,271219800432) := advance 4 22106 state928
def state936 : C 936 (25890500,271529841951) := advance 4 22153 state932
def state940 : C 940 (25995256,271737461594) := advance 4 22200 state936
def state944 : C 944 (26100000,271945822745) := advance 4 22247 state940
def state948 : C 948 (26204897,272154958474) := advance 4 22295 state944
def state949 : C 949 (26231161,272207399704) := advance 1 22302 state948
theorem quotient : (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime,
    (Nat.primeCounting (11092009835083/p) : ℤ)) = 272207163267 := by
  have h := p2_final state949 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 11092009835083) hp.1.1 (by decide : 0 < 22302)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 22301) (p := 3330467) (by decide)
  change Nat.primeCounting 3330466 = Nat.primeCounting 22301 + _ at hc
  rw [pi3330466, pi22301] at hc
  have hn : ((Ico (22301+1) 3330467).filter Nat.Prime).card = 236437 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (236437+w) % 0 = 272207399704) : w = 272207163267 := by
    simp only [Int.emod_zero] at h
    omega
  exact drop _ h
end W844Large3
end
section
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun H2TargetRank
namespace W844Large3
def PLm : ℕ := W844Large4.PLm % 2^22302
def NLm : ℕ := W844Large4.NLm % 2^22302
def RLm : ℕ := 2 * ((2^22302 - 1) / 3)
def MLm : List ℕ := W844Large4.MLm.take 280
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 22301 148 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 22301 3 (primes 22301) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 22301) 1825 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 11092009835083 22301 A S 46 W 9 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 11092009835083 22301 1825 148 46 9 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 11092009835083 22301 1825 148 46 9 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 11092009835083 22301 1825 148 46 9 A S W) (run 11092009835083 22301 1825 148 46 9 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 11092009835083 22301 1825 148 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 11092009835083) (Re := 1825) (s := 148) (V := 9)
    (by decide) (by decide) sorted22301 (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 11092009835083 22301 1825 148 46 9 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 11092009835083 22301 1825 148 46 9 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM {a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m16384 : QM 16384 70366567439812 := advM 16384 9 1 70366567439812 m0
def m32768 : QM 32768 70364569861368 := advM 16384 9 1 70366746599219 m16384
def m49152 : QM 49152 70362635824869 := advM 16384 9 1 70366810141164 m32768
def m65536 : QM 65536 70360740434298 := advM 16384 9 1 70366848787092 m49152
def m81920 : QM 81920 70358872023765 := advM 16384 9 1 70366875767130 m65536
def m98304 : QM 98304 70357020538835 := advM 16384 9 1 70366892692733 m81920
def m114688 : QM 114688 70355178111071 := advM 16384 9 1 70366901749899 m98304
def m131072 : QM 131072 70353360173593 := advM 16384 9 1 70366926240185 m114688
def m147456 : QM 147456 70351544527197 := advM 16384 9 1 70366928531267 m131072
def m163840 : QM 163840 70349728700147 := advM 16384 9 1 70366928350613 m147456
def m180224 : QM 180224 70347956782427 := advM 16384 9 1 70366972259943 m163840
def m196608 : QM 196608 70346218587165 := advM 16384 9 1 70367005982401 m180224
def m212992 : QM 212992 70344520656575 := advM 16384 9 1 70367046247073 m196608
def m229376 : QM 229376 70342848274989 := advM 16384 9 1 70367071796077 m212992
def m245760 : QM 245760 70341203672074 := advM 16384 9 1 70367099574748 m229376
def m262144 : QM 262144 70339590886425 := advM 16384 9 1 70367131392014 m245760
def m278528 : QM 278528 70338024276342 := advM 16384 9 1 70367177567580 m262144
def m294912 : QM 294912 70336475649130 := advM 16384 9 1 70367195550451 m278528
def m311296 : QM 311296 70334959869217 := advM 16384 9 1 70367228397750 m294912
def m327680 : QM 327680 70333486997123 := advM 16384 9 1 70367271305569 m311296
def m344064 : QM 344064 70332026646639 := advM 16384 9 1 70367283827179 m327680
def m360448 : QM 360448 70330595819204 := advM 16384 9 1 70367313350228 m344064
def m376832 : QM 376832 70329190893719 := advM 16384 9 1 70367339252178 m360448
def m393216 : QM 393216 70327797855628 := advM 16384 9 1 70367351139572 m376832
def m409600 : QM 409600 70326438872619 := advM 16384 9 1 70367385194654 m393216
def m425984 : QM 425984 70325093921497 := advM 16384 9 1 70367399226541 m409600
def m442368 : QM 442368 70323770891895 := advM 16384 9 1 70367421148061 m425984
def m458752 : QM 458752 70322472044609 := advM 16384 9 1 70367445330377 m442368
def m475136 : QM 475136 70321195093579 := advM 16384 9 1 70367467226633 m458752
def m491520 : QM 491520 70319941216735 := advM 16384 9 1 70367490300819 m475136
def m507904 : QM 507904 70318692779255 := advM 16384 9 1 70367495740183 m491520
def m524288 : QM 524288 70317469629664 := advM 16384 9 1 70367521028072 m507904
def m540672 : QM 540672 70316262280491 := advM 16384 9 1 70367536828490 m524288
def m557056 : QM 557056 70315062446083 := advM 16384 9 1 70367544343255 m540672
def m573440 : QM 573440 70313890270009 := advM 16384 9 1 70367572001589 m557056
def m589824 : QM 589824 70312718884735 := advM 16384 9 1 70367572792389 m573440
def m606208 : QM 606208 70311573982390 := advM 16384 9 1 70367599275318 m589824
def m622592 : QM 622592 70310447932748 := advM 16384 9 1 70367618128021 m606208
def m638976 : QM 638976 70309325499079 := advM 16384 9 1 70367621743994 m622592
def m655360 : QM 655360 70308222605451 := advM 16384 9 1 70367641284035 m638976
def m671744 : QM 671744 70307130462959 := advM 16384 9 1 70367652035171 m655360
def m688128 : QM 688128 70306055847566 := advM 16384 9 1 70367669562270 m671744
def m704512 : QM 704512 70304987735777 := advM 16384 9 1 70367676065874 m688128
def m720896 : QM 720896 70303935224431 := advM 16384 9 1 70367691666317 m704512
def m737280 : QM 737280 70302894422325 := advM 16384 9 1 70367703375557 m720896
def m753664 : QM 753664 70301858233096 := advM 16384 9 1 70367707988434 m737280
def m770048 : QM 770048 70300844504497 := advM 16384 9 1 70367730449064 m753664
def m786432 : QM 786432 70299837220419 := advM 16384 9 1 70367736893585 m770048
def m802816 : QM 802816 70298842769419 := advM 16384 9 1 70367749726663 m786432
def m819200 : QM 819200 70297856868302 := advM 16384 9 1 70367758276546 m802816
def m835584 : QM 835584 70296878888888 := advM 16384 9 1 70367766198249 m819200
def m851968 : QM 851968 70295913483936 := advM 16384 9 1 70367778772711 m835584
def m868352 : QM 868352 70294961931450 := advM 16384 9 1 70367792625177 m851968
def m884736 : QM 884736 70294017116603 := advM 16384 9 1 70367799362816 m868352
def m901120 : QM 901120 70293078635382 := advM 16384 9 1 70367805696442 m884736
def m917504 : QM 917504 70292143323053 := advM 16384 9 1 70367808865334 m901120
def m933888 : QM 933888 70291222313404 := advM 16384 9 1 70367823168014 m917504
def m950272 : QM 950272 70290310509261 := advM 16384 9 1 70367832373520 m933888
def m966656 : QM 966656 70289406644175 := advM 16384 9 1 70367840312577 m950272
def m983040 : QM 983040 70288513817979 := advM 16384 9 1 70367851351467 m966656
def m999424 : QM 999424 70287629539156 := advM 16384 9 1 70367859898840 m983040
def m1015808 : QM 1015808 70286750221422 := advM 16384 9 1 70367864859929 m999424
def m1032192 : QM 1032192 70285879647318 := advM 16384 9 1 70367873603559 m1015808
def m1048576 : QM 1048576 70285020959141 := advM 16384 9 1 70367885489486 m1032192
def m1114112 : QM 1114112 70281646785894 := advM 65536 11 1 70365370004416 m1048576
def m1179648 : QM 1179648 70278391062528 := advM 65536 11 1 70365488454297 m1114112
def m1245184 : QM 1245184 70275236662146 := advM 65536 11 1 70365589777281 m1179648
def m1310720 : QM 1310720 70272176280637 := advM 65536 11 1 70365683796154 m1245184
def m1376256 : QM 1376256 70269209940678 := advM 65536 11 1 70365777837704 m1310720
def m1441792 : QM 1441792 70266325885435 := advM 65536 11 1 70365860122420 m1376256
def m1507328 : QM 1507328 70263526558845 := advM 65536 11 1 70365944851073 m1441792
def m1572864 : QM 1572864 70260808073009 := advM 65536 11 1 70366025691827 m1507328
def m1638400 : QM 1638400 70258151816094 := advM 65536 11 1 70366087920748 m1572864
def m1703936 : QM 1703936 70255574047129 := advM 65536 11 1 70366166408698 m1638400
def m1769472 : QM 1769472 70253064639832 := advM 65536 11 1 70366234770366 m1703936
def m1835008 : QM 1835008 70250611318876 := advM 65536 11 1 70366290856707 m1769472
def m1900544 : QM 1900544 70248214341078 := advM 65536 11 1 70366347199865 m1835008
def m1966080 : QM 1966080 70245869885947 := advM 65536 11 1 70366399722532 m1900544
def m2031616 : QM 2031616 70243583346572 := advM 65536 11 1 70366457638288 m1966080
def m2097152 : QM 2097152 70241345889581 := advM 65536 11 1 70366506720672 m2031616
def m2162688 : QM 2162688 70239157462207 := advM 65536 11 1 70366555750289 m2097152
def m2228224 : QM 2228224 70237008573478 := advM 65536 11 1 70366595288934 m2162688
def m2293760 : QM 2293760 70234906240565 := advM 65536 11 1 70366641844750 m2228224
def m2359296 : QM 2359296 70232841296306 := advM 65536 11 1 70366679233404 m2293760
def m2424832 : QM 2424832 70230819255384 := advM 65536 11 1 70366722136741 m2359296
def m2490368 : QM 2490368 70228829411319 := advM 65536 11 1 70366754333598 m2424832
def m2555904 : QM 2555904 70226881686751 := advM 65536 11 1 70366796453095 m2490368
def m2621440 : QM 2621440 70224968172549 := advM 65536 11 1 70366830663461 m2555904
def m2686976 : QM 2686976 70223090820799 := advM 65536 11 1 70366866825913 m2621440
def m2752512 : QM 2752512 70221244503446 := advM 65536 11 1 70366897860310 m2686976
def m2818048 : QM 2818048 70219430174755 := advM 65536 11 1 70366929848972 m2752512
def m2883584 : QM 2883584 70217646437437 := advM 65536 11 1 70366960440345 m2818048
def m2949120 : QM 2949120 70215891097256 := advM 65536 11 1 70366988837482 m2883584
def m3014656 : QM 3014656 70214160005792 := advM 65536 11 1 70367013086199 m2949120
def m3080192 : QM 3080192 70212460152157 := advM 65536 11 1 70367044324028 m3014656
def m3145728 : QM 3145728 70210782751339 := advM 65536 11 1 70367066776845 m3080192
def m3211264 : QM 3211264 70209133822378 := advM 65536 11 1 70367095248702 m3145728
def m3276800 : QM 3276800 70207508369809 := advM 65536 11 1 70367118725094 m3211264
def m3342336 : QM 3342336 70205908052141 := advM 65536 11 1 70367143859995 m3276800
def m3407872 : QM 3407872 70204326631716 := advM 65536 11 1 70367162757238 m3342336
def m3473408 : QM 3473408 70202767564845 := advM 65536 11 1 70367185110792 m3407872
def m3538944 : QM 3538944 70201230847455 := advM 65536 11 1 70367207460273 m3473408
def m3604480 : QM 3604480 70199716874498 := advM 65536 11 1 70367230204706 m3538944
def m3670016 : QM 3670016 70198224114120 := advM 65536 11 1 70367251417285 m3604480
def m3735552 : QM 3735552 70196752179786 := advM 65536 11 1 70367272243329 m3670016
def m3801088 : QM 3801088 70195298150871 := advM 65536 11 1 70367290148748 m3735552
def m3866624 : QM 3866624 70193863189114 := advM 65536 11 1 70367309215906 m3801088
def m3932160 : QM 3932160 70192445960003 := advM 65536 11 1 70367326948552 m3866624
def m3997696 : QM 3997696 70191048396630 := advM 65536 11 1 70367346614290 m3932160
def m4063232 : QM 4063232 70189666575928 := advM 65536 11 1 70367362356961 m3997696
def m4128768 : QM 4128768 70188301348189 := advM 65536 11 1 70367378949924 m4063232
def m4194304 : QM 4194304 70186953627060 := advM 65536 11 1 70367396456534 m4128768
def m4259840 : QM 4259840 70185620915623 := advM 65536 11 1 70367411466226 m4194304
def m4325376 : QM 4325376 70184304957804 := advM 65536 11 1 70367428219844 m4259840
def m4390912 : QM 4390912 70183003135837 := advM 65536 11 1 70367442355696 m4325376
def m4456448 : QM 4456448 70181718262005 := advM 65536 11 1 70367459303831 m4390912
def m4521984 : QM 4521984 70180447702062 := advM 65536 11 1 70367473617720 m4456448
def m4587520 : QM 4587520 70179191437649 := advM 65536 11 1 70367487913250 m4521984
def m4653056 : QM 4653056 70177947405420 := advM 65536 11 1 70367500145434 m4587520
def m4718592 : QM 4718592 70176719110974 := advM 65536 11 1 70367515883217 m4653056
def m4784128 : QM 4784128 70175503924114 := advM 65536 11 1 70367528990803 m4718592
def m4849664 : QM 4849664 70174299958320 := advM 65536 11 1 70367540211869 m4784128
def m4915200 : QM 4915200 70173108909413 := advM 65536 11 1 70367553128756 m4849664
def m4980736 : QM 4980736 70171933715670 := advM 65536 11 1 70367568983920 m4915200
def m5046272 : QM 5046272 70170767588170 := advM 65536 11 1 70367578050163 m4980736
def m5111808 : QM 5111808 70169613743150 := advM 65536 11 1 70367590332643 m5046272
def m5177344 : QM 5177344 70168470332383 := advM 65536 11 1 70367600766896 m5111808
def m5242880 : QM 5242880 70167338404181 := advM 65536 11 1 70367612249461 m5177344
def m5308416 : QM 5308416 70166217167032 := advM 65536 11 1 70367622940514 m5242880
def m5373952 : QM 5373952 70165107815821 := advM 65536 11 1 70367634826452 m5308416
def m5439488 : QM 5439488 70164009229942 := advM 65536 11 1 70367645591784 m5373952
def m5505024 : QM 5505024 70162920871482 := advM 65536 11 1 70367655819203 m5439488
def m5570560 : QM 5570560 70161842946825 := advM 65536 11 1 70367666253006 m5505024
def m5636096 : QM 5636096 70160774705480 := advM 65536 11 1 70367675936318 m5570560
def m5701632 : QM 5701632 70159717168530 := advM 65536 11 1 70367686640713 m5636096
def m5767168 : QM 5767168 70158668053486 := advM 65536 11 1 70367695062619 m5701632
def m5832704 : QM 5832704 70157629278136 := advM 65536 11 1 70367705402313 m5767168
def m5898240 : QM 5898240 70156598662823 := advM 65536 11 1 70367713562350 m5832704
def m5963776 : QM 5963776 70155578610147 := advM 65536 11 1 70367724124987 m5898240
def m6029312 : QM 6029312 70154567478854 := advM 65536 11 1 70367733046370 m5963776
def m6094848 : QM 6094848 70153566219698 := advM 65536 11 1 70367742918507 m6029312
def m6160384 : QM 6160384 70152572256986 := advM 65536 11 1 70367750214951 m6094848
def m6225920 : QM 6225920 70151588017039 := advM 65536 11 1 70367759937716 m6160384
def m6291456 : QM 6291456 70150612762226 := advM 65536 11 1 70367768922850 m6225920
def m6356992 : QM 6356992 70149644766467 := advM 65536 11 1 70367776181904 m6291456
def m6422528 : QM 6422528 70148685601923 := advM 65536 11 1 70367785013119 m6356992
def m6488064 : QM 6488064 70147734315394 := advM 65536 11 1 70367792891134 m6422528
def m6553600 : QM 6553600 70146791948191 := advM 65536 11 1 70367801810460 m6488064
def m6619136 : QM 6619136 70145855839621 := advM 65536 11 1 70367808069093 m6553600
def m6684672 : QM 6684672 70144927700830 := advM 65536 11 1 70367816038872 m6619136
def m6750208 : QM 6750208 70144007271664 := advM 65536 11 1 70367823748497 m6684672
def m6815744 : QM 6815744 70143094111592 := advM 65536 11 1 70367831017591 m6750208
def m6881280 : QM 6881280 70142188427222 := advM 65536 11 1 70367838493293 m6815744
def m6946816 : QM 6946816 70141289553389 := advM 65536 11 1 70367845303830 m6881280
def m7012352 : QM 7012352 70140398678992 := advM 65536 11 1 70367853303266 m6946816
def m7077888 : QM 7077888 70139513864789 := advM 65536 11 1 70367859363460 m7012352
def m7143424 : QM 7143424 70138637254714 := advM 65536 11 1 70367867567588 m7077888
def m7208960 : QM 7208960 70137765150794 := advM 65536 11 1 70367872073743 m7143424
def m7274496 : QM 7274496 70136900723865 := advM 65536 11 1 70367879750734 m7208960
def m7340032 : QM 7340032 70136043250215 := advM 65536 11 1 70367886704013 m7274496
def m7405568 : QM 7405568 70135190645064 := advM 65536 11 1 70367891572512 m7340032
def m7471104 : QM 7471104 70134345696209 := advM 65536 11 1 70367899228808 m7405568
def m7536640 : QM 7536640 70133507059061 := advM 65536 11 1 70367905540515 m7471104
def m7602176 : QM 7602176 70132674680041 := advM 65536 11 1 70367911798643 m7536640
def m7667712 : QM 7667712 70131848055453 := advM 65536 11 1 70367917553075 m7602176
def m7733248 : QM 7733248 70131027941921 := advM 65536 11 1 70367924064131 m7667712
def m7798784 : QM 7798784 70130211784659 := advM 65536 11 1 70367928020401 m7733248
def m7864320 : QM 7864320 70129402613937 := advM 65536 11 1 70367935006941 m7798784
def m7929856 : QM 7929856 70128598239240 := advM 65536 11 1 70367939802966 m7864320
def m7995392 : QM 7995392 70127799441559 := advM 65536 11 1 70367945379982 m7929856
def m8060928 : QM 8060928 70127006337082 := advM 65536 11 1 70367951073186 m7995392
def m8126464 : QM 8126464 70126218893158 := advM 65536 11 1 70367956733739 m8060928
def m8192000 : QM 8192000 70125437206422 := advM 65536 11 1 70367962490927 m8126464
def m8257536 : QM 8257536 70124660301234 := advM 65536 11 1 70367967272475 m8192000
def m8323072 : QM 8323072 70123889235120 := advM 65536 11 1 70367973111549 m8257536
def m8388608 : QM 8388608 70123122976225 := advM 65536 11 1 70367977918768 m8323072
def m8716288 : QM 8716288 70119366740718 := advM 65536 11 5 70364987942156 m8388608
def m9043968 : QM 9043968 70115736217310 := advM 65536 11 5 70365113654255 m8716288
def m9371648 : QM 9371648 70112219465940 := advM 65536 11 5 70365227426293 m9043968
def m9699328 : QM 9699328 70108807965746 := advM 65536 11 5 70365332677469 m9371648
def m10027008 : QM 10027008 70105494831313 := advM 65536 11 5 70365431043230 m9699328
def m10354688 : QM 10354688 70102277531539 := advM 65536 11 5 70365526877889 m10027008
def m10682368 : QM 10682368 70099147861671 := advM 65536 11 5 70365614507795 m10354688
def m11010048 : QM 11010048 70096100522678 := advM 65536 11 5 70365696838670 m10682368
def m11337728 : QM 11337728 70093136136877 := advM 65536 11 5 70365779791862 m11010048
def m11665408 : QM 11665408 70090247037995 := advM 65536 11 5 70365855078781 m11337728
def m11993088 : QM 11993088 70087428489385 := advM 65536 11 5 70365925629053 m11665408
def m12320768 : QM 12320768 70084680812639 := advM 65536 11 5 70365996500917 m11993088
def m12648448 : QM 12648448 70081999696540 := advM 65536 11 5 70366063061564 m12320768
def m12976128 : QM 12976128 70079378428466 := advM 65536 11 5 70366122909589 m12648448
def m13303808 : QM 13303808 70076815549309 := advM 65536 11 5 70366181298506 m12976128
def m13631488 : QM 13631488 70074312209778 := advM 65536 11 5 70366240838132 m13303808
def m13959168 : QM 13959168 70071864654120 := advM 65536 11 5 70366296622005 m13631488
def m14286848 : QM 14286848 70069470802557 := advM 65536 11 5 70366350326100 m13959168
def m14614528 : QM 14614528 70067129068848 := advM 65536 11 5 70366402443954 m14286848
def m14942208 : QM 14942208 70064835757381 := advM 65536 11 5 70366450866196 m14614528
def m15269888 : QM 15269888 70062593349689 := advM 65536 11 5 70366501769971 m14942208
def m15597568 : QM 15597568 70060398424381 := advM 65536 11 5 70366549252355 m15269888
def m15925248 : QM 15925248 70058248050353 := advM 65536 11 5 70366593803635 m15597568
def m16252928 : QM 16252928 70056140018128 := advM 65536 11 5 70366636145438 m15925248
def m16580608 : QM 16580608 70054073204522 := advM 65536 11 5 70366677364057 m16252928
def m16908288 : QM 16908288 70052046211827 := advM 65536 11 5 70366717184968 m16580608
def m17235968 : QM 17235968 70050057253044 := advM 65536 11 5 70366755218880 m16908288
def m17563648 : QM 17563648 70048102967655 := advM 65536 11 5 70366789892274 m17235968
def m17891328 : QM 17891328 70046181422455 := advM 65536 11 5 70366822632463 m17563648
def m18219008 : QM 18219008 70044294483701 := advM 65536 11 5 70366857238909 m17891328
def m18546688 : QM 18546688 70042439577944 := advM 65536 11 5 70366889271906 m18219008
def m18874368 : QM 18874368 70040618069285 := advM 65536 11 5 70366922669004 m18546688
def m19202048 : QM 19202048 70038829437752 := advM 65536 11 5 70366955546130 m18874368
def m19529728 : QM 19529728 70037071672460 := advM 65536 11 5 70366986412371 m19202048
def m19857408 : QM 19857408 70035343237651 := advM 65536 11 5 70367015742854 m19529728
def m20185088 : QM 20185088 70033642644683 := advM 65536 11 5 70367043584695 m19857408
def m20512768 : QM 20512768 70031971266532 := advM 65536 11 5 70367072799512 m20185088
def m20840448 : QM 20840448 70030325149074 := advM 65536 11 5 70367098060205 m20512768
def m21168128 : QM 21168128 70028703606202 := advM 65536 11 5 70367122634791 m20840448
def m21495808 : QM 21495808 70027108336205 := advM 65536 11 5 70367148907666 m21168128
def m21823488 : QM 21823488 70025537829094 := advM 65536 11 5 70367173670552 m21495808
def m22151168 : QM 22151168 70023990831452 := advM 65536 11 5 70367197180021 m21823488
def m22478848 : QM 22478848 70022467218682 := advM 65536 11 5 70367220564893 m22151168
def m22806528 : QM 22806528 70020965037810 := advM 65536 11 5 70367241996791 m22478848
def m23134208 : QM 23134208 70019483022736 := advM 65536 11 5 70367262162589 m22806528
def m23461888 : QM 23461888 70018021907134 := advM 65536 11 5 70367283062061 m23134208
def m23789568 : QM 23789568 70016583036926 := advM 65536 11 5 70367305307455 m23461888
def m24117248 : QM 24117248 70015167265002 := advM 65536 11 5 70367328405739 m23789568
def m24444928 : QM 24444928 70013768548128 := advM 65536 11 5 70367345460789 m24117248
def m24772608 : QM 24772608 70012388465695 := advM 65536 11 5 70367364095230 m24444928
def m25100288 : QM 25100288 70011027861713 := advM 65536 11 5 70367383573681 m24772608
def m25427968 : QM 25427968 70009683613709 := advM 65536 11 5 70367399929659 m25100288
def m25755648 : QM 25755648 70008357527223 := advM 65536 11 5 70367418091177 m25427968
def m26083328 : QM 26083328 70007050316716 := advM 65536 11 5 70367436967156 m25755648
def m26411008 : QM 26411008 70005760936598 := advM 65536 11 5 70367454797545 m26083328
def m26738688 : QM 26738688 70004487320545 := advM 65536 11 5 70367470561610 m26411008
def m27066368 : QM 27066368 70003228904842 := advM 65536 11 5 70367485761960 m26738688
def m27394048 : QM 27394048 70001985768541 := advM 65536 11 5 70367501041362 m27066368
def m27721728 : QM 27721728 70000759598197 := advM 65536 11 5 70367518007319 m27394048
def m28049408 : QM 28049408 69999548453370 := advM 65536 11 5 70367533032836 m27721728
def m28377088 : QM 28377088 69998351113766 := advM 65536 11 5 70367546838059 m28049408
def m28704768 : QM 28704768 69997168426002 := advM 65536 11 5 70367561489899 m28377088
def m29032448 : QM 29032448 69995999753274 := advM 65536 11 5 70367575504935 m28704768
def m29360128 : QM 29360128 69994844770177 := advM 65536 11 5 70367589194566 m29032448
def m29687808 : QM 29687808 69993703231705 := advM 65536 11 5 70367602639191 m29360128
def m30015488 : QM 30015488 69992573749906 := advM 65536 11 5 70367614695864 m29687808
def m30343168 : QM 30343168 69991456479800 := advM 65536 11 5 70367626907557 m30015488
def m30670848 : QM 30670848 69990352149508 := advM 65536 11 5 70367639847371 m30343168
def m30998528 : QM 30998528 69989261320159 := advM 65536 11 5 70367653348314 m30670848
def m31326208 : QM 31326208 69988181208741 := advM 65536 11 5 70367664066245 m30998528
def m31653888 : QM 31653888 69987112796513 := advM 65536 11 5 70367675765435 m31326208
def m31981568 : QM 31981568 69986057065610 := advM 65536 11 5 70367688446760 m31653888
def m32309248 : QM 32309248 69985012766773 := advM 65536 11 5 70367699878826 m31981568
def m32636928 : QM 32636928 69983979409879 := advM 65536 11 5 70367710820769 m32309248
def m32964608 : QM 32964608 69982956279559 := advM 65536 11 5 70367721047343 m32636928
def m33292288 : QM 33292288 69981944974935 := advM 65536 11 5 70367732873039 m32964608
def m33554432 : QM 33554432 69981143997160 := advM 65536 11 4 70367943199888 m33292288
def m35651584 : QM 35651584 69974977499247 := advM 262144 13 8 70362577679750 m33554432
def m37748736 : QM 37748736 69969197448522 := advM 262144 13 8 70362964126938 m35651584
def m39845888 : QM 39845888 69963764682920 := advM 262144 13 8 70363311412061 m37748736
def m41943040 : QM 41943040 69958635979298 := advM 262144 13 8 70363615474041 m39845888
def m44040192 : QM 44040192 69953788267475 := advM 262144 13 8 70363896465840 m41943040
def m46137344 : QM 46137344 69949196206460 := advM 262144 13 8 70364152116648 m44040192
def m48234496 : QM 48234496 69944833872295 := advM 262144 13 8 70364381843498 m46137344
def m50331648 : QM 50331648 69940692763975 := advM 262144 13 8 70364603069343 m48234496
def m52428800 : QM 52428800 69936753253424 := advM 262144 13 8 70364804667112 m50331648
def m54525952 : QM 54525952 69933004220776 := advM 262144 13 8 70364995145015 m52428800
def m56623104 : QM 56623104 69929423342475 := advM 262144 13 8 70365163299362 m54525952
def m58720256 : QM 58720256 69926004101491 := advM 262144 13 8 70365324936679 m56623104
def m60817408 : QM 60817408 69922734977653 := advM 262144 13 8 70365475053825 m58720256
def m62914560 : QM 62914560 69919596638795 := advM 262144 13 8 70365605838805 m60817408
def m65011712 : QM 65011712 69916589861178 := advM 262144 13 8 70365737400046 m62914560
def m67108864 : QM 67108864 69913713979920 := advM 262144 13 8 70365868296405 m65011712
def m69206016 : QM 69206016 69910952163775 := advM 262144 13 8 70365982361518 m67108864
def m71303168 : QM 71303168 69908296416776 := advM 262144 13 8 70366088430664 m69206016
def m73400320 : QM 73400320 69905745041847 := advM 262144 13 8 70366192802734 m71303168
def m75497472 : QM 75497472 69903289331670 := advM 262144 13 8 70366288467486 m73400320
def m77594624 : QM 77594624 69900924686699 := advM 262144 13 8 70366379532692 m75497472
def m79691776 : QM 79691776 69898638046011 := advM 262144 13 8 70366457536975 m77594624
def m81788928 : QM 81788928 69896441121166 := advM 262144 13 8 70366547252818 m79691776
def m83886080 : QM 83886080 69894323583277 := advM 262144 13 8 70366626639774 m81788928
def m85983232 : QM 85983232 69892284426092 := advM 262144 13 8 70366705020478 m83886080
def m88080384 : QM 88080384 69890318037167 := advM 262144 13 8 70366777788738 m85983232
def m90177536 : QM 90177536 69888422115775 := advM 262144 13 8 70366848256271 m88080384
def m92274688 : QM 92274688 69886598904369 := advM 262144 13 8 70366920966257 m90177536
def m94371840 : QM 94371840 69884839367892 := advM 262144 13 8 70366984641186 m92274688
def m96468992 : QM 96468992 69883139194693 := advM 262144 13 8 70367044004464 m94371840
def m98566144 : QM 98566144 69881491661947 := advM 262144 13 8 70367096644917 m96468992
def m100663296 : QM 100663296 69879895775326 := advM 262144 13 8 70367148291042 m98566144
def m102760448 : QM 102760448 69878352821938 := advM 262144 13 8 70367201224275 m100663296
def m104857600 : QM 104857600 69876862076283 := advM 262144 13 8 70367253432008 m102760448
def m106954752 : QM 106954752 69875418944889 := advM 262144 13 8 70367301046269 m104857600
def m109051904 : QM 109051904 69874023076692 := advM 262144 13 8 70367348309466 m106954752
def m111149056 : QM 111149056 69872674095579 := advM 262144 13 8 70367395196550 m109051904
def m113246208 : QM 113246208 69871366201958 := advM 262144 13 8 70367436284042 m111149056
def m115343360 : QM 115343360 69870098232629 := advM 262144 13 8 70367476208334 m113246208
def m117440512 : QM 117440512 69868873809014 := advM 262144 13 8 70367519754048 m115343360
def m119537664 : QM 119537664 69867686245234 := advM 262144 13 8 70367556613883 m117440512
def m121634816 : QM 121634816 69866539739258 := advM 262144 13 8 70367597671687 m119537664
def m123731968 : QM 123731968 69865438267799 := advM 262144 13 8 70367642706204 m121634816
def m125829120 : QM 125829120 69864374768250 := advM 262144 13 8 70367680678114 m123731968
def m127926272 : QM 127926272 69863343060995 := advM 262144 13 8 70367712470408 m125829120
def m130023424 : QM 130023424 69862349111219 := advM 262144 13 8 70367750227887 m127926272
def m132120576 : QM 132120576 69861383785018 := advM 262144 13 8 70367778851462 m130023424
def m134217728 : QM 134217728 69860444009427 := advM 262144 13 8 70367804402072 m132120576
def m136314880 : QM 136314880 69859533028084 := advM 262144 13 8 70367833196320 m134217728
def m138412032 : QM 138412032 69858654743925 := advM 262144 13 8 70367865893504 m136314880
def m140509184 : QM 140509184 69857809628398 := advM 262144 13 8 70367899062136 m138412032
def m142606336 : QM 142606336 69856991475438 := advM 262144 13 8 70367926024703 m140509184
def m144703488 : QM 144703488 69856197592519 := advM 262144 13 8 70367950294744 m142606336
def m146800640 : QM 146800640 69855432562447 := advM 262144 13 8 70367979147591 m144703488
def m148897792 : QM 148897792 69854696704020 := advM 262144 13 8 70368008319236 m146800640
def m150994944 : QM 150994944 69853984107355 := advM 262144 13 8 70368031580998 m148897792
def m153092096 : QM 153092096 69853291715370 := advM 262144 13 8 70368051785678 m150994944
def m155189248 : QM 155189248 69852624110992 := advM 262144 13 8 70368076573285 m153092096
def m157286400 : QM 157286400 69851984303337 := advM 262144 13 8 70368104370008 m155189248
def m159383552 : QM 159383552 69851366776656 := advM 262144 13 8 70368126650982 m157286400
def m161480704 : QM 161480704 69850768918050 := advM 262144 13 8 70368146319057 m159383552
def m163577856 : QM 163577856 69850192877220 := advM 262144 13 8 70368168136833 m161480704
def m165675008 : QM 165675008 69849642860984 := advM 262144 13 8 70368194161427 m163577856
def m167772160 : QM 167772160 69849109404417 := advM 262144 13 8 70368210721096 m165675008
def m169869312 : QM 169869312 69848593749690 := advM 262144 13 8 70368228522936 m167772160
def m171966464 : QM 171966464 69848095687274 := advM 262144 13 8 70368246115247 m169869312
def m174063616 : QM 174063616 69847613974383 := advM 262144 13 8 70368262464772 m171966464
def m176160768 : QM 176160768 69847154393529 := advM 262144 13 8 70368284596809 m174063616
def m178257920 : QM 178257920 69846713730388 := advM 262144 13 8 70368303514522 m176160768
def m180355072 : QM 180355072 69846285685706 := advM 262144 13 8 70368316132981 m178257920
def m182452224 : QM 182452224 69845875613317 := advM 262144 13 8 70368334105274 m180355072
def m184549376 : QM 184549376 69845485553304 := advM 262144 13 8 70368354117650 m182452224
def m186646528 : QM 186646528 69845112660530 := advM 262144 13 8 70368371284889 m184549376
def m188743680 : QM 188743680 69844758602484 := advM 262144 13 8 70368390119617 m186646528
def m190840832 : QM 190840832 69844419782319 := advM 262144 13 8 70368405357498 m188743680
def m192937984 : QM 192937984 69844095789902 := advM 262144 13 8 70368420185246 m190840832
def m195035136 : QM 195035136 69843783019212 := advM 262144 13 8 70368431406973 m192937984
def m197132288 : QM 197132288 69843485783944 := advM 262144 13 8 70368446942395 m195035136
def m199229440 : QM 199229440 69843206203657 := advM 262144 13 8 70368464597376 m197132288
def m201326592 : QM 201326592 69842936873213 := advM 262144 13 8 70368474847219 m199229440
def m203423744 : QM 203423744 69842684455048 := advM 262144 13 8 70368491759498 m201326592
def m205520896 : QM 205520896 69842449936338 := advM 262144 13 8 70368509658953 m203423744
def m207618048 : QM 207618048 69842228633109 := advM 262144 13 8 70368522874434 m205520896
def m209715200 : QM 209715200 69842019589684 := advM 262144 13 8 70368535134238 m207618048
def m211812352 : QM 211812352 69841824358313 := advM 262144 13 8 70368548946292 m209715200
def m213909504 : QM 213909504 69841639537212 := advM 262144 13 8 70368559356562 m211812352
def m216006656 : QM 216006656 69841465240457 := advM 262144 13 8 70368569880908 m213909504
def m218103808 : QM 218103808 69841301913195 := advM 262144 13 8 70368580850401 m216006656
def m220200960 : QM 220200960 69841151415658 := advM 262144 13 8 70368593680126 m218103808
def m222298112 : QM 222298112 69841014041312 := advM 262144 13 8 70368606803317 m220200960
def m224395264 : QM 224395264 69840889081834 := advM 262144 13 8 70368619218185 m222298112
def m226492416 : QM 226492416 69840777120191 := advM 262144 13 8 70368632216020 m224395264
def m228589568 : QM 228589568 69840679716898 := advM 262144 13 8 70368646774370 m226492416
def m230686720 : QM 230686720 69840595231560 := advM 262144 13 8 70368659692325 m228589568
def m232783872 : QM 232783872 69840519538523 := advM 262144 13 8 70368668484626 m230686720
def m234881024 : QM 234881024 69840453314188 := advM 262144 13 8 70368677953328 m232783872
def m236978176 : QM 236978176 69840395054088 := advM 262144 13 8 70368685917563 m234881024
def m239075328 : QM 239075328 69840350704382 := advM 262144 13 8 70368699827957 m236978176
def m241172480 : QM 241172480 69840314674454 := advM 262144 13 8 70368708147735 m239075328
def m243269632 : QM 243269632 69840286299871 := advM 262144 13 8 70368715803080 m241172480
def m245366784 : QM 245366784 69840265822072 := advM 262144 13 8 70368723699864 m243269632
def m247463936 : QM 247463936 69840253300975 := advM 262144 13 8 70368731656566 m245366784
def m248774656 : QM 248774656 69840251666854 := advM 262144 13 5 70368742543542 m247463936
theorem middle : H2Finish.mid 11092009835083 22301 1825 % 70368744177663 = 69840251666854 := by
  have h := H2MiddleChain.finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 70368744177663) (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m248774656
end W844Large3
end
section
open Finset H2Lmo H2EasyI H2Levels H2Finish H2Target H2CatI1
namespace W844Large3
theorem spec_res : Spec (22301+1) 22301 11092009835083 % 70368744177663 = 69736396407268 := by
  have hs := (((((inner1_2.add inner1_3).add inner1_5).add inner1_7).add inner1_11).add inner1_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (22301+1) 22301 11092009835083) ≡ (-67015864009 : ℤ) [ZMOD 70368744177663] :=
    (H2Finish.small (fun r => H2Lmo.Inner r (22301+1) 22301 11092009835083)).symm ▸ hs
  rw [H2Finish.parts (x := 11092009835083) (y := 22301) (Re := 1825) (by decide) (by decide), catI_exact]
  have hm := middle
  unfold Int.ModEq at hsm
  omega
theorem endpoint : Nat.primeCounting 11092009835083 = 382482495196 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity1
  have hb : Nat.primeCounting 11092009835083 ≤ 11092009835083+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844Large3
end
section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Assemble H2Rank
namespace H1Gen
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
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 8219 := by decide +kernel
theorem FLok : PrimeList 8219 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 8220) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
set_option maxRecDepth 100000 in
def FLinc : incFrom FL 0 = true := by decide +kernel
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq]; exact (incFrom_spec _ _ FLinc).2.filter _
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
theorem card_S {a a' y A B : ℕ} (ha1 : 1 ≤ a) (hay : a ≤ y + 1) (haa : a - 1 = a')
    (ha : Nat.primeCounting a' = A) (hy : Nat.primeCounting y = B) : (Sset a y).card = B - A := by
  subst haa
  have h1 : Sset a y = Nat.primesLE y \ Nat.primesLE (a-1) := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE (a-1) ⊆ Nat.primesLE y := Nat.primesLE_mono (by omega)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, ha, hy]
end H1Gen
end
section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace W844T4
theorem PLy : PrimeList 3036 (primes 3036) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 3036) 0 = true := by decide +kernel
theorem sorted : (primes 3036).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 3037 FL).length = 434 := by decide +kernel
theorem piY : Nat.primeCounting 3036 = 434 :=
  (primeCount_list (okF (k := 3037) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 410 FL).length = 80 := by decide +kernel
theorem piRe : Nat.primeCounting 409 = 80 :=
  (primeCount_list (okF (k := 410) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (0 + H2Pop.classSum (segTab 0 131072 (primes 2399) % 2^83675) 24 13 24) % 16777215 = 14933 := by decide +kernel
theorem fcK : Fc 2400 83675 = 14933 := step (t := 83675) fc0 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 167350 = 15289 :=
  pi_from_fc (z := 167350) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 28006150079 / n) (enumAcc 15 (posMask 3036 54 (primes 3036)) 0 []) = 82858223986 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 28006150079 / n) (enumAcc 15 (negMask 3036 54 (primes 3036)) 0 []) = 82895525918 := by decide +kernel
theorem ord : H2Lmo.Ord (3036+1) 3036 28006150079 = (-37301932 : ℤ) := by
  rw [ord_eq PLy (s := 54) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 28006150079 : ℤ) + remaining 28006150079 3036 167351 = 79473656 := by
  have hc := pi_sub_one (y := 3036) (p := 167351) (by decide)
  change Nat.primeCounting 167350 = Nat.primeCounting 3036 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (3036+1) 167351).filter Nat.Prime).card = 14855 := by omega
  have hr := sum_pi_sub_one 3036 167351
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (3036+1) 167351).filter Nat.Prime, Nat.primeCounting (p-1)) = 116775155 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 167350 : ℤ) - _ - _ = _
  rw [piK]
  decide
abbrev C := Q 28006150079 3037 167351 262144 70368744177663
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (434:ℤ) ≡ (Nat.primeCounting 3036 : ℤ) [ZMOD 70368744177663] := by rw [piY]; decide
theorem advance {a : ℕ} (n t : ℕ) {u v : V} (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 3037 ∨ (t ≤ 3037 ∧ 3037 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 28006150079 3037 167351 262144 70368744177663 2400 434 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht cut (by decide) (by decide) h he
def p1 : C 1 (42957,242177666) := advance 1 3037 p0
def p5 : C 5 (190875,587874846) := advance 4 1620 p1
def p9 : C 9 (329744,717574329) := advance 4 2173 p5
def p13 : C 13 (464448,800822693) := advance 4 2611 p9
def p17 : C 17 (596583,863334081) := advance 4 2986 p13
def p18 : C 18 (629279,870627735) := advance 1 3037 p17
theorem quotient : (∑ p ∈ (Ico (3036+1) 167351).filter Nat.Prime,
    (Nat.primeCounting (28006150079/p) : ℤ)) % 70368744177663 = 870612880 := by
  have h := p2_final p18 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 28006150079) hp.1.1 (by decide : 0 < 3037)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 3036) (p := 167351) (by decide)
  change Nat.primeCounting 167350 = Nat.primeCounting 3036 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (3036+1) 167351).filter Nat.Prime).card = 14855 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (14855+w) % 70368744177663 = 870627735) : w % 70368744177663 = 870612880 := by omega
  exact drop _ h
set_option maxRecDepth 100000 in
def vP2 : leafSum 28006150079 3036 54 2 f2 (posMask 3036 54 (primes 3036)) = 1932664361 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 28006150079 3036 54 2 f2 (negMask 3036 54 (primes 3036)) = 1970398698 := by decide +kernel
theorem inner_2 : Inner 2 (3036+1) 3036 28006150079 ≡ (-37734337 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 28006150079 3036 54 3 f3 (posMask 3036 54 (primes 3036)) = 747909300 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 28006150079 3036 54 3 f3 (negMask 3036 54 (primes 3036)) = 813617948 := by decide +kernel
theorem inner_3 : Inner 3 (3036+1) 3036 28006150079 ≡ (-65708648 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 28006150079 3036 54 5 f5 (posMask 3036 54 (primes 3036)) = 334610516 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 28006150079 3036 54 5 f5 (negMask 3036 54 (primes 3036)) = 426205555 := by decide +kernel
theorem inner_5 : Inner 5 (3036+1) 3036 28006150079 ≡ (-91595039 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 28006150079 3036 54 7 f7 (posMask 3036 54 (primes 3036)) = 171747104 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 28006150079 3036 54 7 f7 (negMask 3036 54 (primes 3036)) = 291316536 := by decide +kernel
theorem inner_7 : Inner 7 (3036+1) 3036 28006150079 ≡ (-119569432 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 28006150079 3036 54 11 f11 (posMask 3036 54 (primes 3036)) = 80424300 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 28006150079 3036 54 11 f11 (negMask 3036 54 (primes 3036)) = 201723830 := by decide +kernel
theorem inner_11 : Inner 11 (3036+1) 3036 28006150079 ≡ (-121299530 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 28006150079 3036 54 13 f13 (posMask 3036 54 (primes 3036)) = 44101928 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 28006150079 3036 54 13 f13 (negMask 3036 54 (primes 3036)) = 167446023 := by decide +kernel
theorem inner_13 : Inner 13 (3036+1) 3036 28006150079 ≡ (-123344095 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [vP13, vN13] at h
  exact h.trans (by decide)
abbrev CI := QI 28006150079 3036 410 2400 (2^10) 70368744177663
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 28006150079 3036 410 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 28006150079 3036 10 11 70368744177663 15 (filt 2400 FL) (filt 3037 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 410) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 3037) (by decide) (by decide)) (sortedF 3037) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i5 : CI 5 (898,12939606) := advI 0 5 (0,0) (898,12939606) [(0,3037,3036),(1,2252,3036),(2,1502,2614),(3,1126,2134),(4,901,1848)] i0
set_option maxRecDepth 200000 in
def i17 : CI 17 (3360,65060590) := advI 5 17 (898,12939606) (3360,65060590) [(5,751,1653),(6,644,1509),(7,563,1397),(8,501,1306),(9,451,1232),(10,410,1168),(11,410,1114),(12,410,1066),(13,410,1025),(14,410,987),(15,410,954),(16,410,923)] i5
set_option maxRecDepth 200000 in
def i65 : CI 65 (12069,100404619) := advI 17 65 (3360,65060590) (12069,100404619) [(17,410,896),(18,410,871),(19,410,847),(20,410,826),(21,410,806),(22,410,787),(23,410,770),(24,410,754),(25,410,739),(26,410,724),(27,410,711),(28,410,698),(29,410,686),(30,410,674),(31,410,663),(32,410,653),(33,410,643),(34,410,633),(35,410,624),(36,410,615),(37,410,607),(38,410,599),(39,410,591),(40,410,584),(41,410,577),(42,410,570),(43,410,563),(44,410,556),(45,410,550),(46,410,544),(47,410,538),(48,410,533),(49,410,527),(50,410,522),(51,410,517),(52,410,512),(53,410,507),(54,410,502),(55,410,498),(56,410,493),(57,410,489),(58,410,485),(59,410,480),(60,410,476),(61,410,472),(62,410,469),(63,410,465),(64,410,461)] i17
set_option maxRecDepth 200000 in
def i82 : CI 82 (14978,101187870) := advI 65 82 (12069,100404619) (14978,101187870) [(65,410,458),(66,410,454),(67,410,451),(68,410,447),(69,410,444),(70,410,441),(71,410,438),(72,410,435),(73,410,432),(74,410,429),(75,410,426),(76,410,423),(77,410,420),(78,410,418),(79,410,415),(80,410,412),(81,410,410)] i65
set_option maxRecDepth 100000 in
theorem cardS : (Sset 410 3036).card = 354 := card_S (a' := 409) (A := 80) (B := 434) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 410 3036, Inner r (3036 + 1) 3036 28006150079) % 70368744177663 = 70368633013660 := by
  have hU := QI_final i82 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 28006150079 / r / p ≤ 28006150079 / 410 / 410 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (28006150079 / r / p + 1) / 2 ≤ 83302 := by
      have h2 : 28006150079 / 410 / 410 = 166604 := by decide
      omega
    omega)
  have hc := catI (x := 28006150079) (y := 3036) (Re := 410) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 354 357 434
  have hU' := (Int.natCast_modEq_iff (n := 70368744177663)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 354, (k : ℤ) * ((k : ℤ) + 357 + 1 - 434)) = Q at hc hq
  generalize (∑ r ∈ Sset 410 3036, ∑ p ∈ Pset r 3036, (Fc 2400 (tt 28006150079 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
def PLm : ℕ := W844Large4.PLm % 2^3037
def NLm : ℕ := W844Large4.NLm % 2^3037
def RLm : ℕ := 2 * ((2^3036 - 1) / 3)
def MLm : List ℕ := W844Large4.MLm.take 79
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 3036 3 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 3036) 410 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 28006150079 3036 A S 46 W 7 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 28006150079 3036 410 54 46 7 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 28006150079 3036 410 54 46 7 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 28006150079 3036 410 54 46 7 A S W) (run 28006150079 3036 410 54 46 7 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 28006150079 3036 410 54 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 28006150079) (Re := 410) (s := 54) (V := 7)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 28006150079 3036 410 54 46 7 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 28006150079 3036 410 54 46 7 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM {a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m20480 : QM 20480 70368613025750 := advM 4096 7 5 70368613025750 m0
def m28672 : QM 28672 70368569058300 := advM 4096 7 2 70368700210213 m20480
def m40960 : QM 40960 70368511747746 := advM 4096 7 3 70368686867109 m28672
def m57344 : QM 57344 70368446528465 := advM 4096 7 4 70368678958382 m40960
def m86016 : QM 86016 70368353830747 := advM 4096 7 7 70368651479945 m57344
def m143360 : QM 143360 70368218604388 := advM 4096 7 14 70368608951304 m86016
def m274432 : QM 274432 70368026056693 := advM 4096 7 32 70368551629968 m143360
def m405504 : QM 405504 70367907277489 := advM 4096 7 32 70368625398459 m274432
def m536576 : QM 536576 70367823890864 := advM 4096 7 32 70368660791038 m405504
def m667648 : QM 667648 70367760696354 := advM 4096 7 32 70368680983153 m536576
def m798720 : QM 798720 70367710412309 := advM 4096 7 32 70368693893618 m667648
def m929792 : QM 929792 70367669380054 := advM 4096 7 32 70368703145408 m798720
def m1048576 : QM 1048576 70367638012926 := advM 4096 7 29 70368712810535 m929792
def m1572864 : QM 1572864 70367541640885 := advM 16384 9 32 70368647805622 m1048576
def m2097152 : QM 2097152 70367484714149 := advM 16384 9 32 70368687250927 m1572864
def m2621440 : QM 2621440 70367449358199 := advM 16384 9 32 70368708821713 m2097152
def m3145728 : QM 3145728 70367427173140 := advM 16384 9 32 70368721992604 m2621440
def m3670016 : QM 3670016 70367414349695 := advM 16384 9 32 70368731354218 m3145728
def m4194304 : QM 4194304 70367407858256 := advM 16384 9 32 70368737686224 m3670016
def m4620288 : QM 4620288 70367406209665 := advM 16384 9 26 70368742529072 m4194304
theorem middle : mid 28006150079 3036 410 % 70368744177663 = 70367406209665 := by
  have h := finish (x := 28006150079) (y := 3036) (Re := 410) (s := 54) (d := 15) (A := 4620288) (M := 70368744177663)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m4620288
theorem spec_res : Spec (3036+1) 3036 28006150079 % 70368744177663 = 70366735794581 := by
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (3036+1) 3036 28006150079) ≡ (-559251081 : ℤ) [ZMOD 70368744177663] :=
    (small (fun r => H2Lmo.Inner r (3036+1) 3036 28006150079)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ (-559251081 : ℤ) [ZMOD 70368744177663])
      (h2 : b % 70368744177663 = 70367406209665) (h3 : c % 70368744177663 = 70368633013660) :
      (a+b+c) % 70368744177663 = 70366735794581 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 28006150079) (y := 3036) (Re := 410) (by decide) (by decide)]
  exact combine _ _ _ hsm middle catI_res
theorem endpoint : Nat.primeCounting 28006150079 = 1217243858 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  have hb : Nat.primeCounting 28006150079 ≤ 28006150079+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844T4
end
section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace W844T5
theorem PLy : PrimeList 5894 (primes 5894) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 5894) 0 = true := by decide +kernel
theorem sorted : (primes 5894).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 5895 FL).length = 775 := by decide +kernel
theorem piY : Nat.primeCounting 5894 = 775 :=
  (primeCount_list (okF (k := 5895) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 673 FL).length = 121 := by decide +kernel
theorem piRe : Nat.primeCounting 672 = 121 :=
  (primeCount_list (okF (k := 673) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (22644 + H2Pop.classSum (segTab 131072 131072 (primes 2399) % 2^95190) 24 13 24) % 16777215 = 37550 := by decide +kernel
theorem fcK : Fc 2400 226262 = 37550 := step (t := 95190) fc131072 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 452524 = 37906 :=
  pi_from_fc (z := 452524) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 204778727327 / n) (enumAcc 15 (posMask 5894 75 (primes 5894)) 0 []) = 647150927549 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 204778727327 / n) (enumAcc 15 (negMask 5894 75 (primes 5894)) 0 []) = 647329046756 := by decide +kernel
theorem ord : H2Lmo.Ord (5894+1) 5894 204778727327 = (-178119207 : ℤ) := by
  rw [ord_eq PLy (s := 75) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 204778727327 : ℤ) + remaining 204778727327 5894 452525 = 539995107 := by
  have hc := pi_sub_one (y := 5894) (p := 452525) (by decide)
  change Nat.primeCounting 452524 = Nat.primeCounting 5894 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (5894+1) 452525).filter Nat.Prime).card = 37131 := by omega
  have hr := sum_pi_sub_one 5894 452525
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (5894+1) 452525).filter Nat.Prime, Nat.primeCounting (p-1)) = 718113540 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 452524 : ℤ) - _ - _ = _
  rw [piK]
  decide
abbrev C := Q 204778727327 5895 452525 262144 70368744177663
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (775:ℤ) ≡ (Nat.primeCounting 5894 : ℤ) [ZMOD 70368744177663] := by rw [piY]; decide
theorem advance {a : ℕ} (n t : ℕ) {u v : V} (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 5895 ∨ (t ≤ 5895 ∧ 5895 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 204778727327 5895 452525 262144 70368744177663 2400 775 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht cut (by decide) (by decide) h he
def p1 : C 1 (42616,193953616) := advance 1 5895 p0
def p5 : C 5 (190534,2311615818) := advance 4 1620 p1
def p9 : C 9 (329403,3092611271) := advance 4 2173 p5
def p13 : C 13 (464107,3590391855) := advance 4 2611 p9
def p17 : C 17 (596242,3950783223) := advance 4 2986 p13
def p21 : C 21 (726354,4236284262) := advance 4 3319 p17
def p25 : C 25 (854958,4478023971) := advance 4 3621 p21
def p29 : C 29 (982255,4683984196) := advance 4 3900 p25
def p33 : C 33 (1108602,4867746452) := advance 4 4160 p29
def p37 : C 37 (1234024,5022192687) := advance 4 4405 p33
def p41 : C 41 (1358608,5163428231) := advance 4 4637 p37
def p45 : C 45 (1482399,5303976033) := advance 4 4858 p41
def p49 : C 49 (1605536,5418049571) := advance 4 5069 p45
def p53 : C 53 (1728266,5531257868) := advance 4 5272 p49
def p57 : C 57 (1850306,5633336178) := advance 4 5467 p53
def p61 : C 61 (1971967,5722913914) := advance 4 5656 p57
def p65 : C 65 (2093088,5824385900) := advance 4 5838 p61
def p67 : C 67 (2153290,5843416557) := advance 2 5895 p65
theorem quotient : (∑ p ∈ (Ico (5894+1) 452525).filter Nat.Prime,
    (Nat.primeCounting (204778727327/p) : ℤ)) % 70368744177663 = 5843379426 := by
  have h := p2_final p67 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 204778727327) hp.1.1 (by decide : 0 < 5895)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 5894) (p := 452525) (by decide)
  change Nat.primeCounting 452524 = Nat.primeCounting 5894 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (5894+1) 452525).filter Nat.Prime).card = 37131 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (37131+w) % 70368744177663 = 5843416557) : w % 70368744177663 = 5843379426 := by omega
  exact drop _ h
set_option maxRecDepth 100000 in
def vP2 : leafSum 204778727327 5894 75 2 f2 (posMask 5894 75 (primes 5894)) = 14420778050 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 204778727327 5894 75 2 f2 (negMask 5894 75 (primes 5894)) = 14409411620 := by decide +kernel
theorem inner_2 : Inner 2 (5894+1) 5894 204778727327 ≡ 11366430 [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 204778727327 5894 75 3 f3 (posMask 5894 75 (primes 5894)) = 5514223932 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 204778727327 5894 75 3 f3 (negMask 5894 75 (primes 5894)) = 5864135417 := by decide +kernel
theorem inner_3 : Inner 3 (5894+1) 5894 204778727327 ≡ (-349911485 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 204778727327 5894 75 5 f5 (posMask 5894 75 (primes 5894)) = 2552206261 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 204778727327 5894 75 5 f5 (negMask 5894 75 (primes 5894)) = 3008908874 := by decide +kernel
theorem inner_5 : Inner 5 (5894+1) 5894 204778727327 ≡ (-456702613 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 204778727327 5894 75 7 f7 (posMask 5894 75 (primes 5894)) = 1382622970 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 204778727327 5894 75 7 f7 (negMask 5894 75 (primes 5894)) = 1982028757 := by decide +kernel
theorem inner_7 : Inner 7 (5894+1) 5894 204778727327 ≡ (-599405787 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 204778727327 5894 75 11 f11 (posMask 5894 75 (primes 5894)) = 719268564 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 204778727327 5894 75 11 f11 (negMask 5894 75 (primes 5894)) = 1364854701 := by decide +kernel
theorem inner_11 : Inner 11 (5894+1) 5894 204778727327 ≡ (-645586137 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 204778727327 5894 75 13 f13 (posMask 5894 75 (primes 5894)) = 449619658 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 204778727327 5894 75 13 f13 (negMask 5894 75 (primes 5894)) = 1128488889 := by decide +kernel
theorem inner_13 : Inner 13 (5894+1) 5894 204778727327 ≡ (-678869231 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [vP13, vN13] at h
  exact h.trans (by decide)
abbrev CI := QI 204778727327 5894 673 2400 (2^10) 70368744177663
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 204778727327 5894 673 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 204778727327 5894 10 11 70368744177663 15 (filt 2400 FL) (filt 5895 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 673) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 5895) (by decide) (by decide)) (sortedF 5895) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i5 : CI 5 (898,18154839) := advI 0 5 (0,0) (898,18154839) [(0,5895,5894),(1,5895,5894),(2,5654,5894),(3,4241,5772),(4,3393,4998)] i0
set_option maxRecDepth 200000 in
def i7 : CI 7 (1325,50442255) := advI 5 7 (898,18154839) (1325,50442255) [(5,2828,4471),(6,2424,4081)] i5
set_option maxRecDepth 200000 in
def i9 : CI 9 (1754,86850797) := advI 7 9 (1325,50442255) (1754,86850797) [(7,2121,3778),(8,1885,3534)] i7
set_option maxRecDepth 200000 in
def i12 : CI 12 (2369,141972711) := advI 9 12 (1754,86850797) (2369,141972711) [(9,1697,3332),(10,1543,3161),(11,1414,3014)] i9
set_option maxRecDepth 200000 in
def i16 : CI 16 (3156,212095968) := advI 12 16 (2369,141972711) (3156,212095968) [(12,1305,2886),(13,1212,2772),(14,1131,2671),(15,1061,2581)] i12
set_option maxRecDepth 200000 in
def i23 : CI 23 (4502,323673482) := advI 16 23 (3156,212095968) (4502,323673482) [(16,998,2499),(17,943,2424),(18,893,2356),(19,849,2293),(20,808,2235),(21,772,2181),(22,738,2131)] i16
set_option maxRecDepth 200000 in
def i38 : CI 38 (7293,491005002) := advI 23 38 (4502,323673482) (7293,491005002) [(23,707,2084),(24,679,2040),(25,673,1999),(26,673,1960),(27,673,1923),(28,673,1889),(29,673,1856),(30,673,1825),(31,673,1795),(32,673,1767),(33,673,1740),(34,673,1714),(35,673,1689),(36,673,1666),(37,673,1643)] i23
set_option maxRecDepth 200000 in
def i86 : CI 86 (15647,683245242) := advI 38 86 (7293,491005002) (15647,683245242) [(38,673,1621),(39,673,1600),(40,673,1580),(41,673,1561),(42,673,1542),(43,673,1524),(44,673,1506),(45,673,1490),(46,673,1473),(47,673,1458),(48,673,1442),(49,673,1427),(50,673,1413),(51,673,1399),(52,673,1386),(53,673,1373),(54,673,1360),(55,673,1347),(56,673,1335),(57,673,1323),(58,673,1312),(59,673,1301),(60,673,1290),(61,673,1279),(62,673,1269),(63,673,1259),(64,673,1249),(65,673,1239),(66,673,1230),(67,673,1221),(68,673,1212),(69,673,1203),(70,673,1194),(71,673,1186),(72,673,1177),(73,673,1169),(74,673,1161),(75,673,1154),(76,673,1146),(77,673,1139),(78,673,1131),(79,673,1124),(80,673,1117),(81,673,1110),(82,673,1103),(83,673,1097),(84,673,1090),(85,673,1084)] i38
set_option maxRecDepth 200000 in
def i134 : CI 134 (23636,741184650) := advI 86 134 (15647,683245242) (23636,741184650) [(86,673,1077),(87,673,1071),(88,673,1065),(89,673,1059),(90,673,1053),(91,673,1047),(92,673,1042),(93,673,1036),(94,673,1030),(95,673,1025),(96,673,1020),(97,673,1014),(98,673,1009),(99,673,1004),(100,673,999),(101,673,994),(102,673,989),(103,673,984),(104,673,980),(105,673,975),(106,673,970),(107,673,966),(108,673,961),(109,673,957),(110,673,952),(111,673,948),(112,673,944),(113,673,940),(114,673,936),(115,673,931),(116,673,927),(117,673,923),(118,673,920),(119,673,916),(120,673,912),(121,673,908),(122,673,904),(123,673,901),(124,673,897),(125,673,893),(126,673,890),(127,673,886),(128,673,883),(129,673,879),(130,673,876),(131,673,873),(132,673,869),(133,673,866)] i86
set_option maxRecDepth 200000 in
def i182 : CI 182 (31369,760406224) := advI 134 182 (23636,741184650) (31369,760406224) [(134,673,863),(135,673,860),(136,673,856),(137,673,853),(138,673,850),(139,673,847),(140,673,844),(141,673,841),(142,673,838),(143,673,835),(144,673,832),(145,673,829),(146,673,827),(147,673,824),(148,673,821),(149,673,818),(150,673,815),(151,673,813),(152,673,810),(153,673,807),(154,673,805),(155,673,802),(156,673,800),(157,673,797),(158,673,795),(159,673,792),(160,673,790),(161,673,787),(162,673,785),(163,673,782),(164,673,780),(165,673,777),(166,673,775),(167,673,773),(168,673,770),(169,673,768),(170,673,766),(171,673,764),(172,673,761),(173,673,759),(174,673,757),(175,673,755),(176,673,753),(177,673,751),(178,673,748),(179,673,746),(180,673,744),(181,673,742)] i134
set_option maxRecDepth 200000 in
def i221 : CI 221 (37558,763743511) := advI 182 221 (31369,760406224) (37558,763743511) [(182,673,740),(183,673,738),(184,673,736),(185,673,734),(186,673,732),(187,673,730),(188,673,728),(189,673,726),(190,673,724),(191,673,723),(192,673,721),(193,673,719),(194,673,717),(195,673,715),(196,673,713),(197,673,711),(198,673,710),(199,673,708),(200,673,706),(201,673,704),(202,673,703),(203,673,701),(204,673,699),(205,673,697),(206,673,696),(207,673,694),(208,673,692),(209,673,691),(210,673,689),(211,673,687),(212,673,686),(213,673,684),(214,673,683),(215,673,681),(216,673,679),(217,673,678),(218,673,676),(219,673,675),(220,673,673)] i182
set_option maxRecDepth 100000 in
theorem cardS : (Sset 673 5894).card = 654 := card_S (a' := 672) (A := 121) (B := 775) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 673 5894, Inner r (5894 + 1) 5894 204778727327) % 70368744177663 = 70367976448240 := by
  have hU := QI_final i221 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 204778727327 / r / p ≤ 204778727327 / 673 / 673 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (204778727327 / r / p + 1) / 2 ≤ 226061 := by
      have h2 : 204778727327 / 673 / 673 = 452121 := by decide
      omega
    omega)
  have hc := catI (x := 204778727327) (y := 5894) (Re := 673) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 654 357 775
  have hU' := (Int.natCast_modEq_iff (n := 70368744177663)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 654, (k : ℤ) * ((k : ℤ) + 357 + 1 - 775)) = Q at hc hq
  generalize (∑ r ∈ Sset 673 5894, ∑ p ∈ Pset r 5894, (Fc 2400 (tt 204778727327 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
def PLm : ℕ := W844Large4.PLm % 2^5895
def NLm : ℕ := W844Large4.NLm % 2^5895
def RLm : ℕ := 2 * ((2^5894 - 1) / 3)
def MLm : List ℕ := W844Large4.MLm.take 120
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 5894 75 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 5894 75 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 5894 3 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 5894) 673 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 204778727327 5894 A S 46 W 8 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 204778727327 5894 673 75 46 8 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 204778727327 5894 673 75 46 8 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 204778727327 5894 673 75 46 8 A S W) (run 204778727327 5894 673 75 46 8 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 204778727327 5894 673 75 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 204778727327) (Re := 673) (s := 75) (V := 8)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 204778727327 5894 673 75 46 8 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 204778727327 5894 673 75 46 8 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM {a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m36864 : QM 36864 70368117184068 := advM 4096 7 9 70368117184068 m0
def m40960 : QM 40960 70368053910132 := advM 4096 7 1 70368680903727 m36864
def m45056 : QM 45056 70367992417885 := advM 4096 7 1 70368682685416 m40960
def m49152 : QM 49152 70367932627999 := advM 4096 7 1 70368684387777 m45056
def m53248 : QM 53248 70367874240694 := advM 4096 7 1 70368685790358 m49152
def m61440 : QM 61440 70367761881456 := advM 4096 7 2 70368631818425 m53248
def m69632 : QM 69632 70367654882313 := advM 4096 7 2 70368637178520 m61440
def m77824 : QM 77824 70367551934538 := advM 4096 7 2 70368641229888 m69632
def m86016 : QM 86016 70367454634510 := advM 4096 7 2 70368646877635 m77824
def m98304 : QM 98304 70367314523839 := advM 4096 7 3 70368604066992 m86016
def m110592 : QM 110592 70367182270283 := advM 4096 7 3 70368611924107 m98304
def m126976 : QM 126976 70367016724654 := advM 4096 7 4 70368578632034 m110592
def m143360 : QM 143360 70366861704370 := advM 4096 7 4 70368589157379 m126976
def m163840 : QM 163840 70366680826727 := advM 4096 7 5 70368563300020 m143360
def m188416 : QM 188416 70366480348486 := advM 4096 7 6 70368543699422 m163840
def m221184 : QM 221184 70366235952859 := advM 4096 7 8 70368499782036 m188416
def m262144 : QM 262144 70365961224818 := advM 4096 7 10 70368469449622 m221184
def m319488 : QM 319488 70365622816920 := advM 4096 7 14 70368405769765 m262144
def m401408 : QM 401408 70365207414287 := advM 4096 7 20 70368328775030 m319488
def m520192 : QM 520192 70364707403078 := advM 4096 7 29 70368244166454 m401408
def m651264 : QM 651264 70364252667354 := advM 4096 7 32 70368289441939 m520192
def m782336 : QM 782336 70363870496036 := advM 4096 7 32 70368362006345 m651264
def m913408 : QM 913408 70363540568267 := advM 4096 7 32 70368414249894 m782336
def m1044480 : QM 1044480 70363251819757 := advM 4096 7 32 70368455429153 m913408
def m1048576 : QM 1048576 70363243368010 := advM 4096 7 1 70368735725916 m1044480
def m1572864 : QM 1572864 70362370313199 := advM 16384 9 32 70367871122852 m1048576
def m2097152 : QM 2097152 70361759941590 := advM 16384 9 32 70368133806054 m1572864
def m2621440 : QM 2621440 70361296810215 := advM 16384 9 32 70368281046288 m2097152
def m3145728 : QM 3145728 70360929125489 := advM 16384 9 32 70368376492937 m2621440
def m3670016 : QM 3670016 70360627065369 := advM 16384 9 32 70368442117543 m3145728
def m4194304 : QM 4194304 70360374584618 := advM 16384 9 32 70368491696912 m3670016
def m4718592 : QM 4718592 70360160465366 := advM 16384 9 32 70368530058411 m4194304
def m5242880 : QM 5242880 70359975304749 := advM 16384 9 32 70368559017046 m4718592
def m5767168 : QM 5767168 70359814801009 := advM 16384 9 32 70368583673923 m5242880
def m6291456 : QM 6291456 70359675032922 := advM 16384 9 32 70368604409576 m5767168
def m6815744 : QM 6815744 70359552323880 := advM 16384 9 32 70368621468621 m6291456
def m7340032 : QM 7340032 70359443791805 := advM 16384 9 32 70368635645588 m6815744
def m7864320 : QM 7864320 70359348348289 := advM 16384 9 32 70368648734147 m7340032
def m8388608 : QM 8388608 70359263629646 := advM 16384 9 32 70368659459020 m7864320
def m10485760 : QM 10485760 70359010044991 := advM 65536 11 32 70368490593008 m8388608
def m12582912 : QM 12582912 70358856349221 := advM 65536 11 32 70368590481893 m10485760
def m14680064 : QM 14680064 70358772574371 := advM 65536 11 32 70368660402813 m12582912
def m16777216 : QM 16777216 70358739194372 := advM 65536 11 32 70368710797664 m14680064
def m17432576 : QM 17432576 70358736969920 := advM 65536 11 10 70368741953211 m16777216
theorem middle : mid 204778727327 5894 673 % 70368744177663 = 70358736969920 := by
  have h := finish (x := 204778727327) (y := 5894) (Re := 673) (s := 75) (d := 15) (A := 17432576) (M := 70368744177663)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m17432576
theorem spec_res : Spec (5894+1) 5894 204778727327 % 70368744177663 = 70355250131674 := by
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (5894+1) 5894 204778727327) ≡ (-2719108823 : ℤ) [ZMOD 70368744177663] :=
    (small (fun r => H2Lmo.Inner r (5894+1) 5894 204778727327)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ (-2719108823 : ℤ) [ZMOD 70368744177663])
      (h2 : b % 70368744177663 = 70358736969920) (h3 : c % 70368744177663 = 70367976448240) :
      (a+b+c) % 70368744177663 = 70355250131674 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 204778727327) (y := 5894) (Re := 673) (by decide) (by decide)]
  exact combine _ _ _ hsm middle catI_res
theorem endpoint : Nat.primeCounting 204778727327 = 8190661670 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  have hb : Nat.primeCounting 204778727327 ≤ 204778727327+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844T5
end
section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace W844T6
theorem PLy : PrimeList 8218 (primes 8218) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 8218) 0 = true := by decide +kernel
theorem sorted : (primes 8218).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 8219 FL).length = 1029 := by decide +kernel
theorem piY : Nat.primeCounting 8218 = 1029 :=
  (primeCount_list (okF (k := 8219) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 864 FL).length = 150 := by decide +kernel
theorem piRe : Nat.primeCounting 863 = 150 :=
  (primeCount_list (okF (k := 864) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (43034 + H2Pop.classSum (segTab 262144 131072 (primes 2399) % 2^110401) 24 13 24) % 16777215 = 59527 := by decide +kernel
theorem fcK : Fc 2400 372545 = 59527 := step (t := 110401) fc262144 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 745089 = 59883 :=
  pi_from_fc (z := 745089) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 555157672301 / n) (enumAcc 15 (posMask 8218 89 (primes 8218)) 0 []) = 1811694142280 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 555157672301 / n) (enumAcc 15 (negMask 8218 89 (primes 8218)) 0 []) = 1810165789099 := by decide +kernel
theorem ord : H2Lmo.Ord (8218+1) 8218 555157672301 = (1528353181 : ℤ) := by
  rw [ord_eq PLy (s := 89) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 555157672301 : ℤ) + remaining 555157672301 8218 745090 = 3320782206 := by
  have hc := pi_sub_one (y := 8218) (p := 745090) (by decide)
  change Nat.primeCounting 745089 = Nat.primeCounting 8218 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (8218+1) 745090).filter Nat.Prime).card = 58854 := by omega
  have hr := sum_pi_sub_one 8218 745090
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (8218+1) 745090).filter Nat.Prime, Nat.primeCounting (p-1)) = 1792427997 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 745089 : ℤ) - _ - _ = _
  rw [piK]
  decide
abbrev C := Q 555157672301 8219 745090 262144 70368744177663
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (1029:ℤ) ≡ (Nat.primeCounting 8218 : ℤ) [ZMOD 70368744177663] := by rw [piY]; decide
theorem advance {a : ℕ} (n t : ℕ) {u v : V} (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 8219 ∨ (t ≤ 8219 ∧ 8219 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 555157672301 8219 745090 262144 70368744177663 2400 1029 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht cut (by decide) (by decide) h he
def p1 : C 1 (42362,0) := advance 1 8219 p0
def p5 : C 5 (190280,4140839011) := advance 4 1620 p1
def p9 : C 9 (329149,6091869330) := advance 4 2173 p5
def p13 : C 13 (463853,7312783862) := advance 4 2611 p9
def p17 : C 17 (595988,8211378114) := advance 4 2986 p13
def p21 : C 21 (726100,8923815038) := advance 4 3319 p17
def p25 : C 25 (854704,9512129054) := advance 4 3621 p21
def p29 : C 29 (982001,10022565505) := advance 4 3900 p25
def p33 : C 33 (1108348,10468960332) := advance 4 4160 p29
def p37 : C 37 (1233770,10854129493) := advance 4 4405 p33
def p41 : C 41 (1358354,11206450756) := advance 4 4637 p37
def p45 : C 45 (1482145,11530617920) := advance 4 4858 p41
def p49 : C 49 (1605282,11821094408) := advance 4 5069 p45
def p53 : C 53 (1728012,12100976908) := advance 4 5272 p49
def p57 : C 57 (1850052,12338457387) := advance 4 5467 p53
def p61 : C 61 (1971713,12586931039) := advance 4 5656 p57
def p65 : C 65 (2092834,12798216054) := advance 4 5838 p61
def p69 : C 69 (2213327,13011539618) := advance 4 6015 p65
def p73 : C 73 (2333690,13222977831) := advance 4 6187 p69
def p77 : C 77 (2453830,13397778913) := advance 4 6354 p73
def p81 : C 81 (2573269,13573618417) := advance 4 6517 p77
def p85 : C 85 (2692365,13755351882) := advance 4 6676 p81
def p89 : C 89 (2811481,13926021506) := advance 4 6831 p85
def p93 : C 93 (2929855,14072385485) := advance 4 6983 p89
def p97 : C 97 (3048397,14212829790) := advance 4 7132 p93
def p101 : C 101 (3166383,14352599969) := advance 4 7277 p97
def p105 : C 105 (3284003,14497881763) := advance 4 7420 p101
def p109 : C 109 (3401676,14631847645) := advance 4 7560 p105
def p113 : C 113 (3518888,14767051518) := advance 4 7698 p109
def p117 : C 117 (3635912,14885064435) := advance 4 7833 p113
def p121 : C 121 (3752728,15010605519) := advance 4 7965 p117
def p125 : C 125 (3869338,15132288086) := advance 4 8096 p121
def p129 : C 129 (3985917,15250183111) := advance 4 8219 p125
theorem quotient : (∑ p ∈ (Ico (8218+1) 745090).filter Nat.Prime,
    (Nat.primeCounting (555157672301/p) : ℤ)) % 70368744177663 = 15250124257 := by
  have h := p2_final p129 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 555157672301) hp.1.1 (by decide : 0 < 8219)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 8218) (p := 745090) (by decide)
  change Nat.primeCounting 745089 = Nat.primeCounting 8218 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (8218+1) 745090).filter Nat.Prime).card = 58854 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (58854+w) % 70368744177663 = 15250183111) : w % 70368744177663 = 15250124257 := by omega
  exact drop _ h
set_option maxRecDepth 100000 in
def vP2 : leafSum 555157672301 8218 89 2 f2 (posMask 8218 89 (primes 8218)) = 39415824044 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 555157672301 8218 89 2 f2 (negMask 8218 89 (primes 8218)) = 38505439993 := by decide +kernel
theorem inner_2 : Inner 2 (8218+1) 8218 555157672301 ≡ 910384051 [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 70368744177663
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 555157672301 8218 89 3 f3 (posMask 8218 89 (primes 8218)) = 15395612911 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 555157672301 8218 89 3 f3 (negMask 8218 89 (primes 8218)) = 15549808196 := by decide +kernel
theorem inner_3 : Inner 3 (8218+1) 8218 555157672301 ≡ (-154195285 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 70368744177663
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 555157672301 8218 89 5 f5 (posMask 8218 89 (primes 8218)) = 7136912784 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 555157672301 8218 89 5 f5 (negMask 8218 89 (primes 8218)) = 7914829781 := by decide +kernel
theorem inner_5 : Inner 5 (8218+1) 8218 555157672301 ≡ (-777916997 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 70368744177663
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 555157672301 8218 89 7 f7 (posMask 8218 89 (primes 8218)) = 3919734254 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 555157672301 8218 89 7 f7 (negMask 8218 89 (primes 8218)) = 5197429940 := by decide +kernel
theorem inner_7 : Inner 7 (8218+1) 8218 555157672301 ≡ (-1277695686 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 70368744177663
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 555157672301 8218 89 11 f11 (posMask 8218 89 (primes 8218)) = 2102302150 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 555157672301 8218 89 11 f11 (negMask 8218 89 (primes 8218)) = 3528511775 := by decide +kernel
theorem inner_11 : Inner 11 (8218+1) 8218 555157672301 ≡ (-1426209625 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 70368744177663
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 555157672301 8218 89 13 f13 (posMask 8218 89 (primes 8218)) = 1372350672 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 555157672301 8218 89 13 f13 (negMask 8218 89 (primes 8218)) = 2922398785 := by decide +kernel
theorem inner_13 : Inner 13 (8218+1) 8218 555157672301 ≡ (-1550048113 : ℤ) [ZMOD 70368744177663] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 70368744177663
  rw [vP13, vN13] at h
  exact h.trans (by decide)
abbrev CI := QI 555157672301 8218 864 2400 (2^10) 70368744177663
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 555157672301 8218 864 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 555157672301 8218 10 11 70368744177663 15 (filt 2400 FL) (filt 8219 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 864) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 8219) (by decide) (by decide)) (sortedF 8219) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i6 : CI 6 (1113,23731446) := advI 0 6 (0,0) (1113,23731446) [(0,8219,8218),(1,8219,8218),(2,8219,8218),(3,8219,8218),(4,6597,8218),(5,5498,7362)] i0
set_option maxRecDepth 200000 in
def i7 : CI 7 (1325,47574281) := advI 6 7 (1113,23731446) (1325,47574281) [(6,4712,6720)] i6
set_option maxRecDepth 200000 in
def i8 : CI 8 (1544,75210581) := advI 7 8 (1325,47574281) (1544,75210581) [(7,4123,6222)] i7
set_option maxRecDepth 200000 in
def i9 : CI 9 (1754,105222335) := advI 8 9 (1544,75210581) (1754,105222335) [(8,3665,5820)] i8
set_option maxRecDepth 200000 in
def i10 : CI 10 (1956,137070988) := advI 9 10 (1754,105222335) (1956,137070988) [(9,3299,5487)] i9
set_option maxRecDepth 200000 in
def i11 : CI 11 (2161,169813985) := advI 10 11 (1956,137070988) (2161,169813985) [(10,2999,5205)] i10
set_option maxRecDepth 200000 in
def i13 : CI 13 (2562,235998838) := advI 11 13 (2161,169813985) (2562,235998838) [(11,2749,4963),(12,2538,4752)] i11
set_option maxRecDepth 200000 in
def i15 : CI 15 (2958,302256711) := advI 13 15 (2562,235998838) (2958,302256711) [(13,2357,4565),(14,2199,4399)] i13
set_option maxRecDepth 200000 in
def i17 : CI 17 (3360,367536617) := advI 15 17 (2958,302256711) (3360,367536617) [(15,2062,4250),(16,1941,4115)] i15
set_option maxRecDepth 200000 in
def i20 : CI 20 (3932,462202450) := advI 17 20 (3360,367536617) (3932,462202450) [(17,1833,3992),(18,1737,3880),(19,1650,3776)] i17
set_option maxRecDepth 200000 in
def i24 : CI 24 (4695,583176221) := advI 20 24 (3932,462202450) (4695,583176221) [(20,1571,3680),(21,1500,3592),(22,1435,3509),(23,1375,3432)] i20
set_option maxRecDepth 200000 in
def i29 : CI 29 (5647,724394551) := advI 24 29 (4695,583176221) (5647,724394551) [(24,1320,3360),(25,1269,3292),(26,1222,3228),(27,1179,3168),(28,1138,3110)] i24
set_option maxRecDepth 200000 in
def i36 : CI 36 (6925,906036905) := advI 29 36 (5647,724394551) (6925,906036905) [(29,1100,3056),(30,1065,3005),(31,1031,2956),(32,1000,2909),(33,971,2865),(34,943,2823),(35,917,2782)] i29
set_option maxRecDepth 200000 in
def i46 : CI 46 (8731,1123754058) := advI 36 46 (6925,906036905) (8731,1123754058) [(36,892,2743),(37,869,2706),(38,864,2670),(39,864,2635),(40,864,2602),(41,864,2570),(42,864,2539),(43,864,2510),(44,864,2481),(45,864,2453)] i36
set_option maxRecDepth 200000 in
def i68 : CI 68 (12585,1426988983) := advI 46 68 (8731,1123754058) (12585,1426988983) [(46,864,2427),(47,864,2401),(48,864,2375),(49,864,2351),(50,864,2327),(51,864,2304),(52,864,2282),(53,864,2261),(54,864,2239),(55,864,2219),(56,864,2199),(57,864,2180),(58,864,2161),(59,864,2142),(60,864,2125),(61,864,2107),(62,864,2090),(63,864,2073),(64,864,2057),(65,864,2041),(66,864,2026),(67,864,2010)] i46
set_option maxRecDepth 200000 in
def i116 : CI 116 (20666,1745999263) := advI 68 116 (12585,1426988983) (20666,1745999263) [(68,864,1996),(69,864,1981),(70,864,1967),(71,864,1953),(72,864,1939),(73,864,1926),(74,864,1913),(75,864,1900),(76,864,1888),(77,864,1875),(78,864,1863),(79,864,1851),(80,864,1840),(81,864,1828),(82,864,1817),(83,864,1806),(84,864,1795),(85,864,1785),(86,864,1774),(87,864,1764),(88,864,1754),(89,864,1744),(90,864,1734),(91,864,1725),(92,864,1716),(93,864,1706),(94,864,1697),(95,864,1688),(96,864,1679),(97,864,1671),(98,864,1662),(99,864,1654),(100,864,1645),(101,864,1637),(102,864,1629),(103,864,1621),(104,864,1613),(105,864,1606),(106,864,1598),(107,864,1591),(108,864,1583),(109,864,1576),(110,864,1569),(111,864,1562),(112,864,1555),(113,864,1548),(114,864,1541),(115,864,1534)] i68
set_option maxRecDepth 200000 in
def i164 : CI 164 (28509,1889831756) := advI 116 164 (20666,1745999263) (28509,1889831756) [(116,864,1528),(117,864,1521),(118,864,1515),(119,864,1508),(120,864,1502),(121,864,1496),(122,864,1490),(123,864,1484),(124,864,1478),(125,864,1472),(126,864,1466),(127,864,1460),(128,864,1454),(129,864,1449),(130,864,1443),(131,864,1437),(132,864,1432),(133,864,1427),(134,864,1421),(135,864,1416),(136,864,1411),(137,864,1406),(138,864,1401),(139,864,1395),(140,864,1390),(141,864,1386),(142,864,1381),(143,864,1376),(144,864,1371),(145,864,1366),(146,864,1362),(147,864,1357),(148,864,1352),(149,864,1348),(150,864,1343),(151,864,1339),(152,864,1334),(153,864,1330),(154,864,1326),(155,864,1321),(156,864,1317),(157,864,1313),(158,864,1309),(159,864,1305),(160,864,1301),(161,864,1297),(162,864,1293),(163,864,1289)] i116
set_option maxRecDepth 200000 in
def i212 : CI 212 (36137,1964829268) := advI 164 212 (28509,1889831756) (36137,1964829268) [(164,864,1285),(165,864,1281),(166,864,1277),(167,864,1273),(168,864,1269),(169,864,1265),(170,864,1262),(171,864,1258),(172,864,1254),(173,864,1251),(174,864,1247),(175,864,1244),(176,864,1240),(177,864,1237),(178,864,1233),(179,864,1230),(180,864,1226),(181,864,1223),(182,864,1219),(183,864,1216),(184,864,1213),(185,864,1209),(186,864,1206),(187,864,1203),(188,864,1200),(189,864,1197),(190,864,1193),(191,864,1190),(192,864,1187),(193,864,1184),(194,864,1181),(195,864,1178),(196,864,1175),(197,864,1172),(198,864,1169),(199,864,1166),(200,864,1163),(201,864,1160),(202,864,1157),(203,864,1155),(204,864,1152),(205,864,1149),(206,864,1146),(207,864,1143),(208,864,1141),(209,864,1138),(210,864,1135),(211,864,1132)] i164
set_option maxRecDepth 200000 in
def i260 : CI 260 (43655,2003114221) := advI 212 260 (36137,1964829268) (43655,2003114221) [(212,864,1130),(213,864,1127),(214,864,1124),(215,864,1122),(216,864,1119),(217,864,1117),(218,864,1114),(219,864,1112),(220,864,1109),(221,864,1107),(222,864,1104),(223,864,1102),(224,864,1099),(225,864,1097),(226,864,1094),(227,864,1092),(228,864,1089),(229,864,1087),(230,864,1085),(231,864,1082),(232,864,1080),(233,864,1078),(234,864,1075),(235,864,1073),(236,864,1071),(237,864,1068),(238,864,1066),(239,864,1064),(240,864,1062),(241,864,1060),(242,864,1057),(243,864,1055),(244,864,1053),(245,864,1051),(246,864,1049),(247,864,1047),(248,864,1044),(249,864,1042),(250,864,1040),(251,864,1038),(252,864,1036),(253,864,1034),(254,864,1032),(255,864,1030),(256,864,1028),(257,864,1026),(258,864,1024),(259,864,1022)] i212
set_option maxRecDepth 200000 in
def i308 : CI 308 (51036,2021334137) := advI 260 308 (43655,2003114221) (51036,2021334137) [(260,864,1020),(261,864,1018),(262,864,1016),(263,864,1014),(264,864,1012),(265,864,1010),(266,864,1008),(267,864,1007),(268,864,1005),(269,864,1003),(270,864,1001),(271,864,999),(272,864,997),(273,864,995),(274,864,994),(275,864,992),(276,864,990),(277,864,988),(278,864,986),(279,864,985),(280,864,983),(281,864,981),(282,864,979),(283,864,978),(284,864,976),(285,864,974),(286,864,973),(287,864,971),(288,864,969),(289,864,967),(290,864,966),(291,864,964),(292,864,962),(293,864,961),(294,864,959),(295,864,958),(296,864,956),(297,864,954),(298,864,953),(299,864,951),(300,864,950),(301,864,948),(302,864,946),(303,864,945),(304,864,943),(305,864,942),(306,864,940),(307,864,939)] i260
set_option maxRecDepth 200000 in
def i356 : CI 356 (58364,2025711957) := advI 308 356 (51036,2021334137) (58364,2025711957) [(308,864,937),(309,864,936),(310,864,934),(311,864,933),(312,864,931),(313,864,930),(314,864,928),(315,864,927),(316,864,925),(317,864,924),(318,864,922),(319,864,921),(320,864,919),(321,864,918),(322,864,917),(323,864,915),(324,864,914),(325,864,912),(326,864,911),(327,864,909),(328,864,908),(329,864,907),(330,864,905),(331,864,904),(332,864,903),(333,864,901),(334,864,900),(335,864,899),(336,864,897),(337,864,896),(338,864,895),(339,864,893),(340,864,892),(341,864,891),(342,864,889),(343,864,888),(344,864,887),(345,864,885),(346,864,884),(347,864,883),(348,864,882),(349,864,880),(350,864,879),(351,864,878),(352,864,877),(353,864,875),(354,864,874),(355,864,873)] i308
set_option maxRecDepth 200000 in
def i364 : CI 364 (59550,2025711957) := advI 356 364 (58364,2025711957) (59550,2025711957) [(356,864,872),(357,864,870),(358,864,869),(359,864,868),(360,864,867),(361,864,866),(362,864,864),(363,864,863)] i356
set_option maxRecDepth 100000 in
theorem cardS : (Sset 864 8218).card = 879 := card_S (a' := 863) (A := 150) (B := 1029) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 864 8218, Inner r (8218 + 1) 8218 555157672301) % 70368744177663 = 70366751394218 := by
  have hU := QI_final i364 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 555157672301 / r / p ≤ 555157672301 / 864 / 864 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (555157672301 / r / p + 1) / 2 ≤ 371842 := by
      have h2 : 555157672301 / 864 / 864 = 743684 := by decide
      omega
    omega)
  have hc := catI (x := 555157672301) (y := 8218) (Re := 864) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 879 357 1029
  have hU' := (Int.natCast_modEq_iff (n := 70368744177663)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 879, (k : ℤ) * ((k : ℤ) + 357 + 1 - 1029)) = Q at hc hq
  generalize (∑ r ∈ Sset 864 8218, ∑ p ∈ Pset r 8218, (Fc 2400 (tt 555157672301 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
def PLm : ℕ := W844Large4.PLm % 2^8219
def NLm : ℕ := W844Large4.NLm % 2^8219
def RLm : ℕ := 2 * ((2^8218 - 1) / 3)
def MLm : List ℕ := W844Large4.MLm.take 149
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 8218 89 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 8218 89 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 8218 3 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 8218) 864 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 555157672301 8218 A S 46 W 8 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 555157672301 8218 864 89 46 8 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 555157672301 8218 864 89 46 8 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 555157672301 8218 864 89 46 8 A S W) (run 555157672301 8218 864 89 46 8 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 555157672301 8218 864 89 a ≡ v [ZMOD 70368744177663]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 46*2^W) (he : runL S W n a % 70368744177663 = c)
    (hq : QM a b) (hd : (b+c)%70368744177663 = d) : QM (a+n*S) d := by
  have h := chain (x := 555157672301) (Re := 864) (s := 89) (V := 8)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^46 ≡ 1 [MOD 70368744177663]) n a
  have hh : run 555157672301 8218 864 89 46 8 S W n a ≡ c [ZMOD 70368744177663] :=
    (Int.mod_modEq _ _).symm.trans (show run 555157672301 8218 864 89 46 8 S W n a % 70368744177663 ≡ c [ZMOD 70368744177663] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM {a : ℕ} (S W n : ℕ) {b d : ℤ} (c : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m49152 : QM 49152 70367391691251 := advM 4096 7 12 70367391691251 m0
def m53248 : QM 53248 70367286875187 := advM 4096 7 1 70368639361599 m49152
def m57344 : QM 57344 70367184975096 := advM 4096 7 1 70368642277572 m53248
def m61440 : QM 61440 70367082831097 := advM 4096 7 1 70368642033664 m57344
def m65536 : QM 65536 70366983525041 := advM 4096 7 1 70368644871607 m61440
def m69632 : QM 69632 70366886166657 := advM 4096 7 1 70368646819279 m65536
def m73728 : QM 73728 70366790098624 := advM 4096 7 1 70368648109630 m69632
def m77824 : QM 77824 70366694846353 := advM 4096 7 1 70368648925392 m73728
def m81920 : QM 81920 70366603206783 := advM 4096 7 1 70368652538093 m77824
def m86016 : QM 86016 70366512866190 := advM 4096 7 1 70368653837070 m81920
def m90112 : QM 90112 70366422606021 := advM 4096 7 1 70368653917494 m86016
def m94208 : QM 94208 70366334352040 := advM 4096 7 1 70368655923682 m90112
def m102400 : QM 102400 70366162880043 := advM 4096 7 2 70368572705666 m94208
def m110592 : QM 110592 70365995008712 := advM 4096 7 2 70368576306332 m102400
def m118784 : QM 118784 70365833684571 := advM 4096 7 2 70368582853522 m110592
def m126976 : QM 126976 70365674653853 := advM 4096 7 2 70368585146945 m118784
def m135168 : QM 135168 70365520901167 := advM 4096 7 2 70368590424977 m126976
def m143360 : QM 143360 70365371022760 := advM 4096 7 2 70368594299256 m135168
def m155648 : QM 155648 70365155032102 := advM 4096 7 3 70368528187005 m143360
def m167936 : QM 167936 70364943549015 := advM 4096 7 3 70368532694576 m155648
def m180224 : QM 180224 70364740767706 := advM 4096 7 3 70368541396354 m167936
def m196608 : QM 196608 70364481208963 := advM 4096 7 4 70368484618920 m180224
def m212992 : QM 212992 70364232749240 := advM 4096 7 4 70368495717940 m196608
def m229376 : QM 229376 70363993530680 := advM 4096 7 4 70368504959103 m212992
def m249856 : QM 249856 70363706498797 := advM 4096 7 5 70368457145780 m229376
def m274432 : QM 274432 70363379976705 := advM 4096 7 6 70368417655571 m249856
def m303104 : QM 303104 70363019827380 := advM 4096 7 7 70368384028338 m274432
def m335872 : QM 335872 70362632270929 := advM 4096 7 8 70368356621212 m303104
def m372736 : QM 372736 70362223502039 := advM 4096 7 9 70368335408773 m335872
def m417792 : QM 417792 70361757646946 := advM 4096 7 11 70368278322570 m372736
def m471040 : QM 471040 70361248777319 := advM 4096 7 13 70368235308036 m417792
def m536576 : QM 536576 70360675292450 := advM 4096 7 16 70368170692794 m471040
def m618496 : QM 618496 70360023867018 := advM 4096 7 20 70368092752231 m536576
def m724992 : QM 724992 70359265748453 := advM 4096 7 26 70367986059098 m618496
def m856064 : QM 856064 70358440544912 := advM 4096 7 32 70367918974122 m724992
def m987136 : QM 987136 70357709196025 := advM 4096 7 32 70368012828776 m856064
def m1048576 : QM 1048576 70357393185882 := advM 4096 7 15 70368428167520 m987136
def m1294336 : QM 1294336 70356265311684 := advM 16384 9 15 70367616303465 m1048576
def m1654784 : QM 1654784 70354906835609 := advM 16384 9 22 70367385701588 m1294336
def m2179072 : QM 2179072 70353346690712 := advM 16384 9 32 70367184032766 m1654784
def m2703360 : QM 2703360 70352117565537 := advM 16384 9 32 70367515052488 m2179072
def m3227648 : QM 3227648 70351111462731 := advM 16384 9 32 70367738074857 m2703360
def m3751936 : QM 3751936 70350263400269 := advM 16384 9 32 70367896115201 m3227648
def m4276224 : QM 4276224 70349531819618 := advM 16384 9 32 70368012597012 m3751936
def m4800512 : QM 4800512 70348894178387 := advM 16384 9 32 70368106536432 m4276224
def m5324800 : QM 5324800 70348328824934 := advM 16384 9 32 70368178824210 m4800512
def m5849088 : QM 5849088 70347822706613 := advM 16384 9 32 70368238059342 m5324800
def m6373376 : QM 6373376 70347367579311 := advM 16384 9 32 70368289050361 m5849088
def m6897664 : QM 6897664 70346955086567 := advM 16384 9 32 70368331684919 m6373376
def m7421952 : QM 7421952 70346579277829 := advM 16384 9 32 70368368368925 m6897664
def m7946240 : QM 7946240 70346235140896 := advM 16384 9 32 70368400040730 m7421952
def m8388608 : QM 8388608 70345966852108 := advM 16384 9 27 70368475888875 m7946240
def m10485760 : QM 10485760 70344907184684 := advM 65536 11 32 70367684510239 m8388608
def m12582912 : QM 12582912 70344114360570 := advM 65536 11 32 70367951353549 m10485760
def m14680064 : QM 14680064 70343502227672 := advM 65536 11 32 70368132044765 m12582912
def m16777216 : QM 16777216 70343028866383 := advM 65536 11 32 70368270816374 m14680064
def m18874368 : QM 18874368 70342659933330 := advM 65536 11 32 70368375244610 m16777216
def m20971520 : QM 20971520 70342373778286 := advM 65536 11 32 70368458022619 m18874368
def m23068672 : QM 23068672 70342154207271 := advM 65536 11 32 70368524606648 m20971520
def m25165824 : QM 25165824 70341987451600 := advM 65536 11 32 70368577421992 m23068672
def m27262976 : QM 27262976 70341870212140 := advM 65536 11 32 70368626938203 m25165824
def m29360128 : QM 29360128 70341793388708 := advM 65536 11 32 70368667354231 m27262976
def m31457280 : QM 31457280 70341748366434 := advM 65536 11 32 70368699155389 m29360128
def m33554432 : QM 33554432 70341731741772 := advM 65536 11 32 70368727553001 m31457280
def m33816576 : QM 33816576 70341731602074 := advM 262144 13 1 70368744037965 m33554432
theorem middle : mid 555157672301 8218 864 % 70368744177663 = 70341731602074 := by
  have h := finish (x := 555157672301) (y := 8218) (Re := 864) (s := 89) (d := 15) (A := 33816576) (M := 70368744177663)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m33816576
theorem spec_res : Spec (8218+1) 8218 555157672301 % 70368744177663 = 70335463136974 := by
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (8218+1) 8218 555157672301) ≡ (-4275681655 : ℤ) [ZMOD 70368744177663] :=
    (small (fun r => H2Lmo.Inner r (8218+1) 8218 555157672301)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ (-4275681655 : ℤ) [ZMOD 70368744177663])
      (h2 : b % 70368744177663 = 70341731602074) (h3 : c % 70368744177663 = 70366751394218) :
      (a+b+c) % 70368744177663 = 70335463136974 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 555157672301) (y := 8218) (Re := 864) (by decide) (by decide)]
  exact combine _ _ _ hsm middle catI_res
theorem endpoint : Nat.primeCounting 555157672301 = 21351698638 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  have hb : Nat.primeCounting 555157672301 ≤ 555157672301+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
end W844T6
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H4
  rw [W844T4.endpoint, W844T5.endpoint, W844T6.endpoint, W844Large3.endpoint, W844Large4.endpoint]
  decide
