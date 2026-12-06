import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
Credit: @tharunekam computed the absolute prime-count certificates.
The segmented sieve and modular identities are due to @tushargupta-hy
(#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
for the counterexample found by Khai-Hoan Nguyen-Dang.
-/

namespace W844MiddleSlice4_1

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
end H2Phi
end

section
open Finset ArithmeticFunction
open H2Phi
namespace H2Lmo
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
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
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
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
end H2Middle
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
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
end H2P2
end

section
open Finset
open H2Enum H2Glue H2P2 H2SegT
namespace H2EasyI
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
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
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
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
end H2MiddleSweep
end

section
open H2TargetOrd
namespace W844Order
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)

def primeChunk0 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671]
def primeChunk1 : List ℕ := [3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161]
def primeChunk2 : List ℕ := [8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907]
def primeChunk3 : List ℕ := [12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863]
def primeChunk4 : List ℕ := [17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943]
def primeChunk5 : List ℕ := [22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181]
def primeChunk6 : List ℕ := [28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]

def primeRoster : List ℕ := primeChunk0 ++ primeChunk1 ++ primeChunk2 ++ primeChunk3 ++ primeChunk4 ++ primeChunk5 ++ primeChunk6
set_option maxRecDepth 200000 in
private noncomputable def rosterSeal : PLift (primes 31110 = primeRoster) := ⟨by decide +kernel⟩
theorem roster_eq : primes 31110 = primeRoster := rosterSeal.down
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by
  rw [roster_eq]
  decide +kernel
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end W844Order
end

section
open W844Order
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
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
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
open W844Order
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
end H2MiddlePrune
end

section
open W844Order
open Finset H2Lmo H2EasyI
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
end H2Finish
end

section
open W844Order
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2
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
   (16382,14,11,16383), (16384,16,10,65535), (32768,16,11,65535),
   (65534,16,12,65535), (65536,17,12,131071), (131072,18,13,262143),
   (262144,19,14,524287), (524286,19,15,524287)]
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
end H1P2E
end

section
open W844Order
open Finset H2Lmo H2Middle H2MiddleRange H2MiddleTotal H2MiddleSweep H2MiddlePrune H2MiddleChain
open H2SegT H2Phi H2Masks H2Enum H2Seg H2Demo H2Pop H2EasyI H2TargetOrd H2Glue H2Count
namespace W844MiddleExact
noncomputable def chunkExact (T u : ℕ) : ℕ :=
  Bool.rec (H1P2E.ecnt (Nat.mod T (Nat.pow 2 u)) u) 0 (Nat.beq u 0)
theorem chunkExact_spec {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (hS : S ≤ 524286) :
    Fc r (A+u) ≡ Fc r A + chunkExact T u [MOD 0] := by
  have he : cntBits (T % 2^u) u = ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hj, _, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩
    · rintro ⟨hj, hs⟩; exact ⟨hj, hj, (ht j (by omega)).mpr hs⟩
  have hc : Fc r (A+u) = Fc r A + ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  apply Nat.ModEq.add_left
  unfold chunkExact
  cases hb : Nat.beq u 0 with
  | true =>
    have : u = 0 := Nat.eq_of_beq_eq_true hb
    subst u
    simp [Nat.ModEq]
  | false =>
    have e := H1P2E.ecnt_spec (u := T % 2^u) (l := u) (N := u)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (hu.trans hS) le_rfl
    show _ ≡ H1P2E.ecnt (T % 2^u) u [MOD 0]
    rw [e,he]
theorem chunkExact_zero (T : ℕ) : chunkExact T 0 = 0 := rfl
theorem chunkExact_clip {T A S r : ℕ} (ht : Matches T A S r) (hS : S ≤ 524286) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunkExact T (clip A S t) [MOD 0] := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le],
      chunkExact_zero, Nat.add_zero]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunkExact_spec ht (min_le_left ..) hS
noncomputable def cutCountE (B a b : ℕ) :=
  H1P2E.ecnt (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)
theorem cutCountE_ok {B a b : ℕ} (hb : b - a ≤ 524286) : cutCountE B a b = (bits B a b).card := by
  unfold cutCountE
  show H1P2E.ecnt ((B >>> a) % 2^(b-a)) (b-a) = _
  rw [H1P2E.ecnt_spec (N := b - a) (Nat.mod_lt _ (Nat.two_pow_pos _)) hb le_rfl]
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
noncomputable def pieceExact (T B w a b A S : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountE B a u) (chunkExact T S))
    (lsum (fun n => chunkExact T (Nat.sub (target w n) A)) (ivalA B u v))
theorem pieceExact_ok {T B w a b A S k : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ 524286) (hS : S ≤ 524286) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + pieceExact T B w a b A S [MOD 0] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunkExact T (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD 0] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunkExact_clip ht hS _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunkExact T S := by
    trans ∑ _n ∈ bits B a u, chunkExact T S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunkExact T _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunkExact T _ = _
    rw [hz, chunkExact_zero]
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunkExact T (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunkExact T (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunkExact T _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  rw [cutCountE_ok (B := B) (a := a) (b := u) (by omega)]
  exact Nat.ModEq.refl _
noncomputable def incrementExact (x y r A S T P N R : ℕ) : ℤ :=
  (pieceExact T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
   pieceExact T (N &&& R) (x/r) (y/r+1) (y+1) A S
theorem level_stepExact {x y r A S T P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ 524286) (hS : S ≤ 524286) :
    level x y r (A+S) P N R ≡ level x y r A P N R + incrementExact x y r A S T P N R [ZMOD 0] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := pieceExact_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, incrementExact, signTotal] <;> ring
noncomputable def sweepExact (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then incrementExact x y p A S T P N R' else 0
    val + sweepExact x y A S P N ps (clr A T p (depthOf S p) S) R'
theorem sweep_stepExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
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
    have hs' := level_stepExact (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS
    simp only [total, List.map_cons, List.sum_cons, sweepExact] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (0:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
noncomputable def fastSweepExact (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementExact x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_okExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweepExact x y A S P N ps T (prior y a PL) ≡
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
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
      have hsw := sweep_stepExact (P := P) (N := N) (x := x) hPL hb hy hS (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweepExact, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
noncomputable def blockValueExact (x y Re s A S : ℕ) : ℤ :=
  fastSweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def runExact (x y Re s S : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueExact x y Re s a S) (ih (Nat.add a S))) n A
theorem chainExact {x y Re s S : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1)
    (hS : S ≤ 524286) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + runExact x y Re s S n A [ZMOD 0] := by
  induction n generalizing A with
  | zero => simp [runExact, Int.ModEq]
  | succ n ih =>
    have hPL := primes_ok hy0 hy1
    have h := sweep_stepExact (x := x) (A := A) (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl
      (covers hPL hsort hRe) (initial A S)
    have hf : blockValueExact x y Re s A S ≡ sweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
        (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y)) [ZMOD 0] :=
      fast_okExact (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' : state x y Re s (A+S) ≡ state x y Re s A + blockValueExact x y Re s A S [ZMOD 0] :=
      h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValueExact x y Re s A S + runExact x y Re s S n (A+S)) [ZMOD 0]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end W844MiddleExact
end

section
open W844Order
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace W844Large4
def PLm : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NLm : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RLm : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
private theorem xorFold_append (l r : List (ℕ × ℕ)) (z : ℕ) :
    H2Small.xorFold (l ++ r) z = H2Small.xorFold r (H2Small.xorFold l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons e t ih => exact ih _

private noncomputable def parityRun (xs : List ℕ) (z : ℕ) : ℕ :=
  H2Small.xorFold (H2Masks.lmap (H2Masks.mEntry 31111) xs) z

private theorem parityRun_append (a b : List ℕ) (z : ℕ) :
    parityRun (a ++ b) z = parityRun b (parityRun a z) := by
  simp only [parityRun, H2Masks.lmap_eq, List.map_append, xorFold_append]

private def parityValue0 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000000080008000040000200200018000040c220008500008020120003204000080080004604000210020030a800008001400410000020010001820000880000005040080200000410080042800000440140002000800100202008000001c004000202008010109202c0000005401002240850214089020c081224008142060c002050950a14a8100044a3230428100041830204001060e0c100000a16604090220488902040850200083220508082041a1820418142040a5260408152040898a040817604081d08408923040810080089024408102a428912144c10205081020008182060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040810206089070d0800a04481028408342040812294491020408108140810604481c04048103040a10284065034408102040110215001020c88300000010216481408418102048890204401020e0810380081024404142260d102900a1028009183000912204083028600302049a0000408182040a34605181020c0811004aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a846830200081325428102860910624881000c28100804a002440820064a01022408013040c10a480810a020020a0c481c20528002048810a041890a8429502041218324880020c0c102066010284c83021208986040840234983024c8844684082460408046058816724481222c0852b040000622280a02c088030c8a102840c1422408500242ad02344000f4f2a113028006214080024c18986650912a814c142001800a14e813085019c2220e3821c0a102460340604002100c2a112440836202185824c09d462489140840c024811872a0441928271808a000c35116088c364a850b044010646a8052248006040a8286248b40a280a102862c111951000804c82220508180004015b531888204021021c04306044a210c48a142060980608a8006a42d306850c001141a88a0c5886605888820082290142c1024c2a10714b090405a811a95c10424680410640c5028409841d4041800c18108406a123293219049189231488042440a1030528706620a1124c521420e288020d1a444240ec03840c900401800200c263a0d080a220483a0540e908540b923440001684e8002288812616408000e2864a200d8420409100241841a484212615800c2000830210a9922c05a4078502196040811210c8002882a482080af24a407102801a180500830a0049022a5388028828fa61218b2a400e8130d00186804046704d91028f088020a023882201196424cc23400a10b06418a0a40c186004860a3008d9a482a18106008a210a84124488506a788200058a780201a102808d300048808c05203330249189000a20210088024e6b0022408d20002200a80080422688c824a2852e30092a3a0081140298162b22816717000801828303145811246100424081136846815a840a05280249229a4100b009a0c0ec0980092d806f249a5b848089e6120314b24be4900d0a917924b31200b84200c882264c6944b0982292694c1a6146b7cb20025800d2e92235693c104da5b80b2d062824726a40b3005482c0221ac9907629acd2c022836a640147a08e6b8412000ed001a292614411c52ca209f01a6b20a85d00c90322867825b24384d3430c9063a06383089b81ac5a8234966a043609a1b1062c82a116920610b8f000d4f822124b22627fa1804c20066804920ee49a5946c2aca61cc13490482011552c8260a710ca0011290112e366d0c294a80864104d413a9922170b320a092412c824c44524380b4c52202f827921974b401a21201a8804844121a2798701016e8229201203359a0c0cc4c907b24566a283f53a4928c429a4522385ba52228040069a0034b249bc04000cc3494482c7a41a591402ba42eb15203225a4c254258a03049109208a5982108a66100027a449368a08209261600b426282cc451009b386410ba04d80044104a26b14aa4b285e60a0d2c804876866ba8be0204d0c806966505b28882f32e2842282813c0b09a5c2659c96e9468ccb214ac93986096c801114a0022690842f8a0020900a2098513002c106b2e8718a0b640e402cc24b25f05c0282c066808c26982820d211a0b0c86e806d400083b40a2b65d0c0a622086410cb25d1491c032d2d884a80184304c28d048a482cd0c084c0c944aa6040304a030a030286d52e234884a1189480ef2c7260350aa3208bd11090856a8245240003b020590cc205a8830b4016c18412a934c060493028a122812a31e105820e248a4820c809203c0986b3990194030c1688200081248be140168c368c017a8868acb6102c033863a14c18980b0422c02600530670086502252880ea34b6604c821c8485cc0612109da249a8054ca45668042321409c8404df2004062100a248c051c038bb8921821a2202380483d9020040202a048142220d066042924a8487414042f00f3804142088cea204a49a20421248818a002592596b6269200280f0928c04090934240224504002a3000a80c464380821872a0800706103602688d531808672565904000c8882504ac0e8200282188840a440ea24a0092680408112880482293cc852043a4204369900c840b024008580090c80226203ca248a4b0102e1c41418040b21c2a04045042a36800a048110a232c8ee804470a300b098290081e12c8042260049a5a00b2604402a7002a980008486cc241c9a000c480442c232234064430587804c203040444058ad80c82cc0ce28c247b0226924024ca8681160824a2098425482c92ea04024300202828505932822144a84c25300a371204240000ae88004490810a8440261200ac8060a0e290668044050a093483d826525ab2800500922c2d9a61a4a659288a5880f1e00640c5042888b48c0d4e622982022a421e80059ac00680788af258e023431c80ec21128820884125cac9aa3100a412cca38a0e14164908a25b20816063020d67000320a0e1a9917804ba6a22d0cc01020a388a0b0e02c884020846d8cd299200b41cf2a8ca1920c1c90498dc2006092480612cd23aa4a04944ab0c2512c23642648ca258c493480a128d21ca443488410e02d186820060327c808aca52806b0c122a04ab1862964b250c400420038c8a182cb32062128b0482422696c822ca5920a2406422c08e080374856b263240a4b34974820c25920a0882210850e0a4a00865184501084f22924f2ce02824ab4048900801026b340e4928b09906250136a340209a422cb44024d248841248e0d25706486e2826612cc021a496a0661242348e4a0080c00ac24a810249a710403489a834144b0aca18ccb0cb6693c801884a05162ca0527524a24e6ac8dc2c8ad302822824d24860a2487082e60c9a4c140e5b0542c92620402228c8a0b05a3e10010cc242a0e25800324d228a0be43459aa80680c60492e920b6592203486690ec0420492cba212cd851a6a93042920cc4d00a6342682cc0e9302e48269a29248a0b24b2002dca602c92645392ae04828b2836602cc84876800bc4130824b80304864f8ca059ac96c9e4c2c525a20ba2836964d62944a308771846000a08248e8109d248808a496a00f860ca4e040c4908b28906b141079248809a4ca6124900c50ba42b48468a483488492484eaac940828922aa6806a0412202182e8ac8054242008e6b2490c8a0a2412c308d25064e0c98013c931af09a4004b20c0602c214b0690880cda5106926886a24226b2c42a825c008a4034096d2e6a4ca692482202c0a4030a2c914b0c3649a0aa096642c0238e49a4e049208809ac920c6690c668805914b2a92aca690002488652ca34106320022b049a422c22c16296c000a20a2002292492cca6a24b06da8104820b269e392c826021e24006d468611a410482491c82cba680892cb29d849a440ca2696dc24340ba4026904926084a6cb22800a0548cb2092493c24c82ea04466a0e81488c2242a71e8d2d98ea7003692cca084220e50512c82eaa1e0090c901926924226a24aac8158ceda202092ea041b48acd6cc2a5242a582686a9a400cba52f4220a08ce480226d96412c824ea08b1867926080a20ba42a69bf0048acb868029289a49aca3586c10eda0800aa79e692cf2c1b0225c06f6c08f024d2592e9acc03ae0aa1c2ab8cd261a1b340321a8806eccb2282282482c860424c2912b82d094a20aa6e28c2c9a6a22876a2e8059a4a3cb12d2c0063a1324cee93cd06aa0838a26989140966b2696090d325c24a2080f0348c48802aca8411c8285a6864926e2c8a708c84c924b2c827820ba1a26c2862a9a4a160a6b24d042aca2604696ae00ca4230067fdb5d1dd1d75ce1461978433f615636d1ff8de137d4f3e35454fd1ff5d718d9e53db0741e336df95147d037c37d691594f5f53dffd19d719f1d21c73c513399f3755419efd7d4df5b7d476c5bcf56fdde1d13c7dc33d31f21f51ef847fcdde61f37d55b62d71f71d79577d3a5e3775dc345915dcd3661477e599d2d51f59577479961ff5f758f2879d77511761773dd99595f9e73d73cfde70d71e51413c7b131d71c61dbfc79971571f51d23a70fd1cb777dc93c59961fddee1d37871872cb3d43d714fdc519b9647413e793755d4e71f7bd5a9515f1e11d3b57d859cf3f74433e7ddedde0d71833c49e51ef1bd0543c7dc72db5e63f73cf1955ce9c63c355d9b555f5f61d6b5ebd31cf0c755e3058d7cc73b31437e799505a1edc47167d9717f5ef1d31861c77cb1f417739d9f501f1c52530479b71ff0e45d5fc79601fc4f794f3c7b9784f3f61131678c70cf567de32c39d655e1de1477d79c235f8e41f774eda50df9663c0bc60251db0f7143c95b9714f9cd0da3459871cd27305d3e695f0975379c77d385f17b5fd1d32d79c7bde1b65675cf8141df9e67d174199514f1f7902b479c70d74f79543e5901dc43e30537ad4df14f0f49e33c7d159ff5ff5d63d78806df1561f33ce9dd117de505a3c6dc61cf1ff5918d6bc75cc9f749a7c79849ef3a5157376bdf4df11ec533d39d51e75e70d7e4698735f5e41f336fc9419e877371047bf70d43f7196ff7bc49cf0f41dd345dd79ce5732573e784e4dd1d79cb2dc1d51ee1fe0d4347885bdb5f65412ce9e55ec9562577468f75df9f71c7ad6f9504f1150dc24711eccd6e71567e7ddb1dc1e51c7187c870ffccf1dfac39654c31fe0e67cd9950cf965353343de73d61720d29d7a165de4ff0df2c69859cf3f704236f8860f5036c413c69473fddff14478798634b1f50330cdcd439ede7fd53c796e1c51c71f7a949d50d73d645f3479979df37354726715f4ce1e68d63c30d515b4ef1df3d7dcf3df5761f03ff94449dce13d36cede795e5e7016ac76d30df0d61cf3c29375df7f6047fe59de25d1859472c7d170ee56e7d21878c63ddaf65f72cd0f71da9ed3421d7c941df035797ac63451df3f75c26c78d7b47277153366ddf0ce1f7dc33c72854fd1ef1531d59c73ee1710f43cbdd51dff677d13479f518c5f58c77d7a921dd0e51fb3471978ce3630d73d694c4ef0ff9c37c69960fe5df1d27875e7bd70e65652de9175989671d37c58a455f1f50d30ded8307f14715d2c7a9598d4d63d72c0bdf0c61b61863e3dc70d746f1d53c79055dc1360f29c794400f1e53d32ce9d51db0564c59e7f1455c1f61573c699795f3f10423578b709f9f71c51c79964dd5ff1f02c70ce0db1c6153346f855d61667c23c789f0ed1e71136d51f11de1f5c573c5c860df0e3d552a79a54dc1d71c25c49d59475cd1c736690739a5f76407cf8555dd0e61d31d59f71462f61d63578d315a0f71df3d49071c71f70476859d40df9b51d32521c71ee7765d31471c73dd6761e32c59951161d73e63d78f40df577d95bd7b5545d1fb1c67e70c51cf9f1156067ddf0dc572ec630787758d4f71476c4b873531e6072bcf9863ff1a71513cf9774cc1f40c15c78d31cf0c55d73d6c979cf5974543c79df4db5e79c74c494704f7f51d3bc7c841cb0e65d30ca91755d0e62da3e78d745f1c71172d6dc31df3f714f3d78065cd6f13537c614f05f1b496634f88719f4760d728694f7ce1f61963e78942474ed1532c5df61d71650443c33d665d3e71cb5d79dd14a9f71423e78960dd0777473d79965fe5f71df1d58c40df0771d764e0d58df9e70d47e78871dd1771937d5bd79cfdf40de267d951c71575072c6d5b4ce5f68c77c31d31ff1ee1574065071ce1fe1f43c7c471ddcc73c36c49b71564f7452357c8f5de1671fd7c499718c3f74533e7d9645e0e7dc32c2dc57fe546555bd7a070c38765d72cc9cd10e1d56d17465960df5777c55d6bd31dd5d70ee7cfd9744f3d6457a669d54de1f7454783ca758d5effd3286d9454e1740df1478f459fce65d16479751df1d51837cd4c71c70f715f6c6dd71ce7e64577e304c0cf0f79c73c4dd575f5f5591745cd24c70ce5f36c7dd5cf55672d33c48d61d71e75c3b4459315d1769c41c7897bcf1f25526f49dd44e1e51d21038df9f75f71516c7c075de1b61663c53d515bce65534c7f975ce177194e47d044dd5e79df7c4995dcf3e45573c7ad21df7f6145ee7dd65dd5ff5c55c5d861df5f47f7747dd758f1636c2747c6609d1f6197ed6dd72cf1ff05b2c74a41ce0b35d15c69075cf9f60c25c3d975cf4f54f77cedc73da5f68d43d599419d8e73f365559715f1e70d6df7bd55de0571c13e7d974cc2574523f588704d0f19c7657df75de5f74427878c45ff0f61c31c4dd151e1e64423c7dd67df144553bc695b5455f60d37c599779f4f115e2461e70dc5274a4707cd54cf4ff0d72855c51df1d41461e7d951d71777d13c3d955df1f74c6bd56f60df0451c33c6987dcf3736d37e7546cdf5971477c651511e5f41d476fdc57c70e65f30460157c41f7c531874f51470c71f3c579d70d79764ce7d7d144c12df0476f599f1f61d70c7347c560d7577557687d071d01c65d61cd9c45568c7dd70c75870de5d74161e77061de1f71555c2997d563e52571c799e7c74e6dc53ca5d31fe5fe5d65858056531f41778875f55c61475c61d75971d51d71d7ad49d41df1f71db575cd6d8f0d7d406c6d552d71975c27450874df0e55573c69c51d79d65e65c7d1c59d8e71035455f71465d7477d4649255f4671d56c65874c43f7047fc78d445508d1c72471975d74ff5571c70677c74de5db0c64951179f71d25c79965df1755d17d75c75431f60d34c7c96d472c45555e61df4ce13704c3d3dc51d57f7dd30c6ff744f1444761071c449f1477dbcc61450cc5764d67d56925571f71c31c6d975d41f24559a745f4d75f7dc74c51971cf1ff1c2747cd75db9971553c7cd50dc9e62d25c50fe04f1f55075d6dd73df5671d43c54525ef0c71f64c519d0d71f50c3357d554d34df1854e6507fcd1f66c41c5dd51df8c53d35f75b719e1f75815472d05c71f61d3fc618514e3d14d31572d60d50665c32c29de5ccdf71c66c79c67970d6d7715e5dd5de5c74f1146cd705d3f71d7ac71945d31ed0ce7645c64cf1775554d6a174df0d7d466c10c757e4c50d4e478c79d74d45f07df5c51940e75437c4cf25de1d64d7c570c64d715705e5c60175ce4d70d24c69dd44e0c50d25425575c64761f6487c041d115f4c71e49941d63c43d2047d871df3474da6d6c505960e71d62c6896c0f0c75570678cf5be113c455c70c71d6cd65d05c7dd77461d40c24ce5dc1d75475536d70343dc047446c847964c72f55521474979c61760416e60d64561976c72d4cd6d760c75d52065c65df0560d53c69171df5c70de4cd5d515f1d7856156ed61df1f60ce5d30065cd0f24576651d60464f5ec774685759e46e5c7586de44d62d60f38cd1941d71e54f26c70a71de0d77901c5c534d70f75de2d6db75c71f055768609f0df0654c12c6d871fc5df4d45c48963569e44d72435c51c70e7e542465560df5d70934d67da5d74e71d6127497dde6c70517c71d44ce1f7cd70d64955775d45df0461c77d21564580e65645c40e77c26c78d79df1d40d23467c61574371744c751d1c40c61577c48ce05e2f55826c65171f644f5d71d68447dd0c65f30c69f44968c50d3cc6c841de1535c60cf4171cd5d72d72c6c965475f14575d60965d40965c64469d75fd5d7152485dc756605c05214f7d70d48670d34c41d41cc0f74146d49531d50f78d47c5c1214e2454415d698e4560c78d4741c955454df556045d074160d44d446c96515e8710d25c647405c1d75d7b441c65d405704054e0865c7055555f4460605c1545467c24d714f07f5d30c6dc76584d40c76ee5d55dc1254f30c75dc05c1750d7c058151d50f51c15c66d54c41515551458d54551559cc2440b74f44561d67848c2f5d0e51d224dd445150476524d7cf61dc5775c64575525cf1740946d69867c45554542660564cf05dcc02c545705f0dd152747d747d20c64648645045969475d30c5dd755f3755d40d44961cf0e51dc745015dc5077c5344514605e0b50d47e45c61dc5d65d0055c0e5845f74d61c44955549676c14c7052156166454cc58d35d52f54c65c7c4404725f45146691f4d69550c50d5dd75d64d35d77544665480565f52469161570c75d1045c761ed157054540e541d40640d61464169c61f55155c614445e037dd7647c5755d5453d2704c460550d40f60dd1d555e0541c04e703715c0c6050454e575cf0754d85e45155441f71d724455fdd71164c26464875654575474c46461d01f65d63d551c5e40651d00c55d61dd577cd5b466474dd0e70dc7d649604e2d10570070764574554447c05975d61f17c60410075544b459500e1501901875116551f214d0194d05160175910b50166035021992550134248df5070f34c36859d7118419c87482c26156185cfc1461d04591550d22014d515c5b3484021c0655b1370d2302413d064114855a10564970f75464055d75934135d205e8466141d2014142570045840492787cd71181a7495ec47165524751d9522d9610e067454442cd30163471844814955bc4595074e4d5019d1d00d4590d554560c56d06810421481975d26c10d4dd01770835420925680774055d205605e0d0c867008d3742137156580c457154b14b10035555d89450926c559219c0d3094c137d659113b0843538121913351154859324100c749e6404935570c14962428465550224d10485c655e04461210155391e1524d6526dd65cd0140dd5c65175c20b44134622561da141d846144d15405591d2c138415120901942845965d915168008187315e1555d5490cc61d11b5194707092d910434516948615130354c43066d301019d59404408651c0f44d6195550755401291583cd615e1131d64484d20930330d5d43012d541155476600964925d5493206dd2098415194641d435d60555f02009445440036d14d5c421da1535545c011619143209e5a64145012754dd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck0 : PLift (parityRun W844Order.primeChunk0 0 = parityValue0) := ⟨by decide +kernel⟩
private def parityValue1 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a41a5914023a40eb1520322424c214218a02009109208a5982100a62100027a449368a08209220600b006282cc411009b386410b804c80040004a20b14aa4a285e20a0d28804876862ba8b60204d00806962505828802f32e2842082813c0b09a1c264949688468c89214ac93986096c801114a002229084278a0020900a20901030028106b2e8718a0a640e0028c24a25f01c0282c062808c20982820d211a0b0c862802c400083b4022b61d000a622086010ca21d1481c032d29884880100204c28d008a482cd0c084c08944aa60403008030a030286552a230884a1189080ee287260350aa3208bd01090056a82052000023020190cc205a883094016c084122930c060491028a122812231c001820e24820820c809203c088693990194020016882000812483e040168c348c017a886828b6102c031863a14c18980a0422002000520670086502252880ca30b6204c821c84854c0212109d824928054ca0560804232140948400df20040621008248c0518038bb8921821a220238048359020040202a040142220106604292088487014042f00938041400884aa204a49a20421208818a002192196b622920028070928c04090930240024500002a3000a80c460180821872a08005061036026889531800670561904000c88825042c0e8200282188040a040aa24a00922804001120804822938c05004320204369900c840b00400858009048020620388248a4b0102e1c0141804032142804041040a348008048110a23208ee800470a3003098290081212c8042260009a5a00b200440285002a180008086cc201c9a000c080442c230230064430503804c201000444018ad80c820c08e28c24730226920020ca0681160824a2098425482c92c804024300202828501930822140804c21100a371204200000a688004490810884402212002c8060a0e290628004050a0930835824521ab0800500922c259a4124a61928825880f100064085000888308c0d4e4209820228421e80059ac00280780ad258e023031080ec21120820800121c2c9a83100a412cc218a0e10160908a25920816063020d650003208061a9913804b22a22d0cc01020a388a0b0a02c884020846d88d219200b01cb0a8c21920c14900989c20060924806128d23aa4a00944a30c2512c234422488a258c4930802128d21ca443480410e021186820060127c808aca52806b08122a04a31862964b210c40040003088a1824b30062128904824226960820ca1920a2406022808e0803708569263240a4b30970820c21920a0882210850e0a4a00865180501084f20920f2ce02824ab4040900801026b34064928b019062501328340209a4224b40024d248841208e0d21306406c2822412cc021a49680601200348e4a00804000824a010249a510403089883410090282184cb0cb26934801804a05160ca0521524824c68c0982c8ad300822820d24860820830826208924c140e1b0142492620002008c820b05a32100104820020e258003209228209e010592280280440492892096592203486090080420492cb20124d811a4893000920840d0086342282080e9300e08269a2920820b24b20025ca202c924451922c04828928324028c84876800b00130820b00104820d84a059ac9689e4c28121a20922836964d60944a308351046000208208e81099248808a092000d860ca4e04000908b28906b101059248009a4ca2120900850b240b48028a483488492084ca24940820920aa08068041220218288a08054242008e4b209048a0a2012c300d21064e0498013c931af0920004b20c0202c010906900808d2510492488282422692c42a825c00824034010d266a0c2492482202c0a403082c914b043609a0aa096042c0238e49a4c04920880924920c66904468805910b22928ca6900024884520a34104120022b0492022c020162964000a20a2002292492cca6a20906da0100820b249e192c826021e24000d408611a4104824910828b26808928929d0092440ca22961c2414092002690092408486c920800a01404b2090093404c80e800466a0681080c2242211e0d2598c270030924ca084220250510882e0a1e0090c101924924026a24a24815846da0020902a041b48a8d68c2852022502684a9a4004b250f4220800ce080206d96012c824ea0031861926080a009a02a491300482cb808029289a49aca358641025a0800aa79e4920f281b0201c0076408b024d2590a9a8c038608a1c2ab8cd261a1b30032128806ec492282082402c860424c2110182d094a20a20628c2492482287282e005924838b12d28006321300cec93cd02aa083880498114094692496090d325424a208090348c08802aca00118820506864926c0c82300c848920b24827820ba1a26c286289a48120a4b20d0022c824042962e00ca4230065fd15d1d51d75c61465978433f655654d1ffcde11754f7e35454dd1f75d718dde55db0745c3365795547d037c35d6d1594f5d57df5d19d759f1d21c77c51339973555419cfd7d4df5b75476c5bcf547dde1d15c7dc35d31f21f51ef847fcdde65f35d55962d71d75d71577d3a563775dc145d155c51665475e519d6d51d59577479961f75f758f487dd75511565573d519595f1c73d77cf5c70d71e51411c73131d71c61d3fc71975571f55d25870f55c3757dc93c51961fddce1d37875870c33d43d7147dc559b9645411e7d1755d4c71f71d5e951570e10d2f56485dc73d74432c7dd6dde0d75822c48e55ef0950543c7dc62d24e62f73c61945c68c61c345d5b555e5f64d685e3d35cf0c7556504cd6cc62930437c799545a1cd447467d975775c71d20860c77c31f4057094df40161c52524478971ff0c45d5ec64601f44f784e1c7b9684e2d64135668c70ce4675e26c35d65560d65477d6dc215f8e44f674e5a44de0461c0bc60241db0f7442494d9654f9cd0d21458875cc27305d7c6157096437dc76d305f5534f55d36d68c7bde1b65465c74141df9c64d1741d9514f1f7c020461c60d74f79541e5400dc43c30534ad4df5470d40e27c75159f74ff5d67d78806d61561d31c69dd1175c505a3c65c61ce1df590cd68c75c48f74927c61845e71a5457376ade4df01ec537d3dd51c65e74d6c46d877574c45d316fc9419e077071047bf60d43d7196ff75c49cf0f40d4545dd69ce5532571e684e4d41d75cb2dc5d51ce1d64d4746885bd35d64410ce1e55e48566575460d75de9f70c76d6d950470150d424651eccc4e75567c7dd21dc0e55c70874874fecc71decc3d644c30de4e64ccd954c7965252143dc73d61720d2dd7a165de4ff0de2c61849c70f744214e0864f5036c417c60473d5dd754468698614a1f50120c54d4796dc7dd56c714e1c41c70f6a94cd54d73d645f1479971d63535470670564c61e64d62c24d55534cf5df1d7cce5d75761f03ff14449d4c15d26ce4c795e5c7416ec66d30df0d60c73c28365df7f6447ec41d66551858476c7c174ee54e7d24868c61d4af65f72c50f71da0cd7425d74941df015697ac65451df2f75c24c60d7747057153766dd60ce0d7dc32c62854fc1ef5531d58c63ee0514d41cb5d55d77676d1347dd418c5f58c75d7c925dd0e51fb1471964ce3430d72d69444e60ff0c37c61960d65df1d26865e7fd70c65652d65175980675d36c58a455f1f54d34ded8307704715d4c6e959854d66d70c02df0c60b65866e25c70d644f1d55c7c055dc0360f29c6d444061e53d26ce1d41db0564c5ce671455c1f61563c69979572d10422568b74969d71c41c71964d54ff1f00c74ce4d31c6453346f845d60467c20c749f0ec1e74124d55f15d61f5c573c54860de0c3d554a70a54dc1d71c24c45d59465cd5c75668063925f764064fc555dc0c45d31d59f61462d61d42560535580f70df554c071470750476059d40de9351d22500c75666765d35445c73dd6565e30c59145140577e65d70f405f557d949d77544551fb1c47e70c51cd971156067c5f454570ec630407758d4f5146644a877531c64709cd9063761851507cfd7744c1f44c14464d35cf0454d47d6416dcf4974542c61df45a5478c74c4d470476f51d3cc5c045420c65d204a1165550c46d82e785745e1c74154d4dc35dd3f514f3578065456716535c604e057034d6474d08719f4760d620694e7c61f45940e789464446d4510c54761571650443407d665d3650ca55745c5428571404e68160d50757473d58965fe5551df155c440d70575d764c054cdd9e70d46e748715c1570937d56579c5cf40de467d955471575076c6d5a4c64568c76c21d35fd14e55640640614c1de1f43474471dcc452c26c49361564d7450357c8f5d61670fd5c489610c2d54512e7d16456047cc22c0cc5774444555bd6a070428745d62cc94c10e1d56d15445960dd5577c55d63d21dd4550ee54f59744e3564558660d54de1d7454780ca758454ffd2286d145461540dd0448f4596cc45d164517415f1d518354d4471c50f715c6c6c561cc6e445756104c0cf0758c73c4dd57574d5591544c524c50cc4f36c55d4cf54472d11c40d61d41675c0b445131551769c4147897b471704504f40dd44e0e51d00020df9755d7150645c065de0b61641453d5153cc64534c7f1654e177194e44d044d55679dd544094dcd3445572c42d21567d6045e65cd655d4df5c55c5d061de5f46f6745dd75870616c2645c6609c1f6196e564562c517f0592c64a41440914d15c60075c79560c25425975c74f54f67cedc63d85f68d405599411d8473f345559715d1670d6cf73d55de0551c01674974c42574522f480704c0518c6655cf75565d54427058c457f0f60c11c455051e1464401c7d567dc144453b4405a5455f40d35c511779c45115c2461660dc5254a4706cd54c647f0d70054451d50d41440e45151d61776d01c3d9555f1d74c48d56f60d50451c13c6887d4d2536d3467546c5e59714774651511c4741d466ddc57470e44f20460157441f5c511874751460470f2c578d70d58744ce7d7d144c02dd04767589e1f61d70c7347c56056577556685d061d00c45d40cd9c45568c7dd50c74060de5d74161647061de175154542916d543652551c599e7c64e4dc534a4d317e4fc5d65048056511f40748855f55c60475c61d75971d51571d5a549541df0f71db574c56d8c0d7d40646c542571175c06440874de0655573c48441559d45e6444d1c59d8e70005455f61465d7477c4649255d4671d5646587444277045fc785445508d0c62470975d54fd5571440677c64dc4d80464951179f71d04c59165dd1754d17d74c65431760d1406c16d402c45555e415b44a03104c290dc11117f1dd3042ff740f0044760021c449c14579ac8204404c5364d47d46925571371c1182d175d00b241592145f4535f3dc644509318b1bf182646c535589910543c3cd00d88662d25c507a00f1754075d4dd63994251d438545256a0851b64c50980970f1083315d514124dd185460402f8d1f46c4105d551da8853d25b14b31981b75815002d05831f2090f421801483514911512d60110604832c28de508c711c66c69427950d6c3511e55c55c4874f1044cd701d3771d4a830945d31290ce724546489177515456a134df0d7d466c10c3578485094e438479174905b075d5c11100655017c4cf259e1d24d7c550c649115305e5c201354e4570d04429dd40e0c50905425535844761b6481c0015115b4851a49101d0340390001d0719b3474da656c505920e31942c2816c0d0875550238cb5ba111c455070c3192c145d05c7dd37461900c048855c1575015536d7034358007444c007964872b15501034179841340416220d2456197685254cd6d360475952025465dd05209538291315f58309c4cd55511f153856154e561df1f00ce59300258d0f2457621156046475e8570685751c46e587500de44162960b18091901d51254b26c10231d80d3790101c534d30f759e292d335c31f051768401f01f061481284d8313855d4d45c48923549a44d72015c11450a3e5420455205f5d309349275a595427196127493dda6850117411d444e1f1c950564955735505df0461c77d21144580e25645c00a57c06c78d39d91540d030074611143113448351918404611770484a05a2f158068651313444d5d71d684471d0825b10469f44928c10d1c86c0011e1135c60c9417189511297202c965475b14575d40965540905c64049d35bd517112405d4756405801210b7570508230d34c41d01880f34146d49531950b3894785c1210a2054015d298a4520c38d4741c955454db516045d034160944d446896115a8710d258247005c1d35d7b441c65d001300054e086587055515f4060601c1505067c24d314b07f5d30c6dc76184940876aa5d55d81214b30c75dc01c1710d7c018151d50b11c15826d14841115151458d141115598c2040b34f04121d67808c2f1d0a51d2249d44511043652497cf61dc5775c64175525cb13409469298278051545426605648f059cc02c545301f099152747d707d20c2464860500596907593081dd351b3755d40944961cf0a519c705011dc5077c1340514601a0b50d47e45c2198596590055c0a5845b34d61c4491550963681487052156122454cc18d35d12f14c65c7c4004721f41146291f4929550850d5dd75d64d35977504625480125f52029121570835d1001c761a9153054500e541d40640961464169821b55155c214041a037dd7607c5751d5013d2720c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck1 : PLift (parityRun W844Order.primeChunk1 parityValue0 = parityValue1) := ⟨by decide +kernel⟩
private def parityValue2 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a41a5914023a40eb1520322424c214218a02009109208a5982100a62100027a449368a08209220600b006282cc411009b386410b804c80040004a20b14aa4a285e20a0d28804876862ba8b60204d00806962505828802f32e2842082813c0b09a1c264949688468c89214ac93986096c801114a002229084278a0020900a20901030028106b2e8718a0a640e0028c24a25f01c0282c062808c20982820d211a0b0c862802c400083b4022b61d000a622086010ca21d1481c032d29884880100204c28d008a482cd0c084c08944aa60403008030a030286552a230884a1189080ee287260350aa3208bd01090056a82052000023020190cc205a883094016c084122930c060491028a122812231c001820e24820820c809203c088693990194020016882000812483e040168c348c017a886828b6102c031863a14c18980a0422002000520670086502252880ca30b6204c821c84854c0212109d824928054ca0560804232140948400df20040621008248c0518038bb8921821a220238048359020040202a040142220106604292088487014042f00938041400884aa204a49a20421208818a002192196b622920028070928c04090930240024500002a3000a80c460180821872a08005061036026889531800670561904000c88825042c0e8200282188040a040aa24a00922804001120804822938c05004320204369900c840b00400858009048020620388248a4b0102e1c0141804032142804041040a348008048110a23208ee800470a3003098290081212c8042260009a5a00b200440285002a180008086cc201c9a000c080442c230230064430503804c201000444018ad80c820c08e28c24730226920020ca0681160824a2098425482c92c804024300202828501930822140804c21100a371204200000a688004490810884402212002c8060a0e290628004050a0930835824521ab0800500922c259a4124a61928825880f100064085000888308c0d4e4209820228421e80059ac00280780ad258e023031080ec21120820800121c2c9a83100a412cc218a0e10160908a25920816063020d650003208061a9913804b22a22d0cc01020a388a0b0a02c884020846d88d219200b01cb0a8c21920c14900989c20060924806128d23aa4a00944a30c2512c234422488a258c4930802128d21ca443480410e021186820060127c808aca52806b08122a04a31862964b210c40040003088a1824b30062128904824226960820ca1920a2406022808e0803708569263240a4b30970820c21920a0882210850e0a4a00865180501084f20920f2ce02824ab4040900801026b34064928b019062501328340209a4224b40024d248841208e0d21306406c2822412cc021a49480601000340e4200804000824a010249a510403009883410010282184c30cb06134801804205160c80521504824c6840982c8ad300802820524860820810806208924c140e130142412620000008c020b05232100104820000e258003009220209c010512200280440492890096510203486010080420412cb001245811a409300092084050084342200080e9300c08269a2120800b24b000254a200c904451902c04028928324028484856800b00130020300104820584a051ac1689e4428121a00922836944560144a308351046000208008c81099248800a090000d860ca4e04000108b289063101051240009a44a21009008503040b480208483488490084ca24940800920a808060041220218288a08054242008c43201048a022010c300d21064e0498011c9312f010000432040202c01090690080850510492488282422612c40a025400824034010d266a0c0490482202c0a403080c9143043609802a096040c0230e49a4c04100880124900c46904468805110b029284a6900004884520a34104100002b0492022c020162944000200a0002212492c4a6a009065a01008203249c190c026021e24000d408611a4104804910828b0680892890950092440ca22141c2414012002610012408486c920800201404b2090093404c00e80046620601080c2242211e052518c250030904ca084220250510882e08160090c101924924006a24a04815846da00009022041940a8d48c2852020500684a9a4004b250d42008004e080206d94012c824e800318619060802009a028491300482c3808029289a418ca358641025a08002a79e4120728190201c0074408b024d0590a988c030608a1c2a38c526181b30012108806ec492282082402c060424c2110102d094a20a2062842410482287200e005924038b12d28006301300cec91c5022a083880498114014690494090d3254042208090140c088028ca00118820506844926c0c82300c848900b24827020b81a26c086281a48120a4b2050022c024042942600ca4230065fd15d1d51575c414659784137655454d1ffcde11554f76154545d1f55d718dd655d90745c3365795547d037c35d4d1594f5557df5519d759d1d21c77c51339173555419cdd7d45f5375456c5bcf545d5e1d15c7dc35d11f01f51ef847fcdde45f15d55162d51d75d71557d3a543755dc145d1554516454756511d6d51559577479961f75f558f485dd75511565573d519595d1473d77cf5c70571e51411453131d71c41d3fc71175571f55d0585075543757dc93c519617dd4c1d37875870c33d43d7145dc55999645411e7d1755d4471f71d5e151570e10d0f56405d453d7443247dd6d5e0d75802448e55ef0150543c7dc62504e42f73c41945468c41c145d5b555e5f64d485e3d35cd0c7556504cd6c4629304374791545a14d445465d975755c71d20040c77431f4057094df40141c525044589717d0c45d5ec44601f447584e147b9684e2d64135648470ce4675e26c35d65560545477d6dc215f8e44f674e5a445e0441c0bc60241db077442414d9654d94d0d01458875cc27105d746157096435dc56d305f5514f55d36d4847bdc1b65465c541415f9464d1741d1514d1f7c000461c60d54f5954165400dc43410534ad4df5470540e07c55159774ff5d67558806d61561d31c695d11754505a3c45461ce1df590c568c75c48774907c61845e5125455374ade45f01ec53753dd51c65e54d6c46d877574c45d316fc9419c075071045bf60543d7196f775c49cd0f40d4545d569cc5532571e484e4541d55c925c5d51ce1d64d4744805b515d644104c1e55648566555460575dc9f70c76d6d150450150d424651eccc467554747d521dc0e55c50854874fccc71decc3d644430de4e444cd154c7965252143d473d61720d2d55a165de4fd0de2461849c707744014c0864f5034c41746047355dd75446069061481f50120c5454716dc5dd56c714e1c41470f4a94cd54d53d645f1479971d63515470650564c61664d42424d555344f5df1d7cce5555741f037d14449d4c15d26ce4c795c547414ec66d30dd0d60c734283655f776445ec41d66551858476c7c1746e54c7d24868c61d4af45f52450f71da04d7425d54141dd015697a445451df2f55c04c60d7747057151764dd60ce0d7dc324628547c1ed5531558463ec0514d41c95d55577656d1345dd410c5758c7557c125dd0651f91471964ce3410d72569444e607d0c17c61960d655f192680563f970c65652565175180275d16858a451f1b14d14d8d0303704115d406e959054966970402db0860b65866a25c30d640d195543c055dc0300f09c2d404001613906cc1d419b0124c5ca671451c1341163c29179572110002128b74129d71841871924d147b1b00c344a4d11c6413306f045500047c208749b02c1634104955f15921b5c553c5406058083d554210a14dc1571c24845d59045c95875608023905b164060bc555d80c45d31959f21422d61d42560535580b309f550c031470750476019d009a9311922500c75666325d35445c739d6125a30c59145140537a65d70f405b553d949937544151bb1c47a30c11c9931156063c5b450570e863040775894b5146644a8771318243098d9023721811507cbd734081f44c14464d35cf0054d4796416d8b4974542821df41a5438874c4d470436f51d3cc5c005420c259204a1165510846982e385745e1c7415490dc35dd3f510f35380654563161358204a057030d2474d08719b43609620694a7c61f05940e389064442d4510c14761571210443407d661d36108a51745c5028571004e28120d50717073958925be5551df155c400d705759764c054cd99a30d46a348711c157093795657981cb40de467d91543117507682d5a4824568876c21d35f914e55640640214c19e1b43434431dcc452826c09361124d7450357c8f5961270fd58089210c2d54112a3d12452047c82280cc5774444555bd2a070028705d628c94c10e1956d154059209d5177c55923d21dd4510ae54f59744a3164158260d549e1d3414780ca358054bf92282d1454615409d0408f4596cc45d160117415f1951835094471c10f711c6c6c521886a445756104808b0758c73c4dd57174d1591544c524850cc4b36c55d0cf14032d11840d21d41235c0b40513155132984143893b431304504f40d944e0e11d00020db9755d3110641c0259e0b21641013d1153cc6453487f1250e133194e40d044915639dd544094d893445572c42d21127d6045e65cd655d49f5855c5d0619e5f06f6701dd3587061682605c660981b6196e1645628117b0592c24a01040914915860035c79520825025975834f54f67cadc23985b68d401199411d8473b34515971191670d6cb73d559e0151c01234934842174522b48070480518c6655cf75565d14027018c057f0f20c118455051a1424401c3d527d8100453b4405a5015b00d358111379c41111c2061660d85214a4706cd548643b0970054411950d01440e45111d61336901c3d9555b1d74c48916f60d10411c13c2883d0d253693427542c5e59310770651511843419466ddc57070a44f20060157441f5c111834751060030f2c538d70d583048e793d144c02dd04763189a1f61d30c7307c52016537556685d061d00845940cd9c4552883dd50c340609a5d34161207061da135154542912d1436525518599a7c24e0d8530a4d313e4bc5965008016111f00348815f15c60475861975971911171d5a5095419b0f71db534c52d8c097d40646c502131175806040834de0615573c48441559d45a6404d1c5998a70005015f21065d7477c46492519467195642583444237045fc785441508d0862070975d14b951714406378649c4d80464911139b31d048191659d1754d17974c6503172091406c16d402c45555e415b44a03104c290dc11117f1dd3042ff740f0044760021c449c14579ac8204404c5364d47d46925571371c1182d175d00b241592145f4535f3dc644509318b1bf182646c535589910543c3cd00d88662d25c507a00f1754075d4dd63994251d438545256a0851b64c50980970f1083315d514124dd185460402f8d1f46c4105d551da8853d25b14b31981b75815002d05831f2090f421801483514911512d60110604832c28de508c711c66c69427950d6c3511e55c55c4874f1044cd701d3771d4a830945d31290ce724546489177515456a134df0d7d466c10c3578485094e438479174905b075d5c11100655017c4cf259e1d24d7c550c649115305e5c201354e4570d04429dd40e0c50905425535844761b6481c0015115b4851a49101d0340390001d0719b3474da656c505920e31942c2816c0d0875550238cb5ba111c455070c3192c145d05c7dd37461900c048855c1575015536d7034358007444c007964872b15501034179841340416220d2456197685254cd6d360475952025465dd05209538291315f58309c4cd55511f153856154e561df1f00ce59300258d0f2457e29376046475ea5726877f1c66ed8f520de4c3629e8b18293909f53254ba6c922b3f80d3fb8121c73cf32f75beabad3b5e39f871fe8c21f03f8616a12a4fa3338d5def45c489ab54bac4d72215e13652abe7c22c55a05fddb29349275afb562f19612f6bbffa6850397411f4e6e1f1c9d85649d773f50dff06e3cffd231c6588e256cdc00a5fe8ee7adbbd935cad0300746911c31b344ab5393a4046317704a4a27a2f17a0e8e513134e4d5d79de844f3da8a5b98469fccb28c90d9c8ee0091e3135ee0c94373a9d11a97a0ae96767db9c575d42965740907ee42c9f35bdd17b32405f4fd64a58a1290b75f05082b0f3ccc3d01a82f3e146d4973995abb894fade1a12aa054015da9aa6528c38f4749eb5d45edb51e845d0bc36894cdcc68b6937aa710d2d8a47005cbd35f7b6c1ce5f001ba2054e2ae587055d1df4062603c15872e7e26d3b4b27f5fb8cefcfe1849c08f6aa7d57f8329cbb0ef7dc01c9798ffc0983d3d50b1bc15826f94841115359458f1611b5d98ca240bbcf0c12bde788ae2f3d8ad1daa69d6c51124be724bfcf61fc777fc6437572dcbb3c8b46b298a78051545ca6e25668f859ec82cd65ba1f099b7a76ff70ff28c266c860520fb690fd9b081fd3f3b3757d40bc49e3cf2ad99cf25211fe5877e33c0516681a8b50d4fec5e2b987965b887dc0a584fbb4de1e46b1d509636a1c8705ab56322e5cce98dbdd12f9cc65e7e48267a1fc31c6ab3f6b2b5d0858f5dffdd66d3f97770662d4801aff5a22b123570835d1821c7e9a9b5b854500e7c1f426c0b61464369a29b573ddc2360c1a03ffff62fc7751dd01bdaf20c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck2 : PLift (parityRun W844Order.primeChunk2 parityValue1 = parityValue2) := ⟨by decide +kernel⟩
private def parityValue3 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a4185914023240eb1520302424c214218802009109200a5182100a621000272449168a00209220400b004280cc4110099386410b804480040004220b14a84a285c20a0528004876862388b60204500806962505808002f32e0842002811c0b0981c264941488468c812148c13984094c801114a002221084270a0000900a20101030028106b0e8710a0a440e0028c24225f01c0202c062808420982800521180b0c862002c40008394022361d0008622084010c22151481c032529884080100204c28d0088482cd0c084408144aa60403008030a030284552a23088421189080e6287060150aa3008bd01010054a82052000023020190c42058881094014c084122110c0604910288122810231c001800e04820020c801203c088693910194020014880000810481e040148c340c015a88602836100c031843a14418180a0422000000520670084502252880c230b6204c021484854c0210109d0241080544a05608042321409484005d20040621008248c05180183b812180122200380403510200402028040142220104604292088407014040f00938041400804aa204a418204212008188002190194b622900008070128c0409011024002450000223000a80c46018080187220800506101600608953180067054190400048882504240e8200282188040a040aa04200902804001120804822138c05004300204369100c840b00400850001048020620188240a430100e1c0141804032142804041040a148008048110a23008ce000470a1003098290001210c8042260009a520032004402850028100008084c4201c9a000c080442c230210044430503804c2010004440108d80c820408e28424710206120020ca068114080422018425482c90c804024300202028501910022140804c21100a171204000000a608004410810884402210000c006080e290628004050a0130815024521a90000500922425184104a611088258807100064085000880308c0d4e4201820028421c80051ac00280780a5258c023031080e421120800800121c2c1a83100a412c4218a0e10140908a25120816063000d650003008061a9113804322a02d0c401000a388a030a02c8840208465885219000b01cb088421920c14900189c20060904806128d23aa4a00944a1042510c214422488a250c4130802128521c8443480410e021186800060107c808ac252806308122a042318629443210c40040003088a1824b10042128104804226940800ca1900a0406022808e0803508561263240a4330950800c21120a0882210850e0a4a00845180501084720900f2c602024ab4040900801026314044128b019062501128140201a4204b40004d240841208e0521306406c2820410c4021849480601000340e4200804000824a010249a510403009883410010282184c30cb06134801804205160c80521504824c6840982c8ad300802820524860820810806208924c140e130142412620000008c020b05232100104820000e258003009220209c010512200280440492890096510203486010080420412cb001245811a409300092084050084342200080e9300c08269a2120800b24b000254a200c904451902c04028928324028484856800b00130020300104820584a051ac1689e4428121a00922836944560144a308351046000208008c81099248800a090000d860ca4e04000108b289063101051240009a44a21009008503040b480208483488490084ca24940800920a808060041220218288a08054242008c43201048a022010c300d21064e0498011c9312f010000432040202c01090690080850510492488282422612c40a025400824034010d266a0c0490482202c0a403080c9143043609802a096040c0230e49a4c04100880124900c46904468805110b029284a6900004884520a34104100002b0492022c020162944000200a0002212492c4a6a009065a01008203249c190c026021e24000d408611a4104804910828b0680892890950092440ca22141c2414012002610012408486c920800201404b2090093404c00e80046620601080c2242211e052518c250030904ca084220250510882e08160090c101924924006a24a04815846da00009022041940a8d48c2852020500684a9a4004b250d42008004e080206d94012c824e800318619060802009a028491300482c3808029289a418ca358641025a08002a79e4120728190201c0074408b024d0590a988c030608a1c2a38c526181b30012108806ec492282082402c060424c2110102d094a20a2062842410482287200e005924038b12d28006301300cec91c5022a083880498114014690494090d3254042208090140c088028ca00118820506844926c0c82300c848900b24827020b81a26c086281a48120a4b2050022c024042942600ca4230065fd15d1d51575c414659784137655454d1ffcde11554f76154545d1f55d718dd655d90745c3365795547d037c35d4d1594f5557df5519d759d1d21c77c51339173555419cdd7d45f5375456c5bcf545d5e1d15c7dc35d11f01f51ef847fcdde45f15d55162d51d75d71557d3a543755dc145d1554516454756511d6d51559577479961f75f558f485dd75511565573d519595d1473d77cf5c70571e51411453131d71c41d3fc71175571f55d0585075543757dc93c519617dd4c1d37875870c33d43d7145dc55999645411e7d1755d4431f7195e151530e10d0f16405d41397443247dd2d5a0d35802048e15af0150143c7dc22504e02f73841905428841c14195b551e5f64d481a3d358d087516500cd6c0229300370391141a14d445425d935715c71920040c77031b4017094df00141c12504418971390c05d5e844601f047184e107b9284a2964135248430ce4675e26835d65520145477d6dc215f8a44f674a5a445a040180bc202419b037442414d9654994909014188758827105d706153096431d8569305b5514f55936d4843b9c1b25065c141015b942491701d111491b7c000421c60d54b5954161400dc03010534a94db5030500e07c55159774bb5d67558806d611219318295911350505a3c05461ce19f590c528c75848774907861845a1125415334ada41f01ac13713dd51825e54d6c42d877574c459312fc94198031071045bf2054397196f375c49cd0f40d4501d529cc5532571a484e4501d558925c5d51ca1964d4740801b1159644104c1e55648566155460575d89b30c7696d150410110d424651ac8c467554703d521980e55c50854874f8c871decc3d6444309a4e440cd114c3921252143d433921320d2d51a165de4f90de2021849c70774001480864b5030c41746043311dd35446069061081b1012081454712d81d9568314e1841470f4a90cd54d539641f1439931d63515070250564c21664942424d155344f59f1d7cca5555341f03791444994c15926ca4c3958543414e866d30dd0d208730283651b776445e841d66511858476c7c1742a5487924868c2194af45b52050f71da04d7025d141419d011697a4054519b2f55c04c60d7743017111724dd208e0d3d832462854781e95531518423ac0114d41c95d55577256d1341dd01085358c7557c125990211f914719248e3010972529404e60790c17c619209255b192680563f970c65652565175180275d16858a451f1b14d14d8d0303704115d406e959054966970402db0860b65866a25c30d640d195543c055dc0300f09c2d404001613906cc1d419b0124c5ca671451c1341163c29179572110002128b74129d71841871924d147b1b00c344a4d11c6413306f045500047c208749b02c1634104955f15921b5c553c5406058083d554210a14dc1571c24845d59045c95875608023905b164060bc555d80c45d31959f21422d61d42560535580b309f550c031470750476019d009a9311922500c75666325d35445c739d6125a30c59145140537a65d70f405b553d949937544151bb1c47a30c11c9931156063c5b450570e863040775894b5146644a8771318243098d9023721811507cbd734081f44c14464d35cf0054d4796416d8b4974542821df41a5438874c4d470436f51d3cc5c005420c259204a1165510846982e385745e1c7415490dc35dd3f510f35380654563161358204a057030d2474d08719b43609620694a7c61f05940e389064442d4510c14761571210443407d661d36108a51745c5028571004e28120d50717073958925be5551df155c400d705759764c054cd99a30d46a348711c157093795657981cb40de467d91543117507682d5a4824568876c21d35f914e55640640214c19e1b43434431dcc452826c09361124d7450357c8f5961270fd58089210c2d54112a3d12452047c82280cc5774444555bd2a070028705d628c94c10e1956d154059209d5177c55923d21dd4510ae54f59744a3164158260d549e1d3414780ca358054bf92282d1454615409d0408f4596cc45d160117415f1951835094471c10f711c6c6c521886a445756104808b0758c73c4dd57174d1591544c524850cc4b36c55d0cf14032d11840d21d41235c0b40513155132984143893b431304504f40d944e0e11d00020db9755d3110641c0259e0b21641013d1153cc6453487f1250e133194e40d044915639dd544094d893445572c42d21127d6045e65cd655d49f5855c5d0619e5f06f6701dd3587061682605c660981b6196e1645628117b0592c24a01040914915860035c79520825025975834f54f67cadc23985b68d401199411d8473b34515971191670d6cb73d559e0151c01234934842174522b48070480518c6655cf75565d14027018c057f0f20c118455051a1424401c3d527d8100453b4405a5015b00d358111379c41111c2061660d85214a4706cd548643b0970054411950d01440e45111d61336901c3d9555b1d74c48916f60d10411c13c2883d0d253693427542c5e59310770651511843419466ddc57070a44f20060157441f5c111834751060030f2c538d70d583048e793d144c02dd04763189a1f61d30c7307c52816d37f56e85d0e1d0a8c5940ed9ec572a83df58c3406a9a7d3e1612070e9da335b5456ab32d14b65a5518d9ba7e2ee8f8db0a4f393ecbcf96520a29e311f083c8a17f97e6047dae1975971b11179dda5097c99baff1dbd3cc52dac09ff40e4ee502331175a0e242ab6de861577bec8449559dc7aec24d1cf99aaf8085015f2906fdf47fc4649a51946f995e625a344423f86dfc7a54635a8d0ae20f09fdd14b953796426b78669ccd80466993339b31f8c81b1e7bd9754d17b74e6f033728b140ec16f402c4575de437b44aa3924c290fe99117f1dd306afff40f80c67e8023ecebc1457bac8204c24cd364fc7dc69257713f9e19a2d3f7f00b2c1592145fc737fbfcec4529b38b3bfbaae46c5355899985cbe3cf8ad8a66ad2de507aa0f375c0f5f4dde399c253f438565a76a88d9b6cc52982978f92a333dd71412edd9a5c6842afadbfcec4125f5d1fa885bf2db16b33983b7f895202d87839fa2b0f62380148b516b11512d681126068baca8fed08c713ceece96a7958dec3d93e75c57c48fcf984cedf23db7f3f4a8b094dd33292ee72c76e68917753d456a13effadff666c90c3d78685894e6386f937c98db8f7d5e9110265501fe4cfaf9e1da4f7c750c6491b5b05e5e201b56e4572f044abfdc0e0c5090d4255bf84c763be481e20151b5be851a49189d03403b8021f0fb9b34fefa65ec50792ae3194aca836e0d08ff5d0238ebfbab11e6dd2f0e3192e145f0dcffd37669902c0c8875c1775095736df03c37820f64cc207966a7ab1f5012341f984134a49e222f2476997685a5ccf6f36247f9520254edfd85a89db8291b35f78b8bc4cd55591f35ba76154e7ebdf1f88eed9b20278d0fae5fe29376046475ea5726877f1c66ed8f520de4c3629e8b18293909f53254ba6c922b3f80d3fb8121c73cf32f75beabad3b5e39f871fe8c21f03f8616a12a4fa3338d5def45c489ab54bac4d72215e13652abe7c22c55a05fddb29349275afb562f19612f6bbffa6850397411f4e6e1f1c9d85649d773f50dff06e3cffd231c6588e256cdc00a5fe8ee7adbbd935cad0300746911c31b344ab5393a4046317704a4a27a2f17a0e8e513134e4d5d79de844f3da8a5b98469fccb28c90d9c8ee0091e3135ee0c94373a9d11a97a0ae96767db9c575d42965740907ee42c9f35bdd17b32405f4fd64a58a1290b75f05082b0f3ccc3d01a82f3e146d4973995abb894fade1a12aa054015da9aa6528c38f4749eb5d45edb51e845d0bc36894cdcc68b6937aa710d2d8a47005cbd35f7b6c1ce5f001ba2054e2ae587055d1df4062603c15872e7e26d3b4b27f5fb8cefcfe1849c08f6aa7d57f8329cbb0ef7dc01c9798ffc0983d3d50b1bc15826f94841115359458f1611b5d98ca240bbcf0c12bde788ae2f3d8ad1daa69d6c51124be724bfcf61fc777fc6437572dcbb3c8b46b298a78051545ca6e25668f859ec82cd65ba1f099b7a76ff70ff28c266c860520fb690fd9b081fd3f3b3757d40bc49e3cf2ad99cf25211fe5877e33c0516681a8b50d4fec5e2b987965b887dc0a584fbb4de1e46b1d509636a1c8705ab56322e5cce98dbdd12f9cc65e7e48267a1fc31c6ab3f6b2b5d0858f5dffdd66d3f97770662d4801aff5a22b123570835d1821c7e9a9b5b854500e7c1f426c0b61464369a29b573ddc2360c1a03ffff62fc7751dd01bdaf20c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck3 : PLift (parityRun W844Order.primeChunk3 parityValue2 = parityValue3) := ⟨by decide +kernel⟩
private def parityValue4 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a4185914023240eb1520302424c214218802009109200a5182100a621000272449168a00209220400b004280cc4110099386410b804480040004220b14a84a285c20a0528004876862388b60204500806962505808002f32e0842002811c0b0981c264941488468c812148c13984094c801114a002221084270a0000900a20101030028106b0e8710a0a440e0028c24225f01c0202c062808420982800521180b0c862002c40008394022361d0008622084010c22151481c032529884080100204c28d0088482cd0c084408144aa60403008030a030284552a23088421189080e6287060150aa3008bd01010054a82052000023020190c42058881094014c084122110c0604910288122810231c001800e04820020c801203c088693910194020014880000810481e040148c340c015a88602836100c031843a14418180a0422000000520670084502252880c230b6204c021484854c0210109d0241080544a05608042321409484005d20040621008248c05180183b812180122200380403510200402028040142220104604292088407014040f00938041400804aa204a418204212008188002190194b622900008070128c0409011024002450000223000a80c46018080187220800506101600608953180067054190400048882504240e8200282188040a040aa04200902804001120804822138c05004300204369100c840b00400850001048020620188240a430100e1c0141804032142804041040a148008048110a23008ce000470a1003098290001210c8042260009a520032004402850028100008084c4201c9a000c080442c230210044430503804c2010004440108d80c820408e28424710206120020ca068114080422018425482c90c804024300202028501910022140804c21100a171204000000a608004410810884402210000c006080e290628004050a0130815024521a90000500922425184104a611088258807100064085000880308c0d4e4201820028421c80051ac00280780a5258c023031080e421120800800121c2c1a83100a412c4218a0e10140908a25120816063000d650003008061a9113804322a02d0c401000a388a030a02c8840208465885219000b01cb088421920c14900189c20060904806128d23aa4a00944a1042510c214422488a250c4130802128521c8443480410e021186800060107c808ac252806308122a042318629443210c40040003088a1824b10042128104804226940800ca1900a0406022808e0803508561263240a4330950800c21120a0882210850e0a4a00845180501084720900f2c602024ab4040900801026314044128b019062501128140201a4204b40004d240841208e0521306406c2820410c4021849480601000340e4200804000824a010249a510403009883410010282184c30cb06134801804205160c80521504824c6840982c8ad300802820524860820810806208924c140e130142412620000008c020b05232100104820000e258003009220209c010512200280440492890096510203486010080420412cb001245811a409300092084050084342200080e9300c08269a2120800b24b000254a200c904451902c04028928324028484856800b00130020300104820584a051ac1689e4428121a00922836944560144a308351046000208008c81099248800a090000d860ca4e04000108b289063101051240009a44a21009008503040b480208483488490084ca24940800920a808060041220218288a08054242008c43201048a022010c300d21064e0498011c9312f010000432040202c01090690080850510492488282422612c40a025400824034010d266a0c0490482202c0a403080c9143043609802a096040c0230e49a4c04100880124900c46904468805110b029284a6900004884520a34104100002b0492022c020162944000200a0002212492c4a6a009065a01008203249c190c026021e24000d408611a4104804910828b0680892890950092440ca22141c2414012002610012408486c920800201404b2090093404c00e80046620601080c2242211e052518c250030904ca084220250510882e08160090c101924924006a24a04815846da00009022041940a8d48c2852020500684a9a4004b250d42008004e080206d94012c824e800318619060802009a028491300482c3808029289a418ca358641025a08002a79e4120728190201c0074408b024d0590a988c030608a1c2a38c526181b30012108806ec492282082402c060424c2110102d094a20a2062842410482287200e005924038b12d28006301300cec91c5022a083880498114014690494090d3254042208090140c088028ca00118820506844926c0c82300c848900b24827020b81a26c086281a48120a4b2050022c024042942600ca4230065fd15d1d51575c414659784137655454d1ffcde11554f76154545d1f55d718dd655d90745c3365795547d037c35d4d1594f5557df5519d759d1d21c77c51339173555419cdd7d45f5375456c5bcf545d5e1d15c7dc35d11f01f51ef847fcdde45f15d55162d51d75d71557d3a543755dc145d1554516454756511d6d51559577479961f75f558f485dd75511565573d519595d1473d77cf5c70571e51411453131d71c41d3fc71175571f55d0585075543757dc93c519617dd4c1d37875870c33d43d7145dc55999645411e7d1755d4431f7195e151530e10d0f16405d41397443247dd2d5a0d35802048e15af0150143c7dc22504e02f73841905428841c14195b551e5f64d481a3d358d087516500cd6c0229300370391141a14d445425d935715c71920040c77031b4017094df00141c12504418971390c05d5e844601f047184e107b9284a2964135248430ce4675e26835d65520145477d6dc215f8a44f674a5a445a040180bc202419b037442414d9654994909014188758827105d706153096431d8569305b5514f55936d4843b9c1b25065c141015b942491701d111491b7c000421c60d54b5954161400dc03010534a94db5030500e07c55159774bb5d67558806d611219318295911350505a3c05461ce19f590c528c75848774907861845a1125415334ada41f01ac13713dd51825e54d6c42d877574c459312fc94198031071045bf2054397196f375c49cd0f40d4501d529cc5532571a484e4501d558925c5d51ca1964d4740801b1159644104c1e55648566155460575d89b30c7696d150410110d424651ac8c467554703d521980e55c50854874f8c871decc3d6444309a4e440cd114c3921252143d433921320d2d51a165de4f90de2021849c70774001480864b5030c41746043311dd35446069061081b1012081454712d81d9568314e1841470f4a90cd54d539641f1439931d63515070250564c21664942424d155344f59f1d7cca5555341f03791444994c15926ca4c3958543414e866d30dd0d208730283651b776445e841d66511858476c7c1742a5487924868c2194af45b52050f71da04d7025d141419d011697a4054519b2f55c04c60d7743017111724dd208e0d3d832462854781e95531518423ac0114d41c95d55577256d1341dd01085358c7557c125990211f914719248e3010972529404e60790c17c619209255b192680563f970c65652565175180275d16858a451f1b14d14d8d0303704115d406e959054966970402db0860b65866a25c30d640d195543c055dc0300f09c2d404001613906cc1d419b0124c5ca671451c1341163c29179572110002128b74129d71841871924d147b1b00c344a4d11c6413306f045500047c208749b02c1634104955f15921b5c553c5406058083d554210a14dc1571c24845d59045c95875608023905b164060bc555d80c45d31959f21422d61d42560535580b309f550c031470750476019d009a9311922500c75666325d35445c739d6125a30c59145140537a65d70f405b553d949937544151bb1c47a30c11c9931156063c5b450570e863040775894b5146644a8771318243098d9023721811507cbd734081f44c14464d35cf0054d4796416d8b4974542821df41a5438874c4d470436f51d3cc5c005420c259204a1165510846982e385745e1c7415490dc35dd3f510f35380654563161358204a057038f2476d08f39b43629e22eb4a7c61f079c8e3898e6462d4590e947e377321a4c3487f661db69a8a53f65c502857128ce2832ad587170f3b5892fbe7551ff975e400d725779f66c07ccd9bab0d46a348f91c95fabb79d65f981eb40de467fb1543917f27e82f7ac82e568af6ca3dbdf994ef5ec0660296c99e3b43634439fce4528a6c0b36312cdfc5837fc8f7b612f8fdd80a9a12cad5e11aa3f1265204fca22a0ced77444477dbfaa2f022a78fd628c96cb2e19def9d6059a09d5177e559a3da3fdc59aae54f59f64a31ee358260d5cbe3d3414f80cab780d4bfbaa8ad34d6635c89d0608fc796ec45d1e2917415f99dbab529447bc10ff91cecec723886ace57d692480ab2758c73c4dfd7176d15b954ce7ac858cceb3ec57d0ef140b2d11ac0da1d4923de0b40513955b3a9a41638bbb43138e504f40d9e4e8e11d880a2fb9757d3b30e61e0ad9e0b23649013f1353ec647b48ff1270e13b3b4e60d2cc9176bbfdd640b4d89b4c55fac42f2b12fd626de6ded6f5d69f785dcdf0619eff06f6f21fd3f87061ea2625e660b81be9bee1e45e2a137ba59ae24a0304091491586023de795a28a50a797f83cf54f6feade2bb8fbead4831bbcb3d84f3bbc797971191670f6cbf3f579e2151e092b4b34a4a17c7aab4807a48059ac667dcf77565d1402f29ae057f8f22c918477071a142c601cbd5a7d8100e7bb4c05a5017b08d358911379c41933ca063660f87294ac70eed5686c3b89f0254411b50d03440e47199d61336b01ebd95f7b1df4e48b16f62f18499e1bc2a83f2d253e9bc27742e5e79312ff2653d1186343bc66dfe5f278a4cfa0260357443fdc399ab4751262032f2c7b8ffad58304ae793d3c6e0adda476398babf6bdb0cf327c52816d37f56e85d0e1d0a8c5940ed9ec572a83df58c3406a9a7d3e1612070e9da335b5456ab32d14b65a5518d9ba7e2ee8f8db0a4f393ecbcf96520a29e311f083c8a17f97e6047dae1975971b11179dda5097c99baff1dbd3cc52dac09ff40e4ee502331175a0e242ab6de861577bec8449559dc7aec24d1cf99aaf8085015f2906fdf47fc4649a51946f995e625a344423f86dfc7a54635a8d0ae20f09fdd14b953796426b78669ccd80466993339b31f8c81b1e7bd9754d17b74e6f033728b140ec16f402c4575de437b44aa3924c290fe99117f1dd306afff40f80c67e8023ecebc1457bac8204c24cd364fc7dc69257713f9e19a2d3f7f00b2c1592145fc737fbfcec4529b38b3bfbaae46c5355899985cbe3cf8ad8a66ad2de507aa0f375c0f5f4dde399c253f438565a76a88d9b6cc52982978f92a333dd71412edd9a5c6842afadbfcec4125f5d1fa885bf2db16b33983b7f895202d87839fa2b0f62380148b516b11512d681126068baca8fed08c713ceece96a7958dec3d93e75c57c48fcf984cedf23db7f3f4a8b094dd33292ee72c76e68917753d456a13effadff666c90c3d78685894e6386f937c98db8f7d5e9110265501fe4cfaf9e1da4f7c750c6491b5b05e5e201b56e4572f044abfdc0e0c5090d4255bf84c763be481e20151b5be851a49189d03403b8021f0fb9b34fefa65ec50792ae3194aca836e0d08ff5d0238ebfbab11e6dd2f0e3192e145f0dcffd37669902c0c8875c1775095736df03c37820f64cc207966a7ab1f5012341f984134a49e222f2476997685a5ccf6f36247f9520254edfd85a89db8291b35f78b8bc4cd55591f35ba76154e7ebdf1f88eed9b20278d0fae5fe29376046475ea5726877f1c66ed8f520de4c3629e8b18293909f53254ba6c922b3f80d3fb8121c73cf32f75beabad3b5e39f871fe8c21f03f8616a12a4fa3338d5def45c489ab54bac4d72215e13652abe7c22c55a05fddb29349275afb562f19612f6bbffa6850397411f4e6e1f1c9d85649d773f50dff06e3cffd231c6588e256cdc00a5fe8ee7adbbd935cad0300746911c31b344ab5393a4046317704a4a27a2f17a0e8e513134e4d5d79de844f3da8a5b98469fccb28c90d9c8ee0091e3135ee0c94373a9d11a97a0ae96767db9c575d42965740907ee42c9f35bdd17b32405f4fd64a58a1290b75f05082b0f3ccc3d01a82f3e146d4973995abb894fade1a12aa054015da9aa6528c38f4749eb5d45edb51e845d0bc36894cdcc68b6937aa710d2d8a47005cbd35f7b6c1ce5f001ba2054e2ae587055d1df4062603c15872e7e26d3b4b27f5fb8cefcfe1849c08f6aa7d57f8329cbb0ef7dc01c9798ffc0983d3d50b1bc15826f94841115359458f1611b5d98ca240bbcf0c12bde788ae2f3d8ad1daa69d6c51124be724bfcf61fc777fc6437572dcbb3c8b46b298a78051545ca6e25668f859ec82cd65ba1f099b7a76ff70ff28c266c860520fb690fd9b081fd3f3b3757d40bc49e3cf2ad99cf25211fe5877e33c0516681a8b50d4fec5e2b987965b887dc0a584fbb4de1e46b1d509636a1c8705ab56322e5cce98dbdd12f9cc65e7e48267a1fc31c6ab3f6b2b5d0858f5dffdd66d3f97770662d4801aff5a22b123570835d1821c7e9a9b5b854500e7c1f426c0b61464369a29b573ddc2360c1a03ffff62fc7751dd01bdaf20c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck4 : PLift (parityRun W844Order.primeChunk4 parityValue3 = parityValue4) := ⟨by decide +kernel⟩
private def parityValue5 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a4185914023240eb1520302424c214218802009109200a5182100a621000272449168a00209220400b004280cc4110099386410b804480040004220b14a84a285c20a0528004876862388b60204500806962505808002f32e0842002811c0b0981c264941488468c812148c13984094c801114a002221084270a0000900a20101030028106b0e8710a0a440e0028c24225f01c0202c062808420982800521180b0c862002c40008394022361d0008622084010c22151481c032529884080100204c28d0088482cd0c084408144aa60403008030a030284552a23088421189080e6287060150aa3008bd01010054a82052000023020190c42058881094014c084122110c0604910288122810231c001800e04820020c801203c088693910194020014880000810481e040148c340c015a88602836100c031843a14418180a0422000000520670084502252880c230b6204c021484854c0210109d0241080544a05608042321409484005d20040621008248c05180183b812180122200380403510200402028040142220104604292088407014040f00938041400804aa204a418204212008188002190194b622900008070128c0409011024002450000223000a80c46018080187220800506101600608953180067054190400048882504240e8200282188040a040aa04200902804001120804822138c05004300204369100c840b00400850001048020620188240a430100e1c0141804032142804041040a148008048110a23008ce000470a1003098290001210c8042260009a520032004402850028100008084c4201c9a000c080442c230210044430503804c2010004440108d80c820408e28424710206120020ca068114080422018425482c90c804024300202028501910022140804c21100a171204000000a608004410810884402210000c006080e290628004050a0130815024521a90000500922425184104a611088258807100064085000880308c0d4e4201820028421c80051ac00280780a5258c023031080e421120800800121c2c1a83100a412c4218a0e10140908a25120816063000d650003008061a9113804322a02d0c401000a388a030a02c8840208465885219000b01cb088421920c14900189c20060904806128d23aa4a00944a1042510c214422488a250c4130802128521c8443480410e021186800060107c808ac252806308122a042318629443210c40040003088a1824b10042128104804226940800ca1900a0406022808e0803508561263240a4330950800c21120a0882210850e0a4a00845180501084720900f2c602024ab4040900801026314044128b019062501128140201a4204b40004d240841208e0521306406c2820410c4021849480601000340e4200804000824a010249a510403009883410010282184c30cb06134801804205160c80521504824c6840982c8ad300802820524860820810806208924c140e130142412620000008c020b05232100104820000e258003009220209c010512200280440492890096510203486010080420412cb001245811a409300092084050084342200080e9300c08269a2120800b24b000254a200c904451902c04028928324028484856800b00130020300104820584a051ac1689e4428121a00922836944560144a308351046000208008c81099248800a090000d860ca4e04000108b289063101051240009a44a21009008503040b480208483488490084ca24940800920a808060041220218288a08054242008c43201048a022010c300d21064e0498011c9312f010000432040202c01090690080850510492488282422612c40a025400824034010d266a0c0490482202c0a403080c9143043609802a096040c0230e49a4c04100880124900c46904468805110b029284a6900004884520a34104100002b0492022c020162944000200a0002212492c4a6a009065a01008203249c190c026021e24000d408611a4104804910828b0680892890950092440ca22141c2414012002610012408486c920800201404b2090093404c00e80046620601080c2242211e052518c250030904ca084220250510882e08160090c101924924006a24a04815846da00009022041940a8d48c2852020500684a9a4004b250d42008004e080206d94012c824e800318619060802009a028491300482c3808029289a418ca358641025a08002a79e4120728190201c0074408b024d0590a988c030608a1c2a38c526181b30012108806ec492282082402c060424c2110102d094a20a2062842410482287200e005924038b12d28006301300cec91c5022a083880498114014690494090d3254042208090140c088028ca00118820506844926c0c82300c848900b24827020b81a26c086281a48120a4b2050022c024042942600ca4230065fd15d1d51575c414659784137655454d1ffcde11554f76154545d1f55d718dd655d90745c3365795547d037c35d4d1594f5557df5519d759d1d21c77c51339173555419cdd7d45f5375456c5bcf545d5e1d15c7dc35d11f01f51ef847fcdde45f15d55162d51d75d71557d3a543755dc145d1554516454756511d6d51559577479961f75f558f485dd75511565573d519595d1473d77cf5c70571e51411453131d71c41d3fc71175571f55d0585075543757dc93c519617dd4c1d37875870c33d43d7145dc55999645411e7d1755d4431f7195e151530e10d0f16405d41397443247dd2d5a0d35802048e15af0150143c7dc22504e02f73841905428841c14195b551e5f64d481a3d358d087516500cd6c0229300370391141a14d445425d935715c71920040c77031b4017094df00141c12504418971390c05d5e844601f047184e107b9284a2964135248430ce4675e26835d65520145477d6dc215f8a44f674a5a445a040180bc202419b037442414d9654994909014188758827105d706153096431d8569305b5514f55936d4843b9c1b25065c141015b942491701d111491b7c000421c60d54b5954161400dc03010534a94db5030500e07c55159774bb5d67558806d611219318295911350505a3c05461ce19f590c528c75848774907861845a1125415334ada41f01ac13713dd51825e54d6c42d877574c459312fc94198031071045bf2054397196f375c49cd0f40d4501d529cc5532571a484e4501d558925c5d51ca1964d4740801b1159644104c1e55648566155460577d89bb0cf696d15841a11ad4a6653acacc6755cf0bd523b80ed5c58a568fef8c87bdece3f64c4309a4ecc0cd19ce3b29a7a14bf4bb92b3aaf2d51a167feef90fe20238c9c7877608148086eb5030c4976e06b311fd3544e2e9061283b121a88147c732d81d95ea314e1a43470f4a98cd5ef5b96c3f16b9931d6b5170f02d0564c216e494a424f9d53c4f7bf9ffccad55d343f837934c6994c1dbaeca4cbb5854b43ceae6d3add2d28a7322a3671b77e645e8c1d6671b8da6f6efe1fe2a748792ca6aca194af47bd2052f73fa04df025d16143bd211e97a485651bbafd7c0cce2df743817311f2cdd22ae2d3fa324628de78be9753951862bac2196dc1e97d5757725ef9b49dd09085358e7577c327b9029bf91671b248eb098bf25ab40ce62790e1fc61ba29255b9926a8763f978ced65a7671753802f5f168daac53f1b9cf14f8d23a37249b5d426e95b2549e6970402db086abe7a6eaa5c38d6e0d19d543e0d5fc2388f09e2d68e001613906ec3dc9bb212cc5ca6734d1cb3c136bc291fb77a11200a12ab74329d73ac1873924d167bbb88c364acd11cee13b06f24570004fca8a749b22c363c304b55f9d923b5c753c542607888bf5d4290a14dc95f1ca4847d5904dc958fd60a0a3b07b1e4062be755d80ccdd31bdbfa142ad69fc25e0535782b329f550c0334707504fe099f089a9393922780e7566e327f35647efbbde1a7ab0e5934d1425bfa6df72f427bd53f94993774435bbb9e4fab2e11e993117e86be5b650770ea6b2427ff894b5946644aaf733b8a43098db2ab723899707ebd7be283f4ec94464f35ef0054f479e41ed8bc9765428a1df41af43a874ccf4f243ef53fbccdc205428c259284a136f712846b8aeb857c5e9c7615498dcb7ddbfdb2f37b82e765e3963358224aa57038f2476d08f39b43629e22eb4a7c61f079c8e3898e6462d4590e947e377321a4c3487f661db69a8a53f65c502857128ce2832ad587170f3b5892fbe7551ff975e400d725779f66c07ccd9bab0d46a348f91c95fabb79d65f981eb40de467fb1543917f27e82f7ac82e568af6ca3dbdf994ef5ec0660296c99e3b43634439fce4528a6c0b36312cdfc5837fc8f7b612f8fdd80a9a12cad5e11aa3f1265204fca22a0ced77444477dbfaa2f022a78fd628c96cb2e19def9d6059a09d5177e559a3da3fdc59aae54f59f64a31ee358260d5cbe3d3414f80cab780d4bfbaa8ad34d6635c89d0608fc796ec45d1e2917415f99dbab529447bc10ff91cecec723886ace57d692480ab2758c73c4dfd7176d15b954ce7ac858cceb3ec57d0ef140b2d11ac0da1d4923de0b40513955b3a9a41638bbb43138e504f40d9e4e8e11d880a2fb9757d3b30e61e0ad9e0b23649013f1353ec647b48ff1270e13b3b4e60d2cc9176bbfdd640b4d89b4c55fac42f2b12fd626de6ded6f5d69f785dcdf0619eff06f6f21fd3f87061ea2625e660b81be9bee1e45e2a137ba59ae24a0304091491586023de795a28a50a797f83cf54f6feade2bb8fbead4831bbcb3d84f3bbc797971191670f6cbf3f579e2151e092b4b34a4a17c7aab4807a48059ac667dcf77565d1402f29ae057f8f22c918477071a142c601cbd5a7d8100e7bb4c05a5017b08d358911379c41933ca063660f87294ac70eed5686c3b89f0254411b50d03440e47199d61336b01ebd95f7b1df4e48b16f62f18499e1bc2a83f2d253e9bc27742e5e79312ff2653d1186343bc66dfe5f278a4cfa0260357443fdc399ab4751262032f2c7b8ffad58304ae793d3c6e0adda476398babf6bdb0cf327c52816d37f56e85d0e1d0a8c5940ed9ec572a83df58c3406a9a7d3e1612070e9da335b5456ab32d14b65a5518d9ba7e2ee8f8db0a4f393ecbcf96520a29e311f083c8a17f97e6047dae1975971b11179dda5097c99baff1dbd3cc52dac09ff40e4ee502331175a0e242ab6de861577bec8449559dc7aec24d1cf99aaf8085015f2906fdf47fc4649a51946f995e625a344423f86dfc7a54635a8d0ae20f09fdd14b953796426b78669ccd80466993339b31f8c81b1e7bd9754d17b74e6f033728b140ec16f402c4575de437b44aa3924c290fe99117f1dd306afff40f80c67e8023ecebc1457bac8204c24cd364fc7dc69257713f9e19a2d3f7f00b2c1592145fc737fbfcec4529b38b3bfbaae46c5355899985cbe3cf8ad8a66ad2de507aa0f375c0f5f4dde399c253f438565a76a88d9b6cc52982978f92a333dd71412edd9a5c6842afadbfcec4125f5d1fa885bf2db16b33983b7f895202d87839fa2b0f62380148b516b11512d681126068baca8fed08c713ceece96a7958dec3d93e75c57c48fcf984cedf23db7f3f4a8b094dd33292ee72c76e68917753d456a13effadff666c90c3d78685894e6386f937c98db8f7d5e9110265501fe4cfaf9e1da4f7c750c6491b5b05e5e201b56e4572f044abfdc0e0c5090d4255bf84c763be481e20151b5be851a49189d03403b8021f0fb9b34fefa65ec50792ae3194aca836e0d08ff5d0238ebfbab11e6dd2f0e3192e145f0dcffd37669902c0c8875c1775095736df03c37820f64cc207966a7ab1f5012341f984134a49e222f2476997685a5ccf6f36247f9520254edfd85a89db8291b35f78b8bc4cd55591f35ba76154e7ebdf1f88eed9b20278d0fae5fe29376046475ea5726877f1c66ed8f520de4c3629e8b18293909f53254ba6c922b3f80d3fb8121c73cf32f75beabad3b5e39f871fe8c21f03f8616a12a4fa3338d5def45c489ab54bac4d72215e13652abe7c22c55a05fddb29349275afb562f19612f6bbffa6850397411f4e6e1f1c9d85649d773f50dff06e3cffd231c6588e256cdc00a5fe8ee7adbbd935cad0300746911c31b344ab5393a4046317704a4a27a2f17a0e8e513134e4d5d79de844f3da8a5b98469fccb28c90d9c8ee0091e3135ee0c94373a9d11a97a0ae96767db9c575d42965740907ee42c9f35bdd17b32405f4fd64a58a1290b75f05082b0f3ccc3d01a82f3e146d4973995abb894fade1a12aa054015da9aa6528c38f4749eb5d45edb51e845d0bc36894cdcc68b6937aa710d2d8a47005cbd35f7b6c1ce5f001ba2054e2ae587055d1df4062603c15872e7e26d3b4b27f5fb8cefcfe1849c08f6aa7d57f8329cbb0ef7dc01c9798ffc0983d3d50b1bc15826f94841115359458f1611b5d98ca240bbcf0c12bde788ae2f3d8ad1daa69d6c51124be724bfcf61fc777fc6437572dcbb3c8b46b298a78051545ca6e25668f859ec82cd65ba1f099b7a76ff70ff28c266c860520fb690fd9b081fd3f3b3757d40bc49e3cf2ad99cf25211fe5877e33c0516681a8b50d4fec5e2b987965b887dc0a584fbb4de1e46b1d509636a1c8705ab56322e5cce98dbdd12f9cc65e7e48267a1fc31c6ab3f6b2b5d0858f5dffdd66d3f97770662d4801aff5a22b123570835d1821c7e9a9b5b854500e7c1f426c0b61464369a29b573ddc2360c1a03ffff62fc7751dd01bdaf20c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck5 : PLift (parityRun W844Order.primeChunk5 parityValue4 = parityValue5) := ⟨by decide +kernel⟩
private def parityValue6 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000400000000020000000000000000000000000000000000000000000000000200000020000020000000000000000000002000000000000000000000000100000040000000000000000000000000000000000000000000000000000080000080000000000000000000000000024000000000000040000000000040080100000040000100000000000000200000000000000400000800000020800200000000401000008000000002008002000000004000000000000018000400000000010000000000020020000000000000040000000000000088000800000000100000000000000a0001000000008040000400000228080481100000080108004000000204200010000000800600040004002000800300280008001000c00000020202009002000080004004000000600008010120400800010040000002014020100000008000040400000020000081000088888000184000000200800210000004800000440080002800000904400049000001400000030060003000080080008000040080200200018000040c220008500008020120003204000080080024604000210020030a800008001400410000028010001a20000880000005240080200000410080042800000440140002000800100202008008001c004000202008010109202c0000005401202240858214089020c081224008142060c002050950a14a8100044a3230428100041830204201060e0c100000a16604098220488902040858200083220508082041a1820418142040a5260408152040898a060817604081d08408923040810080089024408902a428b12144c1020508102000818a060850e050c10204a81420408502142c106043810244401120c0c006040a02004093024608920040830206089070d0800a044810a8408342040812294491022408108140810604481c04048103042a10284065034408102040110215001020c88380000010216481408418102048890284401020e0810388081024404142260d102902a1028009183000912204083028600302049a0000408182040a34e05181020c0811084aa10a24081a604881000408583040c11285080540448102240a10a54041021c08902002810204481020c0c122048c102047c1000429102249010604241020400942008a102060d0020109303040ad22040910214180020c000c0041a12a806830000001325020102860910624881000c20100804a002440820064a01002008011040c10a480010a020020a0c481c201280000088108041890a8029500041218124880020c04102066010284c03021200986000840234983024c8844684082460400046018816520481202c0852b040000622280a02c088030c82102840c1422408500242ad00304000d4f2a113028006210080004c109866109128814c142001000a14e013085019c2220e3821c02100420340604002100c22110440836202105824801d462089140840402481187280041928271008a000c35116088c164a850b044010446a8052248006040a0284248b40a28021028224111951000804c822201081800040159531088200021001c04306044a210c48a142020980608a0006a42d306850c001141a88a085086605888800082290142c102482a10714b090401a011a95c10424680410600c5028409841d4041800c10108406a12329321904918923108804044021030128706620a1124c521420e208000d1a444240ec038404900401800200c263a0d000a020483a0540e9085403923440001684e8002288812416408000e2864a200d8420409100241841a484212615800c2000030210a9920c05a4058502196040011210c80028822482080af24a407100801a18050003080049000a5388028828da61218b2a40068130d00184804046704d91028f0080202023882201196424cc23400a1090641880a40c104004860a300859a482a18106008a210a84124480504a7882000582780001a102808d300048008c05203310249109000a00210088024e6b0022408d20002200880080422688c824a2052e30092a320081140290162b228147170008018281011458110461004240811368468158840a0528024920924100b00920c0ec0980092d806f24925984800966120314924be4900d08915924b31200b04200c882244c69449098229269441a4146b7cb20025800d26920356934104da5b80b2d062824526a40b3005482c0221a499076292cd2c022834a640145208e6b8412000cd001a292614411c52c8209f01a6920a85d00c90322865825924304d3410c9043a06383089381a45a8234966a043609a1b1062482a116920610b0f000d45820124b22427da1804c20066804920ee49a5946c2aca41cc1349048201155248240a710ca00112901126364d0c294a80864104d413a992217093202092412c824c44524380b4c52202f827921974b401221201a0804844121a2798701016e8209201203359a0c0cc44907b245668283753a4928c429a4522185b252228040069a00349249bc040004c3494482c7a4185914023240eb1520302424c214218802009109200a5182100a621000272449168a00209220400b004280cc4110099386410b804480040004220b14a84a285c20a0528004876862388b60204500806962505808002f32e0842002811c0b0981c264941488468c812148c13984094c801114a002221084270a0000900a20101030028106b0e8710a0a440e0028c24225f01c0202c062808420982800521180b0c862002c40008394022361d0008622084010c22151481c032529884080100204c28d0088482cd0c084408144aa60403008030a030284552a23088421189080e6287060150aa3008bd01010054a82052000023020190c42058881094014c084122110c0604910288122810231c001800e04820020c801203c088693910194020014880000810481e040148c340c015a88602836100c031843a14418180a0422000000520670084502252880c230b6204c021484854c0210109d0241080544a05608042321409484005d20040621008248c05180183b812180122200380403510200402028040142220104604292088407014040f00938041400804aa204a418204212008188002190194b622900008070128c0409011024002450000223000a80c46018080187220800506101600608953180067054190400048882504240e8200282188040a040aa04200902804001120804822138c05004300204369100c840b00400850001048020620188240a430100e1c0141804032142804041040a148008048110a23008ce000470a1003098290001210c8042260009a520032004402850028100008084c4201c9a000c080442c230210044430503804c2010004440108d80c820408e28424710206120020ca068114080422018425482c90c804024300202028501910022140804c21100a171204000000a608004410810884402210000c006080e290628004050a0130815024521a90000500922425184104a611088258807100064085000880308c0d4e4201820028421c80051ac00280780a5258c023031080e421120800800121c2c1a83100a412c4218a0e10140908a25120816063000d650003008061a9113804322a02d0c401000a388a030a02c8840208465885219000b01cb088421920c14900189c20060904806128d23aa4a00944a1042510c214422488a250c4130802128521c8443480410e021186800060107c808ac252806308122a042318629443210c40040003088a1824b10042128104804226940800ca1900a0406022808e0803508561263240a4330950800c21120a0882210850e0a4a00845180501084720900f2c602024ab4040900801026314044128b019062501128140201a4204b40004d240841208e0521306406c2820410c4021849480601000340e4200804000824a010249a510403009883410010282184c30cb06134801804205160c80521504824c6840982c8ad300802820524860820810806208924c140e130142412620000008c020b05232100104820000e258003009220209c010512200280440492890096510203486010080420412cb001245811a409300092084050084342200080e9300c08269a2120800b24b000254a200c904451902c04028928324028484856800b00130020300104820584a051ac1689e4428121a00922836944560144a308351046000208008c81099248800a090000d860ca4e04000108b289063101051240009a44a21009008503040b480208483488490084ca24940800920a808060041220218288a08054242008c43201048a022010c300d21064e0498011c9312f010000432040202c01090690080850510492488282422612c40a025400824034010d266a0c0490482202c0a403080c9143043609802a096040c0230e49a4c04100880124900c46904468805110b029284a6900004884520a34104100002b0492022c020162944000200a0002212492c4a6a009065a01008203249c190c026021e24000d408611a4104804910828b0680892890950092440ca22141c2414012002610012408486c920800201404b2090093404c00e80046620601080c2242211e052518c250030904ca084220250510882e08160090c101924924006a24a04815846da00009022041940a8d48c2852020500684a9a4004b250d42008004e080206d94012c824e800318619060802009a028491300482c3808029289a418ca358641025a08002a79e4120728190201c0074408b024d0590a988c030608a1c2a38c526181b30012108806ec492282082402c060424c2110102d094a20a2062842410482287200e005924038b12d28006301300cec91c5022a083880498114014690494090d3254042208090140c088028ca00118820506844926c0c82300c848900b24827020b81a26c086281a48120a4b2050022c024042942600ca4230065fd15d1d51575c414659784137655454d1ffcde11554f76154545d1f55d718dd655d90745c3365795547d037c35d4d1594f5557df5519d759d1d21c77c51339173555419cdd7d45f5375456c5bcf545d5e1d15c7dc35d11f01f51ef847fcdde45f15d55162d51d75d71557d3a543755dc145d1554516454756511d6d51559577479961f75f558f485dd75511565573d519595d1473d77cf5c70571e51411453131d71c41d3fc71175571f55d0585075543757dc93c519617dd4c1d37875870c33d43d7145dc55999645411e7d1755d4431ff1bde359538e18f0f1e605d4139f64b247df2f7a8d3588204ae17afa1583c3efde22706e82f73a4390d628841c1c197bdd3e7f66dc83a3f3dad887516500ed6c22293a2370b93143a34d66d425dbb5717c719a8040c7f03bb4017894df82141c9a70c41a97139ac0df5ea44609f0c79a4e927bb2a4a296e3352ca638eee675ea68b5de55221456f7d6de295f8a4cf6f4a5ac67a040180bea22c99b83766241cd96d49b49090169a8778827925d706153896e39d856b327b551cf5d93ef4a6bb9c1b270edc141035b94a4b1701f119693bfc0806a1ee8d54bd954969608dc0b09253ca94fb5038580e87e553db77cbbdf6f55a886f6b1a1931a295913350d85a3c074ebee39f590c5a8c7784a774b0fa61a47a1125c1db3cadac3f01ae33f13ff5182de5cfec42da7f57ccc79392fcb4bb823907986dbfa874b979bef3f5ecbed0f42f4509f529ec55b2579aca6e450bdd5a9a5c5d51cab964d4748829b3179ee4104c1e5564a56e1d566057fd89bb0cf696d15841a11ad4a6653acacc6755cf0bd523b80ed5c58a568fef8c87bdece3f64c4309a4ecc0cd19ce3b29a7a14bf4bb92b3aaf2d51a167feef90fe20238c9c7877608148086eb5030c4976e06b311fd3544e2e9061283b121a88147c732d81d95ea314e1a43470f4a98cd5ef5b96c3f16b9931d6b5170f02d0564c216e494a424f9d53c4f7bf9ffccad55d343f837934c6994c1dbaeca4cbb5854b43ceae6d3add2d28a7322a3671b77e645e8c1d6671b8da6f6efe1fe2a748792ca6aca194af47bd2052f73fa04df025d16143bd211e97a485651bbafd7c0cce2df743817311f2cdd22ae2d3fa324628de78be9753951862bac2196dc1e97d5757725ef9b49dd09085358e7577c327b9029bf91671b248eb098bf25ab40ce62790e1fc61ba29255b9926a8763f978ced65a7671753802f5f168daac53f1b9cf14f8d23a37249b5d426e95b2549e6970402db086abe7a6eaa5c38d6e0d19d543e0d5fc2388f09e2d68e001613906ec3dc9bb212cc5ca6734d1cb3c136bc291fb77a11200a12ab74329d73ac1873924d167bbb88c364acd11cee13b06f24570004fca8a749b22c363c304b55f9d923b5c753c542607888bf5d4290a14dc95f1ca4847d5904dc958fd60a0a3b07b1e4062be755d80ccdd31bdbfa142ad69fc25e0535782b329f550c0334707504fe099f089a9393922780e7566e327f35647efbbde1a7ab0e5934d1425bfa6df72f427bd53f94993774435bbb9e4fab2e11e993117e86be5b650770ea6b2427ff894b5946644aaf733b8a43098db2ab723899707ebd7be283f4ec94464f35ef0054f479e41ed8bc9765428a1df41af43a874ccf4f243ef53fbccdc205428c259284a136f712846b8aeb857c5e9c7615498dcb7ddbfdb2f37b82e765e3963358224aa57038f2476d08f39b43629e22eb4a7c61f079c8e3898e6462d4590e947e377321a4c3487f661db69a8a53f65c502857128ce2832ad587170f3b5892fbe7551ff975e400d725779f66c07ccd9bab0d46a348f91c95fabb79d65f981eb40de467fb1543917f27e82f7ac82e568af6ca3dbdf994ef5ec0660296c99e3b43634439fce4528a6c0b36312cdfc5837fc8f7b612f8fdd80a9a12cad5e11aa3f1265204fca22a0ced77444477dbfaa2f022a78fd628c96cb2e19def9d6059a09d5177e559a3da3fdc59aae54f59f64a31ee358260d5cbe3d3414f80cab780d4bfbaa8ad34d6635c89d0608fc796ec45d1e2917415f99dbab529447bc10ff91cecec723886ace57d692480ab2758c73c4dfd7176d15b954ce7ac858cceb3ec57d0ef140b2d11ac0da1d4923de0b40513955b3a9a41638bbb43138e504f40d9e4e8e11d880a2fb9757d3b30e61e0ad9e0b23649013f1353ec647b48ff1270e13b3b4e60d2cc9176bbfdd640b4d89b4c55fac42f2b12fd626de6ded6f5d69f785dcdf0619eff06f6f21fd3f87061ea2625e660b81be9bee1e45e2a137ba59ae24a0304091491586023de795a28a50a797f83cf54f6feade2bb8fbead4831bbcb3d84f3bbc797971191670f6cbf3f579e2151e092b4b34a4a17c7aab4807a48059ac667dcf77565d1402f29ae057f8f22c918477071a142c601cbd5a7d8100e7bb4c05a5017b08d358911379c41933ca063660f87294ac70eed5686c3b89f0254411b50d03440e47199d61336b01ebd95f7b1df4e48b16f62f18499e1bc2a83f2d253e9bc27742e5e79312ff2653d1186343bc66dfe5f278a4cfa0260357443fdc399ab4751262032f2c7b8ffad58304ae793d3c6e0adda476398babf6bdb0cf327c52816d37f56e85d0e1d0a8c5940ed9ec572a83df58c3406a9a7d3e1612070e9da335b5456ab32d14b65a5518d9ba7e2ee8f8db0a4f393ecbcf96520a29e311f083c8a17f97e6047dae1975971b11179dda5097c99baff1dbd3cc52dac09ff40e4ee502331175a0e242ab6de861577bec8449559dc7aec24d1cf99aaf8085015f2906fdf47fc4649a51946f995e625a344423f86dfc7a54635a8d0ae20f09fdd14b953796426b78669ccd80466993339b31f8c81b1e7bd9754d17b74e6f033728b140ec16f402c4575de437b44aa3924c290fe99117f1dd306afff40f80c67e8023ecebc1457bac8204c24cd364fc7dc69257713f9e19a2d3f7f00b2c1592145fc737fbfcec4529b38b3bfbaae46c5355899985cbe3cf8ad8a66ad2de507aa0f375c0f5f4dde399c253f438565a76a88d9b6cc52982978f92a333dd71412edd9a5c6842afadbfcec4125f5d1fa885bf2db16b33983b7f895202d87839fa2b0f62380148b516b11512d681126068baca8fed08c713ceece96a7958dec3d93e75c57c48fcf984cedf23db7f3f4a8b094dd33292ee72c76e68917753d456a13effadff666c90c3d78685894e6386f937c98db8f7d5e9110265501fe4cfaf9e1da4f7c750c6491b5b05e5e201b56e4572f044abfdc0e0c5090d4255bf84c763be481e20151b5be851a49189d03403b8021f0fb9b34fefa65ec50792ae3194aca836e0d08ff5d0238ebfbab11e6dd2f0e3192e145f0dcffd37669902c0c8875c1775095736df03c37820f64cc207966a7ab1f5012341f984134a49e222f2476997685a5ccf6f36247f9520254edfd85a89db8291b35f78b8bc4cd55591f35ba76154e7ebdf1f88eed9b20278d0fae5fe29376046475ea5726877f1c66ed8f520de4c3629e8b18293909f53254ba6c922b3f80d3fb8121c73cf32f75beabad3b5e39f871fe8c21f03f8616a12a4fa3338d5def45c489ab54bac4d72215e13652abe7c22c55a05fddb29349275afb562f19612f6bbffa6850397411f4e6e1f1c9d85649d773f50dff06e3cffd231c6588e256cdc00a5fe8ee7adbbd935cad0300746911c31b344ab5393a4046317704a4a27a2f17a0e8e513134e4d5d79de844f3da8a5b98469fccb28c90d9c8ee0091e3135ee0c94373a9d11a97a0ae96767db9c575d42965740907ee42c9f35bdd17b32405f4fd64a58a1290b75f05082b0f3ccc3d01a82f3e146d4973995abb894fade1a12aa054015da9aa6528c38f4749eb5d45edb51e845d0bc36894cdcc68b6937aa710d2d8a47005cbd35f7b6c1ce5f001ba2054e2ae587055d1df4062603c15872e7e26d3b4b27f5fb8cefcfe1849c08f6aa7d57f8329cbb0ef7dc01c9798ffc0983d3d50b1bc15826f94841115359458f1611b5d98ca240bbcf0c12bde788ae2f3d8ad1daa69d6c51124be724bfcf61fc777fc6437572dcbb3c8b46b298a78051545ca6e25668f859ec82cd65ba1f099b7a76ff70ff28c266c860520fb690fd9b081fd3f3b3757d40bc49e3cf2ad99cf25211fe5877e33c0516681a8b50d4fec5e2b987965b887dc0a584fbb4de1e46b1d509636a1c8705ab56322e5cce98dbdd12f9cc65e7e48267a1fc31c6ab3f6b2b5d0858f5dffdd66d3f97770662d4801aff5a22b123570835d1821c7e9a9b5b854500e7c1f426c0b61464369a29b573ddc2360c1a03ffff62fc7751dd01bdaf20c4a0550dc2be0b93fd75e2549a04ab033178a82070450e57dcfa756b8dec51d7401bfbf7a0075bf9331a6826466a7525453f274e464a9f01bad9ebf57385e42299d00e55da9d9f3fef5b6a66f6b92eb2dcfde4be22e291a1f003276437c514247805b75d2bb17ee06102f5744bc59500e3589b0387d39e553fa16d019cd851603f7912bd01660b5221b925d813c2cadf7278fb6cbead9ff118419e8fc8ac26956b8defc1663f8c5915d0fa2294d5b5c5b36a4029c26f5bb378f232a613d26411c85da90566b7aff56ec055f77934135da07ea66614bd2014962570065a40cb2fafed79383af69deec71e572e7d3d9d22db632e86fe54442ed3816b4f1ac4a16957bce59d27ce4f589bd3d00dcd90d5d6560c56f068904a94819f7d26e90fcff0b7f883d6229a76887fc055d2076a7e0d0e8e720af3f42337b7eda8c45f154b14b9023775df894509aeed59ab9c0dba9cc137f6fb193baa4b5ba1a39133511dc85b32c102cf69e6686937570c16bea42866575222cd98487ce55e044e3292955bb3e152cde52edd6fcda1c8fddc673f5e28bc63b46a2769da341f8c6344d1540d593f2c3ba69d1209099c2847b6fd9159688089a7397eb5dfd54b0cc69f19bd194f270bad9104be71e94a61f1303d6ccb266d3a1039d79c044286d3c2f4ed69955507756092b95abed6b5eb13bde4684d20b3033af5d4b23ad54915d6f6682964b2fd5493a2efdaa98615194e41d4bdd6a5dff8a0096476400b6f9cd5e42bda15b7745c813e3914328bedae434721a756fd08e950c768dbee5f176c6f19cb5fb6c2dafe5bc89599c3275f8f24a234e44c361f59ab1747c8ac85fd9ba3d83c96e436540955f3d6920336b325a188e645fb934071617769ce211021ecc782cd7076405bdda479512118b8b2f560e45b5ad2b929495a492621a9d2f7468174f3eb556c6e05ef27b0f51ffe8deeffdf49f8e84c08f563322815a878905203bb5fcd8461446c950752b0f0a4db360c1d25f63e37aef28717dcaae7d3554e037f7c66e7e31cc8dfb40e07bbd720a1c904f5654bbdb134ff4086bef953b94f510ac3953e85ae37c0d35255aac10ac7142db7512f3f3ac60c6e5168d849c17407cd70991cb7ce5662b00335ef44a257edb30312d5d3af3e6e805fc9cd4c2fac0685909d61defbb9481d9becd8e2ed942d1cd40246797524154d88294fab69b9afd460c0365b9a1f23653361a75285d42d5004f097227d6ace144f7f14a31dfc5e8f726349d968e87275e778201c98cd245bf3410baf442947ef95e70294c426227b4d1fcb7c1887271281d6346ac6cfe508b1fb6c7ce5a525a1b694830572f51258cdc89945ab3861dcee42c4746b0229c74d3a67ad308046bdc10666f32e597984bc6f8d00810eac47867a834e01e1de3066ae2061ac2cd38228e21ea8b2bbc
set_option maxRecDepth 200000 in
private noncomputable def parityCheck6 : PLift (parityRun W844Order.primeChunk6 parityValue5 = parityValue6) := ⟨by decide +kernel⟩

private theorem parity_exact : H2Masks.parMask 31111 (primes 31110) = parityValue6 := by
  change parityRun (primes 31110) 0 = _
  rw [W844Order.roster_eq]
  unfold W844Order.primeRoster
  rw [parityRun_append, parityCheck0.down, parityRun_append, parityCheck1.down, parityRun_append, parityCheck2.down, parityRun_append, parityCheck3.down, parityRun_append, parityCheck4.down, parityRun_append, parityCheck5.down, parityCheck6.down]

private def squareValue : ℕ := 0x6eec6eaec6eae6eaaceeec6caeceeee6ea6ceeee2eaece0666eae4eeee66aece6ae6eaecceee6eaeceee66eaacaeee2e86ceeee6eac8e2ee6eaaceeae4eacce6ee4eae4eeee6aaecee4e6eaeceeee6a2eceeea6eaecceee6eaeceeee66aeceace6e2cceeee6eaecae6e6eae0aeec6caeceeee6eaec6eee6caece6cc6aaeceeee2aa6ceeee2eaccecee6eaeceeee66ae4eeae66acceece6eae86ee66eaecaece6e8eceeee6e2ece6e26eaac6eee4eaeceeea6eae4eeee6a8eceece6eae8eeee6e2eceeea6eaecceee6eaaceeea6eaece8ee66acceeea6eaecee6e6eae0eeee6caeceeae6eaac6eee6caecceec6eaeceeec6ea6cece62eaececee6eaec6eee66aecceae6eaeceeee6eaeceee66ea6caeee6e8e4eaee6eaece6ee4eaaceeea4eaeceeae6eae4ee6e68aeceace4aaeceeee6c2eceeea6eaecceee6eae8eeec6e2cceaee6eacc2eee6eaecee6c6eae8eee66caeceeee6eaec66ee6eaeceeec2eaeceeee6ea4ceeee2eaece46e6eaecceee66aecaeae6eae8eeee6eae8eec66eae8aeec4e8eceeee6eaec66ee6ea2ceeea4eaeceeee4c8e4ceee6aaeceace6eaecceee6e2eceeca6ea2cceee4eaececee6eaeceaee6eacceeee6eae4ee6e6eae86eae6caeceeee6caec6e6e66aeceeec6eaeceee66ea6ceeee2aaececee6eaecceee66aeceeae6eaeceeec6ea6ceee66aaecaaee6e8eceeee4eaece6ee6eaaceeee4eaecee6e6e264eeee6aaecaece6eaeceeee6c26caeea6eaecceee6e2eceeee6eaecaaec6eacceaec2eaecee6e6eae8ceee6caece6ee6eaec6cee2eaececec6eacce6ee6ea6ceeee2eaececee66aeceeee26ae8ecae6eaeceece6e2eceee66eaccaeee6e8ec6eee66aece6ea6eaaceeee4e8eceeee6eae46eee6a2ecee8e662eceeee6e2aceeea6eaecccee6eae8eaee6eaeceaee6eac4eeee6eaecee0e6eae8eeee6c8eceeee6eaec6eee6eaecee646eaeceeee6ea6ceeee2eaac4ce66eaeceeee66aeceeae6ea6ceeea6eaeceae66eaecaeee4e8eceeee6e8ece6ae6eaacee6a4ea6cceee6a8e4eeee6aa6ceece6eaeceeee6e2eceeea6e2ecceee6eaecaaee6eaeceaec6ea8ceece6eaecee6e66aa8e6ee6caececee2eaec6eee6eacceeec6eaeceeee6ea2ceeee06aececee6eae8eeee66ac4ee8e6eaeceeee4eaeceee66eaec2eae6e8eceeea6e8ece6e66e8aceeae4caecee6e6eae4eeee6aaeceece6eaaceee66e2e4ecea6eaecceee6eaeceee66eae4eaee4eacceeae6aae4ee6e6cae8eeee6caeceeee6eaec6ee66eaeccec86eaeceeee6ea6cc2ee2eaececee6eae8eeee66a6ceeae6eaeceaee6ea6ceee64eaecaeee2e8eceeee6e2ece26c6eaaceeee4aaeceeee6eae4eeee4aaeceeca6eaeceeee6e0eceeea6eaec8eee6eaeceeec6eaeccaee6eaccee6e6eaece66e6eae8eeee2caeceeee6aacc6eee6eaeceeec6eaeceaee66a6ceeee2eae86cee6eacceece66aeceea66eaeceeee6eaec6ee66eaecaaea6e0eceeee6e8ece6ee6eaacaeee4eaecaeee6eac4eeee6a8aceece6eaececec2e2eceeea6eaec8eee6eae4eeee6eaeccaae6eaccaeee4caecee6e6eae8e66e6caecee666aaec6eee6eaeceeec0eaecceee6ea68eeee2eaececee6ea4ceeee66aace8ae6eaeceeee4caeceee66eaecaeee6e8ecee6e6e8ece6ee62aaceeee4eaeceeee6eae4eeee6aae8eece6e2eceeee6e2ec2eea6eaeccecc6eaeceaee6eaeceaee6eacce6ee66aecee6e2eae8eeee6ca8ceeee6eaec6eee6eae8eeec66aececee6ea68eeea2eaececce6eaeceeee66aeceeae6a8ec6eee6eaecaee26eaecaeee6e8eceeee6ea6ce6ee6eaaceeee4eaeceeee6eaa4e6ee6aaece4ce2eaeceeee6c2aceeea6ea64ce6e6eaeceeae6eaece8ee6cacceeee2eaecee6e6eae8ee666caeceeee6eaec6eee6eaecceac6eae4eeee6ca6ceeee2ea6cecee66aaceaae66aeceeae4eaeceeee6eaeceee66caecae0e6e8eceeee6aaece6ee6e2aceeee4eaeceeee6eae4eeee6a2eceec66eaecaeee6e2ec6ee86eaecceee6eaeceeee4eaece2ee6eacceeee2eaecce6e6eac8eee66caeceeee6eaec6ee666ae4eeec4eae8eeee6ea6caece2ea6cecee6eaeceeee66aac6eae6e8eceaea6e8eceee26e8ecaeee6e8eceeee4eaece6ee6eaaceeee4eaaceeee6eae4ecee6aaeceece2eaeceeec6e2c4e66a6eaecc6ae6eaeceeee6caeceaee6aacceeec6eaacee666eae8eeee6cae4eeae62aec4eee6eaeceeec4ea6ceeee6ea6ceeee2eaece8ee6eaeceeee462ec6eae6eaeceeee6eaecee666eaecaeee6a8eceeee6eae4e6ee6eaaceeec4eaeceeee6a2e4eeee6aaecaece2aaeceeec6e2eceeea6eaecceee6eacce6ee6eaeceace2eacceeee6eaccee6e2cae8eeee4caeceeee66aec6eee6eac8eeec6eaeceece6ea6ceece2eaececee6e0ec6eee66aeceeaa6eaeceeee668eceee66eaecaeea6e8eceeee6eae8e6ee4eaaceeee4eaececee6eae4cece62aeceece6eae4eeee6e2e4eeaa6eaecceee6caeceeee6eaecaaee6eacc6ea66eaecee6e6aae8eeee6caecceea6eaec6eee6eaeceeec6ea68eeee6e86ceaee2eaececee4eaeceeee64aeceeae6eaecee6e6e2cceee66aaecaeec6e8eceeee6eaece6ee6eaaceeee4e2aceeee6eae4aeee6aaececcc6eaececee6e2ecee6a6eaecc6ee6eaece6e62eaeceaee6eacceeee6e2e8ee6a6eae0eaee64aeceeee6eae86eee6eaecee8c6caeceeee6ea6ceeee2eaec6cee6caeceeea66aeceeae6e8ec6eee6eaeceee66e2ecaeee6e8eceeee6eaac66e66eaacccee4e8eceeee6eae4eeee6aae4eece6eaeceeae6e2ecaeea6caecc6ee6eaeceeee6eae4eae46eacceeee6eaecee6e6eae8ceee6caeceeee6ea6c6eee6ea6ceeec6eaeccaee6ea6ceaee0ea6cecee6ea6ceeee66aecee2e4eaeceeee6aaeceee66eaecaeee2e8eceeee6eaece6ee6e2aceeee4ea6cae6e6eae4ecec6aaeceece6eaecceee6a2ece6ea6eaecceee2eaeceeee6eacceaee6eacceeee6eaece66e66ae8ceee64ae8eeee6eaec6ece6eaeceeec6e2eceeee6ea6c6eae2eaececea6eaecaeee268eceaae6eaeceaee6eae8eee46eaecaeee6e8aceeee6eae4e4ee6eaaceeee4eaeceeee6eae4e6ee2aaece68e6eaeceeee6c2ecece26eaecceee2eae8eee66eaecaaee6eacceeee6eacc8e6e6eae8eeee6caeceeee6ea6c6eee6eaeceaec6e8eceeee4ea6ceeee262ececee6eaecee6e66aeceeae6aae8eeee6eaeceee64eaecaeee6e8eceece6e2ece6ee6eaacae6e4ea6ceeec6eae4eeee6aaeceece6eaace4ee2e2ec6eea2eaec4eee6eacceeee6eaeceaea4eacceeee66aecee2e6eae8eeee6c8eceece6eaec6e6e6eaecaeec6eaec6eee6ea6ceeea2eaececee6e8e4eeee66aeceeae6eaeceece6eaecece66eaac8eee6a8ececee6eaece2e66eaacecee4eae4eeee6eae4ee8e6aae8eece6caeceeee6e2eceeea6eaeccee66eae4eeee6eaece8ee6eaccceee6eaecee2e6eae8eeee6c26ceeee6eaec62ee6caeceeec4eaeceee66ea6ce6ea2eaecec6e6caecaeee62aeceeac6eaeceee66eaeccae66eaecaeee4e0eceeee6eaeca6ee6eaaceee84eaeceeee6eae4ceee6aaece6ce6eaececee2e2eceaea6eaccceee4eaeceeee66aeceaee66a4ceeee6eae8ea6c6eae8e6ce6caeceaee6eaec6eee6eaec6eec6eacceeea4ea6ceeee2e8ececee6eacceeee66aeceeae6eaecee6e6eaacaae66eaec2c6e6e8eceeee6eaece66e6eaa4eeee4aaeceeae6eae4eeee68aecee8e6eae8eeee6e2eceee26eaecceee6eaeceeee6eaeccaee6cacceeae6eaec6e6e6e268eece6caeceaee6eaec6eee4eaecaeec6eacceeee2ea6cee6e2eaececec6aaec6eee66aecee2c6eaeceeee6eaeceee66e2ecaeee6e8ecaeee6eaece6ec6eaaceeee4eaeceeec6eaa4e6e42aaeceece2eaeceeee6e2cceeea6eaccceee6eaeceeee66aeceaee6eac8eeee6eaecee4a6eae8eeee6ca6ceeee66aec6eee6eaeceee86eaeceeee6e868eeee2eaece4ee6a8eceeec66aecee8e6eaaceeee66aecece66eaecaeee6e8ecaeee6eae4e6ee6eaaceeae4eaec6eee6cae4eeee6aaeceece6eaeceee26e2eceeea62a6cccee6eaecceee6e8eceaee6eacceeee6ea6cee2e6eae8eaee6caeceeee4eaec6eee6eaeceeec6eaecee6e6ca6ceeee2aaececee2eaaceeee66aeceeae2eaeceeee2e2ecece66eaecaeee6e8eceeec6eaece6e66eaaceeee4eaece6ee6eae4eeee2aae4eece6eaccaeee6e2eceeea6eaecceae66aeceeee6eaa8eaee6e8cceece6caccec6e6e2e8ceee6caec6eee6eaec6eea6eaeceee46e8eceeee6ea6ceee626aece4ee6eaece6ee66aaceeae6eaececee6eaeceee66eaecaeee6e8a4ceee6eaece6ae6aaaceeee4caeceeee6eae4eeee4aacceec66eaeceeee6e26ceeea6e8ecceee6eaeceeee6caeceaee6ea4ceeee6eaecea6e6eae8eeee4cae4eeee6e2ec6eee6eaecee6c66aeceeee6aa6caeee2aaececee6eaecee6e66aeceeae6e2eceaee6eaecaec66aaeca6ec6e8eceeee6e2ece6ee6eaace6ee4ea6ceeee2eae4eeee6aaccecce6eaeceeae6e2eceeea662ecceee6e2e8eeee6eaeceace6eacceeee6eaecae6a6eaa824ee6caeceeea6eaec6eec6e8eceeec6e8ecceee6ea6ceeee2eaececee6e8aceeee66aececae6eaece6ee6eacceee66eae4aeee6e8eceeae2eaece6ee6caaceeee4eaeceeee4eac4eee66aaeceece2eaeceaee6e2ecceea6ea6cceee6eaeceeee6ea6ceaee66acceaec6eaecee6e4eae8eeee6cae8e6ee6eaec6e6e6eaaceeec6aaeceece6ea64eeee2eaececee6eaecee6e662eceeae6eaecaeee6eaeceee46eacc2eee6e8c8eee62eaece6ee6eaaceeea0eae8eeee6eac4eeee68aeceece6e8eceeee462eceeea6eae8ceee6eaeceece6eaaceaee6eacceeee6eaec6e6e6eae8eeea6caec6eee6e8e42eee6eaaceeec6eaeceeee6ea6ceeee2eaacecee6eaececee66aeceeae6eaeceeee6eae0e6e46eaecaeae6e8ececee6cae4e6ee6eaaceaee4eaeceee66eae4eeae6a8eceece6eaecceee6e2eceeea6ca6c46ee6ea6ceeee6eaeceaee6eacceeee4eaecee6e2eae8eeee6caecee666eaec6eee6aaeceeec6eaccecee6ea6caeee2eaececee6e2eceeee66aec8eae6eaec6eec6eaeceee66eaecaeee6e8ace6ee6eaece6ee26a8ceeee4ea4cceee6eae4eeee6aaecaece66aeceaae0e2e8eeea6eaeccece6eaece6ee4eaeceaee6eacc6eee6eaecee6a6eae8ceee6c8eceeee6eaec6cee6eaecee6c6eaeceeee6ea2ceeee2eaececee6aaeceee666aeceeae6eae4eeee6eaece6a66eaacaeee6c8ecaeee6eaece6ee4eaaceee64eaeceeee6eae4e6ee6a0cccece6eaeceeee6e2eceeea6ea6c8aee6eaeceaee6eaeceaee4eacceeec6eaecea6e6eae8ee6e4caece6ee6aaec6eee6eaeceeec6eaeceeee6ea6ce4ee2e2acecee6eaecacee66aeceeac2eaeceeee6eaeceee64eaeca6ee6e8cceeee2eaece6ee6ea8ceeee4eaecee
set_option maxRecDepth 200000 in
private noncomputable def squareCheck : PLift (H2Masks.sqMask 31111 175 = squareValue) := ⟨by decide +kernel⟩

theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by
  unfold negMask
  rw [squareCheck.down, parity_exact]
  decide +kernel

theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by
  unfold posMask
  rw [← NLm_eq, squareCheck.down]
  decide +kernel
set_option maxRecDepth 200000 in
private noncomputable def sealed_RLm_eq : PLift (RLm = prior 31110 3 (primes 31110)) := ⟨by rw [W844Order.roster_eq]; decide +kernel⟩
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := sealed_RLm_eq.down
set_option maxRecDepth 200000 in
private noncomputable def sealed_MLm_eq : PLift (MLm = primesIn (primes 31110) 2343) := ⟨by rw [W844Order.roster_eq]; decide +kernel⟩
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := sealed_MLm_eq.down
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact 30110134441897 31110 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A
theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 A S)
        (W844MiddleExact.runExact 30110134441897 31110 2343 175 S n (Nat.add A S))
    rw [hb, ih]
abbrev At (A : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 A = v
theorem beginState : At 0 0 := start _ _ _ _
theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175)
    (by decide) (by decide) sorted31110 (by decide) hS n A
  have eqStep : state 30110134441897 31110 2343 175 (A+n*S) =
      state 30110134441897 31110 2343 175 A + W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
    exact Int.modEq_zero_iff.mp hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
end W844Large4
end

section
open Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep
open H2MiddleChain H2TargetOrd H2SegT H2Count

namespace PublicPrefix

noncomputable def entries (y r : ℕ) (z : ℤ) : Finset ℕ :=
  (Ico (y / r + 1) (y + 1)).filter
    (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, r < q)

noncomputable def signed (x y r A : ℕ) (z : ℤ) : ℕ :=
  ∑ j ∈ entries y r z, ((range (min ((x / r / j + 1) / 2) A)).filter
    (fun i => ∀ m < r, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card

noncomputable def part (x y Re A : ℕ) : ℤ :=
  ∑ p ∈ (Ico 17 Re).filter Nat.Prime, ((signed x y p A 1 : ℤ) - signed x y p A (-1))

theorem rough_iff {y r n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hn : n ≤ y) :
    (rough y r PL).testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q := by
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  unfold rough
  rw [testBit_roughMask (by omega) hpos]
  constructor
  · intro h q hq
    by_contra hc
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
    exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
  · intro h p hp hpd
    obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
    have hpp := ((hPL.mem p).mp hpl).1
    have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
    simp at hpr; omega

theorem sign_eq {x y r A mask : ℕ} {z : ℤ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hsign : ∀ j ≤ y, mask.testBit j = true ↔ 1 ≤ j ∧ Squarefree j ∧ moebius j = z) :
    signTotal x y r A mask (rough y r PL) = signed x y r A z := by
  have hset : bits (mask &&& rough y r PL) (y / r + 1) (y + 1) = entries y r z := by
    ext j
    by_cases hb : j ∈ Ico (y / r + 1) (y + 1)
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hb
      have h1 : 1 ≤ j := (Nat.succ_le_succ (Nat.zero_le (y / r))).trans hlo
      have h2 : j ≤ y := by omega
      simp only [bits, entries, mem_filter, hb, true_and, Nat.testBit_and, Bool.and_eq_true,
        hsign j h2, rough_iff (r := r) hPL h1 h2, h1, true_and]
    · simp [bits, entries, hb]
  unfold signTotal prefixTotal signed
  rw [hset] <;> rfl

theorem part_eq_state (x y Re s A : ℕ) (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y + 1) (hs : ∀ m, m * m < y + 1 → m < s + 2) :
    part x y Re A = state x y Re s A := by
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
  unfold part
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro p hp
  by_cases h : 17 ≤ p
  · simp only [if_pos h, level]
    rw [sign_eq (mask := posMask y s (primes y)) (z := (1 : ℤ)) hPL
          (fun j hj => testBit_posMask hPL hs hj),
        sign_eq (mask := negMask y s (primes y)) (z := (-1 : ℤ)) hPL
          (fun j hj => testBit_negMask hPL hs hj)]
  · simp [h]

end PublicPrefix
end

end W844MiddleSlice4_1

namespace W844Interval4_1

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 0 + v

theorem initialState : At 0 0 := by simp [At]

private theorem advanceBlock {A : ℕ} {total delta next : ℤ}
    (prev : At A total) (value : W844MiddleSlice4_1.W844Large4.runL 32768 1 A = delta)
    (sum : total + delta = next) : At (A+32768) next :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := A) 32768 1 delta prev (he := value) (hadd := by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert32768 : PLift (At 32768 (-6895673770)) :=
  ⟨advanceBlock (A := 0) (total := (0)) (delta := (-6895673770)) initialState (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert65536 : PLift (At 65536 (-13215863660)) :=
  ⟨advanceBlock (A := 32768) (total := (-6895673770)) (delta := (-6320189890)) cert32768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert98304 : PLift (At 98304 (-19334728457)) :=
  ⟨advanceBlock (A := 65536) (total := (-13215863660)) (delta := (-6118864797)) cert65536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert131072 : PLift (At 131072 (-25340457513)) :=
  ⟨advanceBlock (A := 98304) (total := (-19334728457)) (delta := (-6005729056)) cert98304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert163840 : PLift (At 163840 (-31309012010)) :=
  ⟨advanceBlock (A := 131072) (total := (-25340457513)) (delta := (-5968554497)) cert131072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert196608 : PLift (At 196608 (-37199076701)) :=
  ⟨advanceBlock (A := 163840) (total := (-31309012010)) (delta := (-5890064691)) cert163840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert229376 : PLift (At 229376 (-43034172286)) :=
  ⟨advanceBlock (A := 196608) (total := (-37199076701)) (delta := (-5835095585)) cert196608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert262144 : PLift (At 262144 (-48825694162)) :=
  ⟨advanceBlock (A := 229376) (total := (-43034172286)) (delta := (-5791521876)) cert229376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert294912 : PLift (At 294912 (-54466938530)) :=
  ⟨advanceBlock (A := 262144) (total := (-48825694162)) (delta := (-5641244368)) cert262144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert327680 : PLift (At 327680 (-59949688333)) :=
  ⟨advanceBlock (A := 294912) (total := (-54466938530)) (delta := (-5482749803)) cert294912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert360448 : PLift (At 360448 (-65303583908)) :=
  ⟨advanceBlock (A := 327680) (total := (-59949688333)) (delta := (-5353895575)) cert327680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert393216 : PLift (At 393216 (-70525307795)) :=
  ⟨advanceBlock (A := 360448) (total := (-65303583908)) (delta := (-5221723887)) cert360448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert425984 : PLift (At 425984 (-75603997396)) :=
  ⟨advanceBlock (A := 393216) (total := (-70525307795)) (delta := (-5078689601)) cert393216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert458752 : PLift (At 458752 (-80554955614)) :=
  ⟨advanceBlock (A := 425984) (total := (-75603997396)) (delta := (-4950958218)) cert425984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert491520 : PLift (At 491520 (-85357444171)) :=
  ⟨advanceBlock (A := 458752) (total := (-80554955614)) (delta := (-4802488557)) cert458752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert524288 : PLift (At 524288 (-90071890146)) :=
  ⟨advanceBlock (A := 491520) (total := (-85357444171)) (delta := (-4714445975)) cert491520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert557056 : PLift (At 557056 (-94682314429)) :=
  ⟨advanceBlock (A := 524288) (total := (-90071890146)) (delta := (-4610424283)) cert524288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert589824 : PLift (At 589824 (-99189061675)) :=
  ⟨advanceBlock (A := 557056) (total := (-94682314429)) (delta := (-4506747246)) cert557056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert622592 : PLift (At 622592 (-103569607184)) :=
  ⟨advanceBlock (A := 589824) (total := (-99189061675)) (delta := (-4380545509)) cert589824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert655360 : PLift (At 655360 (-107884574137)) :=
  ⟨advanceBlock (A := 622592) (total := (-103569607184)) (delta := (-4314966953)) cert622592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert688128 : PLift (At 688128 (-112096205158)) :=
  ⟨advanceBlock (A := 655360) (total := (-107884574137)) (delta := (-4211631021)) cert655360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert720896 : PLift (At 720896 (-116240294708)) :=
  ⟨advanceBlock (A := 688128) (total := (-112096205158)) (delta := (-4144089550)) cert688128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert753664 : PLift (At 753664 (-120314220546)) :=
  ⟨advanceBlock (A := 720896) (total := (-116240294708)) (delta := (-4073925838)) cert720896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert786432 : PLift (At 786432 (-124283797504)) :=
  ⟨advanceBlock (A := 753664) (total := (-120314220546)) (delta := (-3969576958)) cert753664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert819200 : PLift (At 819200 (-128187939259)) :=
  ⟨advanceBlock (A := 786432) (total := (-124283797504)) (delta := (-3904141755)) cert786432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert851968 : PLift (At 851968 (-132031130167)) :=
  ⟨advanceBlock (A := 819200) (total := (-128187939259)) (delta := (-3843190908)) cert819200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert884736 : PLift (At 884736 (-135786188465)) :=
  ⟨advanceBlock (A := 851968) (total := (-132031130167)) (delta := (-3755058298)) cert851968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert917504 : PLift (At 917504 (-139512812431)) :=
  ⟨advanceBlock (A := 884736) (total := (-135786188465)) (delta := (-3726623966)) cert884736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert950272 : PLift (At 950272 (-143166211441)) :=
  ⟨advanceBlock (A := 917504) (total := (-139512812431)) (delta := (-3653399010)) cert917504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert983040 : PLift (At 983040 (-146757194547)) :=
  ⟨advanceBlock (A := 950272) (total := (-143166211441)) (delta := (-3590983106)) cert950272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1015808 : PLift (At 1015808 (-150290755069)) :=
  ⟨advanceBlock (A := 983040) (total := (-146757194547)) (delta := (-3533560522)) cert983040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1048576 : PLift (At 1048576 (-153762916618)) :=
  ⟨advanceBlock (A := 1015808) (total := (-150290755069)) (delta := (-3472161549)) cert1015808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1081344 : PLift (At 1081344 (-157201958749)) :=
  ⟨advanceBlock (A := 1048576) (total := (-153762916618)) (delta := (-3439042131)) cert1048576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1114112 : PLift (At 1114112 (-160565357699)) :=
  ⟨advanceBlock (A := 1081344) (total := (-157201958749)) (delta := (-3363398950)) cert1081344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1146880 : PLift (At 1146880 (-163891549391)) :=
  ⟨advanceBlock (A := 1114112) (total := (-160565357699)) (delta := (-3326191692)) cert1114112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1179648 : PLift (At 1179648 (-167159554353)) :=
  ⟨advanceBlock (A := 1146880) (total := (-163891549391)) (delta := (-3268004962)) cert1146880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1212416 : PLift (At 1212416 (-170391188962)) :=
  ⟨advanceBlock (A := 1179648) (total := (-167159554353)) (delta := (-3231634609)) cert1179648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1245184 : PLift (At 1245184 (-173576509905)) :=
  ⟨advanceBlock (A := 1212416) (total := (-170391188962)) (delta := (-3185320943)) cert1212416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1277952 : PLift (At 1277952 (-176723165103)) :=
  ⟨advanceBlock (A := 1245184) (total := (-173576509905)) (delta := (-3146655198)) cert1245184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1310720 : PLift (At 1310720 (-179828284319)) :=
  ⟨advanceBlock (A := 1277952) (total := (-176723165103)) (delta := (-3105119216)) cert1277952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1343488 : PLift (At 1343488 (-182895219490)) :=
  ⟨advanceBlock (A := 1310720) (total := (-179828284319)) (delta := (-3066935171)) cert1310720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1376256 : PLift (At 1376256 (-185911984505)) :=
  ⟨advanceBlock (A := 1343488) (total := (-182895219490)) (delta := (-3016765015)) cert1343488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1409024 : PLift (At 1409024 (-188908239698)) :=
  ⟨advanceBlock (A := 1376256) (total := (-185911984505)) (delta := (-2996255193)) cert1376256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1441792 : PLift (At 1441792 (-191852597440)) :=
  ⟨advanceBlock (A := 1409024) (total := (-188908239698)) (delta := (-2944357742)) cert1409024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1474560 : PLift (At 1474560 (-194759097129)) :=
  ⟨advanceBlock (A := 1441792) (total := (-191852597440)) (delta := (-2906499689)) cert1441792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1507328 : PLift (At 1507328 (-197638905042)) :=
  ⟨advanceBlock (A := 1474560) (total := (-194759097129)) (delta := (-2879807913)) cert1474560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1540096 : PLift (At 1540096 (-200471274690)) :=
  ⟨advanceBlock (A := 1507328) (total := (-197638905042)) (delta := (-2832369648)) cert1507328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1572864 : PLift (At 1572864 (-203277522768)) :=
  ⟨advanceBlock (A := 1540096) (total := (-200471274690)) (delta := (-2806248078)) cert1540096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1605632 : PLift (At 1605632 (-206068785253)) :=
  ⟨advanceBlock (A := 1572864) (total := (-203277522768)) (delta := (-2791262485)) cert1572864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1638400 : PLift (At 1638400 (-208817024516)) :=
  ⟨advanceBlock (A := 1605632) (total := (-206068785253)) (delta := (-2748239263)) cert1605632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1671168 : PLift (At 1671168 (-211526356838)) :=
  ⟨advanceBlock (A := 1638400) (total := (-208817024516)) (delta := (-2709332322)) cert1638400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1703936 : PLift (At 1703936 (-214207114784)) :=
  ⟨advanceBlock (A := 1671168) (total := (-211526356838)) (delta := (-2680757946)) cert1671168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1736704 : PLift (At 1736704 (-216867574934)) :=
  ⟨advanceBlock (A := 1703936) (total := (-214207114784)) (delta := (-2660460150)) cert1703936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1769472 : PLift (At 1769472 (-219470644543)) :=
  ⟨advanceBlock (A := 1736704) (total := (-216867574934)) (delta := (-2603069609)) cert1736704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1802240 : PLift (At 1802240 (-222066944900)) :=
  ⟨advanceBlock (A := 1769472) (total := (-219470644543)) (delta := (-2596300357)) cert1769472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1835008 : PLift (At 1835008 (-224640002143)) :=
  ⟨advanceBlock (A := 1802240) (total := (-222066944900)) (delta := (-2573057243)) cert1802240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1867776 : PLift (At 1867776 (-227203104028)) :=
  ⟨advanceBlock (A := 1835008) (total := (-224640002143)) (delta := (-2563101885)) cert1835008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1900544 : PLift (At 1900544 (-229707594622)) :=
  ⟨advanceBlock (A := 1867776) (total := (-227203104028)) (delta := (-2504490594)) cert1867776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1933312 : PLift (At 1933312 (-232207632170)) :=
  ⟨advanceBlock (A := 1900544) (total := (-229707594622)) (delta := (-2500037548)) cert1900544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1966080 : PLift (At 1966080 (-234681051429)) :=
  ⟨advanceBlock (A := 1933312) (total := (-232207632170)) (delta := (-2473419259)) cert1933312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert1998848 : PLift (At 1998848 (-237113737540)) :=
  ⟨advanceBlock (A := 1966080) (total := (-234681051429)) (delta := (-2432686111)) cert1966080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2031616 : PLift (At 2031616 (-239542682250)) :=
  ⟨advanceBlock (A := 1998848) (total := (-237113737540)) (delta := (-2428944710)) cert1998848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2064384 : PLift (At 2064384 (-241936158750)) :=
  ⟨advanceBlock (A := 2031616) (total := (-239542682250)) (delta := (-2393476500)) cert2031616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2097152 : PLift (At 2097152 (-244312097047)) :=
  ⟨advanceBlock (A := 2064384) (total := (-241936158750)) (delta := (-2375938297)) cert2064384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2129920 : PLift (At 2129920 (-246666508209)) :=
  ⟨advanceBlock (A := 2097152) (total := (-244312097047)) (delta := (-2354411162)) cert2097152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2162688 : PLift (At 2162688 (-248984834659)) :=
  ⟨advanceBlock (A := 2129920) (total := (-246666508209)) (delta := (-2318326450)) cert2129920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2195456 : PLift (At 2195456 (-251289459140)) :=
  ⟨advanceBlock (A := 2162688) (total := (-248984834659)) (delta := (-2304624481)) cert2162688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2228224 : PLift (At 2228224 (-253584740504)) :=
  ⟨advanceBlock (A := 2195456) (total := (-251289459140)) (delta := (-2295281364)) cert2195456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2260992 : PLift (At 2260992 (-255850145523)) :=
  ⟨advanceBlock (A := 2228224) (total := (-253584740504)) (delta := (-2265405019)) cert2228224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2293760 : PLift (At 2293760 (-258089348239)) :=
  ⟨advanceBlock (A := 2260992) (total := (-255850145523)) (delta := (-2239202716)) cert2260992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2326528 : PLift (At 2326528 (-260312467953)) :=
  ⟨advanceBlock (A := 2293760) (total := (-258089348239)) (delta := (-2223119714)) cert2293760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2359296 : PLift (At 2359296 (-262520870493)) :=
  ⟨advanceBlock (A := 2326528) (total := (-260312467953)) (delta := (-2208402540)) cert2326528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2392064 : PLift (At 2392064 (-264707832081)) :=
  ⟨advanceBlock (A := 2359296) (total := (-262520870493)) (delta := (-2186961588)) cert2359296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2424832 : PLift (At 2424832 (-266870779467)) :=
  ⟨advanceBlock (A := 2392064) (total := (-264707832081)) (delta := (-2162947386)) cert2392064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2457600 : PLift (At 2457600 (-269027612964)) :=
  ⟨advanceBlock (A := 2424832) (total := (-266870779467)) (delta := (-2156833497)) cert2424832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2490368 : PLift (At 2490368 (-271162994609)) :=
  ⟨advanceBlock (A := 2457600) (total := (-269027612964)) (delta := (-2135381645)) cert2457600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2523136 : PLift (At 2523136 (-273272764015)) :=
  ⟨advanceBlock (A := 2490368) (total := (-271162994609)) (delta := (-2109769406)) cert2490368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2555904 : PLift (At 2555904 (-275367465784)) :=
  ⟨advanceBlock (A := 2523136) (total := (-273272764015)) (delta := (-2094701769)) cert2523136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2588672 : PLift (At 2588672 (-277443886189)) :=
  ⟨advanceBlock (A := 2555904) (total := (-275367465784)) (delta := (-2076420405)) cert2555904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2621440 : PLift (At 2621440 (-279506788805)) :=
  ⟨advanceBlock (A := 2588672) (total := (-277443886189)) (delta := (-2062902616)) cert2588672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2654208 : PLift (At 2654208 (-281550387026)) :=
  ⟨advanceBlock (A := 2621440) (total := (-279506788805)) (delta := (-2043598221)) cert2621440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2686976 : PLift (At 2686976 (-283575205294)) :=
  ⟨advanceBlock (A := 2654208) (total := (-281550387026)) (delta := (-2024818268)) cert2654208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2719744 : PLift (At 2719744 (-285592603280)) :=
  ⟨advanceBlock (A := 2686976) (total := (-283575205294)) (delta := (-2017397986)) cert2686976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2752512 : PLift (At 2752512 (-287582109564)) :=
  ⟨advanceBlock (A := 2719744) (total := (-285592603280)) (delta := (-1989506284)) cert2719744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2785280 : PLift (At 2785280 (-289558779764)) :=
  ⟨advanceBlock (A := 2752512) (total := (-287582109564)) (delta := (-1976670200)) cert2752512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2818048 : PLift (At 2818048 (-291521417071)) :=
  ⟨advanceBlock (A := 2785280) (total := (-289558779764)) (delta := (-1962637307)) cert2785280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2850816 : PLift (At 2850816 (-293466815800)) :=
  ⟨advanceBlock (A := 2818048) (total := (-291521417071)) (delta := (-1945398729)) cert2818048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2883584 : PLift (At 2883584 (-295400820062)) :=
  ⟨advanceBlock (A := 2850816) (total := (-293466815800)) (delta := (-1934004262)) cert2850816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2916352 : PLift (At 2916352 (-297320552941)) :=
  ⟨advanceBlock (A := 2883584) (total := (-295400820062)) (delta := (-1919732879)) cert2883584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2949120 : PLift (At 2949120 (-299222781713)) :=
  ⟨advanceBlock (A := 2916352) (total := (-297320552941)) (delta := (-1902228772)) cert2916352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert2981888 : PLift (At 2981888 (-301120520581)) :=
  ⟨advanceBlock (A := 2949120) (total := (-299222781713)) (delta := (-1897738868)) cert2949120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3014656 : PLift (At 3014656 (-302998146219)) :=
  ⟨advanceBlock (A := 2981888) (total := (-301120520581)) (delta := (-1877625638)) cert2981888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3047424 : PLift (At 3047424 (-304854273547)) :=
  ⟨advanceBlock (A := 3014656) (total := (-302998146219)) (delta := (-1856127328)) cert3014656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3080192 : PLift (At 3080192 (-306704564681)) :=
  ⟨advanceBlock (A := 3047424) (total := (-304854273547)) (delta := (-1850291134)) cert3047424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3112960 : PLift (At 3112960 (-308539173034)) :=
  ⟨advanceBlock (A := 3080192) (total := (-306704564681)) (delta := (-1834608353)) cert3080192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3145728 : PLift (At 3145728 (-310368098080)) :=
  ⟨advanceBlock (A := 3112960) (total := (-308539173034)) (delta := (-1828925046)) cert3112960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3178496 : PLift (At 3178496 (-312182043201)) :=
  ⟨advanceBlock (A := 3145728) (total := (-310368098080)) (delta := (-1813945121)) cert3145728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3211264 : PLift (At 3211264 (-313971921599)) :=
  ⟨advanceBlock (A := 3178496) (total := (-312182043201)) (delta := (-1789878398)) cert3178496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3244032 : PLift (At 3244032 (-315754341663)) :=
  ⟨advanceBlock (A := 3211264) (total := (-313971921599)) (delta := (-1782420064)) cert3211264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3276800 : PLift (At 3276800 (-317530467102)) :=
  ⟨advanceBlock (A := 3244032) (total := (-315754341663)) (delta := (-1776125439)) cert3244032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3309568 : PLift (At 3309568 (-319295024447)) :=
  ⟨advanceBlock (A := 3276800) (total := (-317530467102)) (delta := (-1764557345)) cert3276800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3342336 : PLift (At 3342336 (-321035555424)) :=
  ⟨advanceBlock (A := 3309568) (total := (-319295024447)) (delta := (-1740530977)) cert3309568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3375104 : PLift (At 3375104 (-322775418494)) :=
  ⟨advanceBlock (A := 3342336) (total := (-321035555424)) (delta := (-1739863070)) cert3342336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3407872 : PLift (At 3407872 (-324502348697)) :=
  ⟨advanceBlock (A := 3375104) (total := (-322775418494)) (delta := (-1726930203)) cert3375104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3440640 : PLift (At 3440640 (-326221865160)) :=
  ⟨advanceBlock (A := 3407872) (total := (-324502348697)) (delta := (-1719516463)) cert3407872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3473408 : PLift (At 3473408 (-327925853381)) :=
  ⟨advanceBlock (A := 3440640) (total := (-326221865160)) (delta := (-1703988221)) cert3440640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3506176 : PLift (At 3506176 (-329615286704)) :=
  ⟨advanceBlock (A := 3473408) (total := (-327925853381)) (delta := (-1689433323)) cert3473408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3538944 : PLift (At 3538944 (-331303687279)) :=
  ⟨advanceBlock (A := 3506176) (total := (-329615286704)) (delta := (-1688400575)) cert3506176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3571712 : PLift (At 3571712 (-332972342547)) :=
  ⟨advanceBlock (A := 3538944) (total := (-331303687279)) (delta := (-1668655268)) cert3538944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3604480 : PLift (At 3604480 (-334632357821)) :=
  ⟨advanceBlock (A := 3571712) (total := (-332972342547)) (delta := (-1660015274)) cert3571712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3637248 : PLift (At 3637248 (-336279580983)) :=
  ⟨advanceBlock (A := 3604480) (total := (-334632357821)) (delta := (-1647223162)) cert3604480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3670016 : PLift (At 3670016 (-337919043599)) :=
  ⟨advanceBlock (A := 3637248) (total := (-336279580983)) (delta := (-1639462616)) cert3637248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3702784 : PLift (At 3702784 (-339542848294)) :=
  ⟨advanceBlock (A := 3670016) (total := (-337919043599)) (delta := (-1623804695)) cert3670016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3735552 : PLift (At 3735552 (-341161739566)) :=
  ⟨advanceBlock (A := 3702784) (total := (-339542848294)) (delta := (-1618891272)) cert3702784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3768320 : PLift (At 3768320 (-342767623174)) :=
  ⟨advanceBlock (A := 3735552) (total := (-341161739566)) (delta := (-1605883608)) cert3735552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3801088 : PLift (At 3801088 (-344369022181)) :=
  ⟨advanceBlock (A := 3768320) (total := (-342767623174)) (delta := (-1601399007)) cert3768320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3833856 : PLift (At 3833856 (-345958970417)) :=
  ⟨advanceBlock (A := 3801088) (total := (-344369022181)) (delta := (-1589948236)) cert3801088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3866624 : PLift (At 3866624 (-347536646769)) :=
  ⟨advanceBlock (A := 3833856) (total := (-345958970417)) (delta := (-1577676352)) cert3833856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3899392 : PLift (At 3899392 (-349102963812)) :=
  ⟨advanceBlock (A := 3866624) (total := (-347536646769)) (delta := (-1566317043)) cert3866624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3932160 : PLift (At 3932160 (-350667786449)) :=
  ⟨advanceBlock (A := 3899392) (total := (-349102963812)) (delta := (-1564822637)) cert3899392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3964928 : PLift (At 3964928 (-352217213123)) :=
  ⟨advanceBlock (A := 3932160) (total := (-350667786449)) (delta := (-1549426674)) cert3932160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert3997696 : PLift (At 3997696 (-353758310871)) :=
  ⟨advanceBlock (A := 3964928) (total := (-352217213123)) (delta := (-1541097748)) cert3964928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4030464 : PLift (At 4030464 (-355289981989)) :=
  ⟨advanceBlock (A := 3997696) (total := (-353758310871)) (delta := (-1531671118)) cert3997696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4063232 : PLift (At 4063232 (-356815641718)) :=
  ⟨advanceBlock (A := 4030464) (total := (-355289981989)) (delta := (-1525659729)) cert4030464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4096000 : PLift (At 4096000 (-358331017279)) :=
  ⟨advanceBlock (A := 4063232) (total := (-356815641718)) (delta := (-1515375561)) cert4063232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4128768 : PLift (At 4128768 (-359840111734)) :=
  ⟨advanceBlock (A := 4096000) (total := (-358331017279)) (delta := (-1509094455)) cert4096000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4161536 : PLift (At 4161536 (-361340041362)) :=
  ⟨advanceBlock (A := 4128768) (total := (-359840111734)) (delta := (-1499929628)) cert4128768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4194304 : PLift (At 4194304 (-362828914918)) :=
  ⟨advanceBlock (A := 4161536) (total := (-361340041362)) (delta := (-1488873556)) cert4161536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4227072 : PLift (At 4227072 (-364310820673)) :=
  ⟨advanceBlock (A := 4194304) (total := (-362828914918)) (delta := (-1481905755)) cert4194304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4259840 : PLift (At 4259840 (-365788513803)) :=
  ⟨advanceBlock (A := 4227072) (total := (-364310820673)) (delta := (-1477693130)) cert4227072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4292608 : PLift (At 4292608 (-367259053666)) :=
  ⟨advanceBlock (A := 4259840) (total := (-365788513803)) (delta := (-1470539863)) cert4259840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4325376 : PLift (At 4325376 (-368716919378)) :=
  ⟨advanceBlock (A := 4292608) (total := (-367259053666)) (delta := (-1457865712)) cert4292608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4358144 : PLift (At 4358144 (-370173419902)) :=
  ⟨advanceBlock (A := 4325376) (total := (-368716919378)) (delta := (-1456500524)) cert4325376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4390912 : PLift (At 4390912 (-371617373775)) :=
  ⟨advanceBlock (A := 4358144) (total := (-370173419902)) (delta := (-1443953873)) cert4358144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4423680 : PLift (At 4423680 (-373052027244)) :=
  ⟨advanceBlock (A := 4390912) (total := (-371617373775)) (delta := (-1434653469)) cert4390912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4456448 : PLift (At 4456448 (-374480134205)) :=
  ⟨advanceBlock (A := 4423680) (total := (-373052027244)) (delta := (-1428106961)) cert4423680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4489216 : PLift (At 4489216 (-375904075203)) :=
  ⟨advanceBlock (A := 4456448) (total := (-374480134205)) (delta := (-1423940998)) cert4456448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4521984 : PLift (At 4521984 (-377315304060)) :=
  ⟨advanceBlock (A := 4489216) (total := (-375904075203)) (delta := (-1411228857)) cert4489216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4554752 : PLift (At 4554752 (-378722922145)) :=
  ⟨advanceBlock (A := 4521984) (total := (-377315304060)) (delta := (-1407618085)) cert4521984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4587520 : PLift (At 4587520 (-380121953383)) :=
  ⟨advanceBlock (A := 4554752) (total := (-378722922145)) (delta := (-1399031238)) cert4554752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4620288 : PLift (At 4620288 (-381518644281)) :=
  ⟨advanceBlock (A := 4587520) (total := (-380121953383)) (delta := (-1396690898)) cert4587520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4653056 : PLift (At 4653056 (-382905185933)) :=
  ⟨advanceBlock (A := 4620288) (total := (-381518644281)) (delta := (-1386541652)) cert4620288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4685824 : PLift (At 4685824 (-384283514050)) :=
  ⟨advanceBlock (A := 4653056) (total := (-382905185933)) (delta := (-1378328117)) cert4653056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4718592 : PLift (At 4718592 (-385654186178)) :=
  ⟨advanceBlock (A := 4685824) (total := (-384283514050)) (delta := (-1370672128)) cert4685824.down (by decide +kernel) (by decide)⟩

theorem m4718592 : At 4718592 (-385654186178) := cert4718592.down

end W844Interval4_1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  have hp (a : ℕ) : W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 a = W844MiddleSlice4_1.H2MiddleChain.state 30110134441897 31110 2343 175 a :=
    W844MiddleSlice4_1.PublicPrefix.part_eq_state 30110134441897 31110 2343 175 a
      (by decide) (by decide) (by decide) (fun m hm => by nlinarith)
  change W844MiddleSlice4_1.PublicPrefix.part 30110134441897 31110 2343 4718592 = (-385654186178 : ℤ)
  rw [hp 4718592]
  simpa only [W844Interval4_1.At, W844MiddleSlice4_1.H2MiddleChain.start, zero_add] using W844Interval4_1.m4718592
