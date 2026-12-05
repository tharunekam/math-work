import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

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
set_option maxRecDepth 200000 in
def sortedB22301 : incFrom (primes 22301) 0 = true := by decide +kernel
theorem sorted22301 : (primes 22301).Pairwise (· < ·) := (incFrom_spec _ _ sortedB22301).2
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
open W844Order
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
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
end H1P2E
end

section
open W844Order
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun
namespace W844Large3
def PLm : ℕ := 267784510865627559837990493698699850393522838910026253678093624166408339300089633111480912963758292472206001773785252811251083430147401880279894716919047493484162824325140595977062379726626383279298738076297566980062219723156019246878353519008954514438041784103323431158982629586022879795969476056615955895782067439635223721344748547667801277694876315983853138586862324375763501345587590281284076830654366942119962322317644106566032367619272758784177095733700381940336615913836967937581311202054861001005544799284338840064001722620446986797190978827354337984100994220594736559786445584205043633031741524863011726166114799307129361864630835040928064062768850759937208224254907508673549426921894319469342523851206920620840915338924170060859118372903224330513623081559691050083167190953163815903051102476524985694736351724892341288578107254540469820285096083350752316384353304301136108698581833045128425593480478728156886949013769589944213668518986163559679106897935911917813556425644102765923805258658281625765813798701932663764763506552246579280263151488870101508646490973515151026351421929375544637141994939018144632827276112215698694460224044451815989865180819498269772387841768403155349968545142787299689894839196905662103256368118392578134008441167571100726799298999370449913134138473610731644182404224968418304101358947611924011551012297663508879940586147873392484713498594939732614886288622144152724395118605271033701667598966255807366830220728355495979720386438024849501633342431799680653896343661711314893070029684330598175366102412892884260409241228230809469192475771979458995735691311595751805796355859994859040798048844371475038565915878226163522791349234372739215740991716044078760463614128161406569013126011199012338319907752550437097353114279033013410454188652318184703858694092880534081953074626686220025583424910088046606104275031578958961746691734935567129507747618710368526385322920125628359080594516923470130553896627568364567260545155299331018843478251177850345926135013961137539730517940022556862365263707077705771841405783113343773712361494023598651335678256396831206122207182647565586770907688986643228909924861825638566564411185216887451451553570599728276479989852339610618579246350146402779194902133415659451598066537467217813379316028535968830372244351478058322438920844962688689102166615741110995025690338119047270641807630816670659223684201330386217634891722712866472478097148095529163745660038027357276069691333739099613020392031829264929718177525538392996352513867224610850666607405551519058376983876381537370683469825385912286257621544641942027780487689580267799364554764595042961670147844914751077823945904005632734982946958483358781871793790036657014606254809387777903763331381337534252568793309211851303504310471578176737938130205572896484129016798767966356968894604695549861847860126926647869829197512309782048507040075181491390295683846292227276412550477790041249787284238645763799610418585674185577392339524024014781752574377796430407063297311713285173509801424205255201023987268168611049738109780215015852538687009334185558849665613720919686694143635789770353246982318572533564666490720257571822630569426701924165431490187157297231644938981424255560832841103070371289682222578380899128117857639224409233775095149480040989691776195199063266317529531117620517059975152044002128733985306197706362797387646292148885364188436368921874889301110036947752331905993610791780319268936287698582915953436555506813777188422034992389164508627914969619685753900247901722145870749515255119659545575418787679001052172641545177265482755344895064623535571182496591548477238466177797340363161512299874353459682307198990537793120228331410093209932213342812586200642551043714148067909843711270400574511950916065042881957601020377006030185523887033412886148247310016524343276825420840542360101725596283856676744566423767911244595318927662569763539306432734055779413565277997256221426522183555557391159625077268308069917482920308879488852701905284000022550266041486402612626444800262287769412258675334001115426775594784817099937638039894298048057384988301604193929388495816037899345933476165340554608656971838379326258729169637452170502526504504334438672174681636901568133346607882304021096896178083018195552732825657251351580412550386289494450604841262199001913440265097929621507441860533975790963605317541705754863280525694307699878184158035524125615126921446999553915939797964673365577949937577430657075756186880861990666330655604766479511506859448528658507259218859521039425365246708605147410513690201196983064667554177103297318029456145431061743956013356374056007053095212211625632983652981464649710136002254321234135038513806976321532981517370929292547819472320676248391849557578698401006402428115599179243501459752446398182268941236522497739460656663190575580678807707392824545280946328555403490931014958878099715094103197077351667927658076346236098051043739383504812384684163943390492051380430586109580685968758746120628500919613139429706929040604561123877770260883861997404588063782278690655475174800442641895200942220454030617850455491490778073279865879243793743748437761886221673808626545400693040109345760435280003678463943116721878433086528993804997273174282743754305943896524417396752923344092882953230290011086625837486459358000632728565909128630168427709075914418117505086283362312483284185426952773135094073651865565213329673299620521997105275853979597226911781321541741776124805980488708171448657045258269335266647065617018647603710764499426696000779929201414235676537071791932380076557974579851103630186830840791756060634572410267511940350720369841359104738976365443741500863060907563966355382557730247981332797282852742331464042145422836958804832732978987001805292593084214909435891371303183164854432528506154047663697056747217436015906700718278507862235929942263085133770485439938406244865181950090647458964581275410236085820689923671601357289419882114445789698088964519840711389378892226407964332688428136598294929136921605740851567957631256628713248192428492992796086156380054538961326541676607318143535780965065100078898126756855356868500722958307424220082927239567488138054992794858988321676824304783392861459144984992135067559791375005345393018999291523373562526934303273935230897638147400015342833507346814202689714269246968099459114870032245049186013112436956215806048704964630135141642520305230129318280088980207404489291994843591959044302991309875993972959493303940482573742539138478246157154640845496522688064310133933793657622313232172408746866529746880112857916054015620271585831451483933800750516903183875379306914879464996075354103435454308288406272967071558497220480121138931321437346029220963685651908904990240763078210165536885236225016257987269249759969353450562
def NLm : ℕ := 1643329750428903471545085387935687612814142306931033322823490959845005500486118620633443595405654307332311072558993558465820478961064791662883247152138491840271315468164841542010005849888191517989511294178597575071676464718845389994843763815052716900330957561525135859001504126371535423468225019564792897974723044759701324072370683586567287011992723823093143975624974913542660079345845039313190707504871898222575631730420396260469595174584303524373817157915161058842187703109455676589722887678859047186133243924232653633768452935149461721625474937508631715676615227929905983480496181258396824830425778011516675536194036294352727188674728648762768640358243589107818230656797202176579910841240409990539883339149887207419733459700683065143332494017919281825792671616159010692963655396938281892221462733637364883076015766121685695109468784239584866784516110023081549641271992598518796905412733290186721547098130336110382964843485994317175642317669311742284689895081149000733220759612664802598550432637283020386462561730054324241981935886534318758171040549387179504273759459621503586033518962463535752279968980082052337080794945859216472015926442924861768611862201551659684717462174686860659724217928661858846508902298364952968905764840846769536415545938613548618020139350420227491994848647091880053018112053226440109186020400162660230779601432825437964670082477006141261019197660880506080009380694756567653967912191117248704721191882833193346604277200448640866086648791727546158061463036623607610312769190534918719332228276709697759139142229221842054356365170944173642382244215274492722027847617077168560547788711620394543805038687407731823985936653040047001739526636683134408744481322826204285608111612073378017576875424198671150962544604355048098649124651676317964205903190337798836854589743237394332848635832213718784197398454771098056943889714570960054179367855868319595479501985900793735878863796753394887404893112465297698780688834342972519707021548633751074105927502299030823089682092936868144536955862860249124581841481840594082469194466690905038021131010112945520936519038398048564300830826781373519399459110567591049013961755103857685815092623562200141226506270036245495869011744157268936230137365723788811975101107694495815259954612118120789719174701398759245349211068879117996237879894220579134346706791106133918882442401627384398944924663233692753118332368071858296394136785242094408490702884957534149269213931280977702523866619564245908899091312909416074147435890107287831097693167595533102980287600353426643312393323027227690818693527833194932129717235630016159664956752515095898910442779987677462342321982315908961681432759120574336736330097215476778994133690330272341404884459426319219567797594736715443003042602815050567479824982382222427162113604391173306088470556755452729730911767733551725932302251399551231695605012911888796934922504632981144907708061151019984293024929306875800455135280943596499607683679358371373504291068596750527714684484023594704072308135269464307262712088755877047318603640533838482469057450858495894172338021866655008588011955040978671129783830742191392180244460217562484673583984764275301421371627384167123946209353162661090724646122810182221012678274459296041191561601244578854017099036425863133959893967146423377563957876337136868843215540258220215630059726856842914324656559045180672789118170494479574191144416071747210033827874901533063578130662681514229827394882822416522998652255585035668504949406991742216545796859739370766398444398620252737247459549493034550067411106742665299939819912065410129778910482053300681810904017382921386548089197334575742417346378823837698654977073689927104525024677639625756724160856536871838723499190560245200827882935113509804174436676066127410640838419308610207126821258691559585246709815193700404417977891886922480555458629100337992483231065046084666383186956689372524689775646947881276617606290282014135043146883969603612961513414894876571033742462690092111936077166535416021662927979218778148561561246944348156405465051112470842523873425571825157625968480383857829558748946787018349164922422810400919411479459143123370106441727873503851057326846617882248969205742817092057554707219580874399600029163199169525036814802981442667297956696226893469648817118100562900989594633087967476262887939356403541612856948529870658073995481796069530217341256148326034286358318249163685681872200996334897456279499563108641382693316958643861957612073774878195617976691336828716301307383315254368529274734023650343226102413303265672333302131644121601660056868607701958961541521780238405475698233291086830578656554243645426500504802780746744390634653887549059719527138124916617888614676526624986583644104758509925214393310938972978069105348095103544366272781472468587352747235191424361533142457024458463528140013317620908669346843279091032111751816669447552054960461319298395186921399213743630245642803056946356428464273787573895419123564106885781441329113193662961816192089520700736430108295378534911759519807872167519786357067295107585811256435975448530695451566580527104807297621844908019795596408334715648072909660408042527935111254624810295653217040210139251853727779637490510615876754215144123492919369697902750840221999015175765945480188177041868699910560887242047193352908182470126303912615854324833256272493589055938851748776416883024071579193933658837730034619476359786086868789203075699840176956078850618288226751797263871818317995287452084197741486779370779021916935020178386195285278302412580069817904478112444478866647590783339215904432424900216374604832034663685624359166877997976257024667469418799803267513092953534287985577493962298084741317034596881416681256987314678506132711778541546950856674789687774951275308257319119503611346130995200997124624259826434066853918584544280934538885438625224808428831177526502483548337026502517820239266509610256594093079725843541135850557599553451531369121937933301882523434180413444311732152945200109349016775857197680321793477463425242167012680328824996943018701342149501050394835728411676493701670153191672054913436188106047375202400616739577626666562011194448363808679250624335846861681487004363138488749182487605299937824020011818646647757503607739696172062349494322022378464515853969184695452787823325428867111763320013771867324638442527703584066273460881339520042149622896657959267534296106928168700871023890415361508613783961467520855373637718530305912806211757078992378411468838905763546568954337455859745763791465343224132738904877800451129712456245529921784819657118937107975609968692153849926767718397293269932388232346597229296383973409938138126693321351745551792141369186831646132911511637362310323819942942854192981851304298619467204016722316572375391978829004382875775182448812
def RLm : ℕ := 248240158032468219330717742099194769232921708620850883625080076274583333460594675156703969909186141647541168120298966051516692791106659712103991096938448681275428058195674696137116109496898762089157171085785643625651783976712421679215477730058922221826831117609548360067838244794148228503667776782282327953046278125110535698754881835851059184435450153491964778780925734507206382684428574580400440360626299661525319094514272272317313570998192517254443896988949934905945350496493189225332205521316053946153270156472023429826314664326195213508140764656735630214520860708456478135083392158916539455523921941249578319419282205608962684273053067870886747062559057310079380403524269853586732549975624213439823087665386025694608415796056213620399681269687202718461550956852048980699652286566307863762557872079161081933626497989304304296466079146872126173496353773457558911048603539043744041203532553798808057101346930614182952909874922879028636865617992273068660266257573436476821453164652000436344978491983142816278057610218025994782595660928287668173332762725544377168896739803733445836932304464394572166602539947380856670482047727794824509691845172246626218275422754343476918815482345288270088697114813636549688221816918729783366909296658124472123916979305982383064909363923729855548505084520212906253664381767047288266787883540724118357125682893807694322520566619216911917161004011371771955324064504845054861484932512122894986976848927777511996798045108075029521067583226703403368743537357782300914759372744558333128642083739527518231798679518659452716777999450337048499316396377629120263085008630011692658619975402213048128678370371707569821946387762415709881358258067694707916978303379399641902755147416597200699686111772341537180454083487643847303915774078908841066779558382165223078631075972414420422695669902746620696878475611803687285875848620507657260699305398058755943206670899401448587864903965735924932603605763848919105684060386567866791788914135021840646711889372164667013505896822034348854669945159650207377015880583733944234600953658478548249700482318865677555608416814415578622127001057090232523335546477642021456903657327410399059939006155235005963624861737809374611974347274560800997403381183118302407115686467399515078985101415269664928766450461251937060661645508104675998644729342546677603398480447737505458021075753505527053431048556629818798327190622721143840957316679719729902868026926735509335500413641655744717690448023682105448472971448166604641157112441629841368222382028020582885643469587386691546709174699515500706097435062491594041110322961839840430995480651698630383505790954383148333488776811588185176255793333580593437847917638275601726297611864937107968553938842149978594975072056461199599101565815825556898965140557689152987118672688297575064704717989463558758979297225860646088947172148891887396329458081657829206936041690144319515944768245051255472798744261577731242333912887210670463426583443797219247448018973821344342528050236428971158010943429900803671461865255521277067088257181244406229904692536051771997119057125167198207167555211138653942421581934022631932720913706914601980437878817164239871504873164747359534721043751148999047991146896181397101279833558018024403098772360129031670386929200862222631462207290779056242320019916260289602792192021288792679435069449026566236895058987504236313357534704083014984037133443248356485972154836398848459913655505616468515589990869623003700713788247367703308370565542529077613178308603815862741559286908461643151527444737469817510938190470047620240237165071774479386872704935975036118354975512124089229454318772700093511504488210449956245060136627353472633084768033777699742188371540560197494507773870019134694310102849910697205482187482688169654629338014356082216657625551045524417535932047645122976299210960770956216553104656238066532990340176689651070158876994345074077187599752932217970109191207040374437171678438984671010807287604662493357337550754556268076669966295364693985079423231932416913852398308993383618501518778842668576974431672993035796919540847702125299768795451774998700412321229985512943728971450171320937288653225154285561020048612198178392760243037840945240892079418942964912588709405516464243497530752676250481142497978495064163041484127660978562521168564125838572776534903374698512627329644974350499737489039949134687489996970549324866209201782658498340446716462820591044471760357618721508494531057483442470914409716461627692072248652311029236568157057550949256012174805081137002861397757257690838589948449172312311507289263234147249820207974026345042986931741163039827738425553664051390888008563543361138606370007702972280775163425951633575716886398746212089749748439811368418697011591071458118422788753203680633197890179490199791819104583499360685613831799220188650759078436321858030807955042729389929274486164377552975815166036388906229103860891575567333178410595016503948088535235298551668871827953691236895437950582286256619157208229311647143095052034996732661590940312979293099265808589148891348039313818568785169703438080017717967959406941803235175151009565762384842885644719694482046928849526327361826283035586139720545799953032895124406664000876192800414277058992617977243943596092631555912698420558348536942181171757093317925191471404256985068314511119585513878634605796657221553570075858645885158017619479578045428465256971648996893853687194754829560427216441972679429953297284538412437838397707354291308704452955059796856255034570973112945372070737048606667024025560317417868356883878437981742551284779683586611015632347535918050707390233280504448067658868102697109479721935755488676792075780085560120767841985206639848712646782785494105345936170626077862763925452349972379063783079254508340363823364551653717620462978008868975487006944447688668966287382704686343636727050489976414078797212314523777001293547686842964588442106239531024696153875983952239492972107738564138811702994519071507737173130590753346241808303141151463612137171441886864705768727423560321585468382224102523173526802905395418659964062915608029477359135694682163536369524031991502001079947719669775574796403044125784379215974423271616893324502128995628369228544056762538318617747013211437728172082760854226073976995434709133223602813691584160111264785786155082780379487834220997966550331098445063783034213739905466581342670918298977806490187289160096028552955908923991016389975293907243393709813905826390628754384922596009981757096202721607599574956156296027134231463127611744208479787850902690447355719934265971297194131057247233800187499047347301289449806389746312356814893889285905291008772020354367741856559095311502277867496649960597799221022968606352133336079919211941966253824062440003101811415848248262890938676598713002
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823]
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
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 46*2^W := by decide)
    (he : runL S W n a % 70368744177663 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%70368744177663 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m16384 : QM 16384 70366567439812 := advM 0 16384 9 1 0 70366567439812 70366567439812 m0
def m32768 : QM 32768 70364569861368 := advM 16384 16384 9 1 70366567439812 70366746599219 70364569861368 m16384
def m49152 : QM 49152 70362635824869 := advM 32768 16384 9 1 70364569861368 70366810141164 70362635824869 m32768
def m65536 : QM 65536 70360740434298 := advM 49152 16384 9 1 70362635824869 70366848787092 70360740434298 m49152
def m81920 : QM 81920 70358872023765 := advM 65536 16384 9 1 70360740434298 70366875767130 70358872023765 m65536
def m98304 : QM 98304 70357020538835 := advM 81920 16384 9 1 70358872023765 70366892692733 70357020538835 m81920
def m114688 : QM 114688 70355178111071 := advM 98304 16384 9 1 70357020538835 70366901749899 70355178111071 m98304
def m131072 : QM 131072 70353360173593 := advM 114688 16384 9 1 70355178111071 70366926240185 70353360173593 m114688
def m147456 : QM 147456 70351544527197 := advM 131072 16384 9 1 70353360173593 70366928531267 70351544527197 m131072
def m163840 : QM 163840 70349728700147 := advM 147456 16384 9 1 70351544527197 70366928350613 70349728700147 m147456
def m180224 : QM 180224 70347956782427 := advM 163840 16384 9 1 70349728700147 70366972259943 70347956782427 m163840
def m196608 : QM 196608 70346218587165 := advM 180224 16384 9 1 70347956782427 70367005982401 70346218587165 m180224
def m212992 : QM 212992 70344520656575 := advM 196608 16384 9 1 70346218587165 70367046247073 70344520656575 m196608
def m229376 : QM 229376 70342848274989 := advM 212992 16384 9 1 70344520656575 70367071796077 70342848274989 m212992
def m245760 : QM 245760 70341203672074 := advM 229376 16384 9 1 70342848274989 70367099574748 70341203672074 m229376
def m262144 : QM 262144 70339590886425 := advM 245760 16384 9 1 70341203672074 70367131392014 70339590886425 m245760
def m278528 : QM 278528 70338024276342 := advM 262144 16384 9 1 70339590886425 70367177567580 70338024276342 m262144
def m294912 : QM 294912 70336475649130 := advM 278528 16384 9 1 70338024276342 70367195550451 70336475649130 m278528
def m311296 : QM 311296 70334959869217 := advM 294912 16384 9 1 70336475649130 70367228397750 70334959869217 m294912
def m327680 : QM 327680 70333486997123 := advM 311296 16384 9 1 70334959869217 70367271305569 70333486997123 m311296
def m344064 : QM 344064 70332026646639 := advM 327680 16384 9 1 70333486997123 70367283827179 70332026646639 m327680
def m360448 : QM 360448 70330595819204 := advM 344064 16384 9 1 70332026646639 70367313350228 70330595819204 m344064
def m376832 : QM 376832 70329190893719 := advM 360448 16384 9 1 70330595819204 70367339252178 70329190893719 m360448
def m393216 : QM 393216 70327797855628 := advM 376832 16384 9 1 70329190893719 70367351139572 70327797855628 m376832
def m409600 : QM 409600 70326438872619 := advM 393216 16384 9 1 70327797855628 70367385194654 70326438872619 m393216
def m425984 : QM 425984 70325093921497 := advM 409600 16384 9 1 70326438872619 70367399226541 70325093921497 m409600
def m442368 : QM 442368 70323770891895 := advM 425984 16384 9 1 70325093921497 70367421148061 70323770891895 m425984
def m458752 : QM 458752 70322472044609 := advM 442368 16384 9 1 70323770891895 70367445330377 70322472044609 m442368
def m475136 : QM 475136 70321195093579 := advM 458752 16384 9 1 70322472044609 70367467226633 70321195093579 m458752
def m491520 : QM 491520 70319941216735 := advM 475136 16384 9 1 70321195093579 70367490300819 70319941216735 m475136
def m507904 : QM 507904 70318692779255 := advM 491520 16384 9 1 70319941216735 70367495740183 70318692779255 m491520
def m524288 : QM 524288 70317469629664 := advM 507904 16384 9 1 70318692779255 70367521028072 70317469629664 m507904
def m540672 : QM 540672 70316262280491 := advM 524288 16384 9 1 70317469629664 70367536828490 70316262280491 m524288
def m557056 : QM 557056 70315062446083 := advM 540672 16384 9 1 70316262280491 70367544343255 70315062446083 m540672
def m573440 : QM 573440 70313890270009 := advM 557056 16384 9 1 70315062446083 70367572001589 70313890270009 m557056
def m589824 : QM 589824 70312718884735 := advM 573440 16384 9 1 70313890270009 70367572792389 70312718884735 m573440
def m606208 : QM 606208 70311573982390 := advM 589824 16384 9 1 70312718884735 70367599275318 70311573982390 m589824
def m622592 : QM 622592 70310447932748 := advM 606208 16384 9 1 70311573982390 70367618128021 70310447932748 m606208
def m638976 : QM 638976 70309325499079 := advM 622592 16384 9 1 70310447932748 70367621743994 70309325499079 m622592
def m655360 : QM 655360 70308222605451 := advM 638976 16384 9 1 70309325499079 70367641284035 70308222605451 m638976
def m671744 : QM 671744 70307130462959 := advM 655360 16384 9 1 70308222605451 70367652035171 70307130462959 m655360
def m688128 : QM 688128 70306055847566 := advM 671744 16384 9 1 70307130462959 70367669562270 70306055847566 m671744
def m704512 : QM 704512 70304987735777 := advM 688128 16384 9 1 70306055847566 70367676065874 70304987735777 m688128
def m720896 : QM 720896 70303935224431 := advM 704512 16384 9 1 70304987735777 70367691666317 70303935224431 m704512
def m737280 : QM 737280 70302894422325 := advM 720896 16384 9 1 70303935224431 70367703375557 70302894422325 m720896
def m753664 : QM 753664 70301858233096 := advM 737280 16384 9 1 70302894422325 70367707988434 70301858233096 m737280
def m770048 : QM 770048 70300844504497 := advM 753664 16384 9 1 70301858233096 70367730449064 70300844504497 m753664
def m786432 : QM 786432 70299837220419 := advM 770048 16384 9 1 70300844504497 70367736893585 70299837220419 m770048
def m802816 : QM 802816 70298842769419 := advM 786432 16384 9 1 70299837220419 70367749726663 70298842769419 m786432
def m819200 : QM 819200 70297856868302 := advM 802816 16384 9 1 70298842769419 70367758276546 70297856868302 m802816
def m835584 : QM 835584 70296878888888 := advM 819200 16384 9 1 70297856868302 70367766198249 70296878888888 m819200
def m851968 : QM 851968 70295913483936 := advM 835584 16384 9 1 70296878888888 70367778772711 70295913483936 m835584
def m868352 : QM 868352 70294961931450 := advM 851968 16384 9 1 70295913483936 70367792625177 70294961931450 m851968
def m884736 : QM 884736 70294017116603 := advM 868352 16384 9 1 70294961931450 70367799362816 70294017116603 m868352
def m901120 : QM 901120 70293078635382 := advM 884736 16384 9 1 70294017116603 70367805696442 70293078635382 m884736
def m917504 : QM 917504 70292143323053 := advM 901120 16384 9 1 70293078635382 70367808865334 70292143323053 m901120
def m933888 : QM 933888 70291222313404 := advM 917504 16384 9 1 70292143323053 70367823168014 70291222313404 m917504
def m950272 : QM 950272 70290310509261 := advM 933888 16384 9 1 70291222313404 70367832373520 70290310509261 m933888
def m966656 : QM 966656 70289406644175 := advM 950272 16384 9 1 70290310509261 70367840312577 70289406644175 m950272
def m983040 : QM 983040 70288513817979 := advM 966656 16384 9 1 70289406644175 70367851351467 70288513817979 m966656
def m999424 : QM 999424 70287629539156 := advM 983040 16384 9 1 70288513817979 70367859898840 70287629539156 m983040
def m1015808 : QM 1015808 70286750221422 := advM 999424 16384 9 1 70287629539156 70367864859929 70286750221422 m999424
def m1032192 : QM 1032192 70285879647318 := advM 1015808 16384 9 1 70286750221422 70367873603559 70285879647318 m1015808
def m1048576 : QM 1048576 70285020959141 := advM 1032192 16384 9 1 70285879647318 70367885489486 70285020959141 m1032192
def m1114112 : QM 1114112 70281646785894 := advM 1048576 65536 11 1 70285020959141 70365370004416 70281646785894 m1048576
def m1179648 : QM 1179648 70278391062528 := advM 1114112 65536 11 1 70281646785894 70365488454297 70278391062528 m1114112
def m1245184 : QM 1245184 70275236662146 := advM 1179648 65536 11 1 70278391062528 70365589777281 70275236662146 m1179648
def m1310720 : QM 1310720 70272176280637 := advM 1245184 65536 11 1 70275236662146 70365683796154 70272176280637 m1245184
def m1376256 : QM 1376256 70269209940678 := advM 1310720 65536 11 1 70272176280637 70365777837704 70269209940678 m1310720
def m1441792 : QM 1441792 70266325885435 := advM 1376256 65536 11 1 70269209940678 70365860122420 70266325885435 m1376256
def m1507328 : QM 1507328 70263526558845 := advM 1441792 65536 11 1 70266325885435 70365944851073 70263526558845 m1441792
def m1572864 : QM 1572864 70260808073009 := advM 1507328 65536 11 1 70263526558845 70366025691827 70260808073009 m1507328
def m1638400 : QM 1638400 70258151816094 := advM 1572864 65536 11 1 70260808073009 70366087920748 70258151816094 m1572864
def m1703936 : QM 1703936 70255574047129 := advM 1638400 65536 11 1 70258151816094 70366166408698 70255574047129 m1638400
def m1769472 : QM 1769472 70253064639832 := advM 1703936 65536 11 1 70255574047129 70366234770366 70253064639832 m1703936
def m1835008 : QM 1835008 70250611318876 := advM 1769472 65536 11 1 70253064639832 70366290856707 70250611318876 m1769472
def m1900544 : QM 1900544 70248214341078 := advM 1835008 65536 11 1 70250611318876 70366347199865 70248214341078 m1835008
def m1966080 : QM 1966080 70245869885947 := advM 1900544 65536 11 1 70248214341078 70366399722532 70245869885947 m1900544
def m2031616 : QM 2031616 70243583346572 := advM 1966080 65536 11 1 70245869885947 70366457638288 70243583346572 m1966080
def m2097152 : QM 2097152 70241345889581 := advM 2031616 65536 11 1 70243583346572 70366506720672 70241345889581 m2031616
def m2162688 : QM 2162688 70239157462207 := advM 2097152 65536 11 1 70241345889581 70366555750289 70239157462207 m2097152
def m2228224 : QM 2228224 70237008573478 := advM 2162688 65536 11 1 70239157462207 70366595288934 70237008573478 m2162688
def m2293760 : QM 2293760 70234906240565 := advM 2228224 65536 11 1 70237008573478 70366641844750 70234906240565 m2228224
def m2359296 : QM 2359296 70232841296306 := advM 2293760 65536 11 1 70234906240565 70366679233404 70232841296306 m2293760
def m2424832 : QM 2424832 70230819255384 := advM 2359296 65536 11 1 70232841296306 70366722136741 70230819255384 m2359296
def m2490368 : QM 2490368 70228829411319 := advM 2424832 65536 11 1 70230819255384 70366754333598 70228829411319 m2424832
def m2555904 : QM 2555904 70226881686751 := advM 2490368 65536 11 1 70228829411319 70366796453095 70226881686751 m2490368
def m2621440 : QM 2621440 70224968172549 := advM 2555904 65536 11 1 70226881686751 70366830663461 70224968172549 m2555904
def m2686976 : QM 2686976 70223090820799 := advM 2621440 65536 11 1 70224968172549 70366866825913 70223090820799 m2621440
def m2752512 : QM 2752512 70221244503446 := advM 2686976 65536 11 1 70223090820799 70366897860310 70221244503446 m2686976
def m2818048 : QM 2818048 70219430174755 := advM 2752512 65536 11 1 70221244503446 70366929848972 70219430174755 m2752512
def m2883584 : QM 2883584 70217646437437 := advM 2818048 65536 11 1 70219430174755 70366960440345 70217646437437 m2818048
def m2949120 : QM 2949120 70215891097256 := advM 2883584 65536 11 1 70217646437437 70366988837482 70215891097256 m2883584
def m3014656 : QM 3014656 70214160005792 := advM 2949120 65536 11 1 70215891097256 70367013086199 70214160005792 m2949120
def m3080192 : QM 3080192 70212460152157 := advM 3014656 65536 11 1 70214160005792 70367044324028 70212460152157 m3014656
def m3145728 : QM 3145728 70210782751339 := advM 3080192 65536 11 1 70212460152157 70367066776845 70210782751339 m3080192
def m3211264 : QM 3211264 70209133822378 := advM 3145728 65536 11 1 70210782751339 70367095248702 70209133822378 m3145728
def m3276800 : QM 3276800 70207508369809 := advM 3211264 65536 11 1 70209133822378 70367118725094 70207508369809 m3211264
def m3342336 : QM 3342336 70205908052141 := advM 3276800 65536 11 1 70207508369809 70367143859995 70205908052141 m3276800
def m3407872 : QM 3407872 70204326631716 := advM 3342336 65536 11 1 70205908052141 70367162757238 70204326631716 m3342336
def m3473408 : QM 3473408 70202767564845 := advM 3407872 65536 11 1 70204326631716 70367185110792 70202767564845 m3407872
def m3538944 : QM 3538944 70201230847455 := advM 3473408 65536 11 1 70202767564845 70367207460273 70201230847455 m3473408
def m3604480 : QM 3604480 70199716874498 := advM 3538944 65536 11 1 70201230847455 70367230204706 70199716874498 m3538944
def m3670016 : QM 3670016 70198224114120 := advM 3604480 65536 11 1 70199716874498 70367251417285 70198224114120 m3604480
def m3735552 : QM 3735552 70196752179786 := advM 3670016 65536 11 1 70198224114120 70367272243329 70196752179786 m3670016
def m3801088 : QM 3801088 70195298150871 := advM 3735552 65536 11 1 70196752179786 70367290148748 70195298150871 m3735552
def m3866624 : QM 3866624 70193863189114 := advM 3801088 65536 11 1 70195298150871 70367309215906 70193863189114 m3801088
def m3932160 : QM 3932160 70192445960003 := advM 3866624 65536 11 1 70193863189114 70367326948552 70192445960003 m3866624
def m3997696 : QM 3997696 70191048396630 := advM 3932160 65536 11 1 70192445960003 70367346614290 70191048396630 m3932160
def m4063232 : QM 4063232 70189666575928 := advM 3997696 65536 11 1 70191048396630 70367362356961 70189666575928 m3997696
def m4128768 : QM 4128768 70188301348189 := advM 4063232 65536 11 1 70189666575928 70367378949924 70188301348189 m4063232
def m4194304 : QM 4194304 70186953627060 := advM 4128768 65536 11 1 70188301348189 70367396456534 70186953627060 m4128768
def m4259840 : QM 4259840 70185620915623 := advM 4194304 65536 11 1 70186953627060 70367411466226 70185620915623 m4194304
def m4325376 : QM 4325376 70184304957804 := advM 4259840 65536 11 1 70185620915623 70367428219844 70184304957804 m4259840
def m4390912 : QM 4390912 70183003135837 := advM 4325376 65536 11 1 70184304957804 70367442355696 70183003135837 m4325376
def m4456448 : QM 4456448 70181718262005 := advM 4390912 65536 11 1 70183003135837 70367459303831 70181718262005 m4390912
def m4521984 : QM 4521984 70180447702062 := advM 4456448 65536 11 1 70181718262005 70367473617720 70180447702062 m4456448
def m4587520 : QM 4587520 70179191437649 := advM 4521984 65536 11 1 70180447702062 70367487913250 70179191437649 m4521984
def m4653056 : QM 4653056 70177947405420 := advM 4587520 65536 11 1 70179191437649 70367500145434 70177947405420 m4587520
def m4718592 : QM 4718592 70176719110974 := advM 4653056 65536 11 1 70177947405420 70367515883217 70176719110974 m4653056
def m4784128 : QM 4784128 70175503924114 := advM 4718592 65536 11 1 70176719110974 70367528990803 70175503924114 m4718592
def m4849664 : QM 4849664 70174299958320 := advM 4784128 65536 11 1 70175503924114 70367540211869 70174299958320 m4784128
def m4915200 : QM 4915200 70173108909413 := advM 4849664 65536 11 1 70174299958320 70367553128756 70173108909413 m4849664
def m4980736 : QM 4980736 70171933715670 := advM 4915200 65536 11 1 70173108909413 70367568983920 70171933715670 m4915200
def m5046272 : QM 5046272 70170767588170 := advM 4980736 65536 11 1 70171933715670 70367578050163 70170767588170 m4980736
def m5111808 : QM 5111808 70169613743150 := advM 5046272 65536 11 1 70170767588170 70367590332643 70169613743150 m5046272
def m5177344 : QM 5177344 70168470332383 := advM 5111808 65536 11 1 70169613743150 70367600766896 70168470332383 m5111808
def m5242880 : QM 5242880 70167338404181 := advM 5177344 65536 11 1 70168470332383 70367612249461 70167338404181 m5177344
def m5308416 : QM 5308416 70166217167032 := advM 5242880 65536 11 1 70167338404181 70367622940514 70166217167032 m5242880
def m5373952 : QM 5373952 70165107815821 := advM 5308416 65536 11 1 70166217167032 70367634826452 70165107815821 m5308416
def m5439488 : QM 5439488 70164009229942 := advM 5373952 65536 11 1 70165107815821 70367645591784 70164009229942 m5373952
def m5505024 : QM 5505024 70162920871482 := advM 5439488 65536 11 1 70164009229942 70367655819203 70162920871482 m5439488
def m5570560 : QM 5570560 70161842946825 := advM 5505024 65536 11 1 70162920871482 70367666253006 70161842946825 m5505024
def m5636096 : QM 5636096 70160774705480 := advM 5570560 65536 11 1 70161842946825 70367675936318 70160774705480 m5570560
def m5701632 : QM 5701632 70159717168530 := advM 5636096 65536 11 1 70160774705480 70367686640713 70159717168530 m5636096
def m5767168 : QM 5767168 70158668053486 := advM 5701632 65536 11 1 70159717168530 70367695062619 70158668053486 m5701632
def m5832704 : QM 5832704 70157629278136 := advM 5767168 65536 11 1 70158668053486 70367705402313 70157629278136 m5767168
def m5898240 : QM 5898240 70156598662823 := advM 5832704 65536 11 1 70157629278136 70367713562350 70156598662823 m5832704
def m5963776 : QM 5963776 70155578610147 := advM 5898240 65536 11 1 70156598662823 70367724124987 70155578610147 m5898240
def m6029312 : QM 6029312 70154567478854 := advM 5963776 65536 11 1 70155578610147 70367733046370 70154567478854 m5963776
def m6094848 : QM 6094848 70153566219698 := advM 6029312 65536 11 1 70154567478854 70367742918507 70153566219698 m6029312
def m6160384 : QM 6160384 70152572256986 := advM 6094848 65536 11 1 70153566219698 70367750214951 70152572256986 m6094848
def m6225920 : QM 6225920 70151588017039 := advM 6160384 65536 11 1 70152572256986 70367759937716 70151588017039 m6160384
def m6291456 : QM 6291456 70150612762226 := advM 6225920 65536 11 1 70151588017039 70367768922850 70150612762226 m6225920
def m6356992 : QM 6356992 70149644766467 := advM 6291456 65536 11 1 70150612762226 70367776181904 70149644766467 m6291456
def m6422528 : QM 6422528 70148685601923 := advM 6356992 65536 11 1 70149644766467 70367785013119 70148685601923 m6356992
def m6488064 : QM 6488064 70147734315394 := advM 6422528 65536 11 1 70148685601923 70367792891134 70147734315394 m6422528
def m6553600 : QM 6553600 70146791948191 := advM 6488064 65536 11 1 70147734315394 70367801810460 70146791948191 m6488064
def m6619136 : QM 6619136 70145855839621 := advM 6553600 65536 11 1 70146791948191 70367808069093 70145855839621 m6553600
def m6684672 : QM 6684672 70144927700830 := advM 6619136 65536 11 1 70145855839621 70367816038872 70144927700830 m6619136
def m6750208 : QM 6750208 70144007271664 := advM 6684672 65536 11 1 70144927700830 70367823748497 70144007271664 m6684672
def m6815744 : QM 6815744 70143094111592 := advM 6750208 65536 11 1 70144007271664 70367831017591 70143094111592 m6750208
def m6881280 : QM 6881280 70142188427222 := advM 6815744 65536 11 1 70143094111592 70367838493293 70142188427222 m6815744
def m6946816 : QM 6946816 70141289553389 := advM 6881280 65536 11 1 70142188427222 70367845303830 70141289553389 m6881280
def m7012352 : QM 7012352 70140398678992 := advM 6946816 65536 11 1 70141289553389 70367853303266 70140398678992 m6946816
def m7077888 : QM 7077888 70139513864789 := advM 7012352 65536 11 1 70140398678992 70367859363460 70139513864789 m7012352
def m7143424 : QM 7143424 70138637254714 := advM 7077888 65536 11 1 70139513864789 70367867567588 70138637254714 m7077888
def m7208960 : QM 7208960 70137765150794 := advM 7143424 65536 11 1 70138637254714 70367872073743 70137765150794 m7143424
def m7274496 : QM 7274496 70136900723865 := advM 7208960 65536 11 1 70137765150794 70367879750734 70136900723865 m7208960
def m7340032 : QM 7340032 70136043250215 := advM 7274496 65536 11 1 70136900723865 70367886704013 70136043250215 m7274496
def m7405568 : QM 7405568 70135190645064 := advM 7340032 65536 11 1 70136043250215 70367891572512 70135190645064 m7340032
def m7471104 : QM 7471104 70134345696209 := advM 7405568 65536 11 1 70135190645064 70367899228808 70134345696209 m7405568
def m7536640 : QM 7536640 70133507059061 := advM 7471104 65536 11 1 70134345696209 70367905540515 70133507059061 m7471104
def m7602176 : QM 7602176 70132674680041 := advM 7536640 65536 11 1 70133507059061 70367911798643 70132674680041 m7536640
def m7667712 : QM 7667712 70131848055453 := advM 7602176 65536 11 1 70132674680041 70367917553075 70131848055453 m7602176
def m7733248 : QM 7733248 70131027941921 := advM 7667712 65536 11 1 70131848055453 70367924064131 70131027941921 m7667712
def m7798784 : QM 7798784 70130211784659 := advM 7733248 65536 11 1 70131027941921 70367928020401 70130211784659 m7733248
def m7864320 : QM 7864320 70129402613937 := advM 7798784 65536 11 1 70130211784659 70367935006941 70129402613937 m7798784
def m7929856 : QM 7929856 70128598239240 := advM 7864320 65536 11 1 70129402613937 70367939802966 70128598239240 m7864320
def m7995392 : QM 7995392 70127799441559 := advM 7929856 65536 11 1 70128598239240 70367945379982 70127799441559 m7929856
def m8060928 : QM 8060928 70127006337082 := advM 7995392 65536 11 1 70127799441559 70367951073186 70127006337082 m7995392
def m8126464 : QM 8126464 70126218893158 := advM 8060928 65536 11 1 70127006337082 70367956733739 70126218893158 m8060928
def m8192000 : QM 8192000 70125437206422 := advM 8126464 65536 11 1 70126218893158 70367962490927 70125437206422 m8126464
def m8257536 : QM 8257536 70124660301234 := advM 8192000 65536 11 1 70125437206422 70367967272475 70124660301234 m8192000
def m8323072 : QM 8323072 70123889235120 := advM 8257536 65536 11 1 70124660301234 70367973111549 70123889235120 m8257536
def m8388608 : QM 8388608 70123122976225 := advM 8323072 65536 11 1 70123889235120 70367977918768 70123122976225 m8323072
def m8716288 : QM 8716288 70119366740718 := advM 8388608 65536 11 5 70123122976225 70364987942156 70119366740718 m8388608
def m9043968 : QM 9043968 70115736217310 := advM 8716288 65536 11 5 70119366740718 70365113654255 70115736217310 m8716288
def m9371648 : QM 9371648 70112219465940 := advM 9043968 65536 11 5 70115736217310 70365227426293 70112219465940 m9043968
def m9699328 : QM 9699328 70108807965746 := advM 9371648 65536 11 5 70112219465940 70365332677469 70108807965746 m9371648
def m10027008 : QM 10027008 70105494831313 := advM 9699328 65536 11 5 70108807965746 70365431043230 70105494831313 m9699328
def m10354688 : QM 10354688 70102277531539 := advM 10027008 65536 11 5 70105494831313 70365526877889 70102277531539 m10027008
def m10682368 : QM 10682368 70099147861671 := advM 10354688 65536 11 5 70102277531539 70365614507795 70099147861671 m10354688
def m11010048 : QM 11010048 70096100522678 := advM 10682368 65536 11 5 70099147861671 70365696838670 70096100522678 m10682368
def m11337728 : QM 11337728 70093136136877 := advM 11010048 65536 11 5 70096100522678 70365779791862 70093136136877 m11010048
def m11665408 : QM 11665408 70090247037995 := advM 11337728 65536 11 5 70093136136877 70365855078781 70090247037995 m11337728
def m11993088 : QM 11993088 70087428489385 := advM 11665408 65536 11 5 70090247037995 70365925629053 70087428489385 m11665408
def m12320768 : QM 12320768 70084680812639 := advM 11993088 65536 11 5 70087428489385 70365996500917 70084680812639 m11993088
def m12648448 : QM 12648448 70081999696540 := advM 12320768 65536 11 5 70084680812639 70366063061564 70081999696540 m12320768
def m12976128 : QM 12976128 70079378428466 := advM 12648448 65536 11 5 70081999696540 70366122909589 70079378428466 m12648448
def m13303808 : QM 13303808 70076815549309 := advM 12976128 65536 11 5 70079378428466 70366181298506 70076815549309 m12976128
def m13631488 : QM 13631488 70074312209778 := advM 13303808 65536 11 5 70076815549309 70366240838132 70074312209778 m13303808
def m13959168 : QM 13959168 70071864654120 := advM 13631488 65536 11 5 70074312209778 70366296622005 70071864654120 m13631488
def m14286848 : QM 14286848 70069470802557 := advM 13959168 65536 11 5 70071864654120 70366350326100 70069470802557 m13959168
def m14614528 : QM 14614528 70067129068848 := advM 14286848 65536 11 5 70069470802557 70366402443954 70067129068848 m14286848
def m14942208 : QM 14942208 70064835757381 := advM 14614528 65536 11 5 70067129068848 70366450866196 70064835757381 m14614528
def m15269888 : QM 15269888 70062593349689 := advM 14942208 65536 11 5 70064835757381 70366501769971 70062593349689 m14942208
def m15597568 : QM 15597568 70060398424381 := advM 15269888 65536 11 5 70062593349689 70366549252355 70060398424381 m15269888
def m15925248 : QM 15925248 70058248050353 := advM 15597568 65536 11 5 70060398424381 70366593803635 70058248050353 m15597568
def m16252928 : QM 16252928 70056140018128 := advM 15925248 65536 11 5 70058248050353 70366636145438 70056140018128 m15925248
def m16580608 : QM 16580608 70054073204522 := advM 16252928 65536 11 5 70056140018128 70366677364057 70054073204522 m16252928
def m16908288 : QM 16908288 70052046211827 := advM 16580608 65536 11 5 70054073204522 70366717184968 70052046211827 m16580608
def m17235968 : QM 17235968 70050057253044 := advM 16908288 65536 11 5 70052046211827 70366755218880 70050057253044 m16908288
def m17563648 : QM 17563648 70048102967655 := advM 17235968 65536 11 5 70050057253044 70366789892274 70048102967655 m17235968
def m17891328 : QM 17891328 70046181422455 := advM 17563648 65536 11 5 70048102967655 70366822632463 70046181422455 m17563648
def m18219008 : QM 18219008 70044294483701 := advM 17891328 65536 11 5 70046181422455 70366857238909 70044294483701 m17891328
def m18546688 : QM 18546688 70042439577944 := advM 18219008 65536 11 5 70044294483701 70366889271906 70042439577944 m18219008
def m18874368 : QM 18874368 70040618069285 := advM 18546688 65536 11 5 70042439577944 70366922669004 70040618069285 m18546688
def m19202048 : QM 19202048 70038829437752 := advM 18874368 65536 11 5 70040618069285 70366955546130 70038829437752 m18874368
def m19529728 : QM 19529728 70037071672460 := advM 19202048 65536 11 5 70038829437752 70366986412371 70037071672460 m19202048
def m19857408 : QM 19857408 70035343237651 := advM 19529728 65536 11 5 70037071672460 70367015742854 70035343237651 m19529728
def m20185088 : QM 20185088 70033642644683 := advM 19857408 65536 11 5 70035343237651 70367043584695 70033642644683 m19857408
def m20512768 : QM 20512768 70031971266532 := advM 20185088 65536 11 5 70033642644683 70367072799512 70031971266532 m20185088
def m20840448 : QM 20840448 70030325149074 := advM 20512768 65536 11 5 70031971266532 70367098060205 70030325149074 m20512768
def m21168128 : QM 21168128 70028703606202 := advM 20840448 65536 11 5 70030325149074 70367122634791 70028703606202 m20840448
def m21495808 : QM 21495808 70027108336205 := advM 21168128 65536 11 5 70028703606202 70367148907666 70027108336205 m21168128
def m21823488 : QM 21823488 70025537829094 := advM 21495808 65536 11 5 70027108336205 70367173670552 70025537829094 m21495808
def m22151168 : QM 22151168 70023990831452 := advM 21823488 65536 11 5 70025537829094 70367197180021 70023990831452 m21823488
def m22478848 : QM 22478848 70022467218682 := advM 22151168 65536 11 5 70023990831452 70367220564893 70022467218682 m22151168
def m22806528 : QM 22806528 70020965037810 := advM 22478848 65536 11 5 70022467218682 70367241996791 70020965037810 m22478848
def m23134208 : QM 23134208 70019483022736 := advM 22806528 65536 11 5 70020965037810 70367262162589 70019483022736 m22806528
def m23461888 : QM 23461888 70018021907134 := advM 23134208 65536 11 5 70019483022736 70367283062061 70018021907134 m23134208
def m23789568 : QM 23789568 70016583036926 := advM 23461888 65536 11 5 70018021907134 70367305307455 70016583036926 m23461888
def m24117248 : QM 24117248 70015167265002 := advM 23789568 65536 11 5 70016583036926 70367328405739 70015167265002 m23789568
def m24444928 : QM 24444928 70013768548128 := advM 24117248 65536 11 5 70015167265002 70367345460789 70013768548128 m24117248
def m24772608 : QM 24772608 70012388465695 := advM 24444928 65536 11 5 70013768548128 70367364095230 70012388465695 m24444928
def m25100288 : QM 25100288 70011027861713 := advM 24772608 65536 11 5 70012388465695 70367383573681 70011027861713 m24772608
def m25427968 : QM 25427968 70009683613709 := advM 25100288 65536 11 5 70011027861713 70367399929659 70009683613709 m25100288
def m25755648 : QM 25755648 70008357527223 := advM 25427968 65536 11 5 70009683613709 70367418091177 70008357527223 m25427968
def m26083328 : QM 26083328 70007050316716 := advM 25755648 65536 11 5 70008357527223 70367436967156 70007050316716 m25755648
def m26411008 : QM 26411008 70005760936598 := advM 26083328 65536 11 5 70007050316716 70367454797545 70005760936598 m26083328
def m26738688 : QM 26738688 70004487320545 := advM 26411008 65536 11 5 70005760936598 70367470561610 70004487320545 m26411008
def m27066368 : QM 27066368 70003228904842 := advM 26738688 65536 11 5 70004487320545 70367485761960 70003228904842 m26738688
def m27394048 : QM 27394048 70001985768541 := advM 27066368 65536 11 5 70003228904842 70367501041362 70001985768541 m27066368
def m27721728 : QM 27721728 70000759598197 := advM 27394048 65536 11 5 70001985768541 70367518007319 70000759598197 m27394048
def m28049408 : QM 28049408 69999548453370 := advM 27721728 65536 11 5 70000759598197 70367533032836 69999548453370 m27721728
def m28377088 : QM 28377088 69998351113766 := advM 28049408 65536 11 5 69999548453370 70367546838059 69998351113766 m28049408
def m28704768 : QM 28704768 69997168426002 := advM 28377088 65536 11 5 69998351113766 70367561489899 69997168426002 m28377088
def m29032448 : QM 29032448 69995999753274 := advM 28704768 65536 11 5 69997168426002 70367575504935 69995999753274 m28704768
def m29360128 : QM 29360128 69994844770177 := advM 29032448 65536 11 5 69995999753274 70367589194566 69994844770177 m29032448
def m29687808 : QM 29687808 69993703231705 := advM 29360128 65536 11 5 69994844770177 70367602639191 69993703231705 m29360128
def m30015488 : QM 30015488 69992573749906 := advM 29687808 65536 11 5 69993703231705 70367614695864 69992573749906 m29687808
def m30343168 : QM 30343168 69991456479800 := advM 30015488 65536 11 5 69992573749906 70367626907557 69991456479800 m30015488
def m30670848 : QM 30670848 69990352149508 := advM 30343168 65536 11 5 69991456479800 70367639847371 69990352149508 m30343168
def m30998528 : QM 30998528 69989261320159 := advM 30670848 65536 11 5 69990352149508 70367653348314 69989261320159 m30670848
def m31326208 : QM 31326208 69988181208741 := advM 30998528 65536 11 5 69989261320159 70367664066245 69988181208741 m30998528
def m31653888 : QM 31653888 69987112796513 := advM 31326208 65536 11 5 69988181208741 70367675765435 69987112796513 m31326208
def m31981568 : QM 31981568 69986057065610 := advM 31653888 65536 11 5 69987112796513 70367688446760 69986057065610 m31653888
def m32309248 : QM 32309248 69985012766773 := advM 31981568 65536 11 5 69986057065610 70367699878826 69985012766773 m31981568
def m32636928 : QM 32636928 69983979409879 := advM 32309248 65536 11 5 69985012766773 70367710820769 69983979409879 m32309248
def m32964608 : QM 32964608 69982956279559 := advM 32636928 65536 11 5 69983979409879 70367721047343 69982956279559 m32636928
def m33292288 : QM 33292288 69981944974935 := advM 32964608 65536 11 5 69982956279559 70367732873039 69981944974935 m32964608
def m33554432 : QM 33554432 69981143997160 := advM 33292288 65536 11 4 69981944974935 70367943199888 69981143997160 m33292288
def m35651584 : QM 35651584 69974977499247 := advM 33554432 262144 13 8 69981143997160 70362577679750 69974977499247 m33554432
def m37748736 : QM 37748736 69969197448522 := advM 35651584 262144 13 8 69974977499247 70362964126938 69969197448522 m35651584
def m39845888 : QM 39845888 69963764682920 := advM 37748736 262144 13 8 69969197448522 70363311412061 69963764682920 m37748736
def m41943040 : QM 41943040 69958635979298 := advM 39845888 262144 13 8 69963764682920 70363615474041 69958635979298 m39845888
def m44040192 : QM 44040192 69953788267475 := advM 41943040 262144 13 8 69958635979298 70363896465840 69953788267475 m41943040
def m46137344 : QM 46137344 69949196206460 := advM 44040192 262144 13 8 69953788267475 70364152116648 69949196206460 m44040192
def m48234496 : QM 48234496 69944833872295 := advM 46137344 262144 13 8 69949196206460 70364381843498 69944833872295 m46137344
def m50331648 : QM 50331648 69940692763975 := advM 48234496 262144 13 8 69944833872295 70364603069343 69940692763975 m48234496
def m52428800 : QM 52428800 69936753253424 := advM 50331648 262144 13 8 69940692763975 70364804667112 69936753253424 m50331648
def m54525952 : QM 54525952 69933004220776 := advM 52428800 262144 13 8 69936753253424 70364995145015 69933004220776 m52428800
def m56623104 : QM 56623104 69929423342475 := advM 54525952 262144 13 8 69933004220776 70365163299362 69929423342475 m54525952
def m58720256 : QM 58720256 69926004101491 := advM 56623104 262144 13 8 69929423342475 70365324936679 69926004101491 m56623104
def m60817408 : QM 60817408 69922734977653 := advM 58720256 262144 13 8 69926004101491 70365475053825 69922734977653 m58720256
def m62914560 : QM 62914560 69919596638795 := advM 60817408 262144 13 8 69922734977653 70365605838805 69919596638795 m60817408
def m65011712 : QM 65011712 69916589861178 := advM 62914560 262144 13 8 69919596638795 70365737400046 69916589861178 m62914560
def m67108864 : QM 67108864 69913713979920 := advM 65011712 262144 13 8 69916589861178 70365868296405 69913713979920 m65011712
def m69206016 : QM 69206016 69910952163775 := advM 67108864 262144 13 8 69913713979920 70365982361518 69910952163775 m67108864
def m71303168 : QM 71303168 69908296416776 := advM 69206016 262144 13 8 69910952163775 70366088430664 69908296416776 m69206016
def m73400320 : QM 73400320 69905745041847 := advM 71303168 262144 13 8 69908296416776 70366192802734 69905745041847 m71303168
def m75497472 : QM 75497472 69903289331670 := advM 73400320 262144 13 8 69905745041847 70366288467486 69903289331670 m73400320
def m77594624 : QM 77594624 69900924686699 := advM 75497472 262144 13 8 69903289331670 70366379532692 69900924686699 m75497472
def m79691776 : QM 79691776 69898638046011 := advM 77594624 262144 13 8 69900924686699 70366457536975 69898638046011 m77594624
def m81788928 : QM 81788928 69896441121166 := advM 79691776 262144 13 8 69898638046011 70366547252818 69896441121166 m79691776
def m83886080 : QM 83886080 69894323583277 := advM 81788928 262144 13 8 69896441121166 70366626639774 69894323583277 m81788928
def m85983232 : QM 85983232 69892284426092 := advM 83886080 262144 13 8 69894323583277 70366705020478 69892284426092 m83886080
def m88080384 : QM 88080384 69890318037167 := advM 85983232 262144 13 8 69892284426092 70366777788738 69890318037167 m85983232
def m90177536 : QM 90177536 69888422115775 := advM 88080384 262144 13 8 69890318037167 70366848256271 69888422115775 m88080384
def m92274688 : QM 92274688 69886598904369 := advM 90177536 262144 13 8 69888422115775 70366920966257 69886598904369 m90177536
def m94371840 : QM 94371840 69884839367892 := advM 92274688 262144 13 8 69886598904369 70366984641186 69884839367892 m92274688
def m96468992 : QM 96468992 69883139194693 := advM 94371840 262144 13 8 69884839367892 70367044004464 69883139194693 m94371840
def m98566144 : QM 98566144 69881491661947 := advM 96468992 262144 13 8 69883139194693 70367096644917 69881491661947 m96468992
def m100663296 : QM 100663296 69879895775326 := advM 98566144 262144 13 8 69881491661947 70367148291042 69879895775326 m98566144
def m102760448 : QM 102760448 69878352821938 := advM 100663296 262144 13 8 69879895775326 70367201224275 69878352821938 m100663296
def m104857600 : QM 104857600 69876862076283 := advM 102760448 262144 13 8 69878352821938 70367253432008 69876862076283 m102760448
def m106954752 : QM 106954752 69875418944889 := advM 104857600 262144 13 8 69876862076283 70367301046269 69875418944889 m104857600
def m109051904 : QM 109051904 69874023076692 := advM 106954752 262144 13 8 69875418944889 70367348309466 69874023076692 m106954752
def m111149056 : QM 111149056 69872674095579 := advM 109051904 262144 13 8 69874023076692 70367395196550 69872674095579 m109051904
def m113246208 : QM 113246208 69871366201958 := advM 111149056 262144 13 8 69872674095579 70367436284042 69871366201958 m111149056
def m115343360 : QM 115343360 69870098232629 := advM 113246208 262144 13 8 69871366201958 70367476208334 69870098232629 m113246208
def m117440512 : QM 117440512 69868873809014 := advM 115343360 262144 13 8 69870098232629 70367519754048 69868873809014 m115343360
def m119537664 : QM 119537664 69867686245234 := advM 117440512 262144 13 8 69868873809014 70367556613883 69867686245234 m117440512
def m121634816 : QM 121634816 69866539739258 := advM 119537664 262144 13 8 69867686245234 70367597671687 69866539739258 m119537664
def m123731968 : QM 123731968 69865438267799 := advM 121634816 262144 13 8 69866539739258 70367642706204 69865438267799 m121634816
def m125829120 : QM 125829120 69864374768250 := advM 123731968 262144 13 8 69865438267799 70367680678114 69864374768250 m123731968
def m127926272 : QM 127926272 69863343060995 := advM 125829120 262144 13 8 69864374768250 70367712470408 69863343060995 m125829120
def m130023424 : QM 130023424 69862349111219 := advM 127926272 262144 13 8 69863343060995 70367750227887 69862349111219 m127926272
def m132120576 : QM 132120576 69861383785018 := advM 130023424 262144 13 8 69862349111219 70367778851462 69861383785018 m130023424
def m134217728 : QM 134217728 69860444009427 := advM 132120576 262144 13 8 69861383785018 70367804402072 69860444009427 m132120576
def m136314880 : QM 136314880 69859533028084 := advM 134217728 262144 13 8 69860444009427 70367833196320 69859533028084 m134217728
def m138412032 : QM 138412032 69858654743925 := advM 136314880 262144 13 8 69859533028084 70367865893504 69858654743925 m136314880
def m140509184 : QM 140509184 69857809628398 := advM 138412032 262144 13 8 69858654743925 70367899062136 69857809628398 m138412032
def m142606336 : QM 142606336 69856991475438 := advM 140509184 262144 13 8 69857809628398 70367926024703 69856991475438 m140509184
def m144703488 : QM 144703488 69856197592519 := advM 142606336 262144 13 8 69856991475438 70367950294744 69856197592519 m142606336
def m146800640 : QM 146800640 69855432562447 := advM 144703488 262144 13 8 69856197592519 70367979147591 69855432562447 m144703488
def m148897792 : QM 148897792 69854696704020 := advM 146800640 262144 13 8 69855432562447 70368008319236 69854696704020 m146800640
def m150994944 : QM 150994944 69853984107355 := advM 148897792 262144 13 8 69854696704020 70368031580998 69853984107355 m148897792
def m153092096 : QM 153092096 69853291715370 := advM 150994944 262144 13 8 69853984107355 70368051785678 69853291715370 m150994944
def m155189248 : QM 155189248 69852624110992 := advM 153092096 262144 13 8 69853291715370 70368076573285 69852624110992 m153092096
def m157286400 : QM 157286400 69851984303337 := advM 155189248 262144 13 8 69852624110992 70368104370008 69851984303337 m155189248
def m159383552 : QM 159383552 69851366776656 := advM 157286400 262144 13 8 69851984303337 70368126650982 69851366776656 m157286400
def m161480704 : QM 161480704 69850768918050 := advM 159383552 262144 13 8 69851366776656 70368146319057 69850768918050 m159383552
def m163577856 : QM 163577856 69850192877220 := advM 161480704 262144 13 8 69850768918050 70368168136833 69850192877220 m161480704
def m165675008 : QM 165675008 69849642860984 := advM 163577856 262144 13 8 69850192877220 70368194161427 69849642860984 m163577856
def m167772160 : QM 167772160 69849109404417 := advM 165675008 262144 13 8 69849642860984 70368210721096 69849109404417 m165675008
def m169869312 : QM 169869312 69848593749690 := advM 167772160 262144 13 8 69849109404417 70368228522936 69848593749690 m167772160
def m171966464 : QM 171966464 69848095687274 := advM 169869312 262144 13 8 69848593749690 70368246115247 69848095687274 m169869312
def m174063616 : QM 174063616 69847613974383 := advM 171966464 262144 13 8 69848095687274 70368262464772 69847613974383 m171966464
def m176160768 : QM 176160768 69847154393529 := advM 174063616 262144 13 8 69847613974383 70368284596809 69847154393529 m174063616
def m178257920 : QM 178257920 69846713730388 := advM 176160768 262144 13 8 69847154393529 70368303514522 69846713730388 m176160768
def m180355072 : QM 180355072 69846285685706 := advM 178257920 262144 13 8 69846713730388 70368316132981 69846285685706 m178257920
def m182452224 : QM 182452224 69845875613317 := advM 180355072 262144 13 8 69846285685706 70368334105274 69845875613317 m180355072
def m184549376 : QM 184549376 69845485553304 := advM 182452224 262144 13 8 69845875613317 70368354117650 69845485553304 m182452224
def m186646528 : QM 186646528 69845112660530 := advM 184549376 262144 13 8 69845485553304 70368371284889 69845112660530 m184549376
def m188743680 : QM 188743680 69844758602484 := advM 186646528 262144 13 8 69845112660530 70368390119617 69844758602484 m186646528
def m190840832 : QM 190840832 69844419782319 := advM 188743680 262144 13 8 69844758602484 70368405357498 69844419782319 m188743680
def m192937984 : QM 192937984 69844095789902 := advM 190840832 262144 13 8 69844419782319 70368420185246 69844095789902 m190840832
def m195035136 : QM 195035136 69843783019212 := advM 192937984 262144 13 8 69844095789902 70368431406973 69843783019212 m192937984
def m197132288 : QM 197132288 69843485783944 := advM 195035136 262144 13 8 69843783019212 70368446942395 69843485783944 m195035136
def m199229440 : QM 199229440 69843206203657 := advM 197132288 262144 13 8 69843485783944 70368464597376 69843206203657 m197132288
def m201326592 : QM 201326592 69842936873213 := advM 199229440 262144 13 8 69843206203657 70368474847219 69842936873213 m199229440
def m203423744 : QM 203423744 69842684455048 := advM 201326592 262144 13 8 69842936873213 70368491759498 69842684455048 m201326592
def m205520896 : QM 205520896 69842449936338 := advM 203423744 262144 13 8 69842684455048 70368509658953 69842449936338 m203423744
def m207618048 : QM 207618048 69842228633109 := advM 205520896 262144 13 8 69842449936338 70368522874434 69842228633109 m205520896
def m209715200 : QM 209715200 69842019589684 := advM 207618048 262144 13 8 69842228633109 70368535134238 69842019589684 m207618048
def m211812352 : QM 211812352 69841824358313 := advM 209715200 262144 13 8 69842019589684 70368548946292 69841824358313 m209715200
def m213909504 : QM 213909504 69841639537212 := advM 211812352 262144 13 8 69841824358313 70368559356562 69841639537212 m211812352
def m216006656 : QM 216006656 69841465240457 := advM 213909504 262144 13 8 69841639537212 70368569880908 69841465240457 m213909504
def m218103808 : QM 218103808 69841301913195 := advM 216006656 262144 13 8 69841465240457 70368580850401 69841301913195 m216006656
def m220200960 : QM 220200960 69841151415658 := advM 218103808 262144 13 8 69841301913195 70368593680126 69841151415658 m218103808
def m222298112 : QM 222298112 69841014041312 := advM 220200960 262144 13 8 69841151415658 70368606803317 69841014041312 m220200960
def m224395264 : QM 224395264 69840889081834 := advM 222298112 262144 13 8 69841014041312 70368619218185 69840889081834 m222298112
def m226492416 : QM 226492416 69840777120191 := advM 224395264 262144 13 8 69840889081834 70368632216020 69840777120191 m224395264
def m228589568 : QM 228589568 69840679716898 := advM 226492416 262144 13 8 69840777120191 70368646774370 69840679716898 m226492416
def m230686720 : QM 230686720 69840595231560 := advM 228589568 262144 13 8 69840679716898 70368659692325 69840595231560 m228589568
def m232783872 : QM 232783872 69840519538523 := advM 230686720 262144 13 8 69840595231560 70368668484626 69840519538523 m230686720
def m234881024 : QM 234881024 69840453314188 := advM 232783872 262144 13 8 69840519538523 70368677953328 69840453314188 m232783872
def m236978176 : QM 236978176 69840395054088 := advM 234881024 262144 13 8 69840453314188 70368685917563 69840395054088 m234881024
def m239075328 : QM 239075328 69840350704382 := advM 236978176 262144 13 8 69840395054088 70368699827957 69840350704382 m236978176
def m241172480 : QM 241172480 69840314674454 := advM 239075328 262144 13 8 69840350704382 70368708147735 69840314674454 m239075328
def m243269632 : QM 243269632 69840286299871 := advM 241172480 262144 13 8 69840314674454 70368715803080 69840286299871 m241172480
def m245366784 : QM 245366784 69840265822072 := advM 243269632 262144 13 8 69840286299871 70368723699864 69840265822072 m243269632
def m247463936 : QM 247463936 69840253300975 := advM 245366784 262144 13 8 69840265822072 70368731656566 69840253300975 m245366784
def m248774656 : QM 248774656 69840251666854 := advM 247463936 262144 13 5 69840253300975 70368742543542 69840251666854 m247463936
theorem middle : H2Finish.mid 11092009835083 22301 1825 % 70368744177663 = 69840251666854 := by
  have h := H2MiddleChain.finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 70368744177663) (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m248774656
end W844Large3
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  exact W844Large3.middle
