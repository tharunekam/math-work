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
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact 11092009835083 22301 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A
theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 11092009835083 22301 1825 148 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 11092009835083 22301 1825 148 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 11092009835083 22301 1825 148 A S)
        (W844MiddleExact.runExact 11092009835083 22301 1825 148 S n (Nat.add A S))
    rw [hb, ih]
abbrev At (A : ℕ) (v : ℤ) := state 11092009835083 22301 1825 148 A = v
theorem beginState : At 0 0 := start _ _ _ _
theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148)
    (by decide) (by decide) sorted22301 (by decide) hS n A
  have eqStep : state 11092009835083 22301 1825 148 (A+n*S) =
      state 11092009835083 22301 1825 148 A + W844MiddleExact.runExact 11092009835083 22301 1825 148 S n A := by
    exact Int.modEq_zero_iff.mp hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
theorem m16384 : At 16384 (-2176737851) := midAdvance 16384 1 (-2176737851) beginState
theorem m32768 : At 32768 (-4174316295) := midAdvance 16384 1 (-1997578444) m16384
theorem m49152 : At 49152 (-6108352794) := midAdvance 16384 1 (-1934036499) m32768
theorem m65536 : At 65536 (-8003743365) := midAdvance 16384 1 (-1895390571) m49152
theorem m81920 : At 81920 (-9872153898) := midAdvance 16384 1 (-1868410533) m65536
theorem m98304 : At 98304 (-11723638828) := midAdvance 16384 1 (-1851484930) m81920
theorem m114688 : At 114688 (-13566066592) := midAdvance 16384 1 (-1842427764) m98304
theorem m131072 : At 131072 (-15384004070) := midAdvance 16384 1 (-1817937478) m114688
theorem m147456 : At 147456 (-17199650466) := midAdvance 16384 1 (-1815646396) m131072
theorem m163840 : At 163840 (-19015477516) := midAdvance 16384 1 (-1815827050) m147456
theorem m180224 : At 180224 (-20787395236) := midAdvance 16384 1 (-1771917720) m163840
theorem m196608 : At 196608 (-22525590498) := midAdvance 16384 1 (-1738195262) m180224
theorem m212992 : At 212992 (-24223521088) := midAdvance 16384 1 (-1697930590) m196608
theorem m229376 : At 229376 (-25895902674) := midAdvance 16384 1 (-1672381586) m212992
theorem m245760 : At 245760 (-27540505589) := midAdvance 16384 1 (-1644602915) m229376
theorem m262144 : At 262144 (-29153291238) := midAdvance 16384 1 (-1612785649) m245760
theorem m278528 : At 278528 (-30719901321) := midAdvance 16384 1 (-1566610083) m262144
theorem m294912 : At 294912 (-32268528533) := midAdvance 16384 1 (-1548627212) m278528
theorem m311296 : At 311296 (-33784308446) := midAdvance 16384 1 (-1515779913) m294912
theorem m327680 : At 327680 (-35257180540) := midAdvance 16384 1 (-1472872094) m311296
theorem m344064 : At 344064 (-36717531024) := midAdvance 16384 1 (-1460350484) m327680
theorem m360448 : At 360448 (-38148358459) := midAdvance 16384 1 (-1430827435) m344064
theorem m376832 : At 376832 (-39553283944) := midAdvance 16384 1 (-1404925485) m360448
theorem m393216 : At 393216 (-40946322035) := midAdvance 16384 1 (-1393038091) m376832
theorem m409600 : At 409600 (-42305305044) := midAdvance 16384 1 (-1358983009) m393216
theorem m425984 : At 425984 (-43650256166) := midAdvance 16384 1 (-1344951122) m409600
theorem m442368 : At 442368 (-44973285768) := midAdvance 16384 1 (-1323029602) m425984
theorem m458752 : At 458752 (-46272133054) := midAdvance 16384 1 (-1298847286) m442368
theorem m475136 : At 475136 (-47549084084) := midAdvance 16384 1 (-1276951030) m458752
theorem m491520 : At 491520 (-48802960928) := midAdvance 16384 1 (-1253876844) m475136
theorem m507904 : At 507904 (-50051398408) := midAdvance 16384 1 (-1248437480) m491520
theorem m524288 : At 524288 (-51274547999) := midAdvance 16384 1 (-1223149591) m507904
theorem m540672 : At 540672 (-52481897172) := midAdvance 16384 1 (-1207349173) m524288
theorem m557056 : At 557056 (-53681731580) := midAdvance 16384 1 (-1199834408) m540672
theorem m573440 : At 573440 (-54853907654) := midAdvance 16384 1 (-1172176074) m557056
theorem m589824 : At 589824 (-56025292928) := midAdvance 16384 1 (-1171385274) m573440
theorem m606208 : At 606208 (-57170195273) := midAdvance 16384 1 (-1144902345) m589824
theorem m622592 : At 622592 (-58296244915) := midAdvance 16384 1 (-1126049642) m606208
theorem m638976 : At 638976 (-59418678584) := midAdvance 16384 1 (-1122433669) m622592
theorem m655360 : At 655360 (-60521572212) := midAdvance 16384 1 (-1102893628) m638976
theorem m671744 : At 671744 (-61613714704) := midAdvance 16384 1 (-1092142492) m655360
theorem m688128 : At 688128 (-62688330097) := midAdvance 16384 1 (-1074615393) m671744
theorem m704512 : At 704512 (-63756441886) := midAdvance 16384 1 (-1068111789) m688128
theorem m720896 : At 720896 (-64808953232) := midAdvance 16384 1 (-1052511346) m704512
theorem m737280 : At 737280 (-65849755338) := midAdvance 16384 1 (-1040802106) m720896
theorem m753664 : At 753664 (-66885944567) := midAdvance 16384 1 (-1036189229) m737280
theorem m770048 : At 770048 (-67899673166) := midAdvance 16384 1 (-1013728599) m753664
theorem m786432 : At 786432 (-68906957244) := midAdvance 16384 1 (-1007284078) m770048
theorem m802816 : At 802816 (-69901408244) := midAdvance 16384 1 (-994451000) m786432
theorem m819200 : At 819200 (-70887309361) := midAdvance 16384 1 (-985901117) m802816
theorem m835584 : At 835584 (-71865288775) := midAdvance 16384 1 (-977979414) m819200
theorem m851968 : At 851968 (-72830693727) := midAdvance 16384 1 (-965404952) m835584
theorem m868352 : At 868352 (-73782246213) := midAdvance 16384 1 (-951552486) m851968
theorem m884736 : At 884736 (-74727061060) := midAdvance 16384 1 (-944814847) m868352
theorem m901120 : At 901120 (-75665542281) := midAdvance 16384 1 (-938481221) m884736
theorem m917504 : At 917504 (-76600854610) := midAdvance 16384 1 (-935312329) m901120
theorem m933888 : At 933888 (-77521864259) := midAdvance 16384 1 (-921009649) m917504
theorem m950272 : At 950272 (-78433668402) := midAdvance 16384 1 (-911804143) m933888
theorem m966656 : At 966656 (-79337533488) := midAdvance 16384 1 (-903865086) m950272
theorem m983040 : At 983040 (-80230359684) := midAdvance 16384 1 (-892826196) m966656
theorem m999424 : At 999424 (-81114638507) := midAdvance 16384 1 (-884278823) m983040
theorem m1015808 : At 1015808 (-81993956241) := midAdvance 16384 1 (-879317734) m999424
theorem m1032192 : At 1032192 (-82864530345) := midAdvance 16384 1 (-870574104) m1015808
theorem m1048576 : At 1048576 (-83723218522) := midAdvance 16384 1 (-858688177) m1032192
theorem m1114112 : At 1114112 (-87097391769) := midAdvance 65536 1 (-3374173247) m1048576
theorem m1179648 : At 1179648 (-90353115135) := midAdvance 65536 1 (-3255723366) m1114112
theorem m1245184 : At 1245184 (-93507515517) := midAdvance 65536 1 (-3154400382) m1179648
theorem m1310720 : At 1310720 (-96567897026) := midAdvance 65536 1 (-3060381509) m1245184
theorem m1376256 : At 1376256 (-99534236985) := midAdvance 65536 1 (-2966339959) m1310720
theorem m1441792 : At 1441792 (-102418292228) := midAdvance 65536 1 (-2884055243) m1376256
theorem m1507328 : At 1507328 (-105217618818) := midAdvance 65536 1 (-2799326590) m1441792
theorem m1572864 : At 1572864 (-107936104654) := midAdvance 65536 1 (-2718485836) m1507328
theorem m1638400 : At 1638400 (-110592361569) := midAdvance 65536 1 (-2656256915) m1572864
theorem m1703936 : At 1703936 (-113170130534) := midAdvance 65536 1 (-2577768965) m1638400
theorem m1769472 : At 1769472 (-115679537831) := midAdvance 65536 1 (-2509407297) m1703936
theorem m1835008 : At 1835008 (-118132858787) := midAdvance 65536 1 (-2453320956) m1769472
theorem m1900544 : At 1900544 (-120529836585) := midAdvance 65536 1 (-2396977798) m1835008
theorem m1966080 : At 1966080 (-122874291716) := midAdvance 65536 1 (-2344455131) m1900544
theorem m2031616 : At 2031616 (-125160831091) := midAdvance 65536 1 (-2286539375) m1966080
theorem m2097152 : At 2097152 (-127398288082) := midAdvance 65536 1 (-2237456991) m2031616
theorem m2162688 : At 2162688 (-129586715456) := midAdvance 65536 1 (-2188427374) m2097152
theorem m2228224 : At 2228224 (-131735604185) := midAdvance 65536 1 (-2148888729) m2162688
theorem m2293760 : At 2293760 (-133837937098) := midAdvance 65536 1 (-2102332913) m2228224
theorem m2359296 : At 2359296 (-135902881357) := midAdvance 65536 1 (-2064944259) m2293760
theorem m2424832 : At 2424832 (-137924922279) := midAdvance 65536 1 (-2022040922) m2359296
theorem m2490368 : At 2490368 (-139914766344) := midAdvance 65536 1 (-1989844065) m2424832
theorem m2555904 : At 2555904 (-141862490912) := midAdvance 65536 1 (-1947724568) m2490368
theorem m2621440 : At 2621440 (-143776005114) := midAdvance 65536 1 (-1913514202) m2555904
theorem m2686976 : At 2686976 (-145653356864) := midAdvance 65536 1 (-1877351750) m2621440
theorem m2752512 : At 2752512 (-147499674217) := midAdvance 65536 1 (-1846317353) m2686976
theorem m2818048 : At 2818048 (-149314002908) := midAdvance 65536 1 (-1814328691) m2752512
theorem m2883584 : At 2883584 (-151097740226) := midAdvance 65536 1 (-1783737318) m2818048
theorem m2949120 : At 2949120 (-152853080407) := midAdvance 65536 1 (-1755340181) m2883584
theorem m3014656 : At 3014656 (-154584171871) := midAdvance 65536 1 (-1731091464) m2949120
theorem m3080192 : At 3080192 (-156284025506) := midAdvance 65536 1 (-1699853635) m3014656
theorem m3145728 : At 3145728 (-157961426324) := midAdvance 65536 1 (-1677400818) m3080192
theorem m3211264 : At 3211264 (-159610355285) := midAdvance 65536 1 (-1648928961) m3145728
theorem m3276800 : At 3276800 (-161235807854) := midAdvance 65536 1 (-1625452569) m3211264
theorem m3342336 : At 3342336 (-162836125522) := midAdvance 65536 1 (-1600317668) m3276800
theorem m3407872 : At 3407872 (-164417545947) := midAdvance 65536 1 (-1581420425) m3342336
theorem m3473408 : At 3473408 (-165976612818) := midAdvance 65536 1 (-1559066871) m3407872
theorem m3538944 : At 3538944 (-167513330208) := midAdvance 65536 1 (-1536717390) m3473408
theorem m3604480 : At 3604480 (-169027303165) := midAdvance 65536 1 (-1513972957) m3538944
theorem m3670016 : At 3670016 (-170520063543) := midAdvance 65536 1 (-1492760378) m3604480
theorem m3735552 : At 3735552 (-171991997877) := midAdvance 65536 1 (-1471934334) m3670016
theorem m3801088 : At 3801088 (-173446026792) := midAdvance 65536 1 (-1454028915) m3735552
theorem m3866624 : At 3866624 (-174880988549) := midAdvance 65536 1 (-1434961757) m3801088
theorem m3932160 : At 3932160 (-176298217660) := midAdvance 65536 1 (-1417229111) m3866624
theorem m3997696 : At 3997696 (-177695781033) := midAdvance 65536 1 (-1397563373) m3932160
theorem m4063232 : At 4063232 (-179077601735) := midAdvance 65536 1 (-1381820702) m3997696
theorem m4128768 : At 4128768 (-180442829474) := midAdvance 65536 1 (-1365227739) m4063232
theorem m4194304 : At 4194304 (-181790550603) := midAdvance 65536 1 (-1347721129) m4128768
theorem m4259840 : At 4259840 (-183123262040) := midAdvance 65536 1 (-1332711437) m4194304
theorem m4325376 : At 4325376 (-184439219859) := midAdvance 65536 1 (-1315957819) m4259840
theorem m4390912 : At 4390912 (-185741041826) := midAdvance 65536 1 (-1301821967) m4325376
theorem m4456448 : At 4456448 (-187025915658) := midAdvance 65536 1 (-1284873832) m4390912
theorem m4521984 : At 4521984 (-188296475601) := midAdvance 65536 1 (-1270559943) m4456448
theorem m4587520 : At 4587520 (-189552740014) := midAdvance 65536 1 (-1256264413) m4521984
theorem m4653056 : At 4653056 (-190796772243) := midAdvance 65536 1 (-1244032229) m4587520
theorem m4718592 : At 4718592 (-192025066689) := midAdvance 65536 1 (-1228294446) m4653056
theorem m4784128 : At 4784128 (-193240253549) := midAdvance 65536 1 (-1215186860) m4718592
theorem m4849664 : At 4849664 (-194444219343) := midAdvance 65536 1 (-1203965794) m4784128
theorem m4915200 : At 4915200 (-195635268250) := midAdvance 65536 1 (-1191048907) m4849664
theorem m4980736 : At 4980736 (-196810461993) := midAdvance 65536 1 (-1175193743) m4915200
theorem m5046272 : At 5046272 (-197976589493) := midAdvance 65536 1 (-1166127500) m4980736
theorem m5111808 : At 5111808 (-199130434513) := midAdvance 65536 1 (-1153845020) m5046272
theorem m5177344 : At 5177344 (-200273845280) := midAdvance 65536 1 (-1143410767) m5111808
theorem m5242880 : At 5242880 (-201405773482) := midAdvance 65536 1 (-1131928202) m5177344
theorem m5308416 : At 5308416 (-202527010631) := midAdvance 65536 1 (-1121237149) m5242880
theorem m5373952 : At 5373952 (-203636361842) := midAdvance 65536 1 (-1109351211) m5308416
theorem m5439488 : At 5439488 (-204734947721) := midAdvance 65536 1 (-1098585879) m5373952
theorem m5505024 : At 5505024 (-205823306181) := midAdvance 65536 1 (-1088358460) m5439488
theorem m5570560 : At 5570560 (-206901230838) := midAdvance 65536 1 (-1077924657) m5505024
theorem m5636096 : At 5636096 (-207969472183) := midAdvance 65536 1 (-1068241345) m5570560
theorem m5701632 : At 5701632 (-209027009133) := midAdvance 65536 1 (-1057536950) m5636096
theorem m5767168 : At 5767168 (-210076124177) := midAdvance 65536 1 (-1049115044) m5701632
theorem m5832704 : At 5832704 (-211114899527) := midAdvance 65536 1 (-1038775350) m5767168
theorem m5898240 : At 5898240 (-212145514840) := midAdvance 65536 1 (-1030615313) m5832704
theorem m5963776 : At 5963776 (-213165567516) := midAdvance 65536 1 (-1020052676) m5898240
theorem m6029312 : At 6029312 (-214176698809) := midAdvance 65536 1 (-1011131293) m5963776
theorem m6094848 : At 6094848 (-215177957965) := midAdvance 65536 1 (-1001259156) m6029312
theorem m6160384 : At 6160384 (-216171920677) := midAdvance 65536 1 (-993962712) m6094848
theorem m6225920 : At 6225920 (-217156160624) := midAdvance 65536 1 (-984239947) m6160384
theorem m6291456 : At 6291456 (-218131415437) := midAdvance 65536 1 (-975254813) m6225920
theorem m6356992 : At 6356992 (-219099411196) := midAdvance 65536 1 (-967995759) m6291456
theorem m6422528 : At 6422528 (-220058575740) := midAdvance 65536 1 (-959164544) m6356992
theorem m6488064 : At 6488064 (-221009862269) := midAdvance 65536 1 (-951286529) m6422528
theorem m6553600 : At 6553600 (-221952229472) := midAdvance 65536 1 (-942367203) m6488064
theorem m6619136 : At 6619136 (-222888338042) := midAdvance 65536 1 (-936108570) m6553600
theorem m6684672 : At 6684672 (-223816476833) := midAdvance 65536 1 (-928138791) m6619136
theorem m6750208 : At 6750208 (-224736905999) := midAdvance 65536 1 (-920429166) m6684672
theorem m6815744 : At 6815744 (-225650066071) := midAdvance 65536 1 (-913160072) m6750208
theorem m6881280 : At 6881280 (-226555750441) := midAdvance 65536 1 (-905684370) m6815744
theorem m6946816 : At 6946816 (-227454624274) := midAdvance 65536 1 (-898873833) m6881280
theorem m7012352 : At 7012352 (-228345498671) := midAdvance 65536 1 (-890874397) m6946816
theorem m7077888 : At 7077888 (-229230312874) := midAdvance 65536 1 (-884814203) m7012352
theorem m7143424 : At 7143424 (-230106922949) := midAdvance 65536 1 (-876610075) m7077888
theorem m7208960 : At 7208960 (-230979026869) := midAdvance 65536 1 (-872103920) m7143424
theorem m7274496 : At 7274496 (-231843453798) := midAdvance 65536 1 (-864426929) m7208960
theorem m7340032 : At 7340032 (-232700927448) := midAdvance 65536 1 (-857473650) m7274496
theorem m7405568 : At 7405568 (-233553532599) := midAdvance 65536 1 (-852605151) m7340032
theorem m7471104 : At 7471104 (-234398481454) := midAdvance 65536 1 (-844948855) m7405568
theorem m7536640 : At 7536640 (-235237118602) := midAdvance 65536 1 (-838637148) m7471104
theorem m7602176 : At 7602176 (-236069497622) := midAdvance 65536 1 (-832379020) m7536640
theorem m7667712 : At 7667712 (-236896122210) := midAdvance 65536 1 (-826624588) m7602176
theorem m7733248 : At 7733248 (-237716235742) := midAdvance 65536 1 (-820113532) m7667712
theorem m7798784 : At 7798784 (-238532393004) := midAdvance 65536 1 (-816157262) m7733248
theorem m7864320 : At 7864320 (-239341563726) := midAdvance 65536 1 (-809170722) m7798784
theorem m7929856 : At 7929856 (-240145938423) := midAdvance 65536 1 (-804374697) m7864320
theorem m7995392 : At 7995392 (-240944736104) := midAdvance 65536 1 (-798797681) m7929856
theorem m8060928 : At 8060928 (-241737840581) := midAdvance 65536 1 (-793104477) m7995392
theorem m8126464 : At 8126464 (-242525284505) := midAdvance 65536 1 (-787443924) m8060928
theorem m8192000 : At 8192000 (-243306971241) := midAdvance 65536 1 (-781686736) m8126464
theorem m8257536 : At 8257536 (-244083876429) := midAdvance 65536 1 (-776905188) m8192000
theorem m8323072 : At 8323072 (-244854942543) := midAdvance 65536 1 (-771066114) m8257536
theorem m8388608 : At 8388608 (-245621201438) := midAdvance 65536 1 (-766258895) m8323072
theorem m8716288 : At 8716288 (-249377436945) := midAdvance 65536 5 (-3756235507) m8388608
theorem m9043968 : At 9043968 (-253007960353) := midAdvance 65536 5 (-3630523408) m8716288
theorem m9371648 : At 9371648 (-256524711723) := midAdvance 65536 5 (-3516751370) m9043968
theorem m9699328 : At 9699328 (-259936211917) := midAdvance 65536 5 (-3411500194) m9371648
theorem m10027008 : At 10027008 (-263249346350) := midAdvance 65536 5 (-3313134433) m9699328
theorem m10354688 : At 10354688 (-266466646124) := midAdvance 65536 5 (-3217299774) m10027008
theorem m10682368 : At 10682368 (-269596315992) := midAdvance 65536 5 (-3129669868) m10354688
theorem m11010048 : At 11010048 (-272643654985) := midAdvance 65536 5 (-3047338993) m10682368
theorem m11337728 : At 11337728 (-275608040786) := midAdvance 65536 5 (-2964385801) m11010048
theorem m11665408 : At 11665408 (-278497139668) := midAdvance 65536 5 (-2889098882) m11337728
theorem m11993088 : At 11993088 (-281315688278) := midAdvance 65536 5 (-2818548610) m11665408
theorem m12320768 : At 12320768 (-284063365024) := midAdvance 65536 5 (-2747676746) m11993088
theorem m12648448 : At 12648448 (-286744481123) := midAdvance 65536 5 (-2681116099) m12320768
theorem m12976128 : At 12976128 (-289365749197) := midAdvance 65536 5 (-2621268074) m12648448
theorem m13303808 : At 13303808 (-291928628354) := midAdvance 65536 5 (-2562879157) m12976128
theorem m13631488 : At 13631488 (-294431967885) := midAdvance 65536 5 (-2503339531) m13303808
theorem m13959168 : At 13959168 (-296879523543) := midAdvance 65536 5 (-2447555658) m13631488
theorem m14286848 : At 14286848 (-299273375106) := midAdvance 65536 5 (-2393851563) m13959168
theorem m14614528 : At 14614528 (-301615108815) := midAdvance 65536 5 (-2341733709) m14286848
theorem m14942208 : At 14942208 (-303908420282) := midAdvance 65536 5 (-2293311467) m14614528
theorem m15269888 : At 15269888 (-306150827974) := midAdvance 65536 5 (-2242407692) m14942208
theorem m15597568 : At 15597568 (-308345753282) := midAdvance 65536 5 (-2194925308) m15269888
theorem m15925248 : At 15925248 (-310496127310) := midAdvance 65536 5 (-2150374028) m15597568
theorem m16252928 : At 16252928 (-312604159535) := midAdvance 65536 5 (-2108032225) m15925248
theorem m16580608 : At 16580608 (-314670973141) := midAdvance 65536 5 (-2066813606) m16252928
theorem m16908288 : At 16908288 (-316697965836) := midAdvance 65536 5 (-2026992695) m16580608
theorem m17235968 : At 17235968 (-318686924619) := midAdvance 65536 5 (-1988958783) m16908288
theorem m17563648 : At 17563648 (-320641210008) := midAdvance 65536 5 (-1954285389) m17235968
theorem m17891328 : At 17891328 (-322562755208) := midAdvance 65536 5 (-1921545200) m17563648
theorem m18219008 : At 18219008 (-324449693962) := midAdvance 65536 5 (-1886938754) m17891328
theorem m18546688 : At 18546688 (-326304599719) := midAdvance 65536 5 (-1854905757) m18219008
theorem m18874368 : At 18874368 (-328126108378) := midAdvance 65536 5 (-1821508659) m18546688
theorem m19202048 : At 19202048 (-329914739911) := midAdvance 65536 5 (-1788631533) m18874368
theorem m19529728 : At 19529728 (-331672505203) := midAdvance 65536 5 (-1757765292) m19202048
theorem m19857408 : At 19857408 (-333400940012) := midAdvance 65536 5 (-1728434809) m19529728
theorem m20185088 : At 20185088 (-335101532980) := midAdvance 65536 5 (-1700592968) m19857408
theorem m20512768 : At 20512768 (-336772911131) := midAdvance 65536 5 (-1671378151) m20185088
theorem m20840448 : At 20840448 (-338419028589) := midAdvance 65536 5 (-1646117458) m20512768
theorem m21168128 : At 21168128 (-340040571461) := midAdvance 65536 5 (-1621542872) m20840448
theorem m21495808 : At 21495808 (-341635841458) := midAdvance 65536 5 (-1595269997) m21168128
theorem m21823488 : At 21823488 (-343206348569) := midAdvance 65536 5 (-1570507111) m21495808
theorem m22151168 : At 22151168 (-344753346211) := midAdvance 65536 5 (-1546997642) m21823488
theorem m22478848 : At 22478848 (-346276958981) := midAdvance 65536 5 (-1523612770) m22151168
theorem m22806528 : At 22806528 (-347779139853) := midAdvance 65536 5 (-1502180872) m22478848
theorem m23134208 : At 23134208 (-349261154927) := midAdvance 65536 5 (-1482015074) m22806528
theorem m23461888 : At 23461888 (-350722270529) := midAdvance 65536 5 (-1461115602) m23134208
theorem m23789568 : At 23789568 (-352161140737) := midAdvance 65536 5 (-1438870208) m23461888
theorem m24117248 : At 24117248 (-353576912661) := midAdvance 65536 5 (-1415771924) m23789568
theorem m24444928 : At 24444928 (-354975629535) := midAdvance 65536 5 (-1398716874) m24117248
theorem m24772608 : At 24772608 (-356355711968) := midAdvance 65536 5 (-1380082433) m24444928
theorem m25100288 : At 25100288 (-357716315950) := midAdvance 65536 5 (-1360603982) m24772608
theorem m25427968 : At 25427968 (-359060563954) := midAdvance 65536 5 (-1344248004) m25100288
theorem m25755648 : At 25755648 (-360386650440) := midAdvance 65536 5 (-1326086486) m25427968
theorem m26083328 : At 26083328 (-361693860947) := midAdvance 65536 5 (-1307210507) m25755648
theorem m26411008 : At 26411008 (-362983241065) := midAdvance 65536 5 (-1289380118) m26083328
theorem m26738688 : At 26738688 (-364256857118) := midAdvance 65536 5 (-1273616053) m26411008
theorem m27066368 : At 27066368 (-365515272821) := midAdvance 65536 5 (-1258415703) m26738688
theorem m27394048 : At 27394048 (-366758409122) := midAdvance 65536 5 (-1243136301) m27066368
theorem m27721728 : At 27721728 (-367984579466) := midAdvance 65536 5 (-1226170344) m27394048
theorem m28049408 : At 28049408 (-369195724293) := midAdvance 65536 5 (-1211144827) m27721728
theorem m28377088 : At 28377088 (-370393063897) := midAdvance 65536 5 (-1197339604) m28049408
theorem m28704768 : At 28704768 (-371575751661) := midAdvance 65536 5 (-1182687764) m28377088
theorem m29032448 : At 29032448 (-372744424389) := midAdvance 65536 5 (-1168672728) m28704768
theorem m29360128 : At 29360128 (-373899407486) := midAdvance 65536 5 (-1154983097) m29032448
theorem m29687808 : At 29687808 (-375040945958) := midAdvance 65536 5 (-1141538472) m29360128
theorem m30015488 : At 30015488 (-376170427757) := midAdvance 65536 5 (-1129481799) m29687808
theorem m30343168 : At 30343168 (-377287697863) := midAdvance 65536 5 (-1117270106) m30015488
theorem m30670848 : At 30670848 (-378392028155) := midAdvance 65536 5 (-1104330292) m30343168
theorem m30998528 : At 30998528 (-379482857504) := midAdvance 65536 5 (-1090829349) m30670848
theorem m31326208 : At 31326208 (-380562968922) := midAdvance 65536 5 (-1080111418) m30998528
theorem m31653888 : At 31653888 (-381631381150) := midAdvance 65536 5 (-1068412228) m31326208
theorem m31981568 : At 31981568 (-382687112053) := midAdvance 65536 5 (-1055730903) m31653888
theorem m32309248 : At 32309248 (-383731410890) := midAdvance 65536 5 (-1044298837) m31981568
theorem m32636928 : At 32636928 (-384764767784) := midAdvance 65536 5 (-1033356894) m32309248
theorem m32964608 : At 32964608 (-385787898104) := midAdvance 65536 5 (-1023130320) m32636928
theorem m33292288 : At 33292288 (-386799202728) := midAdvance 65536 5 (-1011304624) m32964608
theorem m33554432 : At 33554432 (-387600180503) := midAdvance 65536 4 (-800977775) m33292288
theorem m35651584 : At 35651584 (-393766678416) := midAdvance 262144 8 (-6166497913) m33554432
theorem m37748736 : At 37748736 (-399546729141) := midAdvance 262144 8 (-5780050725) m35651584
theorem m39845888 : At 39845888 (-404979494743) := midAdvance 262144 8 (-5432765602) m37748736
theorem m41943040 : At 41943040 (-410108198365) := midAdvance 262144 8 (-5128703622) m39845888
theorem m44040192 : At 44040192 (-414955910188) := midAdvance 262144 8 (-4847711823) m41943040
theorem m46137344 : At 46137344 (-419547971203) := midAdvance 262144 8 (-4592061015) m44040192
theorem m48234496 : At 48234496 (-423910305368) := midAdvance 262144 8 (-4362334165) m46137344
theorem m50331648 : At 50331648 (-428051413688) := midAdvance 262144 8 (-4141108320) m48234496
theorem m52428800 : At 52428800 (-431990924239) := midAdvance 262144 8 (-3939510551) m50331648
theorem m54525952 : At 54525952 (-435739956887) := midAdvance 262144 8 (-3749032648) m52428800
theorem m56623104 : At 56623104 (-439320835188) := midAdvance 262144 8 (-3580878301) m54525952
theorem m58720256 : At 58720256 (-442740076172) := midAdvance 262144 8 (-3419240984) m56623104
theorem m60817408 : At 60817408 (-446009200010) := midAdvance 262144 8 (-3269123838) m58720256
theorem m62914560 : At 62914560 (-449147538868) := midAdvance 262144 8 (-3138338858) m60817408
theorem m65011712 : At 65011712 (-452154316485) := midAdvance 262144 8 (-3006777617) m62914560
theorem m67108864 : At 67108864 (-455030197743) := midAdvance 262144 8 (-2875881258) m65011712
theorem m69206016 : At 69206016 (-457792013888) := midAdvance 262144 8 (-2761816145) m67108864
theorem m71303168 : At 71303168 (-460447760887) := midAdvance 262144 8 (-2655746999) m69206016
theorem m73400320 : At 73400320 (-462999135816) := midAdvance 262144 8 (-2551374929) m71303168
theorem m75497472 : At 75497472 (-465454845993) := midAdvance 262144 8 (-2455710177) m73400320
theorem m77594624 : At 77594624 (-467819490964) := midAdvance 262144 8 (-2364644971) m75497472
theorem m79691776 : At 79691776 (-470106131652) := midAdvance 262144 8 (-2286640688) m77594624
theorem m81788928 : At 81788928 (-472303056497) := midAdvance 262144 8 (-2196924845) m79691776
theorem m83886080 : At 83886080 (-474420594386) := midAdvance 262144 8 (-2117537889) m81788928
theorem m85983232 : At 85983232 (-476459751571) := midAdvance 262144 8 (-2039157185) m83886080
theorem m88080384 : At 88080384 (-478426140496) := midAdvance 262144 8 (-1966388925) m85983232
theorem m90177536 : At 90177536 (-480322061888) := midAdvance 262144 8 (-1895921392) m88080384
theorem m92274688 : At 92274688 (-482145273294) := midAdvance 262144 8 (-1823211406) m90177536
theorem m94371840 : At 94371840 (-483904809771) := midAdvance 262144 8 (-1759536477) m92274688
theorem m96468992 : At 96468992 (-485604982970) := midAdvance 262144 8 (-1700173199) m94371840
theorem m98566144 : At 98566144 (-487252515716) := midAdvance 262144 8 (-1647532746) m96468992
theorem m100663296 : At 100663296 (-488848402337) := midAdvance 262144 8 (-1595886621) m98566144
theorem m102760448 : At 102760448 (-490391355725) := midAdvance 262144 8 (-1542953388) m100663296
theorem m104857600 : At 104857600 (-491882101380) := midAdvance 262144 8 (-1490745655) m102760448
theorem m106954752 : At 106954752 (-493325232774) := midAdvance 262144 8 (-1443131394) m104857600
theorem m109051904 : At 109051904 (-494721100971) := midAdvance 262144 8 (-1395868197) m106954752
theorem m111149056 : At 111149056 (-496070082084) := midAdvance 262144 8 (-1348981113) m109051904
theorem m113246208 : At 113246208 (-497377975705) := midAdvance 262144 8 (-1307893621) m111149056
theorem m115343360 : At 115343360 (-498645945034) := midAdvance 262144 8 (-1267969329) m113246208
theorem m117440512 : At 117440512 (-499870368649) := midAdvance 262144 8 (-1224423615) m115343360
theorem m119537664 : At 119537664 (-501057932429) := midAdvance 262144 8 (-1187563780) m117440512
theorem m121634816 : At 121634816 (-502204438405) := midAdvance 262144 8 (-1146505976) m119537664
theorem m123731968 : At 123731968 (-503305909864) := midAdvance 262144 8 (-1101471459) m121634816
theorem m125829120 : At 125829120 (-504369409413) := midAdvance 262144 8 (-1063499549) m123731968
theorem m127926272 : At 127926272 (-505401116668) := midAdvance 262144 8 (-1031707255) m125829120
theorem m130023424 : At 130023424 (-506395066444) := midAdvance 262144 8 (-993949776) m127926272
theorem m132120576 : At 132120576 (-507360392645) := midAdvance 262144 8 (-965326201) m130023424
theorem m134217728 : At 134217728 (-508300168236) := midAdvance 262144 8 (-939775591) m132120576
theorem m136314880 : At 136314880 (-509211149579) := midAdvance 262144 8 (-910981343) m134217728
theorem m138412032 : At 138412032 (-510089433738) := midAdvance 262144 8 (-878284159) m136314880
theorem m140509184 : At 140509184 (-510934549265) := midAdvance 262144 8 (-845115527) m138412032
theorem m142606336 : At 142606336 (-511752702225) := midAdvance 262144 8 (-818152960) m140509184
theorem m144703488 : At 144703488 (-512546585144) := midAdvance 262144 8 (-793882919) m142606336
theorem m146800640 : At 146800640 (-513311615216) := midAdvance 262144 8 (-765030072) m144703488
theorem m148897792 : At 148897792 (-514047473643) := midAdvance 262144 8 (-735858427) m146800640
theorem m150994944 : At 150994944 (-514760070308) := midAdvance 262144 8 (-712596665) m148897792
theorem m153092096 : At 153092096 (-515452462293) := midAdvance 262144 8 (-692391985) m150994944
theorem m155189248 : At 155189248 (-516120066671) := midAdvance 262144 8 (-667604378) m153092096
theorem m157286400 : At 157286400 (-516759874326) := midAdvance 262144 8 (-639807655) m155189248
theorem m159383552 : At 159383552 (-517377401007) := midAdvance 262144 8 (-617526681) m157286400
theorem m161480704 : At 161480704 (-517975259613) := midAdvance 262144 8 (-597858606) m159383552
theorem m163577856 : At 163577856 (-518551300443) := midAdvance 262144 8 (-576040830) m161480704
theorem m165675008 : At 165675008 (-519101316679) := midAdvance 262144 8 (-550016236) m163577856
theorem m167772160 : At 167772160 (-519634773246) := midAdvance 262144 8 (-533456567) m165675008
theorem m169869312 : At 169869312 (-520150427973) := midAdvance 262144 8 (-515654727) m167772160
theorem m171966464 : At 171966464 (-520648490389) := midAdvance 262144 8 (-498062416) m169869312
theorem m174063616 : At 174063616 (-521130203280) := midAdvance 262144 8 (-481712891) m171966464
theorem m176160768 : At 176160768 (-521589784134) := midAdvance 262144 8 (-459580854) m174063616
theorem m178257920 : At 178257920 (-522030447275) := midAdvance 262144 8 (-440663141) m176160768
theorem m180355072 : At 180355072 (-522458491957) := midAdvance 262144 8 (-428044682) m178257920
theorem m182452224 : At 182452224 (-522868564346) := midAdvance 262144 8 (-410072389) m180355072
theorem m184549376 : At 184549376 (-523258624359) := midAdvance 262144 8 (-390060013) m182452224
theorem m186646528 : At 186646528 (-523631517133) := midAdvance 262144 8 (-372892774) m184549376
theorem m188743680 : At 188743680 (-523985575179) := midAdvance 262144 8 (-354058046) m186646528
theorem m190840832 : At 190840832 (-524324395344) := midAdvance 262144 8 (-338820165) m188743680
theorem m192937984 : At 192937984 (-524648387761) := midAdvance 262144 8 (-323992417) m190840832
theorem m195035136 : At 195035136 (-524961158451) := midAdvance 262144 8 (-312770690) m192937984
theorem m197132288 : At 197132288 (-525258393719) := midAdvance 262144 8 (-297235268) m195035136
theorem m199229440 : At 199229440 (-525537974006) := midAdvance 262144 8 (-279580287) m197132288
theorem m201326592 : At 201326592 (-525807304450) := midAdvance 262144 8 (-269330444) m199229440
theorem m203423744 : At 203423744 (-526059722615) := midAdvance 262144 8 (-252418165) m201326592
theorem m205520896 : At 205520896 (-526294241325) := midAdvance 262144 8 (-234518710) m203423744
theorem m207618048 : At 207618048 (-526515544554) := midAdvance 262144 8 (-221303229) m205520896
theorem m209715200 : At 209715200 (-526724587979) := midAdvance 262144 8 (-209043425) m207618048
theorem m211812352 : At 211812352 (-526919819350) := midAdvance 262144 8 (-195231371) m209715200
theorem m213909504 : At 213909504 (-527104640451) := midAdvance 262144 8 (-184821101) m211812352
theorem m216006656 : At 216006656 (-527278937206) := midAdvance 262144 8 (-174296755) m213909504
theorem m218103808 : At 218103808 (-527442264468) := midAdvance 262144 8 (-163327262) m216006656
theorem m220200960 : At 220200960 (-527592762005) := midAdvance 262144 8 (-150497537) m218103808
theorem m222298112 : At 222298112 (-527730136351) := midAdvance 262144 8 (-137374346) m220200960
theorem m224395264 : At 224395264 (-527855095829) := midAdvance 262144 8 (-124959478) m222298112
theorem m226492416 : At 226492416 (-527967057472) := midAdvance 262144 8 (-111961643) m224395264
theorem m228589568 : At 228589568 (-528064460765) := midAdvance 262144 8 (-97403293) m226492416
theorem m230686720 : At 230686720 (-528148946103) := midAdvance 262144 8 (-84485338) m228589568
theorem m232783872 : At 232783872 (-528224639140) := midAdvance 262144 8 (-75693037) m230686720
theorem m234881024 : At 234881024 (-528290863475) := midAdvance 262144 8 (-66224335) m232783872
theorem m236978176 : At 236978176 (-528349123575) := midAdvance 262144 8 (-58260100) m234881024
theorem m239075328 : At 239075328 (-528393473281) := midAdvance 262144 8 (-44349706) m236978176
theorem m241172480 : At 241172480 (-528429503209) := midAdvance 262144 8 (-36029928) m239075328
theorem m243269632 : At 243269632 (-528457877792) := midAdvance 262144 8 (-28374583) m241172480
theorem m245366784 : At 245366784 (-528478355591) := midAdvance 262144 8 (-20477799) m243269632
theorem m247463936 : At 247463936 (-528490876688) := midAdvance 262144 8 (-12521097) m245366784
theorem m248774656 : At 248774656 (-528492510809) := midAdvance 262144 5 (-1634121) m247463936
theorem exactMiddle : H2Finish.mid 11092009835083 22301 1825 = (-528492510809 : ℤ) := by
  have h := finish (x := 11092009835083) (y := 22301) (Re := 1825) (s := 148) (d := 15) (A := 248774656) (M := 0)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  have h' : H2Finish.mid 11092009835083 22301 1825 = state 11092009835083 22301 1825 148 248774656 := by
    exact Int.modEq_zero_iff.mp h
  exact h'.trans m248774656
theorem middle : H2Finish.mid 11092009835083 22301 1825 % 70368744177663 = 69840251666854 := by
  rw [exactMiddle] <;> decide
end W844Large3
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  exact W844Large3.middle
