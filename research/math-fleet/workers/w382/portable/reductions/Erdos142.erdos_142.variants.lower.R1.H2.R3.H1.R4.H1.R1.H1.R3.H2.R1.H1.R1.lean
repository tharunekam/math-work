import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
Split the 90-point interval into two halves of length 45. In a putative set
of 41 or more points, reflection puts at least 21 selected points in the
first half. The three hypotheses are bounds on the opposite half for first
populations 21 and 22, and a bound on the whole interval for larger first
populations. All positions in the Boolean model are zero-based.

The interval and counting lemmas follow the W128 formalization at
ea256c557a19175ef7970286c71faa34f7479641. The progression bridge follows
mucoucah's canonical R40 characterization. The reflection argument is from
the W382 verified density decomposition.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

/-- Counting chosen positions over adjacent half-open intervals adds their counts. -/
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

def backwards (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem backwards_free {s : Nat → Bool} (free : Free s 90) : Free (backwards s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [backwards,e2] using p2)
    (by simpa only [backwards,e1] using p1)
    (by simpa only [backwards,e0] using p0)

theorem backwards_count (s : Nat → Bool) (i n : Nat) (within : i+n≤90) :
    count (backwards s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

end FourTermInterval

namespace FourAP90

/-- An upper bound on the size of a 4-AP-free set in [1,m]. -/
def IntervalBound (m b : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 m → (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ b

/-- A canonical progression-free set cannot contain all terms of a positive-step progression.
The finite-image proof is the forward direction of mucoucah's canonical R40 apFree_iff. -/
theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

end FourAP90

namespace FourAP90

/-- The Boolean function at index i records whether i+1 belongs to the set. -/
def selected (T : Finset ℕ) (i : ℕ) : Bool := decide (i+1 ∈ T)

theorem selected_free {T : Finset ℕ} (h : (T : Set ℕ).IsAPOfLengthFree 4) (n : ℕ) :
    FourTermInterval.Free (selected T) n := by
  intro a d hd _ h0 h1 h2 h3
  simp only [selected, decide_eq_true_eq] at h0 h1 h2 h3
  apply no_terms (S := T) (k := 4) (a := a+1) h (by decide) hd
  intro t ht
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · simpa using h0
  · have e : a+1+1*d = a+d+1 := by omega
    rwa [e]
  · have e : a+1+2*d = a+2*d+1 := by omega
    rwa [e]
  · have e : a+1+3*d = a+3*d+1 := by omega
    rwa [e]

private theorem window_count (T : Finset ℕ) (i n : ℕ) :
    FourTermInterval.count (selected T) i n =
      (T.filter fun x => i < x ∧ x ≤ i+n).card := by
  induction n generalizing i with
  | zero =>
    rw [FourTermInterval.count]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    omega
  | succ n ih =>
    let R := T.filter fun x => i+1 < x ∧ x ≤ (i+1)+n
    have nextcount : FourTermInterval.count (selected T) (i+1) n = R.card := ih (i+1)
    have fresh : i+1 ∉ R := by simp [R]
    rw [FourTermInterval.count, nextcount]
    by_cases member : i+1 ∈ T
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = insert (i+1) R := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          by_cases eq : x = i+1
          · exact Or.inl eq
          · exact Or.inr ⟨hx, by omega, by omega⟩
        · rintro (rfl | ⟨hx, hlo, hhi⟩)
          · exact ⟨member, by omega, by omega⟩
          · exact ⟨hx, by omega, by omega⟩
      rw [decomp, Finset.card_insert_of_notMem fresh]
      simp [selected, member, Nat.add_comm]
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = R := by
        ext x
        simp only [Finset.mem_filter, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          have ne : x ≠ i+1 := fun e => member (e ▸ hx)
          exact ⟨hx, by omega, by omega⟩
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by omega, by omega⟩
      rw [decomp]
      simp [selected, member]

/-- A verified natural-number count bound proves the catalogue's one-based Finset bound. -/
theorem intervalBound_of_count {n b : ℕ}
    (upper : ∀ s : ℕ → Bool, FourTermInterval.Free s n → FourTermInterval.count s 0 n ≤ b) :
    IntervalBound n b := by
  intro T inside free
  have bound := upper (selected T) (selected_free free n)
  have full : (T.filter fun x => 0 < x ∧ x ≤ 0+n) = T := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have h := Finset.mem_Icc.mp (inside hx)
    omega
  rwa [window_count, full] at bound

end FourAP90

open FourTermInterval

def H1 : Prop :=
  ∀ s : ℕ → Bool, Free s 90 → count s 0 45 = 21 → count s 45 45 ≤ 19

def H2 : Prop :=
  ∀ s : ℕ → Bool, Free s 90 → count s 0 45 = 22 → count s 45 45 ≤ 18

def H3 : Prop :=
  ∀ s : ℕ → Bool, Free s 90 → 23 ≤ count s 0 45 → count s 0 90 ≤ 40

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 := by
  intro h21 h22 h23
  apply FourAP90.intervalBound_of_count
  intro s free
  apply Nat.le_of_not_lt
  intro high
  have exclude (u : ℕ → Bool) (hu : Free u 90) (dense : 21 ≤ count u 0 45)
      (large : 40 < count u 0 90) : False := by
    have sum : count u 0 90 = count u 0 45 + count u 45 45 := count_append u 0 45 45
    by_cases tall : 23 ≤ count u 0 45
    · have limit := h23 u hu tall
      omega
    · rcases (show count u 0 45 = 21 ∨ count u 0 45 = 22 by omega) with one | two
      · have limit := h21 u hu one
        omega
      · have limit := h22 u hu two
        omega
  by_cases left : 21 ≤ count s 0 45
  · exact exclude s free left high
  · have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
    have middle : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have full : count (backwards s) 0 90 = count s 0 90 := backwards_count s 0 90 (by decide)
    exact exclude (backwards s) (backwards_free free) (by omega) (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1
