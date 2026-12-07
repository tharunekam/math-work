import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R1

/-! Elementary consequences of admissibility and the strict truncated-dilate hypothesis. -/

namespace Erdos13LowerHalf
open Finset
open scoped Classical

abbrev Target : Prop := OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1.H2

def Admissible (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
    (∀ i, a < b i) → ¬a ∣ ∑ i, b i

def NoTruncation (r m : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d t : ℕ, 0 < d → t < m →
    m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d * ((r + 1) * t)))).card

/-- The constant tuple singles out pair obstructions even when r is composite. -/
theorem not_dvd_arity_mul {r : ℕ} {A : Finset ℕ} (h : Admissible r A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : ¬a ∣ r * b := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    h a ha (fun _ => b) (fun _ => hb) (fun _ => hab)

/-- Every final block after a grid cut contains more than its share. -/
theorem grid_tail {r m t : ℕ} {A : Finset ℕ} (h : NoTruncation r m A)
    (ht : t < m) : m < t + (A.filter (fun x => (r+1)*t < x)).card := by
  simpa using h 1 t (by decide) ht

/-- Once the cutoff covers A, the truncated-dilate condition counts nonmultiples. -/
theorem nonmultiples {r m d t : ℕ} {A : Finset ℕ} (hs : A ⊆ Icc 1 ((r+1)*m))
    (h : NoTruncation r m A) (hd : 0 < d) (ht : t < m) (hcover : m ≤ d*t) :
    m < t + (A.filter (fun x => ¬d ∣ x)).card := by
  classical
  have heq : A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t))) =
      A.filter (fun x => ¬d ∣ x) := by
    ext x
    by_cases hx : x ∈ A
    · have hb : x ≤ d*((r+1)*t) := calc
        x ≤ (r+1)*m := (mem_Icc.mp (hs hx)).2
        _ ≤ (r+1)*(d*t) := Nat.mul_le_mul_left _ hcover
        _ = d*((r+1)*t) := by ring
      simp only [mem_filter, hx, true_and, hb, and_true]
    · simp [hx]
  simpa only [heq] using h d t hd ht

end Erdos13LowerHalf
