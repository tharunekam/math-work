import RamseyDegreeWindow

namespace Erdos77Table

open Erdos77Bounds Erdos77Moments Erdos77Asymmetric Erdos77DegreeWindow
open scoped BigOperators

private theorem cap_cast {c r A : ℕ} (hc : c ≤ r - 1) (hr : r ≤ A) (hA : 0 < A) :
    (c : ℤ) ≤ (A : ℤ) - 1 := by
  have h := hc.trans (Nat.sub_le_sub_right hr 1)
  omega

/-- The red and blue degrees cannot sum to N-1 if both degree caps are too small. -/
theorem le_of_degree_caps (k l N P Q : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : 0 < N)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (reject : (P - 1) + (Q - 1) < N - 1) : SimpleGraph.classicalRamsey k l ≤ N := by
  classical
  by_contra bad
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (n := N) (k := k) (l := l) (by omega)
  let i : Fin N := ⟨0, hN⟩
  have hd := (asymmetric_degree_cap G hk hG hC i).trans (Nat.sub_le_sub_right hP 1)
  have he := (asymmetric_degree_cap Gᶜ hl hC (by simpa using hG) i).trans
    (Nat.sub_le_sub_right hQ 1)
  rw [SimpleGraph.degree_compl, Fintype.card_fin] at he
  have hi := G.degree_lt_card_verts i
  rw [Fintype.card_fin] at hi
  omega

/-- The supplied bounds need only dominate the four smaller ordered Ramsey numbers.
The finite degree window contributes M to the order inequality. -/
theorem le_of_square_window (k l N P Q A B : ℕ) (M : ℤ)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hN : 0 < N) (posA : 0 < A) (posB : 0 < B)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (hA : SimpleGraph.classicalRamsey (k - 2) l ≤ A)
    (hB : SimpleGraph.classicalRamsey (l - 2) k ≤ B)
    (window : ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e →
      M ≤ (3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ))) ^ 2)
    (reject : ((A : ℤ) - (B : ℤ)) ^ 2 <
      3 * ((N : ℤ) - 1) * (((N : ℤ) - 1) - 2 * ((A : ℤ) + (B : ℤ))) + M) :
    SimpleGraph.classicalRamsey k l ≤ N := by
  classical
  by_contra bad
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (n := N) (k := k) (l := l) (by omega)
  have hr (i j : Fin N) (h : G.Adj i j) : ((commonFinset G {i, j}).card : ℤ) ≤ (A : ℤ) - 1 :=
    cap_cast (asymmetric_pair_cap G hk hG hC h) hA posA
  have hb (i j : Fin N) (h : Gᶜ.Adj i j) : ((commonFinset Gᶜ {i, j}).card : ℤ) ≤ (B : ℤ) - 1 :=
    cap_cast (asymmetric_pair_cap Gᶜ hl hC (by simpa using hG) h) hB posB
  have hdr (i : Fin N) : G.degree i ≤ P - 1 :=
    (asymmetric_degree_cap G (by omega : 1 ≤ k) hG hC i).trans (Nat.sub_le_sub_right hP 1)
  have hdb (i : Fin N) : Gᶜ.degree i ≤ Q - 1 :=
    (asymmetric_degree_cap Gᶜ (by omega : 1 ≤ l) hC (by simpa using hG) i).trans
      (Nat.sub_le_sub_right hQ 1)
  have h := order_with_degree_window G A B M (P - 1) (Q - 1)
    (by simpa only [Fintype.card_fin] using hN) hr hb hdr hdb
    (fun d e he => window d e (by simpa only [Fintype.card_fin] using he))
  rw [Fintype.card_fin] at h
  exact (not_lt_of_ge h) reject

/-- A linear gap from zero certifies a quadratic residual, including t=0. -/
theorem square_of_gap {v : ℤ} {t : ℕ} (h : v ≤ -(t : ℤ) ∨ (t : ℤ) ≤ v) :
    (t : ℤ) ^ 2 ≤ v ^ 2 := by
  rcases h with hn | hp
  · have one : 0 ≤ -v - (t : ℤ) := by omega
    have two : 0 ≤ -v + (t : ℤ) := by omega
    nlinarith only [mul_nonneg one two]
  · have one : 0 ≤ v - (t : ℤ) := by omega
    have two : 0 ≤ v + (t : ℤ) := by omega
    nlinarith only [mul_nonneg one two]

/-- Generator-friendly square certificate. The only quantified numerical obligation
is linear in the two degrees and retains their exact sum. -/
theorem le_of_square_gap (k l N P Q A B t : ℕ)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hN : 0 < N) (posA : 0 < A) (posB : 0 < B)
    (hP : SimpleGraph.classicalRamsey (k - 1) l ≤ P)
    (hQ : SimpleGraph.classicalRamsey (l - 1) k ≤ Q)
    (hA : SimpleGraph.classicalRamsey (k - 2) l ≤ A)
    (hB : SimpleGraph.classicalRamsey (l - 2) k ≤ B)
    (gap : ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e →
      3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ)) ≤ -(t : ℤ) ∨
      (t : ℤ) ≤ 3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ)))
    (reject : ((A : ℤ) - (B : ℤ)) ^ 2 <
      3 * ((N : ℤ) - 1) * (((N : ℤ) - 1) - 2 * ((A : ℤ) + (B : ℤ))) + (t : ℤ) ^ 2) :
    SimpleGraph.classicalRamsey k l ≤ N :=
  le_of_square_window k l N P Q A B ((t : ℤ) ^ 2) hk hl hN posA posB hP hQ hA hB
    (fun d e h => square_of_gap (gap d e h)) reject

/-- An exhaustive alternative to a linear gap proof. Its finite index runs over
the admissible red degree interval, including each endpoint exactly once. -/
def finiteWindow (N P Q A B : ℕ) (M : ℤ) : Prop :=
  let lo := (N - 1) - (Q - 1)
  let hi := min (N - 1) (P - 1)
  ∀ i : Fin (hi + 1 - lo),
    let d := lo + i.val
    let e := N - 1 - d
    M ≤ (3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ))) ^ 2

instance (N P Q A B : ℕ) (M : ℤ) : Decidable (finiteWindow N P Q A B M) := by
  unfold finiteWindow
  infer_instance

theorem window_of_finite {N P Q A B : ℕ} {M : ℤ} (test : finiteWindow N P Q A B M) :
    ∀ d e : ℕ, degreePair N (P - 1) (Q - 1) d e →
      M ≤ (3 * ((d : ℤ) - (e : ℤ)) - ((A : ℤ) - (B : ℤ))) ^ 2 := by
  intro d e h
  obtain ⟨hd, he, total⟩ := h
  let lo := (N - 1) - (Q - 1)
  let hi := min (N - 1) (P - 1)
  have lower : lo ≤ d := by dsimp only [lo]; omega
  have upper : d ≤ hi := le_min (by omega) hd
  let i : Fin (hi + 1 - lo) := ⟨d - lo, by omega⟩
  have score := test i
  change M ≤ (3 * (((lo + (d - lo) : ℕ) : ℤ) - ((N - 1 - (lo + (d - lo)) : ℕ) : ℤ)) -
    ((A : ℤ) - (B : ℤ))) ^ 2 at score
  rw [show lo + (d - lo) = d by omega, show N - 1 - d = e by omega] at score
  exact score

end Erdos77Table

#print axioms Erdos77Table.le_of_degree_caps
#print axioms Erdos77Table.le_of_square_window
#print axioms Erdos77Table.square_of_gap
#print axioms Erdos77Table.le_of_square_gap
#print axioms Erdos77Table.window_of_finite
