import SquareWitness
import AcceptedA354457

namespace W68.A354457

open OMA.S_oeis_a354457 (a b)

def squareRoots (n : ℕ) : Set ℕ :=
  {m | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = m ^ 2}

def commonProducts (n : ℕ) : Set ℕ :=
  {m | ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
    A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m}

theorem factorial_mem_commonProducts (n : ℕ) (hn : 2 ≤ n) :
    (2 * n).factorial ∈ commonProducts n := by
  obtain ⟨U, hzero, hcard, hprod⟩ := A354457Attainment.factorial_square_witness n
  exact _root_.A354457.square_balancing hn U hzero hcard hprod

theorem squareMinimum_isLeast (n : ℕ) : IsLeast (squareRoots n) (b n) := by
  change IsLeast (squareRoots n) (sInf (squareRoots n))
  exact ⟨Nat.sInf_mem ⟨(2 * n).factorial, A354457Attainment.factorial_square_witness n⟩,
    by
      intro m hm
      exact Nat.sInf_le hm⟩

theorem commonMinimum_isLeast (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (commonProducts n) (a n) := by
  change IsLeast (commonProducts n) (sInf (commonProducts n))
  exact ⟨Nat.sInf_mem ⟨(2 * n).factorial, factorial_mem_commonProducts n hn⟩,
    by
      intro m hm
      exact Nat.sInf_le hm⟩

theorem squareMinimum_attained (n : ℕ) :
    ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = b n ^ 2 :=
  (squareMinimum_isLeast n).1

theorem commonMinimum_attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = a n ∧ B.prod id = a n :=
  (commonMinimum_isLeast n hn).1

theorem squareMinimum_bounds (n : ℕ) : 0 < b n ∧ b n ≤ (2 * n).factorial := by
  obtain ⟨U, hz, _, hp⟩ := squareMinimum_attained n
  have hpos : 0 < U.prod id := by
    apply Finset.prod_pos
    intro i hi
    change 0 < i
    exact Nat.pos_of_ne_zero fun h => hz (h ▸ hi)
  rw [hp] at hpos
  refine ⟨Nat.pos_of_ne_zero (fun h => ?_), (squareMinimum_isLeast n).2 (A354457Attainment.factorial_square_witness n)⟩
  simp [h] at hpos

theorem commonMinimum_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 < a n ∧ a n ≤ (2 * n).factorial := by
  have heq : a n = b n := _root_.A354457.full_minima_equality n hn
  rw [heq]
  exact squareMinimum_bounds n

end W68.A354457

namespace A354457Attainment

open OMA.S_oeis_a354457 (a b)
open W68.A354457

theorem attained_minima (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (commonProducts n) (a n) ∧ IsLeast (squareRoots n) (b n) ∧
    0 < a n ∧ 0 < b n ∧ a n ≤ (2 * n).factorial ∧ b n ≤ (2 * n).factorial := by
  have ha := commonMinimum_bounds n hn
  have hb := squareMinimum_bounds n
  exact ⟨commonMinimum_isLeast n hn, squareMinimum_isLeast n, ha.1, hb.1, ha.2, hb.2⟩

end A354457Attainment
