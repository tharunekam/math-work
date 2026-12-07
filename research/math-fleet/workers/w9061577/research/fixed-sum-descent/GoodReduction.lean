import Mathlib

namespace W9061577.GoodReduction

/-- The two finite reduction maps have jointly cyclic image when rank is at most one
and the torsion has order prime to three. The exponents of the two target groups
are divisors of three and nine. -/
theorem joint_cyclic {A B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : A → C) (u : B) (v : C)
    (joint : ∀ x, ∃ k : ℤ, f x = k • u ∧ g x = k • v)
    (hu : (3 : ℤ) • u = 0) (hv : (9 : ℤ) • v = 0)
    (P : A) (hP : f P = 0) (h3 : (3 : ℤ) • g P ≠ 0) :
    ∀ x, f x = 0 := by
  obtain ⟨k, hk, hkg⟩ := joint P
  have hk0 : k • u = 0 := hk.symm.trans hP
  have hn : k % 3 ≠ 0 := by
    intro hz
    have hmul : 3 * k = (k / 3) * 9 := by omega
    apply h3
    rw [hkg, ← mul_zsmul, hmul, mul_zsmul, hv, zsmul_zero]
  have hcases : k = (k / 3) * 3 + 1 ∨ k = (k / 3 + 1) * 3 - 1 := by omega
  have hu0 : u = 0 := by
    rcases hcases with h | h
    · calc
        u = ((k / 3) * 3 + 1) • u := by rw [add_zsmul, mul_zsmul, hu]; simp
        _ = k • u := congrArg (fun t : ℤ => t • u) h.symm
        _ = 0 := hk0
    · have hneg : -u = 0 := by
        calc
          -u = ((k / 3 + 1) * 3 - 1) • u := by rw [sub_zsmul, mul_zsmul, hu]; simp
          _ = k • u := congrArg (fun t : ℤ => t • u) h.symm
          _ = 0 := hk0
      simpa using hneg
  intro x
  obtain ⟨m, hm, _⟩ := joint x
  simpa [hu0] using hm

theorem source_curve (z d : ℤ)
    (h : -114 * d^2 = 224448 - z^3 + z) :
    (12996*d)^2 = (114*z)^3 - 12996*(114*z) - 332529587712 := by
  linear_combination -1481544 * h

private def card (p a b : Nat) : Nat :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    y*y % p == (x*x*x + a*x + b) % p).length

theorem reduction_orders : card 5 4 3 = 3 ∧ card 7 3 0 = 8 ∧ card 11 6 8 = 9 := by decide

end W9061577.GoodReduction
