import Mathlib

namespace A154258.FibonacciOffsetCollision

open Nat

theorem squareGap (j : ℕ) :
    fib (j+2)^2 = fib j^2 + fib (2*j+2) := by
  have h := Nat.fib_add j (j+1)
  have e : j+(j+1)+1 = 2*j+2 := by omega
  rw [e] at h
  change fib (2*j+2) = fib j * fib (j+1) + fib (j+1) * fib (j+2) at h
  rw [h, Nat.fib_add_two (n := j)]
  ring

private theorem double_previous {y : ℕ} (hy : 3 ≤ y) : fib (y+1) < 2*fib y := by
  obtain ⟨v, rfl⟩ : ∃ v, y = v+3 := ⟨y-3, by omega⟩
  have h₁ : 0 < fib (v+1) := Nat.fib_pos.mpr (by omega)
  have h₂ : fib (v+3) = fib (v+1) + fib (v+2) := Nat.fib_add_two
  have h₃ : fib (v+4) = fib (v+2) + fib (v+3) := Nat.fib_add_two
  omega

theorem threeBounds (y k : ℕ) (hy : 3 ≤ y) (hk : k = 2*y+1) :
    fib (k+2) + fib (y+2)^2 < fib (y+3)^2 ∧
    fib (y+3)^2 < 2*fib (k+1) + fib (y+2)^2 ∧
    fib (y+3)^2 < 2*fib (k+2) := by
  have hA : 0 < fib y := Nat.fib_pos.mpr (by omega)
  have hB : 0 < fib (y+1) := Nat.fib_pos.mpr (by omega)
  have hab : fib y < fib (y+1) := Nat.fib_lt_fib_succ (by omega)
  have hba := double_previous hy
  have c₂ : fib (y+2) = fib y + fib (y+1) := Nat.fib_add_two
  have c₃ : fib (y+3) = fib (y+1) + fib (y+2) := Nat.fib_add_two
  have r₁ : fib (k+1) = fib y * fib (y+1) + fib (y+1) * fib (y+2) := by
    calc
      fib (k+1) = fib (y+(y+1)+1) := congrArg fib (by omega)
      _ = _ := Nat.fib_add y (y+1)
  have r₂ : fib (k+2) = fib (y+2)^2 + fib (y+1)^2 := by
    calc
      fib (k+2) = fib (2*(y+1)+1) := congrArg fib (by omega)
      _ = _ := Nat.fib_two_mul_add_one (y+1)
  have e₁ : fib (y+3)^2 + fib y^2 = fib (k+2) + fib (y+2)^2 + fib (y+1)^2 := by
    rw [r₂,c₃,c₂]
    ring
  have e₂ : fib (y+3)^2 + (2*fib y)*fib (y+1) =
      2*fib (k+1) + fib (y+2)^2 + fib (y+1)*fib (y+1) := by
    rw [r₁,c₃,c₂]
    ring
  have e₃ : fib (y+3)^2 + fib y^2 = 2*fib (k+2) := by
    rw [r₂,c₃,c₂]
    ring
  have hs : fib y^2 < fib (y+1)^2 :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 hab
  have hm : fib (y+1)*fib (y+1) < (2*fib y)*fib (y+1) :=
    Nat.mul_lt_mul_of_pos_right hba hB
  have hp : 0 < fib y^2 := by positivity
  omega

theorem locateOrdinary (k i s d : ℕ) (hs : 0 < fib s) (hsi : s < i)
    (low : fib (k+2) < d) (high : d < 2*fib (k+2))
    (gap : d < 2*fib (k+1) ∨ fib (k+3) ≤ d)
    (eqn : fib i = d + fib s) :
    ((i = k+4 ∧ s = k+2) ∨ (i = k+5 ∧ s = k+4)) ∧ d = fib (k+3) := by
  have r₂ : fib (k+2) = fib k + fib (k+1) := Nat.fib_add_two
  have r₃ : fib (k+3) = fib (k+1) + fib (k+2) := Nat.fib_add_two
  have r₄ : fib (k+4) = fib (k+2) + fib (k+3) := Nat.fib_add_two
  have r₅ : fib (k+5) = fib (k+3) + fib (k+4) := Nat.fib_add_two
  have ilo : k+3 ≤ i := by
    by_contra! q
    have z := Nat.fib_mono (show i ≤ k+2 by omega)
    omega
  have ihi : i ≤ k+5 := by
    by_contra! q
    obtain ⟨u, hu⟩ : ∃ u, i = u+2 := ⟨i-2, by omega⟩
    have x := Nat.fib_mono (show k+4 ≤ u by omega)
    have y := Nat.fib_mono (show s ≤ u+1 by omega)
    have z : fib i = fib u + fib (u+1) := by rw [hu]; exact Nat.fib_add_two
    omega
  rcases (show i=k+3 ∨ i=k+4 ∨ i=k+5 by omega) with h|h|h
  · subst i
    by_cases h : k+1 ≤ s
    · have m := Nat.fib_mono h
      omega
    · have m := Nat.fib_mono (show s ≤ k by omega)
      omega
  · subst i
    rcases (show s=k+3 ∨ s=k+2 ∨ s≤k+1 by omega) with h|h|h
    · subst s
      omega
    · subst s
      exact ⟨Or.inl ⟨rfl,rfl⟩,by omega⟩
    · have m := Nat.fib_mono h
      omega
  · subst i
    by_cases h : s=k+4
    · subst s
      exact ⟨Or.inr ⟨rfl,rfl⟩,by omega⟩
    · have m := Nat.fib_mono (show s ≤ k+3 by omega)
      omega

#print axioms squareGap
#print axioms threeBounds
#print axioms locateOrdinary

end A154258.FibonacciOffsetCollision
