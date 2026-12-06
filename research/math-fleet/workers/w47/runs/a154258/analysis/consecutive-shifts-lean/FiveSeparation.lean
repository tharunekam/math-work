import FiveFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace A154258.Five

open Nat

theorem square_gap {i j : ℕ} (hi : 6≤i) (hij : i<j) :
    fib i^2 + 17 < fib j^2 := by
  have ha := Nat.fib_mono (show 6≤i by omega)
  change 8 ≤ fib i at ha
  have hb := Nat.fib_mono (show 5≤i-1 by omega)
  change 5 ≤ fib (i-1) at hb
  have step := @Nat.fib_add_two (i-1)
  rw [show i-1+2=i+1 by omega, show i-1+1=i by omega] at step
  have hj := Nat.fib_mono (show i+1≤j by omega)
  have gap : fib i+2≤fib j := by omega
  nlinarith [Nat.mul_le_mul gap gap]

theorem near_ordinary_upper {i j : ℕ} (hlt : fib i<fib j)
    (h4 : fib j≤fib i+4) : fib j≤13 := by
  by_contra! bad
  have hj : 8≤j := by
    by_contra! hj
    have h := Nat.fib_mono (show j≤7 by omega)
    change fib j≤13 at h
    omega
  have hij : i<j := by
    by_contra! h
    exact hlt.not_ge (Nat.fib_mono h)
  have ha := Nat.fib_mono (show 6≤j-2 by omega)
  change 8≤fib (j-2) at ha
  have hb := Nat.fib_mono (show i≤j-1 by omega)
  have step := @Nat.fib_add_two (j-2)
  rw [show j-2+2=j by omega, show j-2+1=j-1 by omega] at step
  omega

private theorem middle_index (j : ℕ) :
    fib (2*j+16) + fib (j+7)^2 = fib (j+9)^2 := by
  have h : fib (j+9) = fib (j+7) + fib (j+8) := Nat.fib_add_two
  have e : 2*fib (j+9)-fib (j+8) = fib (j+9)+fib (j+7) := by omega
  rw [show 2*j+16=2*(j+8) by omega, Nat.fib_two_mul, e, h]
  ring

private theorem low_index_gap (j : ℕ) :
    fib (2*j+15) + fib (j+8)^2 + 17 < fib (j+9)^2 := by
  have hd := Nat.fib_two_mul_add_one (j+7)
  rw [show 2*(j+7)+1=2*j+15 by omega] at hd
  change fib (2*j+15)=fib (j+8)^2+fib (j+7)^2 at hd
  have h7 : fib (j+7)=fib (j+5)+fib (j+6) := Nat.fib_add_two
  have h8 : fib (j+8)=fib (j+6)+fib (j+7) := Nat.fib_add_two
  have h9 : fib (j+9)=fib (j+7)+fib (j+8) := Nat.fib_add_two
  have a := Nat.fib_mono (show 5≤j+5 by omega)
  change 5≤fib (j+5) at a
  have c := Nat.fib_mono (show 8≤j+8 by omega)
  change 21≤fib (j+8) at c
  have prod := Nat.mul_le_mul a c
  have exact_gap :
      fib (2*j+15) + fib (j+8)^2 + fib (j+5)*fib (j+8) = fib (j+9)^2 := by
    rw [hd,h9,h8,h7]
    ring
  omega

/-- The only Fibonacci-plus-Fibonacci-square shifts within radius 17 of a large
square are that square itself and its translates by a Fibonacci number. -/
theorem around_square {H y : ℕ} (j : ℕ) (hH : H=fib (j+9)^2)
    (near₁ : y≤H+17) (near₂ : H≤y+17) (shift : Shift y) :
    y=H ∨ ∃ s : ℕ, y=H+fib s := by
  obtain ⟨s,u,hs,hu,eq⟩ := shift
  by_cases same : u=j+9
  · right
    refine ⟨s,?_⟩
    rw [same] at eq
    omega
  by_cases above : j+9<u
  · have g := square_gap (show 6≤j+9 by omega) above
    omega
  have low : u≤j+8 := by omega
  by_cases slarge : 2*j+17≤s
  · have hm := Nat.fib_mono slarge
    have hd := Nat.fib_two_mul_add_one (j+8)
    rw [show 2*(j+8)+1=2*j+17 by omega] at hd
    change fib (2*j+17)=fib (j+9)^2+fib (j+8)^2 at hd
    have h21 := Nat.fib_mono (show 8≤j+8 by omega)
    change 21≤fib (j+8) at h21
    have hsq : 441≤fib (j+8)^2 := by simpa only [pow_two] using Nat.mul_le_mul h21 h21
    omega
  by_cases ssmall : s≤2*j+15
  · have hm := Nat.fib_mono ssmall
    have hu0 := Nat.fib_mono low
    have hum : fib u^2≤fib (j+8)^2 := by simpa only [pow_two] using Nat.mul_le_mul hu0 hu0
    have g := low_index_gap j
    omega
  have mid : s=2*j+16 := by omega
  rw [mid] at eq
  have hm := middle_index j
  by_cases umid : u=j+7
  · rw [umid] at eq
    exact Or.inl (by omega)
  by_cases uhi : j+7<u
  · have g := square_gap (show 6≤j+7 by omega) uhi
    omega
  have uf := Nat.fib_mono (show u≤j+6 by omega)
  have hsq : fib u^2≤fib (j+6)^2 := by simpa only [pow_two] using Nat.mul_le_mul uf uf
  have g := square_gap (show 6≤j+6 by omega) (show j+6<j+7 by omega)
  omega

#print axioms square_gap
#print axioms near_ordinary_upper
#print axioms around_square

end A154258.Five
