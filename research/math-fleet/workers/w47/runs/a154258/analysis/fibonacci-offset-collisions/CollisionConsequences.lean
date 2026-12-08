import CollisionClassification

namespace A154258.FibonacciOffsetCollision

open Nat

private theorem ordinary_order {a b c d : ℕ} (hc : 2≤c) (hcd : c<d)
    (e : fib a + fib c^2 = fib b + fib d^2) : b<a := by
  have z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 ((Nat.fib_lt_fib hc).2 hcd)
  by_contra! n
  have m := Nat.fib_mono n
  omega

/-- Three different squared-coordinate labels cannot give the same shift. -/
theorem no_three {a b c x y z : ℕ} (hc : 2≤c) (hx : 2≤x) (hxy : x<y) (hyz : y<z)
    (first : fib a + fib x^2 = fib c + fib z^2)
    (second : fib b + fib y^2 = fib c + fib z^2) : False := by
  have xz : x<z := by omega
  have hy : 2≤y := by omega
  have one := classify a c z x hc (ordinary_order hx xz first) hx xz first
  have two := classify b c z y hc (ordinary_order hy hyz second) hy hyz second
  simp only [Regular,Isolated,Prod.mk.injEq] at one two
  omega

def SharedDisplacement (d : ℕ) : Prop :=
  ∃ i s t j : ℕ, 2≤s ∧ s<i ∧ 2≤j ∧ j<t ∧ fib i = fib s + d ∧ fib t^2 = fib j^2 + d

private theorem isolated_displacement {i s t j d : ℕ} (hh : Isolated i s t j)
    (he : fib i = fib s + d) : d=3 ∨ d=5 ∨ d=16 := by
  have h3 : fib 3=2 := by decide +kernel
  have h4 : fib 4=3 := by decide +kernel
  have h5 : fib 5=5 := by decide +kernel
  have h6 : fib 6=8 := by decide +kernel
  have h7 : fib 7=13 := by decide +kernel
  have h8 : fib 8=21 := by decide +kernel
  rcases hh with h|h|h|h|h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> omega

/-- Exactly one isolated displacement and the indicated Fibonacci family can
    support both an ordinary-coordinate and a squared-coordinate shift at an odd square. -/
theorem even_shared_iff (d : ℕ) (hpar : d%2=0) :
    SharedDisplacement d ↔ d=16 ∨ ∃ j : ℕ, 2≤j ∧ d=fib (2*j+2) := by
  constructor
  · rintro ⟨i,s,t,j,hs,hsi,hj,hjt,he,hf⟩
    rcases classify i s t j hs hsi hj hjt (by omega) with good|isolated
    · obtain ⟨ht,_⟩ := good
      subst t
      have gap := squareGap j
      exact Or.inr ⟨j,hj,by omega⟩
    · have c := isolated_displacement isolated he
      exact Or.inl (by omega)
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨8,5,5,4,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
    · refine ⟨2*j+4,2*j+3,j+2,j,by omega,by omega,hj,by omega,?_,squareGap j⟩
      have e : fib (2*j+4) = fib (2*j+2) + fib (2*j+3) := Nat.fib_add_two
      omega

#print axioms no_three
#print axioms even_shared_iff

end A154258.FibonacciOffsetCollision
