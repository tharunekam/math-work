module
public import Odd8Tree0

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state26 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 9*x 0+2*x 7 = 3*x 6)
    (h1 : 3*x 1+2*x 7 = 3*x 6)
    (h2 : 9*x 2+6*x 6 = 7*x 7)
    (h3 : 3*x 3 = x 7)
    (h4 : 9*x 4+x 7 = 6*x 6)
    (h5 : 9*x 5+3*x 6 = 8*x 7) : False := by
  have collision := bad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state27 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+2*x 7 = 3*x 6)
    (h1 : x 1+2*x 7 = 3*x 6)
    (h2 : 3*x 2+6*x 6 = 5*x 7)
    (h3 : 3*x 3 = x 7)
    (h4 : x 4+x 7 = 2*x 6)
    (h5 : 3*x 5+3*x 6 = 4*x 7) : False := by
  have collision := bad 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state24 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+3*x 5 = 2*x 7)
    (h1 : x 1+3*x 5 = 2*x 7)
    (h2 : x 2+x 7 = 2*x 5)
    (h3 : 3*x 3 = x 7)
    (h4 : 3*x 4+6*x 5 = 5*x 7) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state25 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state26 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state27 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state23 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 4+x 5)
    (h1 : x 1+3*x 7 = 3*x 4+3*x 5)
    (h2 : x 2+3*x 4+4*x 5 = 4*x 7)
    (h3 : x 3+x 4+2*x 5 = 2*x 7) : False := by
  have collision := bad 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state24 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)

theorem state30 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+2*x 7 = 3*x 6)
    (h1 : 3*x 1+6*x 6 = 5*x 7)
    (h2 : x 2+2*x 7 = 3*x 6)
    (h3 : 3*x 3 = x 7)
    (h4 : x 4+x 7 = 2*x 6)
    (h5 : 3*x 5+3*x 6 = 4*x 7) : False := by
  have collision := bad 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state31 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 3*x 1+2*x 7 = 3*x 6)
    (h2 : 2*x 2+3*x 6 = 3*x 7)
    (h3 : 3*x 3 = x 7)
    (h4 : 3*x 4+3*x 6 = 4*x 7)
    (h5 : 6*x 5 = 3*x 6+x 7) : False := by
  have collision := bad 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state29 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+3*x 5 = 2*x 7)
    (h1 : x 1+x 7 = 2*x 5)
    (h2 : x 2+3*x 5 = 2*x 7)
    (h3 : 3*x 3 = x 7)
    (h4 : 3*x 4+6*x 5 = 5*x 7) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state30 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state31 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state30 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state28 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 4+x 5)
    (h1 : x 1+x 7 = 2*x 5)
    (h2 : x 2+3*x 5 = 2*x 7)
    (h3 : x 3+x 4+2*x 5 = 2*x 7) : False := by
  have collision := bad 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state29 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state22 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 4+x 5)
    (h1 : x 1+x 2+x 5 = x 7)
    (h2 : x 3+x 4+2*x 5 = 2*x 7) : False := by
  have collision := bad 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state23 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state28 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)

theorem state2 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : 2*x 1+2*x 2 = x 3+x 4) : False := by
  have collision := bad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state3 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · exact state4 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · exact state12 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · exact state14 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · exact state20 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · exact state22 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)

theorem state33 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 7)
    (h1 : 2*x 1+x 3+2*x 4 = 2*x 6+x 7)
    (h2 : x 2+x 6 = x 3+x 4) : False := by
  have collision := bad 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state37 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 4*x 0 = x 6)
    (h1 : 4*x 1+3*x 6 = 4*x 7)
    (h2 : 2*x 2 = x 6)
    (h3 : 2*x 3+x 6 = 2*x 7)
    (h4 : 4*x 4 = 3*x 6)
    (h5 : 4*x 5+x 6 = 4*x 7) : False := by
  have collision := bad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state36 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 7*x 0+3*x 5 = x 6+3*x 7)
    (h1 : 7*x 1+4*x 6 = 5*x 5+2*x 7)
    (h2 : 7*x 2+2*x 5 = 3*x 6+2*x 7)
    (h3 : 7*x 3+2*x 6 = 6*x 5+x 7)
    (h4 : 7*x 4+x 5 = 5*x 6+x 7) : False := by
  have collision := bad 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state37 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state35 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 6 = 3*x 4)
    (h1 : x 1+5*x 4 = 3*x 6+x 7)
    (h2 : x 2+x 6 = 2*x 4)
    (h3 : x 3+6*x 4 = 4*x 6+x 7) : False := by
  have collision := bad 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state36 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state34 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 7)
    (h1 : x 1+x 6 = x 3+x 4)
    (h2 : 2*x 2+x 3+2*x 4 = 2*x 6+x 7) : False := by
  have collision := bad 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state35 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state39 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+3*x 4+2*x 5 = 3*x 6+x 7)
    (h1 : x 1+2*x 6 = 2*x 4+x 5)
    (h2 : x 2+x 6 = x 4+x 5)
    (h3 : x 3+6*x 6+x 7 = 6*x 4+4*x 5) : False := by
  have collision := bad 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state38 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 7)
    (h1 : 4*x 1+2*x 6 = x 3+2*x 4+x 7)
    (h2 : 4*x 2+2*x 4 = x 3+2*x 6+x 7) : False := by
  have collision := bad 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state39 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state32 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 7)
    (h1 : 2*x 1+2*x 2 = x 3+x 7) : False := by
  have collision := bad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state33 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state34 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state38 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state40 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 1+x 4)
    (h1 : x 2+x 7 = x 3+x 4) : False := by
  have collision := bad 0 2 4 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state44 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+3*x 7 = 3*x 5+x 6)
    (h1 : x 1+4*x 5+2*x 6 = 5*x 7)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 3+5*x 5+2*x 6 = 6*x 7)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end JSP801.OddEight
