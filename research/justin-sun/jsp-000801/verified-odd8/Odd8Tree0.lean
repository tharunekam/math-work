module
public import Odd8Defs

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state3 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : 2*x 1+x 3+2*x 5 = x 4+2*x 7)
    (h2 : x 2+x 7 = x 3+x 5) : False := by
  have collision := bad 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state7 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 3*x 1+2*x 7 = 3*x 6)
    (h2 : 3*x 2 = x 7)
    (h3 : 6*x 3+5*x 7 = 9*x 6)
    (h4 : 6*x 4 = 3*x 6+x 7)
    (h5 : 6*x 5+3*x 6 = 7*x 7) : False := by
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

theorem state8 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 4*x 1+5*x 7 = 7*x 6)
    (h2 : 2*x 2+3*x 6 = 3*x 7)
    (h3 : 4*x 3+x 7 = 3*x 6)
    (h4 : 4*x 4+x 6 = 3*x 7)
    (h5 : 4*x 5+5*x 6 = 7*x 7) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state6 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 2*x 1+2*x 5 = x 6+x 7)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 3+2*x 7 = x 5+2*x 6)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · exact state7 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state8 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state10 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 7*x 0+2*x 7 = 3*x 6)
    (h1 : 7*x 1+4*x 6 = 5*x 7)
    (h2 : 7*x 2+6*x 7 = 9*x 6)
    (h3 : 7*x 3 = 2*x 6+x 7)
    (h4 : 7*x 4+3*x 7 = 8*x 6)
    (h5 : 7*x 5 = x 6+4*x 7) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state11 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 7*x 0+3*x 7 = 4*x 6)
    (h1 : 7*x 1+3*x 6 = 4*x 7)
    (h2 : 7*x 2+2*x 7 = 5*x 6)
    (h3 : 7*x 3+2*x 6 = 5*x 7)
    (h4 : 7*x 4+x 7 = 6*x 6)
    (h5 : 7*x 5+x 6 = 6*x 7) : False := by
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

theorem state9 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 5 = x 6)
    (h1 : 2*x 1+x 5+x 6 = 2*x 7)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 3+x 7 = 2*x 5)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state10 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state11 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state5 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3+x 7 = x 5+x 6)
    (h1 : 2*x 1+3*x 5+x 6 = x 3+3*x 7)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state6 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state9 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state4 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : 2*x 1+x 4+2*x 5 = x 3+2*x 7)
    (h2 : x 2+x 7 = x 4+x 5) : False := by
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
  · exact state5 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state13 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3+x 7 = x 5+x 6)
    (h1 : x 1+x 7 = x 3+x 5)
    (h2 : 2*x 2+x 3+x 5 = x 6+x 7)
    (h3 : x 4+x 7 = x 5+x 6) : False := by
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

theorem state12 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : x 1+x 7 = x 3+x 5)
    (h2 : 2*x 2+x 3+2*x 5 = x 4+2*x 7) : False := by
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
  · exact state13 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state18 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 23*x 0 = x 7)
    (h1 : 23*x 1 = 5*x 7)
    (h2 : 23*x 2 = 7*x 7)
    (h3 : 23*x 3 = 11*x 7)
    (h4 : 23*x 4 = 13*x 7)
    (h5 : 23*x 5 = 15*x 7)
    (h6 : 23*x 6 = 21*x 7) : False := by
  have collision := bad 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state17 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 3*x 1+3*x 7 = 4*x 6)
    (h2 : 3*x 2 = x 6)
    (h3 : 6*x 3+9*x 7 = 13*x 6)
    (h4 : 6*x 4+3*x 7 = 7*x 6)
    (h5 : 6*x 5 = x 6+3*x 7) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · exact state18 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state16 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : x 1+2*x 7 = 2*x 5+x 6)
    (h2 : 2*x 2+2*x 5 = x 6+x 7)
    (h3 : x 3+2*x 7 = x 5+2*x 6)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state17 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state19 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 5 = x 6)
    (h1 : x 1+2*x 7 = 2*x 5+x 6)
    (h2 : 2*x 2+x 5+x 6 = 2*x 7)
    (h3 : x 3+x 7 = 2*x 5)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state15 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3+x 7 = x 5+x 6)
    (h1 : x 1+2*x 7 = 2*x 5+x 6)
    (h2 : 2*x 2+3*x 5+x 6 = x 3+3*x 7)
    (h3 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state16 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state19 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state14 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : x 1+x 7 = x 4+x 5)
    (h2 : 2*x 2+x 4+2*x 5 = x 3+2*x 7) : False := by
  have collision := bad 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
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
  · exact state15 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state21 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 5+x 6 = x 4+x 7)
    (h1 : 4*x 1+3*x 7 = x 4+3*x 5+x 6)
    (h2 : 4*x 2+x 5 = x 4+x 6+x 7)
    (h3 : x 3+x 7 = x 5+x 6) : False := by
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

theorem state20 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 4)
    (h1 : 4*x 1+2*x 7 = x 3+x 4+2*x 5)
    (h2 : 4*x 2+2*x 5 = x 3+x 4+2*x 7) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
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
  · exact state21 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state25 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 4*x 0+x 6 = x 7)
    (h1 : 4*x 1+3*x 6 = 3*x 7)
    (h2 : 6*x 2+x 7 = 3*x 6)
    (h3 : 3*x 3 = x 7)
    (h4 : 6*x 4+3*x 6 = 5*x 7)
    (h5 : 12*x 5 = 3*x 6+5*x 7) : False := by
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
end JSP801.OddEight
