module
public import Odd8Tree4

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state103 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 4 = x 7)
    (h1 : x 2+2*x 7 = x 4+x 5+x 6)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state102 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 4 = x 7)
    (h1 : x 2+x 7 = x 3+x 4) : False := by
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
  · exact state103 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state105 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 2+x 4)
    (h1 : x 1+2*x 2+x 4 = x 5+x 6)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state104 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 2+x 4)
    (h1 : x 1+2*x 2+x 4 = x 3+x 7) : False := by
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
  · exact state105 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state107 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 4 = x 7)
    (h1 : x 1+2*x 7 = x 4+x 5+x 6)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state106 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 4 = x 7)
    (h1 : x 1+x 7 = x 3+x 4) : False := by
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
  · exact state107 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state109 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 2+x 4 = x 5+x 6)
    (h1 : x 1+x 7 = x 2+x 4)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state108 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 2+x 4 = x 3+x 7)
    (h1 : x 1+x 7 = x 2+x 4) : False := by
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
  · exact state109 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state112 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+3*x 7 = x 5+3*x 6)
    (h1 : x 1+x 2+2*x 6 = 2*x 7)
    (h2 : x 3+x 7 = x 5+x 6)
    (h3 : x 4+x 7 = 2*x 6) : False := by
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

theorem state111 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 6+x 7 = 2*x 4+x 5)
    (h1 : x 1+x 2+x 4 = x 7)
    (h2 : x 3+x 6 = x 4+x 5) : False := by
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
  · exact state112 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state110 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 3+x 4)
    (h1 : x 1+x 2+x 4 = x 7) : False := by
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
  · exact state111 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state100 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 2 = x 3) : False := by
  have collision := bad 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state101 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · exact state102 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · exact state104 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · exact state106 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · exact state108 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · exact state110 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)

theorem state114 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 1+x 2)
    (h1 : x 3+x 7 = x 4+x 6) : False := by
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

theorem state113 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 1+x 2) : False := by
  have collision := bad 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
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
  · exact state114 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega

theorem state117 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 3+3*x 5 = 2*x 6+x 7)
    (h1 : x 1+x 6 = x 3+x 5)
    (h2 : x 2+x 6 = 2*x 5) : False := by
  have collision := bad 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state116 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3+x 5 = x 6+x 7)
    (h1 : x 1+x 6 = x 3+x 5) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state117 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state119 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3+x 5 = 2*x 7)
    (h1 : x 1+x 7 = x 3+x 5)
    (h2 : x 4+x 7 = x 5+x 6) : False := by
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

theorem state118 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3+x 5 = 2*x 7)
    (h1 : x 1+x 7 = x 3+x 5) : False := by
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
  · exact state119 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state121 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 3+x 5+2*x 6 = 3*x 7)
    (h1 : x 1+x 7 = x 3+x 6)
    (h2 : x 2+x 7 = x 5+x 6) : False := by
  have collision := bad 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state120 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3+x 6 = 2*x 7)
    (h1 : x 1+x 7 = x 3+x 6) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state121 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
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
