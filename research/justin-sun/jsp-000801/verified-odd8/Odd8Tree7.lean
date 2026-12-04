module
public import Odd8Tree6

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state141 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 3+x 5+x 6 = 2*x 7)
    (h1 : x 1+x 7 = x 5+x 6) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state142 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state146 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 4+5*x 6 = 5*x 7)
    (h1 : x 1+2*x 7 = x 4+2*x 6)
    (h2 : x 2+x 7 = x 4+x 6)
    (h3 : x 3+2*x 7 = 3*x 6)
    (h4 : x 5+x 7 = 2*x 6) : False := by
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

theorem state145 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+3*x 6 = 3*x 7)
    (h1 : x 2+x 7 = x 4+x 6)
    (h2 : x 3+2*x 7 = 3*x 6)
    (h3 : x 5+x 7 = 2*x 6) : False := by
  have collision := bad 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · exact state146 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state144 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 5+x 6 = 2*x 7)
    (h1 : x 2+x 6 = x 4+x 5)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state145 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state147 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 5+x 6 = 2*x 7)
    (h1 : x 2+x 7 = x 4+x 5)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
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

theorem state149 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 4+2*x 5 = 2*x 7)
    (h1 : x 1+x 6 = x 4+x 5)
    (h2 : x 2+x 7 = x 4+x 6)
    (h3 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state150 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 4+2*x 5+x 6 = 3*x 7)
    (h1 : x 1+x 7 = x 4+x 5)
    (h2 : x 2+x 7 = x 4+x 6)
    (h3 : x 3+x 7 = x 5+x 6) : False := by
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
  · omega
  · omega

theorem state148 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 5+x 6 = 2*x 7)
    (h1 : x 2+x 7 = x 4+x 6)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state149 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state150 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state143 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 5+x 6 = 2*x 7)
    (h1 : x 3+x 7 = x 5+x 6) : False := by
  have collision := bad 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state144 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state147 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state148 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state134 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 1+x 3 = x 7) : False := by
  have collision := bad 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state135 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state137 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state139 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state141 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state143 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega

theorem state152 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 7 = x 2+x 4+x 6)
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

theorem state151 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 2+x 3) : False := by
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
  · exact state152 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega

theorem state156 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+3*x 4+x 5 = 3*x 7)
    (h1 : x 1+2*x 7 = 3*x 4)
    (h2 : x 2+x 7 = 2*x 4)
    (h3 : x 3+x 7 = x 4+x 5) : False := by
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
  · omega
  · omega

theorem state157 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 4+3*x 5 = 3*x 7)
    (h1 : x 1+2*x 7 = x 4+2*x 5)
    (h2 : x 2+x 7 = x 4+x 5)
    (h3 : x 3+x 7 = 2*x 5) : False := by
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
  · omega
  · omega

theorem state155 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 3+x 4 = x 5+x 7)
    (h1 : x 1+2*x 5 = 2*x 3+x 4)
    (h2 : x 2+x 5 = x 3+x 4) : False := by
  have collision := bad 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state156 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state157 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state154 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3 = x 7)
    (h1 : x 1+x 5 = x 2+x 3) : False := by
  have collision := bad 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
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
  · exact state155 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state159 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 5+x 6 = 2*x 7)
    (h1 : x 1+x 7 = x 2+x 5)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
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

theorem state158 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3 = x 7)
    (h1 : x 1+x 7 = x 2+x 5) : False := by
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
  · exact state159 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state161 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3 = x 7)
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

theorem state160 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3 = x 7)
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
  · exact state161 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
end JSP801.OddEight
