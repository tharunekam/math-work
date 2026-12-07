module
public import Odd8Tree1

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state45 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+4*x 5+2*x 6 = 5*x 7)
    (h1 : x 1+3*x 7 = 3*x 5+x 6)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 3+10*x 7 = 9*x 5+4*x 6)
    (h4 : x 4+x 7 = x 5+x 6) : False := by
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

theorem state43 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 5)
    (h1 : 2*x 1+3*x 5+2*x 6 = x 3+4*x 7)
    (h2 : x 2+2*x 7 = 2*x 5+x 6)
    (h3 : x 4+x 7 = x 5+x 6) : False := by
  have collision := bad 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state44 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state45 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state42 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3 = x 5)
    (h1 : 2*x 1+2*x 4+x 5 = x 3+2*x 7)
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
  · exact state43 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state46 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 4 = x 5)
    (h1 : 2*x 1+x 4+x 5 = 2*x 7)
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

theorem state48 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 3+2*x 5+x 6 = 3*x 7)
    (h1 : x 1+x 7 = x 3+x 5)
    (h2 : x 2+x 3+3*x 5+x 6 = 4*x 7)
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

theorem state47 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 3+x 4+x 5 = 2*x 7)
    (h1 : x 1+x 7 = x 3+x 5)
    (h2 : x 2+x 3+x 4+2*x 5 = 3*x 7) : False := by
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
  · exact state48 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state50 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+2*x 4+2*x 5+x 6 = 4*x 7)
    (h1 : 3*x 1+x 4+x 7 = 2*x 5+x 6)
    (h2 : 3*x 2+x 4+x 5 = x 6+2*x 7)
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

theorem state49 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+x 3+2*x 4+x 5 = 3*x 7)
    (h1 : 3*x 1+x 4 = x 3+x 5)
    (h2 : 3*x 2+x 4+2*x 5 = x 3+3*x 7) : False := by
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
  · exact state50 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega

theorem state41 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 3+x 4 = x 2+x 7)
    (h1 : 2*x 1+x 2+x 4 = x 3+x 7) : False := by
  have collision := bad 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · exact state42 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · exact state46 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state47 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · exact state49 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state52 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 2+x 4)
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

theorem state51 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 7 = x 2+x 4)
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
  · exact state52 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state58 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 9*x 0 = x 7)
    (h1 : 9*x 1 = 2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 9*x 3 = 4*x 7)
    (h4 : 9*x 4 = 5*x 7)
    (h5 : 9*x 5 = 7*x 7)
    (h6 : 9*x 6 = 8*x 7) : False := by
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

theorem state57 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 15*x 0+6*x 6 = 7*x 7)
    (h1 : 5*x 1+x 6 = 2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 15*x 3 = 3*x 6+4*x 7)
    (h4 : 5*x 4 = 2*x 6+x 7)
    (h5 : 15*x 5 = 12*x 6+x 7) : False := by
  have collision := bad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state58 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state60 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 15*x 0 = x 7)
    (h1 : 5*x 1 = x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 15*x 3 = 7*x 7)
    (h4 : 5*x 4 = 3*x 7)
    (h5 : 15*x 5 = 11*x 7)
    (h6 : 15*x 6 = 13*x 7) : False := by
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

theorem state61 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 9*x 0 = x 7)
    (h1 : 9*x 1 = 2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 9*x 3 = 4*x 7)
    (h4 : 9*x 4 = 5*x 7)
    (h5 : 3*x 5 = 2*x 7)
    (h6 : 9*x 6 = 7*x 7) : False := by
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

theorem state59 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 0+x 6 = x 7)
    (h1 : 12*x 1+3*x 6 = 5*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 4*x 3 = x 6+x 7)
    (h4 : 6*x 4 = 3*x 6+x 7)
    (h5 : 12*x 5 = 9*x 6+x 7) : False := by
  have collision := bad 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state60 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state61 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state56 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+6*x 6 = 6*x 5+x 7)
    (h1 : 3*x 1+3*x 6 = 3*x 5+x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 3*x 3+3*x 5 = 3*x 6+x 7)
    (h4 : 3*x 4+6*x 5 = 6*x 6+x 7) : False := by
  have collision := bad 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state57 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · exact state59 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state64 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 9*x 0 = x 7)
    (h1 : 9*x 1 = 2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 9*x 3 = 4*x 7)
    (h4 : 9*x 4 = 5*x 7)
    (h5 : 3*x 5 = 2*x 7)
    (h6 : 9*x 6 = 8*x 7) : False := by
  have hodd0 := order.odd 0
  have hodd1 := order.odd 1
  omega

theorem state63 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 15*x 0+6*x 6 = 7*x 7)
    (h1 : 5*x 1+x 6 = 2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 15*x 3 = 3*x 6+4*x 7)
    (h4 : 5*x 4 = 2*x 6+x 7)
    (h5 : 15*x 5 = 9*x 6+2*x 7) : False := by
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
  · exact state64 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state62 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 0+3*x 6 = 3*x 5+x 7)
    (h1 : 6*x 1+3*x 6 = 3*x 5+2*x 7)
    (h2 : 3*x 2 = x 7)
    (h3 : 6*x 3+3*x 5 = 3*x 6+2*x 7)
    (h4 : 3*x 4+3*x 5 = 3*x 6+x 7) : False := by
  have collision := bad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state63 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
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
