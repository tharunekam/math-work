module
public import Odd8Tree7

/-! Kernel-checked arithmetic certificate. Every disjunction branch is discharged
from explicit linear integer hypotheses; the search supplied the five-set hints. -/
@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem state163 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+3*x 5+2*x 6 = 4*x 7)
    (h1 : x 2+2*x 7 = 2*x 5+x 6)
    (h2 : x 3+x 7 = x 5+x 6) : False := by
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

theorem state162 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+2*x 3+x 5 = 2*x 7)
    (h1 : x 2+x 7 = x 3+x 5) : False := by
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
  · exact state163 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state153 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 0+x 2+x 3 = x 7) : False := by
  have collision := bad 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state154 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · exact state158 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state160 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega
  · exact state162 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega

theorem state165 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+2*x 7 = x 2+x 5+x 6)
    (h1 : x 3+x 7 = x 5+x 6) : False := by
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

theorem state164 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 2+x 3) : False := by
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
  · exact state165 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega)
  · omega

theorem state171 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 4*x 0+4*x 7 = 5*x 6)
    (h1 : 4*x 1 = x 6)
    (h2 : 4*x 2+3*x 6 = 4*x 7)
    (h3 : 2*x 3 = x 6)
    (h4 : 2*x 4+x 6 = 2*x 7)
    (h5 : 4*x 5 = 3*x 6) : False := by
  have collision := bad 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · exact state64 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state170 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 4*x 1 = x 6)
    (h1 : 4*x 2+3*x 6 = 4*x 7)
    (h2 : 2*x 3 = x 6)
    (h3 : 2*x 4+x 6 = 2*x 7)
    (h4 : 4*x 5 = 3*x 6) : False := by
  have collision := bad 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · omega
  · omega
  · exact state171 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state169 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+2*x 6 = 3*x 5)
    (h1 : x 2+5*x 5 = 3*x 6+x 7)
    (h2 : x 3+x 6 = 2*x 5)
    (h3 : x 4+6*x 5 = 4*x 6+x 7) : False := by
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
  · exact state170 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem state168 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 1+x 4 = x 7)
    (h1 : x 2+x 6 = x 4+x 5)
    (h2 : 2*x 3+x 4+2*x 5 = 2*x 6+x 7) : False := by
  have collision := bad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state169 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state167 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 6 = x 3+x 5)
    (h1 : x 2+2*x 3+x 5 = x 6+x 7) : False := by
  have collision := bad 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state168 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state173 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 3+x 5)
    (h1 : x 2+2*x 3+x 5 = 2*x 7)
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

theorem state172 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 3+x 5)
    (h1 : x 2+2*x 3+x 5 = 2*x 7) : False := by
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
  · exact state173 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state176 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 1+x 5 = x 7)
    (h1 : x 2+x 7 = x 5+x 6)
    (h2 : 2*x 3+x 5+2*x 6 = 3*x 7)
    (h3 : 2*x 4+3*x 5 = 3*x 7) : False := by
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

theorem state175 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 1 = x 4)
    (h1 : 3*x 2+2*x 4 = 3*x 6)
    (h2 : 3*x 3+3*x 6 = x 4+3*x 7) : False := by
  have collision := bad 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · omega
  · omega
  · exact state176 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state179 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 6 = x 7)
    (h1 : x 2+2*x 7 = 3*x 6)
    (h2 : x 3+2*x 6 = 2*x 7)
    (h3 : x 4+x 7 = 2*x 6)
    (h4 : x 5+3*x 6 = 3*x 7) : False := by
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

theorem state178 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 3*x 1 = x 5)
    (h1 : 3*x 2+2*x 5 = 3*x 6)
    (h2 : 3*x 3+3*x 6 = x 5+3*x 7)
    (h3 : 3*x 4+2*x 5 = 3*x 7) : False := by
  have collision := bad 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state179 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state177 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : 2*x 1+x 4 = x 7)
    (h1 : x 2+x 7 = x 4+x 6)
    (h2 : 2*x 3+x 4+2*x 6 = 3*x 7) : False := by
  have collision := bad 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state178 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem state174 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 3+x 6)
    (h1 : x 2+2*x 3+x 6 = 2*x 7) : False := by
  have collision := bad 1 2 4 6 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state175 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state177 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
  · omega

theorem state181 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 5+x 6)
    (h1 : x 2+3*x 5+2*x 6 = x 4+3*x 7)
    (h2 : x 3+x 4+x 7 = 2*x 5+x 6) : False := by
  have collision := bad 1 2 4 5 7 (by decide) (by decide) (by decide) (by decide)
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

theorem state180 (x : Fin 8 → ℤ) (order : Ordered x) (bad : EveryFiveCollides x)
    (h0 : x 1+x 7 = x 5+x 6)
    (h1 : x 2+x 3+x 5+x 6 = 2*x 7) : False := by
  have collision := bad 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
  unfold FiveCollision at collision
  obtain ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ := order
  rcases collision with rel | rel | rel | rel | rel | rel | rel | rel | rel | rel
  · exact state181 x ⟨pos,lt01,lt12,lt23,lt34,lt45,lt56,lt67,odd⟩ bad (by omega) (by omega) (by omega)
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
