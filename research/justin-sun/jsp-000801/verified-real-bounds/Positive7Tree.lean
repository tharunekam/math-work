module
public import Positive7Defs

@[expose] public section
namespace JSP801.PositiveSeven
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
private theorem state2 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1 = x 3)
    (h1 : x 2+x 3 = x 4) : False := by
  have hit := bad 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state3 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1+x 3 = x 6)
    (h1 : x 2+x 3 = x 4) : False := by
  have hit := bad 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state1 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 2+x 3 = x 4) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state2 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · exact state3 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)

private theorem state5 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1 = x 3)
    (h1 : x 2+x 3 = x 5) : False := by
  have hit := bad 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state6 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1+x 3 = x 6)
    (h1 : x 2+x 3 = x 5) : False := by
  have hit := bad 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state4 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 2+x 3 = x 5) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state5 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · exact state6 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)

private theorem state8 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1 = x 3)
    (h1 : x 2+x 4 = x 5) : False := by
  have hit := bad 0 1 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state9 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1+x 3 = x 6)
    (h1 : x 2+x 4 = x 5) : False := by
  have hit := bad 0 1 2 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state7 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 2+x 4 = x 5) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state8 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · exact state9 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)

private theorem state11 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1+x 4 = x 5)
    (h1 : x 3+x 4 = x 5) : False := by
  have hit := bad 0 1 2 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state12 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1+x 5 = x 4+x 6)
    (h1 : x 3+x 4 = x 5) : False := by
  have hit := bad 0 2 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state10 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 3+x 4 = x 5) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state11 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · exact state12 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)

private theorem state17 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 5 = x 6)
    (h1 : x 1+2*x 5 = 2*x 6)
    (h2 : x 2+3*x 6 = 4*x 5)
    (h3 : x 3+2*x 6 = 3*x 5)
    (h4 : x 4+x 6 = 2*x 5) : False := by
  have hit := bad 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state16 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 4 = x 5)
    (h1 : x 1+2*x 4 = 2*x 5)
    (h2 : x 2+2*x 5 = 3*x 4)
    (h3 : x 3+x 5 = 2*x 4) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state17 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem state15 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 3 = x 4)
    (h1 : x 1+x 3 = x 5)
    (h2 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 0 2 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · exact state16 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

private theorem state18 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 3 = x 4)
    (h1 : x 1+x 4 = x 5)
    (h2 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state14 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 3 = x 4)
    (h1 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · exact state15 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega)
  · exact state18 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

private theorem state19 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 3 = x 5)
    (h1 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state21 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 4 = x 5)
    (h1 : x 1+x 3 = x 4)
    (h2 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state24 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 5 = x 6)
    (h1 : x 1+3*x 6 = 4*x 5)
    (h2 : x 2+2*x 5 = 2*x 6)
    (h3 : x 3+3*x 5 = 3*x 6)
    (h4 : x 4+x 6 = 2*x 5) : False := by
  have hit := bad 1 2 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state23 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 5 = x 6)
    (h1 : x 1+x 3 = x 5)
    (h2 : x 2+x 6 = x 3+x 5)
    (h3 : x 4+x 6 = 2*x 5) : False := by
  have hit := bad 2 4 5 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · exact state24 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

private theorem state22 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 4 = x 5)
    (h1 : x 1+x 3 = x 5)
    (h2 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact state23 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega) (by omega)

private theorem state20 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 4 = x 5)
    (h1 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 1 3 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state21 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega)
  · exact state22 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

private theorem state13 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 2+x 5 = x 3+x 4) : False := by
  have hit := bad 0 3 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state14 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · exact state19 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · exact state20 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega

private theorem state26 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 0+x 1 = x 3)
    (h1 : x 2+x 3+x 4 = x 5) : False := by
  have hit := bad 0 2 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state25 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)
    (h0 : x 2+x 3+x 4 = x 5) : False := by
  have hit := bad 0 1 3 6 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state26 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem state0 (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x) : False := by
  have hit := bad 2 3 4 5 (by decide) (by decide) (by decide)
  unfold FourCollision at hit
  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order
  rcases hit with h | h | h | h | h | h
  · exact state1 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)
  · exact state4 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)
  · exact state7 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)
  · exact state10 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)
  · exact state13 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)
  · exact state25 x ⟨p,ab,bc,cd,de,ef,fg⟩ bad (by omega)

theorem ordered_not_everyFourCollides (x : Fin 7 → ℤ) (order : Ordered x) :
    ¬ EveryFourCollides x := state0 x order

#print axioms ordered_not_everyFourCollides
end JSP801.PositiveSeven
