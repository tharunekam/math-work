prelude
import Init.Data.Fin.Basic
import Init.Tactics

namespace W247.FiveRootPlanes

/-- Incidence properties that follow from unique generation by each
    noncollinear triple in a space of 13-point Steiner planes. -/
structure PlaneIncidence (Point Plane : Type) where
  third : Point → Point → Point
  onPlane : Plane → Point → Prop
  closed : ∀ {P a b}, onPlane P a → onPlane P b → onPlane P (third a b)
  throughThree : ∀ a b c, Exists (fun P => onPlane P a ∧ onPlane P b ∧ onPlane P c)
  uniquePlane : ∀ {P Q a b c}, a ≠ b → a ≠ c → b ≠ c → third a b ≠ c →
    onPlane P a → onPlane P b → onPlane P c →
    onPlane Q a → onPlane Q b → onPlane Q c → P = Q

/-- An exterior four-cycle cannot have three distinct collinear labels and
    a fourth label in the same plane outside their three-point line. -/
theorem returnToLine {X F : Type} (G : PlaneIncidence X F)
    (P : F) (a b x : X) (ha : G.onPlane P a) (hb : G.onPlane P b)
    (hx : ¬ G.onPlane P x) (hab : a ≠ b)
    (z : X) (hz : z = G.third (G.third (G.third a b) (G.third x b)) (G.third x a))
    (hza : a ≠ z) (hzb : b ≠ z) (hzc : G.third a b ≠ z) :
    ¬ G.onPlane P z := by
  intro hpz
  apply Exists.elim (G.throughThree x a b)
  intro Q hQ
  have hqz : G.onPlane Q z := by
    rw [hz]
    exact G.closed (G.closed (G.closed hQ.2.1 hQ.2.2) (G.closed hQ.1 hQ.2.2))
      (G.closed hQ.1 hQ.2.1)
  have e : P = Q := G.uniquePlane hab hza hzb hzc ha hb hpz hQ.2.1 hQ.2.2 hqz
  apply hx
  rw [e]
  exact hQ.1

theorem fivePrescribedProducts {F : Type} (G : PlaneIncidence (Fin 133) F) (P : F)
    (h2 : G.onPlane P 2) (h24 : G.onPlane P 24) (h16 : G.onPlane P 16)
    (h1 : ¬ G.onPlane P 1) (h15 : G.third 1 2 = 15)
    (h9 : G.third 1 24 = 9) (h39 : G.third 2 24 = 39)
    (h7 : G.third 39 9 = 7) (h16' : G.third 7 15 = 16) : False := by
  have hword : (16 : Fin 133) = G.third (G.third (G.third 2 24) (G.third 1 24)) (G.third 1 2) := by
    rw [h39, h9, h7, h15, h16']
  have hneq : G.third 2 24 ≠ 16 := by
    rw [h39]
    decide
  exact returnToLine G P 2 24 1 h2 h24 h1 (by decide) 16 hword (by decide) (by decide) hneq h16

/-- The 42 products from the five tables force all 45 different point labels
    from the seed 1, 2, 24 in any closed subset of any Steiner completion. -/
theorem fortyFivePoints {third : Fin 133 → Fin 133 → Fin 133}
    (C : Fin 133 → Prop) (closed : ∀ {a b}, C a → C b → C (third a b))
    (h1 : C 1) (h2 : C 2) (h24 : C 24)
    (e0 : third 1 2 = 15)
    (e1 : third 1 24 = 9)
    (e2 : third 2 24 = 39)
    (e3 : third 9 39 = 7)
    (e4 : third 7 15 = 16)
    (e5 : third 2 16 = 3)
    (e6 : third 16 24 = 13)
    (e7 : third 16 39 = 14)
    (e8 : third 3 24 = 28)
    (e9 : third 3 39 = 57)
    (e10 : third 1 13 = 56)
    (e11 : third 2 13 = 0)
    (e12 : third 13 15 = 38)
    (e13 : third 13 39 = 35)
    (e14 : third 3 13 = 46)
    (e15 : third 13 14 = 5)
    (e16 : third 9 28 = 61)
    (e17 : third 7 28 = 32)
    (e18 : third 15 56 = 34)
    (e19 : third 0 1 = 12)
    (e20 : third 0 15 = 4)
    (e21 : third 0 9 = 20)
    (e22 : third 0 7 = 18)
    (e23 : third 0 56 = 45)
    (e24 : third 1 38 = 23)
    (e25 : third 0 38 = 27)
    (e26 : third 1 35 = 53)
    (e27 : third 9 35 = 31)
    (e28 : third 5 15 = 48)
    (e29 : third 5 7 = 37)
    (e30 : third 7 61 = 43)
    (e31 : third 0 61 = 50)
    (e32 : third 9 32 = 6)
    (e33 : third 32 61 = 17)
    (e34 : third 9 12 = 10)
    (e35 : third 12 35 = 21)
    (e36 : third 4 7 = 30)
    (e37 : third 4 16 = 59)
    (e38 : third 20 24 = 64)
    (e39 : third 20 35 = 42)
    (e40 : third 15 18 = 26)
    (e41 : third 16 18 = 41) :
    C 0 ∧ C 1 ∧ C 2 ∧ C 3 ∧ C 4 ∧ C 5 ∧ C 6 ∧ C 7 ∧ C 9 ∧ C 10 ∧ C 12 ∧ C 13 ∧ C 14 ∧ C 15 ∧ C 16 ∧ C 17 ∧ C 18 ∧ C 20 ∧ C 21 ∧ C 23 ∧ C 24 ∧ C 26 ∧ C 27 ∧ C 28 ∧ C 30 ∧ C 31 ∧ C 32 ∧ C 34 ∧ C 35 ∧ C 37 ∧ C 38 ∧ C 39 ∧ C 41 ∧ C 42 ∧ C 43 ∧ C 45 ∧ C 46 ∧ C 48 ∧ C 50 ∧ C 53 ∧ C 56 ∧ C 57 ∧ C 59 ∧ C 61 ∧ C 64 := by
  have h15 : C 15 := e0 ▸ closed h1 h2
  have h9 : C 9 := e1 ▸ closed h1 h24
  have h39 : C 39 := e2 ▸ closed h2 h24
  have h7 : C 7 := e3 ▸ closed h9 h39
  have h16 : C 16 := e4 ▸ closed h7 h15
  have h3 : C 3 := e5 ▸ closed h2 h16
  have h13 : C 13 := e6 ▸ closed h16 h24
  have h14 : C 14 := e7 ▸ closed h16 h39
  have h28 : C 28 := e8 ▸ closed h3 h24
  have h57 : C 57 := e9 ▸ closed h3 h39
  have h56 : C 56 := e10 ▸ closed h1 h13
  have h0 : C 0 := e11 ▸ closed h2 h13
  have h38 : C 38 := e12 ▸ closed h13 h15
  have h35 : C 35 := e13 ▸ closed h13 h39
  have h46 : C 46 := e14 ▸ closed h3 h13
  have h5 : C 5 := e15 ▸ closed h13 h14
  have h61 : C 61 := e16 ▸ closed h9 h28
  have h32 : C 32 := e17 ▸ closed h7 h28
  have h34 : C 34 := e18 ▸ closed h15 h56
  have h12 : C 12 := e19 ▸ closed h0 h1
  have h4 : C 4 := e20 ▸ closed h0 h15
  have h20 : C 20 := e21 ▸ closed h0 h9
  have h18 : C 18 := e22 ▸ closed h0 h7
  have h45 : C 45 := e23 ▸ closed h0 h56
  have h23 : C 23 := e24 ▸ closed h1 h38
  have h27 : C 27 := e25 ▸ closed h0 h38
  have h53 : C 53 := e26 ▸ closed h1 h35
  have h31 : C 31 := e27 ▸ closed h9 h35
  have h48 : C 48 := e28 ▸ closed h5 h15
  have h37 : C 37 := e29 ▸ closed h5 h7
  have h43 : C 43 := e30 ▸ closed h7 h61
  have h50 : C 50 := e31 ▸ closed h0 h61
  have h6 : C 6 := e32 ▸ closed h9 h32
  have h17 : C 17 := e33 ▸ closed h32 h61
  have h10 : C 10 := e34 ▸ closed h9 h12
  have h21 : C 21 := e35 ▸ closed h12 h35
  have h30 : C 30 := e36 ▸ closed h4 h7
  have h59 : C 59 := e37 ▸ closed h4 h16
  have h64 : C 64 := e38 ▸ closed h20 h24
  have h42 : C 42 := e39 ▸ closed h20 h35
  have h26 : C 26 := e40 ▸ closed h15 h18
  have h41 : C 41 := e41 ▸ closed h16 h18
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h12, h13, h14, h15, h16, h17, h18, h20, h21, h23, h24, h26, h27, h28, h30, h31, h32, h34, h35, h37, h38, h39, h41, h42, h43, h45, h46, h48, h50, h53, h56, h57, h59, h61, h64⟩

#print axioms returnToLine
#print axioms fivePrescribedProducts
#print axioms fortyFivePoints

end W247.FiveRootPlanes
