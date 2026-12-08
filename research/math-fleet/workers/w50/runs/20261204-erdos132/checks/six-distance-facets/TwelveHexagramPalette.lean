import RhombusPolarization

namespace Erdos132.TwelveHexagramPalette

open Erdos132.RhombusPolarization (Plane same_midpoint polarization)

abbrev Vertex := Fin 12

/-- The only twelve-site catalogue word with sorted histogram 2,4,10,13,15,22.
The lexicographic upper triangle is stored least-significant digit first. -/
def word : Nat := 7068194434844100569218902785952596169886854756951398552064

def colour (i j : Vertex) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  word / 8^(a*(23-a)/2 + (b-a-1)) % 8

noncomputable def square (v : Nat → ℝ) (i j : Vertex) : ℝ :=
  if i=j then 0 else v (colour i j)

/-- One physical rhombus and five evaluations of its polarization identity
fix all six squared lengths in this word, up to scale. -/
theorem palette_rigid (p : Vertex ↪ Plane) (v : Nat → ℝ)
    (measured : ∀ i j, dist (p i) (p j)^2 = square v i j) :
    0 < v 1 ∧ v 0 = 3*v 1 ∧ v 2 = 9*v 1 ∧ v 3 = 12*v 1 ∧
      v 4 = 4*v 1 ∧ v 5 = 7*v 1 := by
  let r := dist (p 0) (p 4)
  have edge (i j : Vertex) (eq : square v i j = square v 0 4) :
      dist (p i) (p j)=r := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    exact (measured i j).trans (eq.trans (measured 0 4).symm)
  have diagonal := same_midpoint (p.injective.ne (by decide : (4:Vertex) ≠ 8))
    (p.injective.ne (by decide : (0:Vertex) ≠ 1))
    (edge 0 4 rfl) (edge 0 8 rfl) (edge 1 4 rfl) (edge 1 8 rfl)
  have pin (x y : Vertex) :
      square v 4 x + square v 8 x - square v 0 x - square v 1 x =
      square v 4 y + square v 8 y - square v 0 y - square v 1 y := by
    simpa only [measured] using polarization diagonal (p x) (p y)
  have a := pin 0 4
  have b := pin 0 7
  have c := pin 4 9
  have d := pin 0 3
  have e := pin 2 3
  change v 1+v 1-0-v 0=0+v 1-v 1-v 1 at a
  change v 1+v 1-0-v 0=v 1+v 4-v 0-v 0 at b
  change 0+v 1-v 1-v 1=v 0+v 4-v 1-v 5 at c
  change v 1+v 1-0-v 0=v 5+v 5-v 0-v 3 at d
  change v 4+v 5-v 0-v 2=v 5+v 5-v 0-v 3 at e
  have metric := measured (0:Vertex) 4
  change dist (p 0) (p 4)^2 = v 1 at metric
  have pos : 0 < v 1 := metric ▸ pow_pos (dist_pos.mpr (p.injective.ne (by decide : (0:Vertex) ≠ 4))) 2
  exact ⟨pos,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Erdos132.TwelveHexagramPalette
#print axioms Erdos132.TwelveHexagramPalette.palette_rigid
