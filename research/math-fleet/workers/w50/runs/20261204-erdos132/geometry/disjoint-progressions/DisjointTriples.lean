module
prelude
public import Init.Grind
public import Init.Tactics
@[expose] public section

namespace Erdos132.DisjointTriples

variable {R : Type} [Lean.Grind.CommRing R]

def dot (x y v w : R) := x*v+y*w
def normSq (x y : R) := x*x+y*y

theorem cross_grid (ux uy vx vy x y s q : R) :
    normSq (x+q*vx-s*ux) (y+q*vy-s*uy) =
      normSq x y+s^2*normSq ux uy+q^2*normSq vx vy
      -2*s*dot x y ux uy+2*q*dot x y vx vy-2*s*q*dot ux uy vx vy := by
  unfold normSq dot
  grind

theorem planar_gram (ux uy vx vy x y : R) :
    normSq x y * (normSq ux uy*normSq vx vy-(dot ux uy vx vy)^2) =
      normSq vx vy*(dot x y ux uy)^2+normSq ux uy*(dot x y vx vy)^2
      -2*dot ux uy vx vy*dot x y ux uy*dot x y vx vy := by
  unfold normSq dot
  grind

theorem centered_second_difference (x y u v : R) :
    normSq (x+u) (y+v)+normSq (x-u) (y-v)-2*normSq x y=2*normSq u v := by
  unfold normSq
  grind

theorem mixed_difference (x y ux uy vx vy : R) :
    normSq (x+vx-ux) (y+vy-uy) - normSq (x-ux) (y-uy)
      - normSq (x+vx) (y+vy) + normSq x y = -2*dot ux uy vx vy := by
  unfold normSq dot
  grind

end Erdos132.DisjointTriples
#print axioms Erdos132.DisjointTriples.cross_grid
#print axioms Erdos132.DisjointTriples.planar_gram
#print axioms Erdos132.DisjointTriples.centered_second_difference
#print axioms Erdos132.DisjointTriples.mixed_difference
