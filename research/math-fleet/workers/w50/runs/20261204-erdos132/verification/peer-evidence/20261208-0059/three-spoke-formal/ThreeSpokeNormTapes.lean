import ThreeSpokeProfiles

namespace Erdos132.ThreeSpokeProfiles
open Erdos132.PlanarGram Erdos132.ThreeSpokeAlgebra

def hitTest (h : Shape) (i j : Code) (a : ℤ) (p : Code) : E :=
  sep h i j*(L h i-L h p).sq - E.num (a*h.D)*(Q h i-Q h p).sq

def insideTest (h : Shape) (i j : Code) (a : ℤ) (p q : Code) (w : ℤ) : E :=
  E.num a*sep h p q-E.num w*sep h i j

def outsideTest (h : Shape) (i j : Code) (a : ℤ) (p q : Code) (k : Fin 3) : E :=
  let w := E.num (a*h.D)
  let e := sep h i j
  let pre := w*(sep h p q-Q h i)-E.num h.N*e
  pre.sq-w*e*(L h i+E.num h.D*offset k).sq

/-- A base consists of two external sites in the same child, whose squared
separation is the fixed integer a. -/
structure Base (h : Shape) (o b c x y : Plane) (l B t : ℝ) (i j : Code) (a : ℤ) : Prop where
  anchors : ShapeAt h o b c
  left : Spokes o b c x l B t i
  right : Spokes o b c y l B t j
  separation : sqDist x y=(a:ℝ)
  positive : 0<B

variable {h : Shape} {o b c x y : Plane} {l B t : ℝ} {i j : Code} {a : ℤ}

theorem Base.scale (data : Base h o b c x y l B t i j a) :
    B^2*(sep h i j).atReal t=((a*h.D:ℤ):ℝ) := by
  have p := pair data.anchors data.left data.right
  rw [data.separation] at p
  rw [Int.cast_mul,mul_comm (a:ℝ)]
  exact p.symm

theorem Base.hit {z : Plane} {p : Code} (data : Base h o b c x y l B t i j a)
    (row : Spokes o b c z l B t p) : (hitTest h i j a p).atReal t=0 := by
  have eq₁ := common data.anchors data.left
  have eq₂ := common data.anchors row
  have diff : B*((L h i).atReal t-(L h p).atReal t)+
      B^2*((Q h i).atReal t-(Q h p).atReal t)=0 := by linear_combination eq₂-eq₁
  simpa [hitTest] using profile_norm data.positive.ne' data.scale diff

theorem Base.inside {z v : Plane} {p q : Code} {w : ℤ}
    (data : Base h o b c x y l B t i j a)
    (left : Spokes o b c z l B t p) (right : Spokes o b c v l B t q)
    (within : sqDist z v=(w:ℝ)) : (insideTest h i j a p q w).atReal t=0 := by
  have pairEq := pair data.anchors left right
  rw [within] at pairEq
  have bEq := data.scale
  rw [Int.cast_mul] at bEq
  have test : B^2*((a:ℝ)*(sep h p q).atReal t-(w:ℝ)*(sep h i j).atReal t)=0 := by
    linear_combination -(a:ℝ)*pairEq-(w:ℝ)*bEq
  have clean := (mul_eq_zero.mp test).resolve_left (pow_ne_zero 2 data.positive.ne')
  simpa [insideTest] using clean

theorem Base.outside {z v : Plane} {p q : Code} {k : Fin 3}
    (data : Base h o b c x y l B t i j a)
    (left : Spokes o b c z l B t p) (right : Spokes o b c v l B t q)
    (across : sqDist z v=l+B*(offset k).atReal t) :
    (outsideTest h i j a p q k).atReal t=0 := by
  have pairEq := pair data.anchors left right
  rw [across] at pairEq
  have commonEq := common data.anchors data.left
  have form : ((a*h.D:ℤ):ℝ)*((sep h p q).atReal t-(Q h i).atReal t)-
      (h.N:ℝ)*(sep h i j).atReal t =
      B*(sep h i j).atReal t*((L h i).atReal t+(h.D:ℝ)*(offset k).atReal t) := by
    rw [←data.scale]
    linear_combination (sep h i j).atReal t*(-pairEq+commonEq)
  simpa [outsideTest] using cross_norm data.scale form

#print axioms Base.scale
#print axioms Base.hit
#print axioms Base.inside
#print axioms Base.outside
end Erdos132.ThreeSpokeProfiles
