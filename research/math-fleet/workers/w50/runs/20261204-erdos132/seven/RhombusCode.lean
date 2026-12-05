import ScaledMoments
import Mathlib.Tactic

namespace Erdos132.Seven
open Erdos132.PlanarGram

/-- Unit rhombus: the two equilateral triangles share the first edge.
The chart coordinates are U=a-b+1 and V=d-c. -/
theorem rhombus_chart_moments (o u v w z : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (huv : sqDist u v = 1)
    (how : sqDist o w = 1) (huw : sqDist u w = 1) (hvw : sqDist v w = 3) :
    let a := sqDist o z
    let b := sqDist u z
    let c := sqDist v z
    let d := sqDist w z
    c+d=a+b+1 ∧ 3*(a-b+1)^2+(d-c)^2=12*a := by
  dsimp only
  have hn := extension_residual o u v z
  have hw := pair_residual o u v z w
  have hzw : sqDist z w = sqDist w z := by simp only [sqDist,dist_comm z w]
  rw [hou,hov,huv] at hn
  rw [hou,hov,huv,how,huw,hvw,hzw] at hw
  simp only [residual,ipCode] at hn hw
  have fourth : sqDist w z = sqDist o z + sqDist u z + 1 - sqDist v z := by
    linarith only [hn,hw]
  rw [fourth]
  constructor
  · ring
  · linarith only [hn]

/-- The same chart computes all pairwise distances without choosing a rotation. -/
theorem rhombus_chart_metric (o u v w z t : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (huv : sqDist u v = 1)
    (how : sqDist o w = 1) (huw : sqDist u w = 1) (hvw : sqDist v w = 3) :
    3*((sqDist o z-sqDist u z+1)-(sqDist o t-sqDist u t+1))^2 +
      ((sqDist w z-sqDist v z)-(sqDist w t-sqDist v t))^2 = 12*sqDist z t := by
  have hz := (rhombus_chart_moments o u v w z hou hov huv how huw hvw).1
  have ht := (rhombus_chart_moments o u v w t hou hov huv how huw hvw).1
  have dz : sqDist w z = sqDist o z + sqDist u z + 1 - sqDist v z := by linarith only [hz]
  have dt : sqDist w t = sqDist o t + sqDist u t + 1 - sqDist v t := by linarith only [ht]
  have hp := pair_residual o u v z t
  rw [hou,hov,huv] at hp
  simp only [residual,ipCode] at hp
  rw [dz,dt]
  linarith only [hp]

/-- Every allowed extension code of a unit rhombus has diameter four.
The six surviving codes are in left-to-right chart order. -/
theorem rhombus_code_table (y a b c d : ℝ) (hy : 3 < y)
    (ha : a = 1 ∨ a = 3 ∨ a = y) (hb : b = 1 ∨ b = 3 ∨ b = y)
    (hc : c = 1 ∨ c = 3 ∨ c = y) (hd : d = 1 ∨ d = 3 ∨ d = y)
    (hs : c+d=a+b+1) (hq : 3*(a-b+1)^2+(d-c)^2=12*a) :
    y = 4 ∧
    ((a=1 ∧ b=4 ∧ c=3 ∧ d=3) ∨
     (a=1 ∧ b=3 ∧ c=4 ∧ d=1) ∨
     (a=1 ∧ b=3 ∧ c=1 ∧ d=4) ∨
     (a=3 ∧ b=1 ∧ c=4 ∧ d=1) ∨
     (a=3 ∧ b=1 ∧ c=1 ∧ d=4) ∨
     (a=4 ∧ b=1 ∧ c=3 ∧ d=3)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d <;>
    first
      | (exfalso; linarith only [hs,hy])
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         exfalso
         norm_num at hq
         done)
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         norm_num
         done)
      | (have h6 : y=6 := by linarith only [hs]
         subst y
         norm_num at hq)
      | (have h7 : y=7/2 := by linarith only [hs]
         subst y
         norm_num at hq)

/-- Integer coordinates and cross-edge counts for the six surviving codes. -/
def rhombusX (i : Fin 6) : ℤ := ![-2,-1,-1,3,3,4] i
def rhombusY (i : Fin 6) : ℤ := ![0,-3,3,-3,3,0] i
def rhombusCrossThree (i : Fin 6) : ℕ := ![2,1,1,1,1,2] i
def rhombusNumerator (i j : Fin 6) : ℤ :=
  3*(rhombusX i-rhombusX j)^2+(rhombusY i-rhombusY j)^2
def rhombusInnerThree (i j : Fin 6) : ℕ :=
  if rhombusNumerator i j = 36 then 1 else 0

/- Three different extension codes with no edge exceeding squared diameter
four have exactly five length-three edges outside the anchors. The anchors
themselves contribute one further edge. Pure finite kernel reduction. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rhombus_triple_budget :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    rhombusNumerator i j ≤ 48 → rhombusNumerator i k ≤ 48 →
    rhombusNumerator j k ≤ 48 →
    rhombusCrossThree i + rhombusCrossThree j + rhombusCrossThree k +
      rhombusInnerThree i j + rhombusInnerThree i k + rhombusInnerThree j k = 5 := by
  decide

end Erdos132.Seven
#print axioms Erdos132.Seven.rhombus_chart_moments
#print axioms Erdos132.Seven.rhombus_chart_metric
#print axioms Erdos132.Seven.rhombus_code_table
#print axioms Erdos132.Seven.rhombus_triple_budget
