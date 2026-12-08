import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.DecagonObserverLaw

def cosine (a b : ℝ) : Fin 5 → ℝ := ![a,b,0,-b,-a]
def old (g : ℝ) : Fin 4 → ℝ := ![(3-g)/2,(5-g)/2,(3+g)/2,(5+g)/2]
def spoke (c r : ℝ) : ℝ := 1+r*r-2*r*c

structure Frame (a b g : ℝ) : Prop where
  g_nonneg : 0 ≤ g
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  g_sq : g^2 = 5
  a_sq : 8*a^2 = 5+g
  b_sq : 8*b^2 = 5-g

structure Bounds (a b g : ℝ) : Prop where
  gl : 2236067/1000000 ≤ g
  gu : g ≤ 2236068/1000000
  al : 951056/1000000 ≤ a
  au : a ≤ 951057/1000000
  bl : 587785/1000000 ≤ b
  bu : b ≤ 587786/1000000

private theorem bracket {x l u : ℝ} (hx : 0 ≤ x) (_hl : 0 ≤ l) (hu : 0 ≤ u)
    (low : l^2 ≤ x^2) (high : x^2 ≤ u^2) : l ≤ x ∧ x ≤ u := by
  constructor
  · by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < l+x by linarith)
    nlinarith
  · by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < x+u by linarith)
    nlinarith

theorem frame_bounds {a b g : ℝ} (F : Frame a b g) : Bounds a b g := by
  have G := bracket (l:=2236067/1000000) (u:=2236068/1000000) F.g_nonneg
    (by norm_num) (by norm_num) (by nlinarith only [F.g_sq]) (by nlinarith only [F.g_sq])
  have A := bracket (l:=951056/1000000) (u:=951057/1000000) F.a_nonneg
    (by norm_num) (by norm_num) (by nlinarith only [F.a_sq,G.1]) (by nlinarith only [F.a_sq,G.2])
  have B := bracket (l:=587785/1000000) (u:=587786/1000000) F.b_nonneg
    (by norm_num) (by norm_num) (by nlinarith only [F.b_sq,G.2]) (by nlinarith only [F.b_sq,G.1])
  exact ⟨G.1,G.2,A.1,A.2,B.1,B.2⟩

theorem observer_upper {a b g r : ℝ} (F : Frame a b g) (cap : spoke (-a) r ≤ 4) :
    r < 11/10 := by
  have B := frame_bounds F
  by_contra! h
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r+11/10 by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr h) F.a_nonneg
  unfold spoke at cap
  nlinarith only [h₁,h₂,B.al,cap]

def oldHitRadius (a b g : ℝ) : Fin 7 → ℝ :=
  ![(-a) + Real.sqrt ((-a)^2 + ((5-g)/2) - 1),
    (-b) + Real.sqrt ((-b)^2 + ((5-g)/2) - 1),
    a - Real.sqrt (a^2 + ((3-g)/2) - 1),
    (0:ℝ) + Real.sqrt ((0:ℝ)^2 + ((5-g)/2) - 1),
    (-a) + Real.sqrt ((-a)^2 + ((3+g)/2) - 1),
    (-b) + Real.sqrt ((-b)^2 + ((3+g)/2) - 1),
    (-a) + Real.sqrt ((-a)^2 + ((5+g)/2) - 1)]

set_option maxHeartbeats 0 in
theorem old_hit_classified {a b g r : ℝ} (F : Frame a b g) (positive : 0 < r)
    (cap : spoke (-a) r ≤ 4) (j : Fin 5) (h : Fin 4)
    (hit : spoke (cosine a b j) r = old g h) :
    ∃ k : Fin 7, r = oldHitRadius a b g k := by
  have B := frame_bounds F
  have upper := observer_upper F cap
  fin_cases j <;> fin_cases h
  · change 1+r*r-2*r*a = ((3-g)/2) at hit
    have q : (r-a)^2 = ((5+g)/8)+((3-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-a
    · have rad := bracket (x:=(r-a)) (l:=5350/10000) (u:=5355/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · refine ⟨2, ?_⟩
      change r = a - Real.sqrt (a^2 + ((3-g)/2) - 1)
      have eqn : a^2 + ((3-g)/2) - 1 = (a-r)^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq (show 0 ≤ (a-r) by linarith)]
      ring
  · change 1+r*r-2*r*a = ((5-g)/2) at hit
    have q : (r-a)^2 = ((5+g)/8)+((5-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-a
    · have rad := bracket (x:=(r-a)) (l:=11340/10000) (u:=11345/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(a-r)) (l:=11340/10000) (u:=11345/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*a = ((3+g)/2) at hit
    have q : (r-a)^2 = ((5+g)/8)+((3+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-a
    · have rad := bracket (x:=(r-a)) (l:=15880/10000) (u:=15885/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(a-r)) (l:=15880/10000) (u:=15885/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*a = ((5+g)/2) at hit
    have q : (r-a)^2 = ((5+g)/8)+((5+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-a
    · have rad := bracket (x:=(r-a)) (l:=18766/10000) (u:=18771/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(a-r)) (l:=18766/10000) (u:=18771/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*b = ((3-g)/2) at hit
    have q : (r-b)^2 = ((5-g)/8)+((3-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    exfalso
    nlinarith only [sq_nonneg (r-b),q,B.gl,B.gu]
  · change 1+r*r-2*r*b = ((5-g)/2) at hit
    have q : (r-b)^2 = ((5-g)/8)+((5-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-b
    · have rad := bracket (x:=(r-b)) (l:=8527/10000) (u:=8532/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(b-r)) (l:=8527/10000) (u:=8532/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*b = ((3+g)/2) at hit
    have q : (r-b)^2 = ((5-g)/8)+((3+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-b
    · have rad := bracket (x:=(r-b)) (l:=14010/10000) (u:=14015/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(b-r)) (l:=14010/10000) (u:=14015/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*b = ((5+g)/2) at hit
    have q : (r-b)^2 = ((5-g)/8)+((5+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-b
    · have rad := bracket (x:=(r-b)) (l:=17212/10000) (u:=17217/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=(b-r)) (l:=17212/10000) (u:=17217/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(0:ℝ) = ((3-g)/2) at hit
    have q : (r-(0:ℝ))^2 = (0:ℝ)+((3-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    exfalso
    nlinarith only [sq_nonneg (r-(0:ℝ)),q,B.gl,B.gu]
  · change 1+r*r-2*r*(0:ℝ) = ((5-g)/2) at hit
    have q : (r-(0:ℝ))^2 = (0:ℝ)+((5-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(0:ℝ)
    · refine ⟨3, ?_⟩
      change r = (0:ℝ) + Real.sqrt ((0:ℝ)^2 + ((5-g)/2) - 1)
      have eqn : (0:ℝ)^2 + ((5-g)/2) - 1 = (r-(0:ℝ))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((0:ℝ)-r)) (l:=6178/10000) (u:=6183/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(0:ℝ) = ((3+g)/2) at hit
    have q : (r-(0:ℝ))^2 = (0:ℝ)+((3+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(0:ℝ)
    · have rad := bracket (x:=(r-(0:ℝ))) (l:=12718/10000) (u:=12723/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=((0:ℝ)-r)) (l:=12718/10000) (u:=12723/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(0:ℝ) = ((5+g)/2) at hit
    have q : (r-(0:ℝ))^2 = (0:ℝ)+((5+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(0:ℝ)
    · have rad := bracket (x:=(r-(0:ℝ))) (l:=16178/10000) (u:=16183/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=((0:ℝ)-r)) (l:=16178/10000) (u:=16183/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-b) = ((3-g)/2) at hit
    have q : (r-(-b))^2 = ((5-g)/8)+((3-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    exfalso
    nlinarith only [sq_nonneg (r-(-b)),q,B.gl,B.gu]
  · change 1+r*r-2*r*(-b) = ((5-g)/2) at hit
    have q : (r-(-b))^2 = ((5-g)/8)+((5-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-b)
    · refine ⟨1, ?_⟩
      change r = (-b) + Real.sqrt ((-b)^2 + ((5-g)/2) - 1)
      have eqn : (-b)^2 + ((5-g)/2) - 1 = (r-(-b))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((-b)-r)) (l:=8527/10000) (u:=8532/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-b) = ((3+g)/2) at hit
    have q : (r-(-b))^2 = ((5-g)/8)+((3+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-b)
    · refine ⟨5, ?_⟩
      change r = (-b) + Real.sqrt ((-b)^2 + ((3+g)/2) - 1)
      have eqn : (-b)^2 + ((3+g)/2) - 1 = (r-(-b))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((-b)-r)) (l:=14010/10000) (u:=14015/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-b) = ((5+g)/2) at hit
    have q : (r-(-b))^2 = ((5-g)/8)+((5+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-b)
    · have rad := bracket (x:=(r-(-b))) (l:=17212/10000) (u:=17217/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=((-b)-r)) (l:=17212/10000) (u:=17217/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-a) = ((3-g)/2) at hit
    have q : (r-(-a))^2 = ((5+g)/8)+((3-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-a)
    · have rad := bracket (x:=(r-(-a))) (l:=5350/10000) (u:=5355/10000)
        side (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
    · have rad := bracket (x:=((-a)-r)) (l:=5350/10000) (u:=5355/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-a) = ((5-g)/2) at hit
    have q : (r-(-a))^2 = ((5+g)/8)+((5-g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-a)
    · refine ⟨0, ?_⟩
      change r = (-a) + Real.sqrt ((-a)^2 + ((5-g)/2) - 1)
      have eqn : (-a)^2 + ((5-g)/2) - 1 = (r-(-a))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((-a)-r)) (l:=11340/10000) (u:=11345/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-a) = ((3+g)/2) at hit
    have q : (r-(-a))^2 = ((5+g)/8)+((3+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-a)
    · refine ⟨4, ?_⟩
      change r = (-a) + Real.sqrt ((-a)^2 + ((3+g)/2) - 1)
      have eqn : (-a)^2 + ((3+g)/2) - 1 = (r-(-a))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((-a)-r)) (l:=15880/10000) (u:=15885/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]
  · change 1+r*r-2*r*(-a) = ((5+g)/2) at hit
    have q : (r-(-a))^2 = ((5+g)/8)+((5+g)/2)-1 := by nlinarith only [hit,F.a_sq,F.b_sq]
    by_cases side : 0 ≤ r-(-a)
    · refine ⟨6, ?_⟩
      change r = (-a) + Real.sqrt ((-a)^2 + ((5+g)/2) - 1)
      have eqn : (-a)^2 + ((5+g)/2) - 1 = (r-(-a))^2 := by nlinarith only [hit]
      rw [eqn, Real.sqrt_sq side]
      ring
    · have rad := bracket (x:=((-a)-r)) (l:=18766/10000) (u:=18771/10000)
        (by linarith) (by norm_num) (by norm_num)
        (by nlinarith only [q,B.gl,B.gu]) (by nlinarith only [q,B.gl,B.gu])
      exfalso
      linarith only [rad.1,rad.2,B.al,B.au,B.bl,B.bu,positive,upper]

end Erdos132.DecagonObserverLaw

#print axioms Erdos132.DecagonObserverLaw.frame_bounds
#print axioms Erdos132.DecagonObserverLaw.observer_upper
#print axioms Erdos132.DecagonObserverLaw.old_hit_classified
