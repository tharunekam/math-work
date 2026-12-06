import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace VegaAndrasfaiEight

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000

abbrev V := Fin 8

def coord (i : V) (reverse : Bool) (j : Nat) : V :=
  ⟨(i.val + (if reverse then 3-j else j)) % 8, Nat.mod_lt _ (by decide)⟩

def a0 (a : V → ℝ) (i : V) (r : Bool) := a (coord i r 0)
def a1 (a : V → ℝ) (i : V) (r : Bool) := a (coord i r 1)
def a2 (a : V → ℝ) (i : V) (r : Bool) := a (coord i r 2)
def a3 (a : V → ℝ) (i : V) (r : Bool) := a (coord i r 3)

def block (a : V → ℝ) (i : V) : ℝ :=
  a0 a i false+a1 a i false+a2 a i false+a3 a i false

def linear (a : V → ℝ) (i : V) (r : Bool) : ℝ := a0 a i r+2*a1 a i r+2*a2 a i r

def shape (i : V) (r : Bool) (u v w z : ℝ) (j : V) : ℝ :=
  if j=coord i r 0 then u else if j=coord i r 1 then v else if j=coord i r 2 then w else
  if j=coord i r 3 then z else 0

/-- Unordered physical sum of the twelve edges of the circulant with differences 3,4,5. -/
def energy (x : V → ℝ) : ℝ :=
  x 0*x 3+x 0*x 4+x 0*x 5+x 1*x 4+x 1*x 5+x 1*x 6+
  x 2*x 5+x 2*x 6+x 2*x 7+x 3*x 6+x 3*x 7+x 4*x 7

def graph (i j : V) : Prop := let d := (j.val+8-i.val)%8; 3≤d ∧ d≤5
instance : DecidableRel graph := fun i j => inferInstanceAs (Decidable (3≤(j.val+8-i.val)%8 ∧ (j.val+8-i.val)%8≤5))

private theorem mass8 (a : V → ℝ) :
    (∑ i,a i)=a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7 := by
  simp [Fin.sum_univ_succ] <;> ring

theorem energy_registered (x : V → ℝ) :
    (∑ i : V, ∑ j : V, if graph i j then x i*x j else 0)/2 = energy x := by
  simp only [mass8]
  change ((0+0+0+x 0*x 3+x 0*x 4+x 0*x 5+0+0)+
    (0+0+0+0+x 1*x 4+x 1*x 5+x 1*x 6+0)+
    (0+0+0+0+0+x 2*x 5+x 2*x 6+x 2*x 7)+
    (x 3*x 0+0+0+0+0+0+x 3*x 6+x 3*x 7)+
    (x 4*x 0+x 4*x 1+0+0+0+0+0+x 4*x 7)+
    (x 5*x 0+x 5*x 1+x 5*x 2+0+0+0+0+0)+
    (0+x 6*x 1+x 6*x 2+x 6*x 3+0+0+0+0)+
    (0+0+x 7*x 2+x 7*x 3+x 7*x 4+0+0+0))/2 = energy x
  unfold energy
  ring

def Feasible (a x : V → ℝ) : Prop := (∀ i,0≤x i ∧ x i≤a i) ∧ (∑ i,x i)=1/2

theorem shape_sum (i : V) (r : Bool) (u v w z : ℝ) :
    (∑ j : V,shape i r u v w z j)=u+v+w+z := by
  rw [mass8]
  fin_cases i <;> cases r
  · change u+v+w+z+0+0+0+0 = u+v+w+z
    ring
  · change z+w+v+u+0+0+0+0 = u+v+w+z
    ring
  · change 0+u+v+w+z+0+0+0 = u+v+w+z
    ring
  · change 0+z+w+v+u+0+0+0 = u+v+w+z
    ring
  · change 0+0+u+v+w+z+0+0 = u+v+w+z
    ring
  · change 0+0+z+w+v+u+0+0 = u+v+w+z
    ring
  · change 0+0+0+u+v+w+z+0 = u+v+w+z
    ring
  · change 0+0+0+z+w+v+u+0 = u+v+w+z
    ring
  · change 0+0+0+0+u+v+w+z = u+v+w+z
    ring
  · change 0+0+0+0+z+w+v+u = u+v+w+z
    ring
  · change z+0+0+0+0+u+v+w = u+v+w+z
    ring
  · change u+0+0+0+0+z+w+v = u+v+w+z
    ring
  · change w+z+0+0+0+0+u+v = u+v+w+z
    ring
  · change v+u+0+0+0+0+z+w = u+v+w+z
    ring
  · change v+w+z+0+0+0+0+u = u+v+w+z
    ring
  · change w+v+u+0+0+0+0+z = u+v+w+z
    ring

theorem shape_energy (i : V) (r : Bool) (u v w z : ℝ) :
    energy (shape i r u v w z)=u*z := by
  fin_cases i <;> cases r
  · change u*z+u*0+u*0+v*0+v*0+v*0+w*0+w*0+w*0+z*0+z*0+0*0 = u*z
    ring
  · change z*u+z*0+z*0+w*0+w*0+w*0+v*0+v*0+v*0+u*0+u*0+0*0 = u*z
    ring
  · change 0*w+0*z+0*0+u*z+u*0+u*0+v*0+v*0+v*0+w*0+w*0+z*0 = u*z
    ring
  · change 0*v+0*u+0*0+z*u+z*0+z*0+w*0+w*0+w*0+v*0+v*0+u*0 = u*z
    ring
  · change 0*v+0*w+0*z+0*w+0*z+0*0+u*z+u*0+u*0+v*0+v*0+w*0 = u*z
    ring
  · change 0*w+0*v+0*u+0*v+0*u+0*0+z*u+z*0+z*0+w*0+w*0+v*0 = u*z
    ring
  · change 0*u+0*v+0*w+0*v+0*w+0*z+0*w+0*z+0*0+u*z+u*0+v*0 = u*z
    ring
  · change 0*z+0*w+0*v+0*w+0*v+0*u+0*v+0*u+0*0+z*u+z*0+w*0 = u*z
    ring
  · change 0*0+0*u+0*v+0*u+0*v+0*w+0*v+0*w+0*z+0*w+0*z+u*z = u*z
    ring
  · change 0*0+0*z+0*w+0*z+0*w+0*v+0*w+0*v+0*u+0*v+0*u+z*u = u*z
    ring
  · change z*0+z*0+z*u+0*0+0*u+0*v+0*u+0*v+0*w+0*v+0*w+0*w = u*z
    ring
  · change u*0+u*0+u*z+0*0+0*z+0*w+0*z+0*w+0*v+0*w+0*v+0*v = u*z
    ring
  · change w*0+w*0+w*0+z*0+z*0+z*u+0*0+0*u+0*v+0*u+0*v+0*v = u*z
    ring
  · change v*0+v*0+v*0+u*0+u*0+u*z+0*0+0*z+0*w+0*z+0*w+0*w = u*z
    ring
  · change v*0+v*0+v*0+w*0+w*0+w*0+z*0+z*0+z*u+0*0+0*u+0*u = u*z
    ring
  · change w*0+w*0+w*0+v*0+v*0+v*0+u*0+u*0+u*z+0*0+0*z+0*z = u*z
    ring

private theorem shape_box (a : V → ℝ) (positive : ∀ j,0≤a j) (i : V) (r : Bool) (u v w z : ℝ)
    (hu : 0≤u ∧ u≤a0 a i r) (hv : 0≤v ∧ v≤a1 a i r)
    (hw : 0≤w ∧ w≤a2 a i r) (hz : 0≤z ∧ z≤a3 a i r) :
    ∀ j,0≤shape i r u v w z j ∧ shape i r u v w z j≤a j := by
  intro j
  unfold shape
  split_ifs with h0 h1 h2 h3
  · subst j; exact hu
  · subst j; exact hv
  · subst j; exact hw
  · subst j; exact hz
  · exact ⟨le_rfl,positive j⟩

private theorem oriented_block (a : V → ℝ) (i : V) (r : Bool) :
    a0 a i r+a1 a i r+a2 a i r+a3 a i r=block a i := by
  cases r <;> simp [block,a0,a1,a2,a3,coord] <;> ring

theorem half_of_block (a : V → ℝ) (positive : ∀ j,0≤a j) (i : V) (r : Bool)
    (δ : ℝ) (high : 1/2≤block a i) (selected : (3+δ)/5≤linear a i r) :
    ∃ x, Feasible a x ∧ energy x≤(2-δ)^2/200 := by
  let A := a0 a i r
  let B := a1 a i r
  let C := a2 a i r
  let D := a3 a i r
  have pa : 0≤A := positive _
  have pb : 0≤B := positive _
  have pc : 0≤C := positive _
  have pd : 0≤D := positive _
  have blk : A+B+C+D=block a i := oriented_block a i r
  change (3+δ)/5≤A+2*B+2*C at selected
  by_cases heavy : 1/2≤A+B+C
  · let k : ℝ := (1/2)/(A+B+C)
    have denom : 0<A+B+C := by linarith only [heavy]
    have kp : 0≤k := div_nonneg (by norm_num) denom.le
    have ku : k≤1 := (div_le_iff₀ denom).2 (by linarith only [heavy])
    have scale (y : ℝ) (py : 0≤y) : 0≤k*y ∧ k*y≤y := by
      exact ⟨mul_nonneg kp py,(mul_le_mul_of_nonneg_right ku py).trans_eq (one_mul y)⟩
    refine ⟨shape i r (k*A) (k*B) (k*C) 0,⟨shape_box a positive i r _ _ _ _ (scale _ pa)
      (scale _ pb) (scale _ pc) ⟨le_rfl,pd⟩,?_⟩,?_⟩
    · rw [shape_sum]
      dsimp [k]
      field_simp [denom.ne'] <;> ring
    · rw [shape_energy,mul_zero]
      positivity
  · let z : ℝ := 1/2-A-B-C
    have zp : 0≤z := by dsimp [z]; linarith only [lt_of_not_ge heavy]
    have zu : z≤D := by dsimp [z]; linarith only [high,blk]
    refine ⟨shape i r A B C z,⟨shape_box a positive i r _ _ _ _
      ⟨pa,le_rfl⟩ ⟨pb,le_rfl⟩ ⟨pc,le_rfl⟩ ⟨zp,zu⟩,?_⟩,?_⟩
    · rw [shape_sum]
      dsimp [z]
      ring
    · rw [shape_energy]
      have comp : A+2*z ≤ (2-δ)/5 := by dsimp [z]; linarith only [selected]
      have pos : 0≤A+2*z := by linarith only [pa,zp]
      have mult := mul_nonneg (sub_nonneg.mpr comp)
        (show 0≤(2-δ)/5+(A+2*z) by linarith only [pos,comp])
      nlinarith only [mult,sq_nonneg (A-2*z)]

theorem large_endpoint (a : V → ℝ) (norm : (∑ i,a i)=1) (δ : ℝ) (floor : ∀ i,δ≤a i) :
    ∃ (i : V) (r : Bool), 1/2≤block a i ∧ (3+δ)/5≤linear a i r := by
  have sum8 := norm
  rw [mass8] at sum8
  have cap : δ≤1/8 := by
    linarith only [sum8,floor 0,floor 1,floor 2,floor 3,floor 4,floor 5,floor 6,floor 7]
  by_contra missing
  have small (i : V) (r : Bool) (large : 1/2≤block a i) : linear a i r < (3+δ)/5 :=
    lt_of_not_ge (fun h => missing ⟨i,r,large,h⟩)
  have pair0 : 1/2≤block a 0 ∨ 1/2≤block a 4 := by
    have join : block a 0+block a 4=1 := by
      change (a 0+a 1+a 2+a 3)+(a 4+a 5+a 6+a 7)=1
      linarith only [sum8]
    by_cases high : 1/2≤block a 0
    · exact Or.inl high
    · exact Or.inr (by linarith only [lt_of_not_ge high,join])
  have pair1 : 1/2≤block a 1 ∨ 1/2≤block a 5 := by
    have join : block a 1+block a 5=1 := by
      change (a 1+a 2+a 3+a 4)+(a 5+a 6+a 7+a 0)=1
      linarith only [sum8]
    by_cases high : 1/2≤block a 1
    · exact Or.inl high
    · exact Or.inr (by linarith only [lt_of_not_ge high,join])
  have pair2 : 1/2≤block a 2 ∨ 1/2≤block a 6 := by
    have join : block a 2+block a 6=1 := by
      change (a 2+a 3+a 4+a 5)+(a 6+a 7+a 0+a 1)=1
      linarith only [sum8]
    by_cases high : 1/2≤block a 2
    · exact Or.inl high
    · exact Or.inr (by linarith only [lt_of_not_ge high,join])
  have pair3 : 1/2≤block a 3 ∨ 1/2≤block a 7 := by
    have join : block a 3+block a 7=1 := by
      change (a 3+a 4+a 5+a 6)+(a 7+a 0+a 1+a 2)=1
      linarith only [sum8]
    by_cases high : 1/2≤block a 3
    · exact Or.inl high
    · exact Or.inr (by linarith only [lt_of_not_ge high,join])
  rcases pair0 with h0 | h0 <;> rcases pair1 with h1 | h1 <;>
    rcases pair2 with h2 | h2 <;> rcases pair3 with h3 | h3
  · have t0 := small 0 false h0
    have t1 := small 1 false h1
    have t2 := small 2 false h2
    have t3 := small 2 true h2
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 0+2*a 1+2*a 2 < (3+δ)/5 at t0
    change a 1+2*a 2+2*a 3 < (3+δ)/5 at t1
    change a 2+2*a 3+2*a 4 < (3+δ)/5 at t2
    change a 5+2*a 4+2*a 3 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 7 false h3
    have t1 := small 0 false h0
    have t2 := small 1 false h1
    have t3 := small 1 true h1
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 7+2*a 0+2*a 1 < (3+δ)/5 at t0
    change a 0+2*a 1+2*a 2 < (3+δ)/5 at t1
    change a 1+2*a 2+2*a 3 < (3+δ)/5 at t2
    change a 4+2*a 3+2*a 2 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 6 false h2
    have t1 := small 0 true h0
    have t2 := small 1 false h1
    have t3 := small 3 true h3
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 6+2*a 7+2*a 0 < (3+δ)/5 at t0
    change a 3+2*a 2+2*a 1 < (3+δ)/5 at t1
    change a 1+2*a 2+2*a 3 < (3+δ)/5 at t2
    change a 6+2*a 5+2*a 4 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 2]
  · have t0 := small 6 false h2
    have t1 := small 7 false h3
    have t2 := small 0 false h0
    have t3 := small 0 true h0
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 6+2*a 7+2*a 0 < (3+δ)/5 at t0
    change a 7+2*a 0+2*a 1 < (3+δ)/5 at t1
    change a 0+2*a 1+2*a 2 < (3+δ)/5 at t2
    change a 3+2*a 2+2*a 1 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 0 false h0
    have t1 := small 2 true h2
    have t2 := small 3 false h3
    have t3 := small 5 true h1
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 0+2*a 1+2*a 2 < (3+δ)/5 at t0
    change a 5+2*a 4+2*a 3 < (3+δ)/5 at t1
    change a 3+2*a 4+2*a 5 < (3+δ)/5 at t2
    change a 0+2*a 7+2*a 6 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 4]
  · have t0 := small 5 false h1
    have t1 := small 7 true h3
    have t2 := small 0 false h0
    have t3 := small 2 true h2
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 5+2*a 6+2*a 7 < (3+δ)/5 at t0
    change a 2+2*a 1+2*a 0 < (3+δ)/5 at t1
    change a 0+2*a 1+2*a 2 < (3+δ)/5 at t2
    change a 5+2*a 4+2*a 3 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 1]
  · have t0 := small 3 false h3
    have t1 := small 5 true h1
    have t2 := small 6 false h2
    have t3 := small 0 true h0
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 3+2*a 4+2*a 5 < (3+δ)/5 at t0
    change a 0+2*a 7+2*a 6 < (3+δ)/5 at t1
    change a 6+2*a 7+2*a 0 < (3+δ)/5 at t2
    change a 3+2*a 2+2*a 1 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 7]
  · have t0 := small 5 false h1
    have t1 := small 6 false h2
    have t2 := small 7 false h3
    have t3 := small 7 true h3
    change 1/2≤a 0+a 1+a 2+a 3 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 5+2*a 6+2*a 7 < (3+δ)/5 at t0
    change a 6+2*a 7+2*a 0 < (3+δ)/5 at t1
    change a 7+2*a 0+2*a 1 < (3+δ)/5 at t2
    change a 2+2*a 1+2*a 0 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 1 false h1
    have t1 := small 2 false h2
    have t2 := small 3 false h3
    have t3 := small 3 true h3
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 1+2*a 2+2*a 3 < (3+δ)/5 at t0
    change a 2+2*a 3+2*a 4 < (3+δ)/5 at t1
    change a 3+2*a 4+2*a 5 < (3+δ)/5 at t2
    change a 6+2*a 5+2*a 4 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 7 false h3
    have t1 := small 1 true h1
    have t2 := small 2 false h2
    have t3 := small 4 true h0
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 7+2*a 0+2*a 1 < (3+δ)/5 at t0
    change a 4+2*a 3+2*a 2 < (3+δ)/5 at t1
    change a 2+2*a 3+2*a 4 < (3+δ)/5 at t2
    change a 7+2*a 6+2*a 5 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 3]
  · have t0 := small 1 false h1
    have t1 := small 3 true h3
    have t2 := small 4 false h0
    have t3 := small 6 true h2
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 1+2*a 2+2*a 3 < (3+δ)/5 at t0
    change a 6+2*a 5+2*a 4 < (3+δ)/5 at t1
    change a 4+2*a 5+2*a 6 < (3+δ)/5 at t2
    change a 1+2*a 0+2*a 7 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 5]
  · have t0 := small 4 false h0
    have t1 := small 6 true h2
    have t2 := small 7 false h3
    have t3 := small 1 true h1
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 1+a 2+a 3+a 4 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 4+2*a 5+2*a 6 < (3+δ)/5 at t0
    change a 1+2*a 0+2*a 7 < (3+δ)/5 at t1
    change a 7+2*a 0+2*a 1 < (3+δ)/5 at t2
    change a 4+2*a 3+2*a 2 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 0]
  · have t0 := small 2 false h2
    have t1 := small 3 false h3
    have t2 := small 4 false h0
    have t3 := small 4 true h0
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 2+2*a 3+2*a 4 < (3+δ)/5 at t0
    change a 3+2*a 4+2*a 5 < (3+δ)/5 at t1
    change a 4+2*a 5+2*a 6 < (3+δ)/5 at t2
    change a 7+2*a 6+2*a 5 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 2 false h2
    have t1 := small 4 true h0
    have t2 := small 5 false h1
    have t3 := small 7 true h3
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 2+a 3+a 4+a 5 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 2+2*a 3+2*a 4 < (3+δ)/5 at t0
    change a 7+2*a 6+2*a 5 < (3+δ)/5 at t1
    change a 5+2*a 6+2*a 7 < (3+δ)/5 at t2
    change a 2+2*a 1+2*a 0 < (3+δ)/5 at t3
    linarith only [sum8,t0,t1,t2,t3,floor 6]
  · have t0 := small 3 false h3
    have t1 := small 4 false h0
    have t2 := small 5 false h1
    have t3 := small 5 true h1
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 3+a 4+a 5+a 6 at h3
    change a 3+2*a 4+2*a 5 < (3+δ)/5 at t0
    change a 4+2*a 5+2*a 6 < (3+δ)/5 at t1
    change a 5+2*a 6+2*a 7 < (3+δ)/5 at t2
    change a 0+2*a 7+2*a 6 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]
  · have t0 := small 4 false h0
    have t1 := small 5 false h1
    have t2 := small 6 false h2
    have t3 := small 6 true h2
    change 1/2≤a 4+a 5+a 6+a 7 at h0
    change 1/2≤a 5+a 6+a 7+a 0 at h1
    change 1/2≤a 6+a 7+a 0+a 1 at h2
    change 1/2≤a 7+a 0+a 1+a 2 at h3
    change a 4+2*a 5+2*a 6 < (3+δ)/5 at t0
    change a 5+2*a 6+2*a 7 < (3+δ)/5 at t1
    change a 6+2*a 7+2*a 0 < (3+δ)/5 at t2
    change a 1+2*a 0+2*a 7 < (3+δ)/5 at t3
    linarith only [h0,h1,h2,h3,t0,t1,t2,t3,cap]

/-- A four-consecutive-vertex half on the original F3, with explicit deficit
for every common lower bound on the eight class weights. -/
theorem sparse_half (a : V → ℝ) (positive : ∀ i,0≤a i) (norm : (∑ i,a i)=1)
    (δ : ℝ) (floor : ∀ i,δ≤a i) :
    ∃ x, Feasible a x ∧ energy x≤(2-δ)^2/200 := by
  obtain ⟨i,r,high,selected⟩ := large_endpoint a norm δ floor
  exact half_of_block a positive i r δ high selected

theorem positive_sparse_half (a : V → ℝ) (positive : ∀ i,0<a i) (norm : (∑ i,a i)=1) :
    ∃ x, Feasible a x ∧ energy x<1/50 := by
  let δ := min (min (min (a 0) (a 1)) (min (a 2) (a 3)))
    (min (min (a 4) (a 5)) (min (a 6) (a 7)))
  have floor (i : V) : δ≤a i := by fin_cases i <;> simp [δ,min_le_iff]
  have dp : 0<δ := by simp [δ,lt_min_iff,positive]
  have sum8 := norm
  rw [mass8] at sum8
  have d8 : 8*δ≤1 := by
    linarith only [sum8,floor 0,floor 1,floor 2,floor 3,floor 4,floor 5,floor 6,floor 7]
  obtain ⟨x,fit,cost⟩ := sparse_half a (fun i => (positive i).le) norm δ floor
  have strict := mul_pos dp (show 0<4-δ by linarith only [d8])
  exact ⟨x,fit,by nlinarith only [cost,strict]⟩

end
end VegaAndrasfaiEight
#print axioms VegaAndrasfaiEight.energy_registered
#print axioms VegaAndrasfaiEight.shape_energy
#print axioms VegaAndrasfaiEight.large_endpoint
#print axioms VegaAndrasfaiEight.sparse_half
#print axioms VegaAndrasfaiEight.positive_sparse_half
