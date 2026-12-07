import Mathlib

namespace Erdos132.UnitLiftObstruction
abbrev Coord := ℝ×ℝ

def sqd (u v : Coord) : ℝ := (u.1-v.1)^2+(u.2-v.2)^2

def base (a : ℝ) : Coord := (a,0)

noncomputable def raised (a b : ℝ) : Coord := ((a+b)/2,Real.sqrt (1-((b-a)/2)^2))

private theorem delta_bound {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) : ((b-a)/2)^2≤(1/8:ℝ)^2 := by
  have p : 0≤1/8-(b-a)/2 := by linarith [ha.1,hb.2]
  have q : 0≤1/8+(b-a)/2 := by linarith [ha.2,hb.1]
  nlinarith only [mul_nonneg p q]

private theorem height {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) :
    (raised a b).2^2=1-((b-a)/2)^2 := by
  apply Real.sq_sqrt
  linarith [delta_bound ha hb]

/-- Exact distance to every centre, not just the two defining sites. -/
theorem centre_square {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) (k : ℝ) :
    sqd (raised a b) (base k)=1+(k-a)*(k-b) := by
  change (((a+b)/2)-k)^2+((raised a b).2-0)^2=_
  rw [sub_zero,height ha hb]
  ring

theorem unit_iff {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) (k : ℝ) :
    sqd (raised a b) (base k)=1 ↔ k=a ∨ k=b := by
  rw [centre_square ha hb]
  constructor
  · intro eq
    have z : (k-a)*(k-b)=0 := by linarith
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl) <;> simp

theorem raised_bounds {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) :
    (raised a b).1∈Set.Icc (0:ℝ) (1/4) ∧ (7/8:ℝ)<(raised a b).2 ∧ (raised a b).2≤1 := by
  have h := height ha hb
  have y : 0≤(raised a b).2 := Real.sqrt_nonneg _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change 0≤(a+b)/2
    linarith [ha.1,hb.1]
  · change (a+b)/2≤1/4
    linarith [ha.2,hb.2]
  · by_contra! bad
    have p := mul_nonneg (sub_nonneg.mpr bad) (show 0≤7/8+(raised a b).2 by linarith)
    nlinarith only [p,h,delta_bound ha hb]
  · by_contra! bad
    have p := mul_pos (sub_pos.mpr bad) (show 0<(raised a b).2+1 by linarith)
    nlinarith only [p,h,sq_nonneg ((b-a)/2)]

theorem raised_inj {a b c d : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) (hc : c∈Set.Icc (0:ℝ) (1/4))
    (hd : d∈Set.Icc (0:ℝ) (1/4)) (ab : a<b) (cd : c<d)
    (eq : raised a b=raised c d) : a=c ∧ b=d := by
  have hx := congrArg Prod.fst eq
  change (a+b)/2=(c+d)/2 at hx
  have hy := congrArg (fun u : Coord=>u.2^2) eq
  rw [height ha hb,height hc hd] at hy
  have zero : ((b-a)-(d-c))*((b-a)+(d-c))=0 := by nlinarith only [hy]
  have dif := (mul_eq_zero.mp zero).resolve_right
    ((add_pos (sub_pos.mpr ab) (sub_pos.mpr cd)).ne')
  constructor <;> linarith

theorem raised_square_lt_one {a b c d : ℝ} (ha : a∈Set.Icc (0:ℝ) (1/4))
    (hb : b∈Set.Icc (0:ℝ) (1/4)) (hc : c∈Set.Icc (0:ℝ) (1/4))
    (hd : d∈Set.Icc (0:ℝ) (1/4)) : sqd (raised a b) (raised c d)<1 := by
  obtain ⟨u,uy,uy'⟩ := raised_bounds ha hb
  obtain ⟨v,vy,vy'⟩ := raised_bounds hc hd
  let dx := (raised a b).1-(raised c d).1
  let dy := (raised a b).2-(raised c d).2
  have xlo : 0≤1/4-dx := by dsimp [dx]; linarith [u.1,u.2,v.1,v.2]
  have xhi : 0≤1/4+dx := by dsimp [dx]; linarith [u.1,u.2,v.1,v.2]
  have ylo : 0≤1/8-dy := by dsimp [dy]; linarith
  have yhi : 0≤1/8+dy := by dsimp [dy]; linarith
  change dx^2+dy^2<1
  nlinarith only [mul_nonneg xlo xhi,mul_nonneg ylo yhi]

end Erdos132.UnitLiftObstruction
#print axioms Erdos132.UnitLiftObstruction.centre_square
#print axioms Erdos132.UnitLiftObstruction.unit_iff
#print axioms Erdos132.UnitLiftObstruction.raised_bounds
#print axioms Erdos132.UnitLiftObstruction.raised_inj
#print axioms Erdos132.UnitLiftObstruction.raised_square_lt_one
