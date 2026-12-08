import PlanarGram
import CircleIncidence
import Mathlib.Tactic.FieldSimp

namespace Erdos132.ConstantDistanceMoment

open Finset EuclideanGeometry Erdos132.PlanarGram
open scoped Classical BigOperators

noncomputable def center (B : Finset Plane) : Plane :=
  !₂[(∑ x∈B, x 0)/(B.card:ℝ),(∑ x∈B, x 1)/(B.card:ℝ)]

noncomputable def moment (B : Finset Plane) (p : Plane) := ∑ x∈B, sqDist p x

private theorem expand (B : Finset Plane) (p : Plane) :
    moment B p=(B.card:ℝ)*((p 0)^2+(p 1)^2)-
      (2*p 0)*(∑ x∈B,x 0)-(2*p 1)*(∑ x∈B,x 1)+
      ∑ x∈B,((x 0)^2+(x 1)^2) := by
  calc
    _ = ∑ x∈B, (((p 0)^2+(p 1)^2)-(2*p 0)*x 0-(2*p 1)*x 1+((x 0)^2+(x 1)^2)) := by
      apply sum_congr rfl
      intro x _
      rw [sqDist_coords]
      ring
    _ = _ := by
      simp [sum_add_distrib,sum_sub_distrib,←mul_sum,nsmul_eq_mul]
      ring

/-- The parallel-axis identity written as a difference of two squared-distance sums. -/
theorem moment_sub (B : Finset Plane) (nonempty : B.Nonempty) (a b : Plane) :
    moment B a-moment B b = (B.card:ℝ)*(sqDist a (center B)-sqDist b (center B)) := by
  let n : ℝ := B.card
  let X : ℝ := ∑ x∈B,x 0
  let Y : ℝ := ∑ x∈B,x 1
  have nz : n≠0 := Nat.cast_ne_zero.mpr (card_pos.mpr nonempty).ne'
  have radial (p : Plane) : n*sqDist p (center B) =
      n*((p 0)^2+(p 1)^2)-(2*p 0)*X-(2*p 1)*Y+(X^2+Y^2)/n := by
    rw [sqDist_coords]
    change n*((p 0-X/n)^2+(p 1-Y/n)^2)=_
    field_simp [nz]
    ring
  change moment B a-moment B b=n*(sqDist a (center B)-sqDist b (center B))
  rw [mul_sub,radial,radial,expand,expand]
  dsimp [n,X,Y]
  ring

/-- Equal sums of squared distances to a finite nonempty set are exactly
equal distances to its centroid. The points themselves can be anywhere. -/
theorem moment_iff (B : Finset Plane) (nonempty : B.Nonempty) (a b : Plane) :
    moment B a=moment B b ↔ dist a (center B)=dist b (center B) := by
  let n : ℝ := B.card
  have nz : n≠0 := Nat.cast_ne_zero.mpr (card_pos.mpr nonempty).ne'
  rw [← (sq_eq_sq₀ dist_nonneg dist_nonneg)]
  change moment B a=moment B b ↔ sqDist a (center B)=sqDist b (center B)
  have difference := moment_sub B nonempty a b
  constructor
  · intro eq
    have zero : n*(sqDist a (center B)-sqDist b (center B))=0 := by rw [←difference,eq,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)
  · intro eq
    exact sub_eq_zero.mp (by rw [difference,eq,sub_self,mul_zero])

/-- More than twice as many cospherical points as observed radii force the
observing point to be their circle center. This also applies when the points
form only a subset of a larger configuration. -/
theorem centered_of_few_radii (B : Finset Plane) (o : Plane) (R : ℝ)
    (lies : ∀ x∈B, dist x o=R) (q : Plane) (S : Finset ℝ)
    (covers : ∀ x∈B, dist x q∈S) (large : 2*S.card<B.card) : q=o := by
  classical
  by_contra ne
  let C : Sphere Plane := ⟨o,R⟩
  have bound (d : ℝ) : (B.filter (fun x=>dist x q=d)).card ≤ 2 := by
    let T : Sphere Plane := ⟨q,d⟩
    have diff : C≠T := fun eq => ne (congrArg Sphere.center eq).symm
    apply (card_le_card (t:=CircleIncidence.sitesOn B C ∩ CircleIncidence.sitesOn B T) ?_).trans
      (CircleIncidence.overlap_le_two B diff)
    intro x hx
    obtain ⟨hb,hd⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hb,lies x hb⟩,mem_filter.mpr ⟨hb,hd⟩⟩
  have cap : B.card≤2*S.card := calc
    _ = ∑ d∈S, (B.filter fun x => dist x q=d).card := card_eq_sum_card_fiberwise covers
    _ ≤ ∑ _d∈S, 2 := sum_le_sum (fun d _ => bound d)
    _ = 2*S.card := by simp [Nat.mul_comm]
  omega

theorem few_radii_of_equal_moments (A B : Finset Plane) (present : A.Nonempty)
    (regular : ∀ x∈B, ∀ y∈B, moment A x=moment A y) (q : Plane) (S : Finset ℝ)
    (covers : ∀ x∈B, dist x q∈S) (large : 2*S.card<B.card) :
    q=center A ∧ ∃ R, ∀ x∈B, dist x q=R := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<B.card by omega)
  have lies (x : Plane) (hx : x∈B) : dist x (center A)=dist a (center A) :=
    (moment_iff A present x a).mp (regular x hx a ha)
  have same := centered_of_few_radii B (center A) _ lies q S covers large
  exact ⟨same,dist a (center A),fun x hx => same.symm ▸ lies x hx⟩

end Erdos132.ConstantDistanceMoment

#print axioms Erdos132.ConstantDistanceMoment.moment_iff
#print axioms Erdos132.ConstantDistanceMoment.centered_of_few_radii
#print axioms Erdos132.ConstantDistanceMoment.few_radii_of_equal_moments
#print axioms Erdos132.ConstantDistanceMoment.moment_sub
