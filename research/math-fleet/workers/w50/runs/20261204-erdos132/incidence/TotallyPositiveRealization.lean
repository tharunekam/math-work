import PlanarGram
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Erdos132.TotallyPositiveRealization
open Erdos132.PlanarGram

/-- The chosen three points may be adjoined to any finite subset of the
axis. Omitting either leaf makes the one changed square occur only once. -/
structure Witness (K : Subfield ℝ) (x : ℝ) where
  axis : K→Plane
  hub : Plane
  left : Plane
  right : Plane
  injective : Function.Injective axis
  axis_disjoint : ∀k, axis k≠hub ∧ axis k≠left ∧ axis k≠right
  disjoint : hub≠left ∧ hub≠right ∧ left≠right
  marked : sqDist hub left=x ∧ sqDist hub right=x
  frozen_tips : sqDist left right∈K
  frozen_axis : ∀k j,sqDist (axis k) (axis j)∈K
  frozen_spokes : ∀k,sqDist (axis k) hub∈K ∧ sqDist (axis k) left∈K ∧ sqDist (axis k) right∈K

/-- Closed-form realization of every relatively foreign quadratic having two
positive conjugates. Each axial coordinate is a ground-field multiple of a
single positive step, so arbitrarily many axial vertices may be present. -/
theorem construct (K : Subfield ℝ) (x : ℝ) (outside : x∉K) (s n : K)
    (trace : 0<(s:ℝ)) (norm : 0<(n:ℝ)) (root : x^2-(s:ℝ)*x+(n:ℝ)=0) :
    Nonempty (Witness K x) := by
  let a : ℝ := (s:ℝ)/4
  let c : ℝ := (n:ℝ)/(s:ℝ)
  let u := Real.sqrt a
  let t := Real.sqrt c
  let v := ((s:ℝ)/2-x)/(2*u)
  have ap : 0<a := div_pos trace (by norm_num)
  have cp : 0<c := div_pos norm trace
  have up : 0<u := Real.sqrt_pos.mpr ap
  have tp : 0<t := Real.sqrt_pos.mpr cp
  have u2 : u^2=a := Real.sq_sqrt ap.le
  have t2 : t^2=c := Real.sq_sqrt cp.le
  have real_a : a∈K := K.div_mem s.property (K.natCast_mem 4)
  have real_c : c∈K := K.div_mem n.property s.property
  have arm : 2*u*v=(s:ℝ)/2-x := by dsimp only [v]; field_simp [up.ne']
  have quarter : ((s:ℝ)/2-x)^2=(s:ℝ)^2/4-(n:ℝ) := by linear_combination root
  have v2 : v^2=a-c := by
    calc
      _ = ((s:ℝ)/2-x)^2/(4*u^2) := by dsimp only [v]; ring
      _ = ((s:ℝ)^2/4-(n:ℝ))/(4*a) := by rw [quarter,u2]
      _ = a-c := by dsimp only [a,c]; field_simp [trace.ne'] <;> ring
  have vn : v≠0 := by
    intro zero
    rw [zero,mul_zero] at arm
    have eq : x=(s:ℝ)/2 := by linarith only [arm]
    exact outside (eq.symm ▸ K.div_mem s.property (K.natCast_mem 2))
  let axis (k : K) : Plane := !₂[(k:ℝ)*t,0]
  let hub : Plane := !₂[(0:ℝ),u]
  let left : Plane := !₂[t,v]
  let right : Plane := !₂[-t,v]
  have fst {p q : Plane} (eq : p=q) : p 0=q 0 := congrArg (fun y : Plane => y 0) eq
  have snd {p q : Plane} (eq : p=q) : p 1=q 1 := congrArg (fun y : Plane => y 1) eq
  refine ⟨⟨axis,hub,left,right,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i j eq
    have val : (i:ℝ)*t=(j:ℝ)*t := fst eq
    exact Subtype.ext (mul_right_cancel₀ tp.ne' val)
  · intro k
    exact ⟨fun h => up.ne (snd h),fun h => vn (snd h).symm,fun h => vn (snd h).symm⟩
  · refine ⟨fun h => tp.ne (fst h),?_,?_⟩
    · intro h
      have hh : (0:ℝ)= -t := fst h
      linarith only [tp,hh]
    · intro h
      have hh : t= -t := fst h
      linarith only [tp,hh]
  · constructor <;> rw [sqDist_coords]
    · change (0-t)^2+(u-v)^2=x
      dsimp only [a] at u2 v2
      nlinarith only [t2,u2,v2,arm]
    · change (0- -t)^2+(u-v)^2=x
      dsimp only [a] at u2 v2
      nlinarith only [t2,u2,v2,arm]
  · have eq : sqDist left right=4*c := by
      rw [sqDist_coords]
      change (t- -t)^2+(v-v)^2=4*c
      nlinarith only [t2]
    exact eq.symm ▸ K.mul_mem (K.natCast_mem 4) real_c
  · intro k j
    have eq : sqDist (axis k) (axis j)=((k:ℝ)-(j:ℝ))^2*c := by
      rw [sqDist_coords]
      change ((k:ℝ)*t-(j:ℝ)*t)^2+(0-0)^2=_
      rw [←t2]
      ring
    exact eq.symm ▸ K.mul_mem (K.pow_mem (K.sub_mem k.property j.property) 2) real_c
  · intro k
    have hubSq : sqDist (axis k) hub=(k:ℝ)^2*c+a := by
      rw [sqDist_coords]
      change ((k:ℝ)*t-0)^2+(0-u)^2=_
      rw [←t2,←u2]
      ring
    have leftSq : sqDist (axis k) left=((k:ℝ)-1)^2*c+(a-c) := by
      rw [sqDist_coords]
      change ((k:ℝ)*t-t)^2+(0-v)^2=_
      rw [←v2,←t2]
      ring
    have rightSq : sqDist (axis k) right=((k:ℝ)+1)^2*c+(a-c) := by
      rw [sqDist_coords]
      change ((k:ℝ)*t- -t)^2+(0-v)^2=_
      rw [←v2,←t2]
      ring
    rw [hubSq,leftSq,rightSq]
    exact ⟨K.add_mem (K.mul_mem (K.pow_mem k.property 2) real_c) real_a,
      K.add_mem (K.mul_mem (K.pow_mem (K.sub_mem k.property K.one_mem) 2) real_c) (K.sub_mem real_a real_c),
      K.add_mem (K.mul_mem (K.pow_mem (K.add_mem k.property K.one_mem) 2) real_c) (K.sub_mem real_a real_c)⟩

end Erdos132.TotallyPositiveRealization
#print axioms Erdos132.TotallyPositiveRealization.construct
