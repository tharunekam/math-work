import OMAReductions.R_oeis_a075788_R1_H3_R1
import Elementary
import QuadraticBridge
import QuadraticUnits
import SmallNormDescent
import UnitExclusion

open Mordell82

theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H2 := by
  intro x y h
  have hyN : y ≠ 0 := by
    intro hz
    have hy8 := (residues x y h).2
    subst y
    exact (by decide : (0 : ZMod 8) ≠ 7) hy8
  have hy : (y : ℤ) ≠ 0 := by exact_mod_cast hyN
  have eqn : (x : ℤ)^2 - (y : ℤ)^3 = 82 := by
    have castEq : (x : ℤ)^2 = (y : ℤ)^3 + 82 := by exact_mod_cast h
    linarith
  obtain ⟨u,v,s,t,det,hpos,h9,hb,disc⟩ := Gauss.mordell_reduced_basis x y eqn
  let A := Gauss.value y x ((y : ℤ)^2) u v
  let b := Gauss.mixed y x ((y : ℤ)^2) u v s t
  let C := Gauss.value y x ((y : ℤ)^2) s t
  let E := QuadraticBridge.quotientCube x y u v
  let T := QuadraticBridge.quotientCube x y s t
  let w := QuadraticBridge.vec x y u v
  change 0 < |A| at hpos
  change |A| ≤ 9 at h9
  change 2 * |b| ≤ |A| at hb
  change b^2 - A*C = 82 at disc
  have hn : E.norm = A^3 := QuadraticBridge.quotient_norm x y u v hy eqn
  have hd : A ∣ b^2-82 := ⟨C, by linarith only [disc]⟩
  have lead := small_norm_leading_unit A b (abs_pos.mp hpos) h9 hb hd E T
    (congrArg abs hn) (QuadraticBridge.cubic_divisibility x y u v s t hy eqn det)
  have absOne : E.norm.natAbs = 1 := by
    rw [hn]
    rcases lead with hA | hA <;> rw [hA] <;> decide
  obtain ⟨z, hz⟩ := cube_up_to_quadratic_unit (QuadraticBridge.alpha x) w E absOne
    (QuadraticBridge.cube_identity x y u v eqn)
  apply exclude_unit_cubes x y h z
  rcases hz with hz | hz | hz
  · exact Or.inl hz
  · exact Or.inr (Or.inl (hz.trans (mul_comm _ _)))
  · exact Or.inr (Or.inr (hz.trans (mul_comm _ _)))
