import RegularCircleWitness
import FiveCircularDeck
import Mathlib.Data.Finset.Sort

namespace Erdos132.DodecagonChords
open Finset OldSpokeCosines IndexedCircleSpokes
open CircleIncidence (Plane)
open scoped Classical

noncomputable def radialLength (a : ℂ) (k : Fin 6) : ℝ :=
  ‖a‖*dist (1:ℂ) ((zeta 12)^(k.val+1))

private theorem squared (e : ℕ) : dist (1:ℂ) ((zeta 12)^e)^2=2-2*Real.cos (theta 12 e) := by
  rw [spoke_square,Complex.arg_one,norm_one,sub_zero]
  ring

theorem injective {a : ℂ} (ha : a≠0) : Function.Injective (radialLength a) := by
  intro i j same
  have distEq : dist (1:ℂ) ((zeta 12)^(i.val+1))=dist 1 ((zeta 12)^(j.val+1)) :=
    mul_left_cancel₀ (norm_pos_iff.mpr ha).ne' same
  have eq:=congrArg (fun d : ℝ=>d^2) distEq
  rw [squared,squared] at eq
  have co : Real.cos (theta 12 (i.val+1))=Real.cos (theta 12 (j.val+1)) := by linarith
  have ends (v : Fin 6) : theta 12 (v.val+1)∈Set.Icc 0 Real.pi := by
    obtain ⟨pos,high⟩:=theta_half (by decide : 0<12) (e:=v.val+1) (by omega) (by have:=v.isLt;omega)
    exact ⟨pos.le,high⟩
  have angles:=Real.injOn_cos (ends i) (ends j) co
  let I : Fin 12:=⟨i.val+1,by have:=i.isLt;omega⟩
  let J : Fin 12:=⟨j.val+1,by have:=j.isLt;omega⟩
  have ij : I=J := (theta_strict (by decide : 0<12)).injective angles
  apply Fin.ext
  have values:=congrArg Fin.val ij
  dsimp only [I,J] at values
  omega

theorem radius (a : ℂ) : radialLength a (1:Fin 6)=‖a‖ := by
  have h:=squared 2
  have angle : theta 12 2=Real.pi/3 := by unfold theta;norm_num <;> ring
  rw [angle,Real.cos_pi_div_three] at h
  have value : dist (1:ℂ) ((zeta 12)^2)=1 := by nlinarith only [h,dist_nonneg (1:ℂ) ((zeta 12)^2)]
  change ‖a‖*dist (1:ℂ) ((zeta 12)^2)=‖a‖
  rw [value,mul_one]

theorem positive (a : ℂ) (k : Fin 6) : 0≤radialLength a k :=
  mul_nonneg (norm_nonneg _) dist_nonneg

/-- Dodecagon row label, numbered zero through five. Encoding a diagonal
entry by zero has no effect since the official count omits identical endpoints. -/
def index (u v : Fin 12) : Fin 6 := ⟨min 5 (FiveCircularDeck.chord v.val u.val-1),by omega⟩

theorem distance (o : Plane) (a : ℂ) {i j : Fin 12} (lt : i<j) :
    dist (vertex o a (zeta 12) i) (vertex o a (zeta 12) j)=radialLength a (index i j) := by
  let e:=j.val-i.val
  have positive : 0<e := by dsimp [e];omega
  have high : e<12 := by dsimp [e];have:=j.isLt;omega
  have half : 1≤min e (12-e) ∧ min e (12-e)≤6 := by omega
  have ix : (index i j).val+1=min e (12-e) := by
    dsimp only [index,FiveCircularDeck.chord,e]
    dsimp only [e] at half
    omega
  have normOne : ‖(zeta 12)^i.val‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one (generator (by decide : 0<12)).pow_eq_one (by decide),one_pow]
  have split : (zeta 12)^j.val=(zeta 12)^i.val*(zeta 12)^e := by
    rw [←pow_add,show i.val+e=j.val by dsimp [e];omega]
  have normal : dist ((zeta 12)^i.val) ((zeta 12)^j.val)=dist (1:ℂ) ((zeta 12)^e) := by
    rw [split,dist_eq_norm,dist_eq_norm]
    have factor : (zeta 12)^i.val-(zeta 12)^i.val*(zeta 12)^e=(zeta 12)^i.val*(1-(zeta 12)^e) := by ring
    rw [factor,norm_mul,normOne,one_mul]
  have reflected : Real.cos (theta 12 (12-e))=Real.cos (theta 12 e) := by
    have angle : theta 12 (12-e)=2*Real.pi-theta 12 e := by
      unfold theta
      rw [Nat.cast_sub (by omega : e≤12)]
      push_cast
      ring
    rw [angle,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi];ring
  rw [two_vertex_dist,normal,radialLength,ix]
  congr 1
  by_cases first : e≤12-e
  · rw [min_eq_left first]
  · rw [min_eq_right (by omega : 12-e≤e)]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [squared,squared,reflected]

end Erdos132.DodecagonChords
#print axioms Erdos132.DodecagonChords.injective
#print axioms Erdos132.DodecagonChords.radius
#print axioms Erdos132.DodecagonChords.distance
