import ElevenNineCircumradius
import FieldCoreContext
import PatternMultiplicity
import ReflectedGramSoundness

noncomputable section
namespace Erdos132.ElevenNineCircumradius
open Finset Erdos132.PlanarGram Erdos132.FieldTables
open Erdos132.NineRhombus (Site key)
open Erdos132.NineCoreSpectra (root5524)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem keys : ∀i j : Site,i<j →
    key root5524 i j=(colour (k:=4) root5524 i j).val := by decide +kernel

/-- Scale the whole 5524 root by the square of its fourth radius, using the
previous rhombus polarization identities on its actual nine points. -/
theorem shape {R : ℕ→ℝ} (f : Site ↪ Plane)
    (core : ∀i j : Site,i<j → sqDist (f i) (f j)=(R (colour (k:=4) root5524 i j).val)^2) :
    (R 1)^2=7*(R 3)^2 ∧
    (∀i j : Site,i<j → sqDist (f i) (f j)=(side i j:ℝ)*(R 3)^2) := by
  let v (k : ℕ) := if k=8 then (0:ℝ) else (R k)^2
  have real : Erdos132.NineRhombus.Realizes root5524 f v := by
    apply Erdos132.NineRhombus.of_distances f v (by simp [v])
    intro i j lt
    have h := keys i j lt
    have small := (colour (k:=4) root5524 i j).isLt
    have diff : key root5524 i j≠8 := by omega
    simpa only [v,if_neg diff,h] using core i j lt
  obtain ⟨h0,h1,h2⟩ := Erdos132.NineCoreSpectra.linear5524 f v real
  norm_num [v] at h0 h1 h2
  have ratios (r : Fin 4) : (R r.val)^2=(coeff r.val:ℝ)*(R 3)^2 := by
    fin_cases r <;> norm_num [coeff] <;> assumption
  refine ⟨h1,?_⟩
  intro i j lt
  rw [core i j lt]
  simpa only [side,keys i j lt] using ratios (colour (k:=4) root5524 i j)

/-- Every point of the plane, including either possible outsider, sees at
most three core sites at the radius of old colour 1. -/
theorem spoke_cap {R : ℕ→ℝ} (f : Site ↪ Plane) (scale : 0<R 3)
    (core : ∀i j : Site,i<j → sqDist (f i) (f j)=(R (colour (k:=4) root5524 i j).val)^2)
    (z : Plane) : (Finset.univ.filter fun i : Site => dist z (f i)=R 1).card≤3 := by
  classical
  obtain ⟨radius,metric⟩ := shape f core
  let L := (R 3)^2
  have nz : L≠0 := pow_ne_zero _ scale.ne'
  apply card_le_three
  intro i hi j hj k hk ij jk
  have on (t : Site) (mem : t∈Finset.univ.filter fun r : Site => dist z (f r)=R 1) :
      sqDist z (f t)=(R 1)^2 :=
    congrArg (fun y : ℝ=>y^2) (Finset.mem_filter.mp mem).2
  have g := Erdos132.CircumcenterSpokes.triangle (f i) (f j) (f k) z ((R 1)^2)
    (on i hi) (on j hj) (on k hk)
  dsimp only at g
  rw [metric i j ij,metric j k jk,metric i k (ij.trans jk),radius] at g
  let a : ℝ := side i j
  let b : ℝ := side j k
  let c : ℝ := side i k
  have factor : (7*(2*a*b+2*a*c+2*b*c-a^2-b^2-c^2)-a*b*c)*L^3=0 := by
    dsimp only [a,b,c,L]
    linear_combination g
  have ident := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (pow_ne_zero 3 nz))
  apply decide_eq_true
  dsimp only [a,b,c] at ident
  exact_mod_cast ident

end Erdos132.ElevenNineCircumradius
#print axioms Erdos132.ElevenNineCircumradius.shape
#print axioms Erdos132.ElevenNineCircumradius.spoke_cap
