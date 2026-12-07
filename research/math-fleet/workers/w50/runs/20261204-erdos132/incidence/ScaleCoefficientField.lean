import UniversalScaleSeparation

namespace Erdos132.ScaleCoefficientField
open Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open Erdos132.ConjugatePalettePlane Erdos132.PhysicalScaleSeparation
open Erdos132.FiniteScaleSeparation Finset
open scoped Classical

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

/-- A positive realization can be used as the reference without changing the
fixed weights, colouring, or set of possible parameter values. -/
theorem rebase {y : ℝ} (yp : 0<y) (realized : Realizes M y) :
    ∃N : Model ι K y,N.colour=M.colour ∧ ∀t : ℝ,Realizes N t ↔ Realizes M t := by
  obtain ⟨k,kp,g,row⟩ := realized
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have zero : lengthSq k (g i) (g j)=0 := by simp [eq,lengthSq,sqDist]
    have pos : 0<profile M y i j := by
      cases col : M.colour i j with
      | false => simpa only [profile,col,Bool.false_eq_true,if_false] using M.weight_pos ne
      | true => simpa only [profile,col,if_true] using mul_pos yp (M.weight_pos ne)
    exact pos.ne (zero.symm.trans (row i j))
  let N : Model ι K y := {
    site := g
    injective := inj
    unit := k
    unit_pos := kp
    colour := M.colour
    symmetry := M.symmetry
    weight := M.weight
    weight_pos := M.weight_pos
    realized := row }
  exact ⟨N,rfl,fun _ => Iff.rfl⟩

/-- A model whose reference parameter lies in K realizes only parameters in K.
This includes every proper positive squared-distance rescaling of rational
squared-distance templates at six or more sites. -/
theorem ground {y : ℝ} (xp : 0<x) (yp : 0<y) (xK : x∈K) (hy : Realizes M y)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    y∈K := by
  by_contra outside
  have xy : x≠y := fun eq => outside (eq ▸ xK)
  obtain ⟨N,col,same⟩ := rebase M yp hy
  have bothN : ∀r,∃i j,i≠j ∧ N.colour i j≠r := by simpa only [col] using both
  obtain ⟨s,p,z,_,_,tr,_,covered⟩ := PhysicalScaleSeparation.exactly_two N yp outside bothN six inj
  have zval := ((covered x xp).mp ((same x).mpr (original M))).resolve_left xy
  have diff : (s:ℝ)-x=y := by rw [←tr,←zval]; ring
  exact outside (by simpa only [diff] using K.sub_mem s.property xK)

/-- Two distinct positive realization parameters always have trace and norm
in the finite template's coefficient field. If either lies outside K, the
two are exactly the roots of the same quadratic over K. -/
theorem trace_norm {y : ℝ} (xp : 0<x) (yp : 0<y) (xy : y≠x) (hy : Realizes M y)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    x+y∈K ∧ x*y∈K := by
  by_cases xK : x∈K
  · have yK := ground M xp yp xK hy both six inj
    exact ⟨K.add_mem xK yK,K.mul_mem xK yK⟩
  · obtain ⟨s,p,z,_,_,tr,norm,covered⟩ := PhysicalScaleSeparation.exactly_two M xp xK both six inj
    have zy := ((covered y yp).mp hy).resolve_left xy
    rw [zy,tr,norm]
    exact ⟨s.property,p.property⟩

/-- For any real subfield containing all squared distances of six or more
actual planar sites, every positive common multiplier of a nonempty proper
class also belongs to that field. -/
theorem physical (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (size : 6≤A.card)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M) (varies : ∃e∈A.offDiag,dist e.1 e.2∈M)
    (allSquared : ∀e∈A.offDiag,sqDist e.1 e.2∈K) {h : ℝ} (positive : 0<h)
    (other : Comparison A M h) : h∈K := by
  classical
  let N := M.erase 0
  have tag (e : Plane×Plane) (he : e∈A.offDiag) : dist e.1 e.2∈N ↔ dist e.1 e.2∈M := by
    have dn : dist e.1 e.2≠0 := (dist_pos.mpr (mem_offDiag.mp he).2.2).ne'
    exact mem_erase.trans ⟨And.right,fun v => ⟨dn,v⟩⟩
  obtain ⟨e,ea,notIn⟩ := fixed
  obtain ⟨f,fa,inM⟩ := varies
  obtain ⟨P,site,col,both,six,inj⟩ := FiniteForeignPalette.model A N K 1 size (by norm_num)
    (by simp [N]) ⟨e,ea,fun hit => notIn ((tag e ea).mp hit)⟩ ⟨f,fa,(tag f fa).mpr inM⟩
    (fun edge he _ => allSquared edge he) (fun edge he _ => by simpa only [div_one] using allSquared edge he)
  have comp : Comparison A N h := by
    obtain ⟨g,row⟩ := other
    exact ⟨g,fun edge he => by simpa only [tag edge he] using row edge he⟩
  have realized : Realizes P h := by simpa only [mul_one] using to_model A N P site col h comp
  exact ground P (by norm_num) positive K.one_mem realized both six inj

end Erdos132.ScaleCoefficientField
#print axioms Erdos132.ScaleCoefficientField.rebase
#print axioms Erdos132.ScaleCoefficientField.ground
#print axioms Erdos132.ScaleCoefficientField.trace_norm
#print axioms Erdos132.ScaleCoefficientField.physical
