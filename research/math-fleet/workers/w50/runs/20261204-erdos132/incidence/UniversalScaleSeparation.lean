import FlatScaleComparison
import FiniteScaleSeparation

namespace Erdos132.UniversalScaleSeparation
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteSites
open Erdos132.QuadraticPaletteGraph Erdos132.PhysicalScaleSeparation Erdos132.QuadraticPaletteConclusion
open Erdos132.FiniteScaleSeparation Finset
open scoped Classical

universe uI
variable {ι : Type uI} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

private theorem ends {y : ℝ} (xp : 0<x) (yp : 0<y) (xy : x≠y) (second : Realizes M y)
    (flat : ∀ r {a b c : ι},Triangle M.colour r a b c→Flat (M.site a) (M.site b) (M.site c)) :
    Ends M.colour := by
  apply endpoints_of_longest M
  intro r a b c tri left right
  have onLine := flat r tri
  cases r with
  | false => exact FlatScaleComparison.endpoint M xy second tri onLine left right
  | true =>
    obtain ⟨ab,ac,bc,rab,rac,rbc⟩ := tri
    have t : Triangle (M.swap xp).colour false a b c :=
      ⟨ab,ac,bc,by simp [Model.swap,rab],by simp [Model.swap,rac],by simp [Model.swap,rbc]⟩
    have scaled (i j : ι) : lengthSq (M.swap xp).unit ((M.swap xp).site i) ((M.swap xp).site j)=
        x⁻¹*lengthSq M.unit (M.site i) (M.site j) := by
      change (x⁻¹*M.unit)*sqDist (M.site i) (M.site j)=x⁻¹*(M.unit*sqDist (M.site i) (M.site j))
      ring
    have reverse := FlatScaleComparison.endpoint (M.swap xp) (fun h => xy (inv_inj.mp h))
      (swapped M xp yp second) t onLine (by rw [scaled,scaled]; exact mul_le_mul_of_nonneg_left left
        (inv_nonneg.mpr xp.le)) (by rw [scaled,scaled]; exact mul_le_mul_of_nonneg_left right
        (inv_nonneg.mpr xp.le))
    simpa [PairHits,Adjacent,Model.swap] using reverse

private theorem diamonds {y : ℝ} (xp : 0<x) (yp : 0<y) (xy : x≠y) (second : Realizes M y)
    (flat : ∀ r {a b c : ι},Triangle M.colour r a b c→Flat (M.site a) (M.site b) (M.site c)) :
    Diamond M.colour := by
  intro r a b u v ab hab au bu av bv
  by_cases uv : u=v
  · exact Or.inl uv
  by_cases a_u : a=u
  · subst u
    exact av
  by_cases b_u : b=u
  · subst u
    exact bv
  by_cases a_v : a=v
  · subst v
    exact Or.inr ((M.symmetry u a).trans (au.resolve_left a_u))
  by_cases b_v : b=v
  · subst v
    exact Or.inr ((M.symmetry u b).trans (bu.resolve_left b_u))
  have eau := au.resolve_left a_u
  have ebu := bu.resolve_left b_u
  have eav := av.resolve_left a_v
  have ebv := bv.resolve_left b_v
  have fu := flat r (a:=a) (b:=b) (c:=u) ⟨ab,a_u,b_u,hab,eau,ebu⟩
  have fv := flat r (a:=a) (b:=b) (c:=v) ⟨ab,a_v,b_v,hab,eav,ebv⟩
  apply Or.inr
  cases r with
  | false => exact FlatScaleComparison.closing M xy second ab uv hab eau ebu eav ebv fu fv
  | true =>
    have fixed := FlatScaleComparison.closing (M.swap xp) (fun h => xy (inv_inj.mp h))
      (swapped M xp yp second) ab uv (by simp [Model.swap,hab]) (by simp [Model.swap,eau])
      (by simp [Model.swap,ebu]) (by simp [Model.swap,eav]) (by simp [Model.swap,ebv]) fu fv
    simpa [Model.swap] using fixed

/-- Any genuinely different positive planar realization already forces a
nonflat monochromatic triangle, even when every squared length is rational. -/
theorem nonflat {y : ℝ} (xp : 0<x) (yp : 0<y) (xy : x≠y) (second : Realizes M y)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    ∃r a b c,Triangle M.colour r a b c ∧ ¬Flat (M.site a) (M.site b) (M.site c) := by
  classical
  by_contra no
  have flat : ∀r {a b c : ι}, Triangle M.colour r a b c → Flat (M.site a) (M.site b) (M.site c) := by
    intro r a b c tri
    by_contra noFlat
    exact no ⟨r,a,b,c,tri,noFlat⟩
  exact impossible_of_six M.colour M.symmetry (ends M xp yp xy second flat)
    (diamonds M xp yp xy second flat) both six inj

/-- The original metric and one distinct realization exhaust the positive
scales of any fixed two-class planar metric with six or more labels. -/
theorem at_most_one_new {y z : ℝ} (xp : 0<x) (yp : 0<y) (zp : 0<z) (xy : x≠y)
    (hy : Realizes M y) (hz : Realizes M z)
    (both : ∀r,∃i j,i≠j ∧ M.colour i j≠r) (six : Fin 6→ι) (inj : Function.Injective six) :
    z=x ∨ z=y := by
  obtain ⟨r,a,b,c,tri,nf⟩ := nonflat M xp yp xy hy both six inj
  obtain ⟨i,j,ij,other⟩ := both r
  cases r with
  | false =>
    have mark : M.colour i j=true := by cases k : M.colour i j <;> simp_all
    exact fixed_frame M tri nf ij mark xy (original M) hy hz
  | true =>
    obtain ⟨ab,ac,bc,rab,rac,rbc⟩ := tri
    have t : Triangle (M.swap xp).colour false a b c :=
      ⟨ab,ac,bc,by simp [Model.swap,rab],by simp [Model.swap,rac],by simp [Model.swap,rbc]⟩
    have mark : (M.swap xp).colour i j=true := by cases k : M.colour i j <;> simp_all [Model.swap]
    have result := fixed_frame (M.swap xp) t nf ij mark (fun h => xy (inv_inj.mp h)) (original (M.swap xp))
      (swapped M xp yp hy) (swapped M xp zp hz)
    exact result.imp inv_inj.mp inv_inj.mp

/-- Unconditional for actual real planar points. The two distance classes
are ordinary disjoint nonempty classes and positive h scales squared length. -/
theorem physical (A : Finset Plane) (M : Finset ℝ) (size : 6≤A.card)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M) (varies : ∃e∈A.offDiag,dist e.1 e.2∈M)
    {h k : ℝ} (hp : 0<h) (kp : 0<k) (ne : h≠1)
    (second : Comparison A M h) (third : Comparison A M k) : k=1 ∨ k=h := by
  classical
  let N := M.erase 0
  have tag (e : Plane×Plane) (inA : e∈A.offDiag) : dist e.1 e.2∈N ↔ dist e.1 e.2∈M := by
    have positive : 0<dist e.1 e.2 := dist_pos.mpr (mem_offDiag.mp inA).2.2
    exact mem_erase.trans ⟨And.right,fun a => ⟨positive.ne',a⟩⟩
  obtain ⟨e,ea,notIn⟩ := fixed
  obtain ⟨f,fa,inM⟩ := varies
  have nz : (0:ℝ)∉N := by simp [N]
  have converts {t : ℝ} (w : Comparison A M t) : Comparison A N t := by
    obtain ⟨p,rows⟩ := w
    exact ⟨p,fun edge hEdge => by simpa only [tag edge hEdge] using rows edge hEdge⟩
  let F : Subfield ℝ := ⊤
  obtain ⟨P,site,col,both,six,inj⟩ := FiniteForeignPalette.model A N F 1 size (by norm_num) nz
    ⟨e,ea,fun v => notIn ((tag e ea).mp v)⟩ ⟨f,fa,(tag f fa).mpr inM⟩
    (fun _ _ _ => by simp [F]) (fun _ _ _ => by simp [F])
  have realH : Realizes P h := by simpa only [mul_one] using to_model A N P site col h (converts second)
  have realK : Realizes P k := by simpa only [mul_one] using to_model A N P site col k (converts third)
  exact at_most_one_new P (by norm_num) hp kp ne.symm realH realK both six inj

end Erdos132.UniversalScaleSeparation
#print axioms Erdos132.UniversalScaleSeparation.nonflat
#print axioms Erdos132.UniversalScaleSeparation.at_most_one_new
#print axioms Erdos132.UniversalScaleSeparation.physical
