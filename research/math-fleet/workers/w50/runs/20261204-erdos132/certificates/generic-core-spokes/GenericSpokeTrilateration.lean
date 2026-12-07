import GenericCoreSpokes
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic

noncomputable section

namespace Erdos132.GenericSpokeTrilateration

open Erdos132.GenericCoreSpokes
open MvPolynomial

abbrev Names := Fin 9 × Bool
abbrev Point := ℝ × ℝ
abbrev Poly := MvPolynomial Names ℚ

def site {K : Type*} (x : Names→K) (i : Fin 9) : K×K := (x (i,false),x (i,true))
def sq {K : Type*} [CommRing K] (p q : K×K) : K := (p.1-q.1)^2+(p.2-q.2)^2
def cross {K : Type*} [CommRing K] (a b c : K×K) : K :=
  (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
def cm {K : Type*} [CommRing K] (a b t u v w : K) : K :=
  let c := a+b-t
  let X := u+a-v
  let Y := u+b-w
  u*(4*a*b-c^2)-(b*X^2-c*X*Y+a*Y^2)
def edgeSquare {K : Type*} [CommRing K] (x : Names→K) (e : Edge) : K :=
  sq (site x e.1) (site x e.2)
def coord (z : Names) : Poly := X z
def sample (z : Names) : ℝ :=
  if z.2 then ((pt z.1.val).2:ℝ) else ((pt z.1.val).1:ℝ)

private theorem sample_square (e : Edge) :
    edgeSquare sample e = (measured e : ℝ) := by
  simp [edgeSquare,sq,site,sample,measured,ds]

private theorem eval_square (x : Names→ℝ) (e : Edge) :
    aeval x (edgeSquare coord e) = edgeSquare x e := by
  simp [edgeSquare,sq,site,coord]

def relation (e f g : Edge) : Poly :=
  cm (edgeSquare coord (0,1)) (edgeSquare coord (0,2)) (edgeSquare coord (1,2))
    (edgeSquare coord e) (edgeSquare coord f) (edgeSquare coord g)

private theorem eval_relation (x : Names→ℝ) (e f g : Edge) :
    aeval x (relation e f g) =
    cm (edgeSquare x (0,1)) (edgeSquare x (0,2)) (edgeSquare x (1,2))
      (edgeSquare x e) (edgeSquare x f) (edgeSquare x g) := by
  simp [relation,cm,eval_square]

private theorem gram_physical (a b c p : Point) :
    cm (sq a b) (sq a c) (sq b c) (sq a p) (sq b p) (sq c p)=0 := by
  unfold cm sq
  ring

theorem residual_at_sample (x : Names→ℝ) (independent : AlgebraicIndependent ℚ x)
    (p : Point) (e f g : Edge)
    (he : sq (site x 0) p=edgeSquare x e)
    (hf : sq (site x 1) p=edgeSquare x f)
    (hg : sq (site x 2) p=edgeSquare x g) :
    gram (measured e) (measured f) (measured g)=0 := by
  have atX : aeval x (relation e f g)=0 := by
    rw [eval_relation,←he,←hf,←hg]
    exact gram_physical _ _ _ _
  have poly := independent.eq_zero_of_aeval_eq_zero (relation e f g) atX
  have atSample : aeval sample (relation e f g)=0 := by rw [poly,map_zero]
  rw [eval_relation] at atSample
  simp only [sample_square] at atSample
  change cm ((ds 0 1:ℤ):ℝ) ((ds 0 2:ℤ):ℝ) ((ds 1 2:ℤ):ℝ)
    ((measured e:ℤ):ℝ) ((measured f:ℤ):ℝ) ((measured g:ℤ):ℝ)=0 at atSample
  unfold gram
  unfold cm at atSample
  exact_mod_cast atSample

private theorem noncollinear (x : Names→ℝ) (independent : AlgebraicIndependent ℚ x) :
    cross (site x 0) (site x 1) (site x 2)≠0 := by
  let P := cross (site coord 0) (site coord 1) (site coord 2)
  have ev (z : Names→ℝ) : aeval z P = cross (site z 0) (site z 1) (site z 2) := by
    simp [P,cross,site,coord]
  intro zero
  have poly := independent.eq_zero_of_aeval_eq_zero P ((ev x).trans zero)
  have bad : cross (site sample 0) (site sample 1) (site sample 2)=0 := by
    rw [←ev sample,poly,map_zero]
  norm_num [cross,site,sample,pt] at bad

private theorem recover {a b c p q : Point} (apart : cross a b c≠0)
    (ha : sq a p=sq a q) (hb : sq b p=sq b q) (hc : sq c p=sq c q) : p=q := by
  unfold sq at ha hb hc
  have E : (b.1-a.1)*(p.1-q.1)+(b.2-a.2)*(p.2-q.2)=0 := by
    linear_combination (1/2)*ha-(1/2)*hb
  have F : (c.1-a.1)*(p.1-q.1)+(c.2-a.2)*(p.2-q.2)=0 := by
    linear_combination (1/2)*ha-(1/2)*hc
  have hx : cross a b c*(p.1-q.1)=0 := by
    unfold cross
    linear_combination (c.2-a.2)*E-(b.2-a.2)*F
  have hy : cross a b c*(p.2-q.2)=0 := by
    unfold cross
    linear_combination (b.1-a.1)*F-(c.1-a.1)*E
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left apart))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left apart))

private theorem same_value (x : Names→ℝ) {e f : Edge} (h : sameEdge e f) :
    edgeSquare x e = edgeSquare x f := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [edgeSquare,h₁,h₂]
  · simp only [edgeSquare,h₁,h₂,sq]
    ring

/-- Three assigned positive distances from a common observer to three fixed
generic pins identify a genuine fourth old site. The three possibly repeated
labels may use any of the 36 core edges. -/
theorem old_spokes_identify (x : Names→ℝ) (independent : AlgebraicIndependent ℚ x)
    (p : Point) (e f g : Edge)
    (ue : e.1≠e.2) (uf : f.1≠f.2) (ug : g.1≠g.2)
    (he : sq (site x 0) p=edgeSquare x e)
    (hf : sq (site x 1) p=edgeSquare x f)
    (hg : sq (site x 2) p=edgeSquare x g) :
    ∃ i : Fin 9, p=site x i := by
  obtain ⟨i,E,F,G⟩ := recognized ue uf ug (residual_at_sample x independent p e f g he hf hg)
  refine ⟨i,recover (noncollinear x independent)
    (he.trans (same_value x E)) (hf.trans (same_value x F)) (hg.trans (same_value x G))⟩

end Erdos132.GenericSpokeTrilateration

#print axioms Erdos132.GenericSpokeTrilateration.residual_at_sample
#print axioms Erdos132.GenericSpokeTrilateration.old_spokes_identify
