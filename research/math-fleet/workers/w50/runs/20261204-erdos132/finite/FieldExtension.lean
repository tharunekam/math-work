import GramChart
import ExtensionAnchors

namespace Erdos132.FieldExtension

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTrilateration (Form mapForm mapPoint gramDet row det distance area reconstruct)
open Erdos132.GramChart (physicalForm chart chart_distance)

variable {K : Type*} [Field K]

/-- Two differences of squared radii completely determine reconstruction.
In particular the zero triple and every constant triple give the same center. -/
theorem differences {F : Type*} [Field F] (g : Form F) (a b c : F × F)
    {r s t u v w : F} (first : r-s=u-v) (second : r-t=u-w) :
    reconstruct g a b c r s t = reconstruct g a b c u v w := by
  simp only [reconstruct, Erdos132.FieldTrilateration.rhs,add_sub_assoc,first,second]

theorem certified_location (f : K →+* ℝ) (g : Form K) (o e₁ e₂ p a b c : Plane)
    (A B C : K × K) (r s t : K)
    (frame : mapForm f g=physicalForm o e₁ e₂) (invertible : gramDet (physicalForm o e₁ e₂)≠0)
    (ha : mapPoint f A=chart o e₁ e₂ a) (hb : mapPoint f B=chart o e₁ e₂ b)
    (hc : mapPoint f C=chart o e₁ e₂ c) (indep : Erdos132.ExtensionAnchors.det a b c≠0)
    (first : f r-f s=sqDist p a-sqDist p b) (second : f r-f t=sqDist p a-sqDist p c) :
    mapPoint f (reconstruct g A B C r s t)=chart o e₁ e₂ p := by
  let G := physicalForm o e₁ e₂
  let X := chart o e₁ e₂
  have metric (x y : Plane) : distance G (X x) (X y)=sqDist x y :=
    chart_distance o e₁ e₂ x y invertible
  have regular : det (row G (X a) (X b)) (row G (X a) (X c))≠0 := by
    apply Erdos132.FieldTrilateration.independent
    rw [metric,metric,metric]
    change Erdos132.ExtensionAnchors.heron (sqDist a b) (sqDist a c) (sqDist b c)≠0
    rw [Erdos132.ExtensionAnchors.heron_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ indep)
  rw [Erdos132.FieldTrilateration.map_reconstruct,frame,ha,hb,hc]
  change reconstruct G (X a) (X b) (X c) (f r) (f s) (f t)=X p
  calc
    _ = reconstruct G (X a) (X b) (X c)
        (distance G (X p) (X a)) (distance G (X p) (X b)) (distance G (X p) (X c)) :=
      differences G (X a) (X b) (X c) (by simpa only [metric] using first) (by simpa only [metric] using second)
    _ = _ := Erdos132.FieldTrilateration.reconstruct_actual two_ne_zero G (X p) (X a) (X b) (X c) regular

/-- Every compatible physical extension of an algebraically represented finite
core is among the algebraic centers and the reconstructions from selected
anchor triples and three old coefficient-field lengths. -/
theorem extension_candidates (f : K →+* ℝ) (g : Form K) (o e₁ e₂ p : Plane)
    (frame : mapForm f g=physicalForm o e₁ e₂) (invertible : gramDet (physicalForm o e₁ e₂)≠0)
    (S : Finset Plane) (code : Plane → K × K)
    (represented : ∀ x ∈ S, mapPoint f (code x)=chart o e₁ e₂ x)
    (old : Finset K) (fresh : Finset ℝ) (allow : ℝ → ℕ)
    (selected : Plane → Plane → Plane → Prop)
    (labels : ∀ x ∈ S, sqDist p x ∈ old.image (fun z => f z) ∨ sqDist p x ∈ fresh)
    (allowance : ∀ t ∈ fresh, (S.filter (fun x => sqDist p x=t)).card≤2 →
      (S.filter (fun x => sqDist p x=t)).card≤allow t)
    (cover : ∀ T ⊆ S, S.card-(∑ t ∈ fresh, allow t)≤T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, Erdos132.ExtensionAnchors.det a b c≠0 ∧ selected a b c) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Erdos132.ExtensionAnchors.det a b c≠0 ∧
      (chart o e₁ e₂ p=mapPoint f (reconstruct g (code a) (code b) (code c) 0 0 0) ∨
       selected a b c ∧ ∃ r ∈ old, ∃ s ∈ old, ∃ t ∈ old,
          chart o e₁ e₂ p=mapPoint f (reconstruct g (code a) (code b) (code c) r s t)) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,rank,kind⟩ := Erdos132.ExtensionAnchors.select_radii S p
    (old.image (fun z => f z)) fresh allow selected labels allowance cover
  refine ⟨a,ha,b,hb,c,hc,rank,?_⟩
  have lift (r s t : K) := certified_location f g o e₁ e₂ p a b c
    (code a) (code b) (code c) r s t frame invertible (represented a ha)
    (represented b hb) (represented c hc) rank
  rcases kind with ⟨ab,ac⟩ | ⟨chosen,ar,br,cr⟩
  · exact Or.inl (lift 0 0 0 (by rw [ab,sub_self,sub_self]) (by rw [ac,sub_self,sub_self])).symm
  · obtain ⟨r,hr,er⟩ := mem_image.mp ar
    obtain ⟨s,hs,es⟩ := mem_image.mp br
    obtain ⟨t,ht,et⟩ := mem_image.mp cr
    exact Or.inr ⟨chosen,r,hr,s,hs,t,ht,(lift r s t (by rw [er,es]) (by rw [er,et])).symm⟩

end Erdos132.FieldExtension
#print axioms Erdos132.FieldExtension.differences
#print axioms Erdos132.FieldExtension.certified_location
#print axioms Erdos132.FieldExtension.extension_candidates
