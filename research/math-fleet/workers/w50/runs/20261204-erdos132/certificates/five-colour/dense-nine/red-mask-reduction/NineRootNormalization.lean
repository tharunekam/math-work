import NinePhysicalFrame
import CoverageEmbedding

namespace Erdos132.NineRootNormalization

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.NinePhysicalFrame

/-- Change from the original four-colour chart to the canonical five-colour
one. The new site and palette embeddings agree everywhere with the old
ones, and the spare canonical label 4 denotes exactly the omitted length. -/
theorem reframe {m n : Nat} {old : Colouring m 4} {normalized : Colouring m 5}
    {d : Colouring n 5} (chart : Embedding old normalized) (actual : Embedding old d)
    (range : ∀i,(chart.colour i).val<4) (red : Fin 5) (miss : ∀i,actual.colour i≠red)
    (mark : Fin 4) (canonical_mark : chart.colour mark=3) :
    ∃ e : Embedding normalized d,
      (∀i,e.site (chart.site i)=actual.site i) ∧
      (∀i,e.colour (chart.colour i)=actual.colour i) ∧
      e.colour 3=actual.colour mark ∧ e.colour 4=red := by
  classical
  let sites : Equiv.Perm (Fin m) := Equiv.ofBijective chart.site
    ⟨chart.site.injective,Finite.surjective_of_injective chart.site.injective⟩
  let small (i : Fin 4) : Fin 4 := ⟨(chart.colour i).val,range i⟩
  have mono : Function.Injective small := by
    intro i j eq
    exact chart.colour.injective (Fin.ext (congrArg Fin.val eq))
  let hues : Equiv.Perm (Fin 4) := Equiv.ofBijective small ⟨mono,Finite.surjective_of_injective mono⟩
  let map (c : Fin 5) : Fin 5 := if h : c.val<4 then actual.colour (hues.symm ⟨c.val,h⟩) else red
  have used (i : Fin 4) : map (chart.colour i)=actual.colour i := by
    change (if h : (chart.colour i).val<4 then _ else _)=_
    rw [dif_pos (range i)]
    change actual.colour (hues.symm (hues i))=_
    rw [hues.symm_apply_apply]
  have full : Function.Injective map := by
    intro i j eq
    by_cases a : i.val<4 <;> by_cases b : j.val<4
    · simp only [map,dif_pos a,dif_pos b] at eq
      exact Fin.ext (congrArg Fin.val (hues.symm.injective (actual.colour.injective eq)))
    · simp only [map,dif_pos a,dif_neg b] at eq
      exact (miss _ eq).elim
    · simp only [map,dif_neg a,dif_pos b] at eq
      exact (miss _ eq.symm).elim
    · exact Fin.ext (by omega)
  let e : Embedding normalized d := {
    site := sites.symm.toEmbedding.trans actual.site
    colour := ⟨map,full⟩
    edges := by
      intro i j ne
      let u := sites.symm i
      let v := sites.symm j
      have uv : u≠v := sites.symm.injective.ne ne
      have a : chart.site u=i := sites.apply_symm_apply i
      have b : chart.site v=j := sites.apply_symm_apply j
      have eq := chart.edges u v uv
      rw [a,b] at eq
      change label d (actual.site u) (actual.site v)=map (label normalized i j)
      rw [actual.edges u v uv,eq,used] }
  refine ⟨e,?_,used,canonical_mark ▸ used mark,?_⟩
  · intro i
    change actual.site (sites.symm (sites i))=actual.site i
    rw [sites.symm_apply_apply]
  · change map 4=red
    simp [map]

def precompose {m : Nat} {A K : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    {red : Fin 5} {j : Id} (f : Frame (m:=m) A K p d red j)
    (g : Embedding (packed m (codes j)) (packed m (codes j))) : Frame (m:=m) A K p d red j where
  e := f.e.comp g
  siteRange := by
    intro i
    rw [f.siteRange]
    constructor
    · rintro ⟨a,eq⟩
      obtain ⟨b,eb⟩ := Finite.surjective_of_injective g.site.injective a
      exact ⟨b,(congrArg f.e.site eb).trans eq⟩
    · rintro ⟨b,eq⟩
      exact ⟨g.site b,eq⟩
  omit := fun i => f.omit (g.colour i)
  hues := by
    intro c ne
    obtain ⟨a,ea⟩ := f.hues c ne
    obtain ⟨b,eb⟩ := Finite.surjective_of_injective g.colour.injective a
    exact ⟨b,(congrArg f.e.colour eb).trans ea⟩

end Erdos132.NineRootNormalization
#print axioms Erdos132.NineRootNormalization.reframe
#print axioms Erdos132.NineRootNormalization.precompose
