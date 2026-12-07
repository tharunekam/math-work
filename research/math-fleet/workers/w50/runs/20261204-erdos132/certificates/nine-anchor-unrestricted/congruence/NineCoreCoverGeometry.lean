import NineCoreCover
import ReflectedGramSoundness
import OMAStatements.S_erdos_132

namespace Erdos132.NineCoreCover

open Finset
open scoped Classical
open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)

private def sites (c : Link) (h : c.checked=true) : Fin 13 ↪ Fin 13 where
  toFun i := ⟨c.site i.val,(site_data c h i.isLt).1⟩
  inj' := by
    intro a b eq
    have e := congrArg Fin.val eq
    rcases lt_trichotomy a.val b.val with ab | same | ba
    · exact False.elim ((site_data c h b.isLt).2 a.val ab e)
    · exact Fin.ext same
    · exact False.elim ((site_data c h a.isLt).2 b.val ba e.symm)

private def colours (c : Link) (h : c.checked=true) : Fin c.palette ↪ Fin 7 where
  toFun i := ⟨c.tag i.val,(tag_data c h i.isLt).1⟩
  inj' := by
    intro a b eq
    have e := congrArg Fin.val eq
    rcases lt_trichotomy a.val b.val with ab | same | ba
    · exact False.elim ((tag_data c h b.isLt).2 a.val ab e)
    · exact Fin.ext same
    · exact False.elim ((tag_data c h a.isLt).2 b.val ba e.symm)

/-- The literal finite subword packet constructs the reordering and its
squared-length palette inside any Euclidean realization of the 13-site word. -/
theorem realize_subword (c : Link) [NeZero c.palette] (h : c.checked=true)
    (f : Fin 13 ↪ Plane) (x : Fin 7 ↪ ℝ)
    (real : ∀ a b : Fin 13,a≠b → sqDist (f a) (f b)=x (colour (k:=7) c.modelWord a b)) :
    ∃ g : Fin 13 ↪ Plane,∃ y : Fin c.palette ↪ ℝ,univ.map g=univ.map f ∧
      (∀ i : Fin c.palette,∃ j : Fin 7,y i=x j) ∧
      ∀ i j : Fin 9,i<j → sqDist (g (Fin.castAdd 4 i)) (g (Fin.castAdd 4 j))=
        y (colour (k:=c.palette) c.coreWord i j) := by
  classical
  let e := sites c h
  let g := e.trans f
  let y := (colours c h).trans x
  refine ⟨g,y,?_,fun i => ⟨colours c h i,rfl⟩,?_⟩
  · ext p
    constructor
    · intro member
      obtain ⟨i,_,eq⟩ := mem_map.mp member
      exact mem_map.mpr ⟨e i,mem_univ _,eq⟩
    · intro member
      obtain ⟨i,_,eq⟩ := mem_map.mp member
      obtain ⟨j,hj⟩ := (Finite.surjective_of_injective e.injective) i
      exact mem_map.mpr ⟨j,mem_univ _,(congrArg f hj).trans eq⟩
  · intro i j lt
    have ne : Fin.castAdd 4 i≠Fin.castAdd 4 j := by
      intro eq
      exact lt.ne (Fin.ext (congrArg Fin.val eq))
    have hh := real (e (Fin.castAdd 4 i)) (e (Fin.castAdd 4 j)) (e.injective.ne ne)
    change sqDist (f (e (Fin.castAdd 4 i))) (f (e (Fin.castAdd 4 j)))=_
    rw [hh]
    apply congrArg x
    apply Fin.ext
    obtain ⟨lower,same⟩ := restriction c h lt j.isLt
    change edge 13 c.modelWord (c.site i.val) (c.site j.val)%7=
      c.tag (edge 9 c.coreWord i.val j.val%c.palette)
    rw [same,Nat.mod_eq_of_lt lower,Nat.mod_eq_of_lt (tag_data c h lower).1]

/-- A canonical rare-distance result on the nine-core hypothesis immediately
applies to the whole reindexed thirteen-site set. -/
theorem transfer_three (c : Link) [NeZero c.palette] (h : c.checked=true)
    (caseProof : ∀ (g : Fin 13 ↪ Plane) (y : Fin c.palette ↪ ℝ),
      (∀ i,0<y i) →
      (∀ i j : Fin 9,i<j → sqDist (g (Fin.castAdd 4 i)) (g (Fin.castAdd 4 j))=
        y (colour (k:=c.palette) c.coreWord i j)) →
      (((univ.map g).offDiag).image fun e => dist e.1 e.2).card≤7 →
      3≤(rareDistances (univ.map g)).card)
    (f : Fin 13 ↪ Plane) (x : Fin 7 ↪ ℝ) (pos : ∀ j,0<x j)
    (real : ∀ a b : Fin 13,a≠b → sqDist (f a) (f b)=x (colour (k:=7) c.modelWord a b))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(rareDistances (univ.map f)).card := by
  obtain ⟨g,y,sites,chosen,old⟩ := realize_subword c h f x real
  have positive (i : Fin c.palette) : 0<y i := by
    obtain ⟨j,e⟩ := chosen i
    exact e.symm ▸ pos j
  rw [←sites] at small ⊢
  exact caseProof g y positive old small

end Erdos132.NineCoreCover
#print axioms Erdos132.NineCoreCover.realize_subword
#print axioms Erdos132.NineCoreCover.transfer_three
