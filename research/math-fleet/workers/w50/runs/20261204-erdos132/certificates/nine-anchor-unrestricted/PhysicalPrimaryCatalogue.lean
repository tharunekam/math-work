import PaletteEncoding
import ReflectedGramSoundness

namespace Erdos132.PhysicalPrimaryCatalogue

open Finset
open Erdos132.PatternRestriction (Colouring Embedding Realizable label)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

abbrev Key := Nat × Nat

/-- A positive catalogue covers a realizable finite colouring up to injections
of its sites and hue names. Equal finite site counts make the former a bijection. -/
def Covers (n hues : Nat) (keys : List Key) : Prop :=
  ∀ c : Colouring n hues, Realizable c →
    ∃ key ∈ keys, ∃ inst : NeZero key.1,
      Nonempty (Embedding (fun i j : Fin n => @colour n key.1 inst key.2 i j) c)

/-- Only the equality relation on distinct-site squared distances is prescribed.
The real coordinates and the positive distances themselves can vary. -/
def Measured {n k : Nat} [NeZero k] {B : Finset Plane} (q : Fin n ≃ B) (word : Nat) : Prop :=
  ∀ i j a b : Fin n, i<j → a<b →
    (sqDist (q i).val (q j).val = sqDist (q a).val (q b).val ↔
      colour (k:=k) word i j = colour (k:=k) word a b)

theorem locate {n hues : Nat} {keys : List Key} (cover : Covers n hues keys)
    (positive : 0<hues) {A : Finset Plane} (size : A.card=n)
    (few : (A.offDiag.image (fun e => dist e.1 e.2)).card≤hues) :
    ∃ key ∈ keys, ∃ inst : NeZero key.1, ∃ q : Fin n ≃ A,
      @Measured n key.1 inst A q key.2 := by
  classical
  obtain ⟨p,x,c,hx,edge,_⟩ := Erdos132.PaletteEncoding.exists_encoding A size positive few
  have live : Realizable c := ⟨fun i => (p i).val,x,
    Subtype.val_injective.comp p.injective,hx,edge⟩
  obtain ⟨key,member,instance_,⟨emb⟩⟩ := cover c live
  letI : NeZero key.1 := instance_
  let order : Fin n ≃ Fin n :=
    Equiv.ofBijective emb.site (Finite.injective_iff_bijective.mp emb.site.injective)
  let q := order.trans p
  let value (h : Fin key.1) := x (emb.colour h)
  have injective : Function.Injective value := hx.comp emb.colour.injective
  have actual (i j : Fin n) (ij : i<j) :
      sqDist (q i).val (q j).val = value (colour (k:=key.1) key.2 i j) := by
    have d := Erdos132.PatternSoundness.realizes_table (fun z => (p z).val) c x edge
      (emb.site i) (emb.site j)
    change sqDist (p (emb.site i)).val (p (emb.site j)).val =
      (if emb.site i=emb.site j then 0 else x (label c (emb.site i) (emb.site j))) at d
    rw [if_neg (emb.site.injective.ne ij.ne),emb.edges i j ij.ne] at d
    change sqDist (p (emb.site i)).val (p (emb.site j)).val =
      x (emb.colour (colour (k:=key.1) key.2 i j))
    simpa only [label,min_eq_left ij.le,max_eq_right ij.le] using d
  refine ⟨key,member,instance_,q,?_⟩
  intro i j a b ij ab
  rw [actual i j ij,actual a b ab]
  exact ⟨fun h => injective h,congrArg value⟩

end Erdos132.PhysicalPrimaryCatalogue

#print axioms Erdos132.PhysicalPrimaryCatalogue.locate
