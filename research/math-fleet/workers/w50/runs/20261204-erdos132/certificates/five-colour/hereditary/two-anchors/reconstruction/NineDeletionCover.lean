import AnchorLocalSeparation
import TenHereditaryCoverage
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction (Colouring Embedding label)
open Erdos132.FiveHereditary (FramedBy pull inclusion)
open Erdos132.FiveColourEmbedding (hue)

def modelAt (words : List Nat) (w : {w : Nat // w ∈ words}) : Fin 9 → Fin 9 → Fin 5 :=
  label (hue (n:=9) (k:=5) w.val)

private def witness {m n : Nat} {g : Colouring m 5} {c : Colouring n 5}
    (e : Embedding g c) : Relabelling (label g) (label c) :=
  ⟨e.site,e.colour,e.site.injective,e.colour.injective,e.edges⟩

/-- Any six marked sites lie in a nine-site subconfiguration as soon as the ambient
configuration contains at least nine sites. This includes the eleven- and twelve-site cases. -/
theorem covered_by_nine_subsets {n : Nat} (hn : 9 ≤ n) (words : List Nat) (c : Colouring n 5)
    (cards : ∀ s : Fin 9 ↪ Fin n, FramedBy words (pull s c)) :
    SixCovered (modelAt words) (label c) := by
  classical
  intro v x y _ _ _
  obtain ⟨a,b,d,f⟩ := v
  let mark : Fin 6 → Fin n := ![a,b,d,f,x,y]
  let marked := Finset.univ.image mark
  have size : marked.card ≤ 6 := by
    simpa only [marked,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=Finset.univ) (f:=mark))
  have enough : 9 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨B,markedB,_,cardB⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ marked) (show marked.card ≤ 9 by omega) enough
  let idx : B ≃ Fin 9 := Finset.equivFinOfCardEq cardB
  let site : Fin 9 ↪ Fin n :=
    ⟨fun i => (idx.symm i).val,fun _ _ h => idx.symm.injective (Subtype.ext h)⟩
  obtain ⟨w,hw,⟨e⟩⟩ := cards site
  let full := (inclusion site c).comp e
  have contains (i : Fin 6) : mark i ∈ B :=
    markedB (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have represent (t : Fin n) (ht : t ∈ B) : ∃ k : Fin 9, full.site k = t := by
    obtain ⟨k,hk⟩ := Finite.surjective_of_injective e.site.injective (idx ⟨t,ht⟩)
    refine ⟨k,?_⟩
    change (idx.symm (e.site k)).val = t
    rw [hk,idx.symm_apply_apply]
  obtain ⟨ia,ha⟩ := represent a (contains 0)
  obtain ⟨ib,hb⟩ := represent b (contains 1)
  obtain ⟨id,hd⟩ := represent d (contains 2)
  obtain ⟨if_,hf⟩ := represent f (contains 3)
  obtain ⟨ix,hx⟩ := represent x (contains 4)
  obtain ⟨iy,hy⟩ := represent y (contains 5)
  refine ⟨⟨w,hw⟩,witness full,⟨ia,ib,id,if_⟩,ix,iy,?_,hx,hy⟩
  change Frame.mk (full.site ia) (full.site ib) (full.site id) (full.site if_) =
    Frame.mk a b d f
  rw [ha,hb,hd,hf]

theorem covered_by_nine_deletions (words : List Nat) (c : Colouring 10 5)
    (cards : ∀ s : Fin 9 ↪ Fin 10, FramedBy words (pull s c)) :
    SixCovered (modelAt words) (label c) := covered_by_nine_subsets (by decide) words c cards

theorem separated_from_nine (words : List Nat) (c : Colouring 10 5)
    (cards : ∀ s : Fin 9 ↪ Fin 10, FramedBy words (pull s c))
    (models : ∀ w, Separated (modelAt words w)) : Separated (label c) :=
  separated_of_local (modelAt words) (label c) models (covered_by_nine_deletions words c cards)

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.covered_by_nine_deletions
#print axioms Erdos132.FiveColourAnchor.separated_from_nine
