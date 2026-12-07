import NineSeparationAll
import NineSeedPhysical
import NineDeletionCover

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction (label)
open Erdos132.FiveColourEmbedding (hue label_hue)
open Erdos132.FiveHereditary (FramedBy pull)

private theorem val_outside (v : Frame (Fin 9)) (a : Fin 9) (h : v.Avoids a) :
    (v.map Fin.val).Avoids a.val := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  exact ⟨fun eq => ha (Fin.ext eq),fun eq => hb (Fin.ext eq),
    fun eq => hc (Fin.ext eq),fun eq => hd (Fin.ext eq)⟩

/-- The finite separation certificates concern precisely the labelled five-hue
charts that are embedded into physical nine-point deletion tables. -/
theorem nine_models_separated (w : Nat) (hw : w ∈ NineSeeds.words) :
    Separated (label (hue (n:=9) (k:=5) w)) := by
  let g := label (hue (n:=9) (k:=5) w)
  have raw (i j : Fin 9) : NineSeeds.edge w i.val j.val = (g i j).val := by
    unfold g
    rw [label_hue]
    rfl
  intro v distinct good x y xout yout equal
  let vf := v.map Fin.val
  have vfValid : NineSeeds.valid vf :=
    ⟨v.a.isLt,v.b.isLt,v.c.isLt,v.d.isLt,frame_map_distinct Fin.val Fin.val_injective v distinct⟩
  have transport := shape_transport g (NineSeeds.edge w) Fin.val Fin.val Fin.val_injective
    (fun i j _ => raw i j) v distinct
  have vfgood : admissible (shape (NineSeeds.edge w) vf) := by
    change admissible (shape (NineSeeds.edge w) (v.map Fin.val))
    rw [transport]
    exact good
  have impossible (a b : Fin 9) (lt : a.val<b.val) (ao : v.Avoids a) (bo : v.Avoids b)
      (seq : signature g v a = signature g v b) : False := by
    obtain ⟨ea,eb,ec,ed⟩ := signature_colours g v good a b seq
    have transfer (z : Fin 9) (h : g a z = g b z) :
        NineSeeds.edge w a.val z.val = NineSeeds.edge w b.val z.val :=
      (raw a z).trans ((congrArg Fin.val h).trans (raw b z).symm)
    apply NineSeparation.all_separated hw a.val b.val a.isLt b.isLt lt vf vfValid
      (val_outside v a ao) (val_outside v b bo) vfgood
    intro z hz
    simp only [NineSeparation.vertices,vf,Frame.map,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h
    · rw [h]; exact transfer v.a ea
    · rw [h]; exact transfer v.b eb
    · rw [h]; exact transfer v.c ec
    · rw [h]; exact transfer v.d ed
  apply Fin.ext
  rcases lt_trichotomy x.val y.val with lt|eq|gt
  · exact False.elim (impossible x y lt xout yout equal)
  · exact eq
  · exact False.elim (impossible y x gt yout xout equal.symm)

/-- Universal ten-site consequence of the exact nine-site model classification.
An admissible four-anchor frame has six pairwise distinguishable exterior sites. -/
theorem exterior_separated {c : Erdos132.PatternRestriction.Colouring 10 5}
    (cards : ∀ s : Fin 9 ↪ Fin 10, FramedBy NineSeeds.words (pull s c)) :
    Separated (label c) :=
  separated_from_nine NineSeeds.words c cards
    (fun w => nine_models_separated w.val w.property)

/-- At every ambient size (including eleven and twelve), nine-point catalogue coverage
alone forces injective four-distance profiles for the two atlas anchors. -/
theorem all_sizes_from_nine {n : Nat} (hn : 9≤n) (c : Erdos132.PatternRestriction.Colouring n 5)
    (geometry : Erdos132.PatternRestriction.Realizable c)
    (nine : Erdos132.FiveHereditary.Covers 9 NineSeeds.words) : Separated (label c) := by
  have cards (s : Fin 9 ↪ Fin n) : FramedBy NineSeeds.words (pull s c) :=
    nine (pull s c) (Erdos132.PatternRestriction.restrict_realization
      (Erdos132.FiveHereditary.inclusion s c) geometry)
  exact separated_of_local (modelAt NineSeeds.words) (label c)
    (fun w => nine_models_separated w.val w.property) (covered_by_nine_subsets hn NineSeeds.words c cards)

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.nine_models_separated
#print axioms Erdos132.FiveColourAnchor.exterior_separated
#print axioms Erdos132.FiveColourAnchor.all_sizes_from_nine
