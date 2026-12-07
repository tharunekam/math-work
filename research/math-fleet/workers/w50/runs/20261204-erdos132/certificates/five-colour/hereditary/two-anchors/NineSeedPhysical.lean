import AnchorFramePhysical
import NineSeeds
import FiveColourEmbedding

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction
open Erdos132.FiveColourEmbedding (hue label_hue)

theorem frame_map_distinct {V W : Type} (f : V → W) (injective : Function.Injective f)
    (v : Frame V) (hd : v.Distinct) : (v.map f).Distinct := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hd
  exact ⟨injective.ne ab,injective.ne ac,injective.ne ad,
    injective.ne bc,injective.ne bd,injective.ne cd⟩

private def toFin (v : Frame Nat) (h : NineSeeds.valid v) : Frame (Fin 9) :=
  ⟨⟨v.a,h.1⟩,⟨v.b,h.2.1⟩,⟨v.c,h.2.2.1⟩,⟨v.d,h.2.2.2.1⟩⟩

private theorem toFin_distinct {v : Frame Nat} (h : NineSeeds.valid v) : (toFin v h).Distinct := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.2.2.2.2
  exact ⟨fun e => ab (congrArg Fin.val e),fun e => ac (congrArg Fin.val e),
    fun e => ad (congrArg Fin.val e),fun e => bc (congrArg Fin.val e),
    fun e => bd (congrArg Fin.val e),fun e => cd (congrArg Fin.val e)⟩

/-- Any embedding of one of the 57 labelled nine-site models gives actual ambient
vertices whose six edge labels normalize to one of the two required anchor words. -/
theorem physical_seed_of_model {n : Nat} {t : Colouring n 5} {w : Nat}
    (hw : w ∈ NineSeeds.words) (e : Embedding (hue (n:=9) (k:=5) w) t) :
    ∃ v : Frame (Fin n), v.Distinct ∧ admissible (shape (label t) v) := by
  obtain ⟨v,hv,hs⟩ := NineSeeds.exists_seed w hw
  let v' := toFin v hv
  have distinct : v'.Distinct := toFin_distinct hv
  have em (i j : Fin 9) (_ : i ≠ j) :
      NineSeeds.edge w i.val j.val = (label (hue (n:=9) (k:=5) w) i j).val := by
    rw [label_hue]
    rfl
  have middle := shape_transport (label (hue (n:=9) (k:=5) w)) (NineSeeds.edge w)
    Fin.val Fin.val (fun {_ _} eq => Fin.ext eq) em v' distinct
  have same : v'.map Fin.val = v := by cases v; rfl
  rw [same] at middle
  refine ⟨v'.map e.site,frame_map_distinct e.site e.site.injective v' distinct,?_⟩
  rw [shape_transport _ _ e.site e.colour e.colour.injective e.edges v' distinct,← middle]
  exact hs

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.physical_seed_of_model
