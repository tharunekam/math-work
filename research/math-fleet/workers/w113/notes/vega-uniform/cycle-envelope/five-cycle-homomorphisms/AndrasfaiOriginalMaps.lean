import AndrasfaiEightDefect
import C00PrimitiveGuard

namespace VegaAndrasfaiMaps
open VegaC00Primitive (bit rowMask)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def record (k : Fin 27) : Nat × Nat :=
  match k.val with
  | 0 => (3583, 46293868636)
  | 1 => (3967, 48705052579)
  | 2 => (4063, 46260840648)
  | 3 => (5119, 206399798033)
  | 4 => (5887, 346690873544)
  | 5 => (6079, 346422501468)
  | 6 => (6655, 343641528119)
  | 7 => (7135, 206837412517)
  | 8 => (7163, 352735399451)
  | 9 => (7165, 353036797639)
  | 10 => (7423, 30078144931)
  | 11 => (7675, 116070314011)
  | 12 => (7678, 282421471088)
  | 13 => (7807, 48587612067)
  | 14 => (7927, 39878140331)
  | 15 => (7933, 355148691136)
  | 16 => (7999, 48368785207)
  | 17 => (8059, 117408009755)
  | 18 => (8061, 117106607815)
  | 19 => (8095, 213011927459)
  | 20 => (8123, 355014504475)
  | 21 => (8126, 39793502064)
  | 22 => (8151, 276630888605)
  | 23 => (8157, 116053800640)
  | 24 => (8175, 117410107355)
  | 25 => (8179, 512087560237)
  | _ => (8188, 355165468352)

def label (k : Fin 27) (v : Fin 13) : Fin 8 :=
  ⟨((record k).2 / 8^v.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Every listed original source support maps edge-preservingly to F3. -/
theorem edge_forward : ∀ (k : Fin 27) (i j : Fin 13),
    bit (record k).1 i.val=true → bit (record k).1 j.val=true →
    bit (rowMask i.val) j.val=true → VegaAndrasfaiEight.graph (label k i) (label k j) := by
  decide +kernel

private def deletion (i : Fin 8) : Fin 5 :=
  match i.val with
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 1 | 6 => 3 | _ => 3

def cycleEdge (i j : Fin 5) : Prop := (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val
instance : DecidableRel cycleEdge := fun i j => inferInstanceAs
  (Decidable ((i.val+1)%5=j.val ∨ (j.val+1)%5=i.val))

theorem proper_image_map : ∀ (i j : Fin 8), i≠4 → j≠4 →
    VegaAndrasfaiEight.graph i j → cycleEdge (deletion i) (deletion j) := by decide +kernel

end
end VegaAndrasfaiMaps
#print axioms VegaAndrasfaiMaps.edge_forward
#print axioms VegaAndrasfaiMaps.proper_image_map
