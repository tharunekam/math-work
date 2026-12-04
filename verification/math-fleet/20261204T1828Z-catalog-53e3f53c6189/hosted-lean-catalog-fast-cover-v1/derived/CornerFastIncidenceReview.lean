import CornerPrefixRowReview
import CornerSlotDecodeReview

/-!
Optional fast implementation of the incidence witness checker.
A single kernel list identity ties the arithmetic decoder to the original
catalog. Every subsequent equivalence is symbolic; the saved-row witnesses
and original physical packing valuation are unchanged.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerFastIncidenceReview

def coordinates (t : Slot) : CornerSlotDecodeReview.Coordinates :=
  (t.1.val,t.2.1.val,t.2.2.1.val,t.2.2.2.val)

def shapeOf (t : CornerSlotDecodeReview.Coordinates) : Tile :=
  vCells t.1 t.2.1 t.2.2.1 t.2.2.2

def fastShape (k : Nat) : Tile := shapeOf (CornerSlotDecodeReview.decode k)

theorem catalog_coordinates :
    CornerIncidenceReview.catalog.map coordinates =
      (List.range 1152).map CornerSlotDecodeReview.decode := by
  decide +kernel

theorem coordinates_get (i : CornerIncidenceReview.Index) :
    coordinates (CornerIncidenceReview.catalog.get i) = CornerSlotDecodeReview.decode i.val := by
  have within : i.val < 1152 := by
    simpa only [CornerIncidenceReview.catalog_length] using i.isLt
  have relation := congrArg
    (fun xs : List CornerSlotDecodeReview.Coordinates => xs[i.val]?) catalog_coordinates
  have left : CornerIncidenceReview.catalog[i.val]? =
      some (CornerIncidenceReview.catalog.get i) := by
    simpa only [List.get_eq_getElem] using
      (getElem?_pos CornerIncidenceReview.catalog i.val i.isLt)
  have right := List.getElem?_range within
  apply Option.some.inj
  simpa only [List.getElem?_map,left,right,Option.map_some] using relation

theorem shapeAt_fast (i : CornerIncidenceReview.Index) :
    CornerIncidenceReview.shapeAt i = fastShape i.val := by
  change shapeOf (coordinates (CornerIncidenceReview.catalog.get i)) =
    shapeOf (CornerSlotDecodeReview.decode i.val)
  exact congrArg shapeOf (coordinates_get i)

def fastValid : CornerIncidenceReview.Primitive → Prop
  | .cover _ => True
  | .conflict i j => i ≠ j ∧ ¬ Disjoint (fastShape i.val) (fastShape j.val)
  | .tileHole i p => CornerIncidenceReview.point p ∈ fastShape i.val

instance (q : CornerIncidenceReview.Primitive) : Decidable (fastValid q) := by
  cases q <;> unfold fastValid <;> infer_instance

theorem fastValid_iff (q : CornerIncidenceReview.Primitive) :
    fastValid q ↔ q.valid := by
  cases q <;>
    simp only [fastValid,CornerIncidenceReview.Primitive.valid,shapeAt_fast]

def fastTilesAt (cell : Cell) : List CornerIncidenceReview.Index :=
  (List.finRange CornerIncidenceReview.catalog.length).filter
    (fun i => decide (cell ∈ fastShape i.val))

def fastClause : CornerIncidenceReview.Primitive → CNF.Clause Nat
  | .cover p =>
      (fastTilesAt (CornerIncidenceReview.point p)).map
        (fun i => (CornerIncidenceReview.tileCode i,true)) ++
      [(CornerIncidenceReview.holeCode p,true)]
  | .conflict i j =>
      [(CornerIncidenceReview.tileCode i,false),(CornerIncidenceReview.tileCode j,false)]
  | .tileHole i p =>
      [(CornerIncidenceReview.tileCode i,false),(CornerIncidenceReview.holeCode p,false)]

theorem fastClause_eq (q : CornerIncidenceReview.Primitive) : fastClause q = q.clause := by
  cases q <;>
    simp only [fastClause,CornerIncidenceReview.Primitive.clause,fastTilesAt,
      CornerIncidenceReview.tilesAt,shapeAt_fast]

def fastCheck (w : Nat) (saved : CNF.Clause Nat) : Bool :=
  match CornerPrefixRowReview.decodeWitness w with
  | none => false
  | some q => decide (fastValid q) && (fastClause q).all (fun lit => saved.contains lit)

theorem fastCheck_sound {F : Family} (packing : IsPacking 35 F)
    (w : Nat) (saved : CNF.Clause Nat) (good : fastCheck w saved = true)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v) :
    saved.eval b = true := by
  cases decoded : CornerPrefixRowReview.decodeWitness w with
  | none => simp [fastCheck,decoded] at good
  | some q =>
    have accepted : (decide (fastValid q) &&
        (fastClause q).all (fun lit => saved.contains lit)) = true := by
      simpa only [fastCheck,decoded] using good
    obtain ⟨valid,included⟩ := Bool.and_eq_true_iff.mp accepted
    have physical := q.physical_extension packing
      ((fastValid_iff q).mp (of_decide_eq_true valid)) b same
    obtain ⟨lit,member,value⟩ := List.any_eq_true.mp physical
    have memberFast : lit ∈ fastClause q := by
      simpa only [fastClause_eq] using member
    have contained := List.all_eq_true.mp included lit memberFast
    exact List.any_eq_true.mpr ⟨lit,List.contains_iff_mem.mp contained,value⟩

#print axioms catalog_coordinates
#print axioms coordinates_get
#print axioms shapeAt_fast
#print axioms fastValid_iff
#print axioms fastClause_eq
#print axioms fastCheck_sound
end Packing35.CornerFastIncidenceReview
