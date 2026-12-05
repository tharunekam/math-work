import RoutedPlanes
import ScalarOffsets

namespace Green14Parallel

def laneFlag (w l : Nat) (p : Plane) : Bool := readLane p.yes w l 0

def makePlanes (w rows : Nat) (data : List (Nat × Nat)) : List Plane :=
  data.map (fun d => routePlane d.1 d.2 w rows)

def inputOffset (l : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | d::ds => (if d.2.testBit l then d.1 else 0) + inputOffset l ds

theorem laneFlag_of_mask (w l rows k mask : Nat) (lane : l<w) (pos : 0<rows)
    (bound : mask<2^w) : laneFlag w l (routePlane k mask w rows) = mask.testBit l := by
  change readLane (repeatRows mask w rows) w l 0 = _
  rw [repeatRows_read _ _ _ _ _ lane bound]
  simp [pos]

theorem routes_made (w l rows : Nat) (data : List (Nat × Nat)) (lane : l<w)
    (pos : 0<rows) (bounded : ∀ d ∈ data, d.2<2^w) :
    ∀ p ∈ makePlanes w rows data, p.Routes w l rows (laneFlag w l p) := by
  intro p member
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp member
  subst p
  rw [laneFlag_of_mask _ _ _ _ _ lane pos (bounded d hd)]
  exact routePlane_spec _ _ _ _ _ lane (bounded d hd)

theorem offset_made (w l rows : Nat) (data : List (Nat × Nat)) (lane : l<w)
    (pos : 0<rows) (bounded : ∀ d ∈ data, d.2<2^w) :
    offset (laneFlag w l) (makePlanes w rows data) = inputOffset l data := by
  induction data with
  | nil => rfl
  | cons d ds ih =>
    have b := bounded d (by simp)
    change (if laneFlag w l (routePlane d.1 d.2 w rows) then d.1 else 0) +
      offset (laneFlag w l) (makePlanes w rows ds) = _
    rw [laneFlag_of_mask _ _ _ _ _ lane pos b, ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))]
    rfl

theorem packed_right (word w l rows q : Nat) (data : List (Nat × Nat)) (lane : l<w)
    (pos : 0<rows) (bounded : ∀ d ∈ data, d.2<2^w)
    (cut : ∀ i, rows≤i → readLane word w l i=false) :
    readLane (barrel rightStep w (makePlanes w rows data) word) w l q =
       readLane word w l (q+inputOffset l data) := by
  have routes := routes_made w l rows data lane pos bounded
  rw [barrel_ok w l rows rightStep rightScalar (laneFlag w l) (makePlanes w rows data)
       (fun p hp v j => rightStep_ok v w l rows p (laneFlag w l p) (routes p hp) j)]
  rw [rightComposition _ _ _ _ cut, offset_made _ _ _ _ lane pos bounded]

theorem packed_left (word w l rows q : Nat) (data : List (Nat × Nat)) (lane : l<w)
    (inside : q<rows) (bounded : ∀ d ∈ data, d.2<2^w) :
    readLane (barrel leftStep w (makePlanes w rows data) word) w l q =
       (if q<inputOffset l data then false else readLane word w l (q-inputOffset l data)) := by
  have pos : 0<rows := by omega
  have routes := routes_made w l rows data lane pos bounded
  rw [barrel_ok w l rows leftStep leftScalar (laneFlag w l) (makePlanes w rows data)
       (fun p hp v j => leftStep_ok v w l rows p (laneFlag w l p) lane (routes p hp) j)]
  rw [leftComposition _ _ _ _ _ inside, offset_made _ _ _ _ lane pos bounded]

#print axioms packed_right
#print axioms packed_left
end Green14Parallel
