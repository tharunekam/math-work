import DualPrismStars
import FourFacetGeometry

/-! Coordinate charts for the ten four-dimensional facets of Q5. -/

namespace MathFleet.W58.FourFacetGraph

open NoTwoIncidenceCNF DualPrismCertificate DualPrismGraph DualPrismMask DualPrismRelative

noncomputable def flags (H : SimpleGraph (Cube 5)) (upper : Bool) (f : Fin 24) : Bool :=
  graphEmpty H (number (horizontal f upper))

def edgePair (upper : Bool) (e : Fin 32) : Nat × Nat :=
  (cornerSite (base e) upper false, cornerSite (base e) upper true)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem boundary_chart : ∀ (upper : Bool) (f : Fin 24),
    let es := squareEndpoints (squareAt 5 (number (horizontal f upper)))
    (∀ e : Fin 32, FourFacetGeometry.onBoundary f e = true → edgePair upper e ∈ es) ∧
    (∀ p ∈ es, ∃ e : Fin 32, FourFacetGeometry.onBoundary f e = true ∧ edgePair upper e = p) := by
  decide +kernel

private theorem empty_by_edges (H : SimpleGraph (Cube 5)) (f : Nat) :
    graphEmpty H f = true ↔ ∀ p ∈ squareEndpoints (squareAt 5 f), !(present H p) = true := by
  change (((squareEndpoints (squareAt 5 f)).map (present H)).all fun b => !b) = true ↔ _
  rw [List.all_map, List.all_eq_true]

/-- Face parity and the corner cap are inherited by the horizontal layer.
For boundary closure, every edge of the proposed square lies on an
actual empty square of the graph. -/
theorem valid_layer (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (upper : Bool) :
    FourFacetGeometry.Valid (flags H upper) := by
  constructor
  · intro u
    change Even (DualPrismLayer.star H upper u).card
    rcases DualPrismStars.zero_or_two H ha hi upper u with h | h
    · rw [h]
      exact ⟨0, rfl⟩
    · rw [h]
      exact ⟨1, rfl⟩
  · intro v
    exact DualPrismLayer.corner_card H hi upper v
  · intro f h
    apply (empty_by_edges H _).mpr
    intro p hp
    obtain ⟨e, hef, he⟩ := (boundary_chart upper f).2 p hp
    obtain ⟨g, hg, heg⟩ := h e hef
    have hge := (empty_by_edges H _).mp hg
    exact he ▸ hge _ ((boundary_chart upper g).1 e heg)

theorem common_horizontal (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (upper : Bool) : LayerCommon H upper :=
  FourFacetGeometry.common_axis _ (valid_layer H ha hi upper)

def order (a : Fin 5) : List Nat := ((List.range 5).filter fun i => i != a.val) ++ [a.val]
def forward (a : Fin 5) (i : Nat) : Nat := (order a)[i]!
def backward (a : Fin 5) (i : Nat) : Nat := (order a).idxOf i

def recode (p : Nat → Nat) (x : Nat) : Nat :=
  ((List.range 5).map fun i => if x.testBit i then 2^(p i) else 0).sum

def reface (p : Nat → Nat) (f : Nat) : Nat :=
  let q := squareAt 5 f
  number ⟨min (p q.first) (p q.second), max (p q.first) (p q.second), recode p q.base⟩

def sendFace (a : Fin 5) : Nat → Nat := reface (forward a)

def moveVertex (a : Fin 5) (x : Cube 5) : Cube 5 :=
  fun i => x ⟨backward a i.val % 5, Nat.mod_lt _ (by decide)⟩

def movePair (a : Fin 5) (p : Nat × Nat) : Nat × Nat :=
  (recode (forward a) p.1, recode (forward a) p.2)

def pull (a : Fin 5) (H : SimpleGraph (Cube 5)) : SimpleGraph (Cube 5) :=
  SimpleGraph.comap (moveVertex a) H

private theorem face_total : (squares 5).length = 80 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem vertex_chart : ∀ (a : Fin 5) (x : Fin 32),
    moveVertex a (vertex 5 x.val) = vertex 5 (recode (forward a) x.val) ∧
    recode (forward a) x.val < 2^5 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem face_chart : ∀ (a : Fin 5) (k : Fin 80),
    let f := k.val
    let tf := sendFace a f
    tf < (squares 5).length ∧ reface (backward a) tf = f ∧
    ((squareEndpoints (squareAt 5 f)).map (movePair a)).Perm
      (squareEndpoints (squareAt 5 tf)) ∧
    (∀ p ∈ squareEndpoints (squareAt 5 f), p.1 < 32 ∧ p.2 < 32) ∧
    (∀ x ∈ corners (squareAt 5 f), recode (forward a) x ∈ corners (squareAt 5 tf)) := by
  decide +kernel

private theorem flags_perm (a : Fin 5) (H : SimpleGraph (Cube 5)) (k : Fin 80) :
    (graphFlags (pull a H) k.val).Perm (graphFlags H (sendFace a k.val)) := by
  obtain ⟨_, _, hp, hends, _⟩ := face_chart a k
  have eqFlags : graphFlags (pull a H) k.val =
      (((squareEndpoints (squareAt 5 k.val)).map (movePair a)).map (present H)) := by
    change (squareEndpoints (squareAt 5 k.val)).map (present (pull a H)) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro p he
    obtain ⟨hl, hr⟩ := hends p he
    classical
    change decide (H.Adj (moveVertex a (vertex 5 p.1)) (moveVertex a (vertex 5 p.2))) =
      decide (H.Adj (vertex 5 (recode (forward a) p.1)) (vertex 5 (recode (forward a) p.2)))
    rw [(vertex_chart a ⟨p.1, hl⟩).1, (vertex_chart a ⟨p.2, hr⟩).1]
  rw [eqFlags]
  exact hp.map (present H)

theorem pull_empty (a : Fin 5) (H : SimpleGraph (Cube 5)) (f : Nat)
    (hf : f < (squares 5).length) :
    graphEmpty (pull a H) f = graphEmpty H (sendFace a f) := by
  have hb : f < 80 := by rwa [face_total] at hf
  exact (flags_perm a H ⟨f, hb⟩).all_eq

theorem pull_allowed (a : Fin 5) (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H) :
    GraphAllowed (pull a H) := by
  intro f hf
  have hb : f < 80 := by rwa [face_total] at hf
  let k : Fin 80 := ⟨f, hb⟩
  have hsum := ((flags_perm a H k).map bitValue).sum_nat
  change Allowed ((graphFlags (pull a H) k.val).map bitValue).sum
  rw [hsum]
  exact ha _ (face_chart a k).1

theorem pull_incidence (a : Fin 5) (H : SimpleGraph (Cube 5))
    (hi : GraphIncidenceAtMostTwo H) : GraphIncidenceAtMostTwo (pull a H) := by
  intro x hx
  have hbound (f : Nat) (hf : f ∈ graphEmptyIncidence (pull a H) x) : f < 80 := by
    rw [← face_total]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  have hle : (graphEmptyIncidence (pull a H) x).card ≤
      (graphEmptyIncidence H (recode (forward a) x)).card := by
    apply Finset.card_le_card_of_injOn (sendFace a)
    · intro f hf
      let k : Fin 80 := ⟨f, hbound f hf⟩
      obtain ⟨hfr, hcorner, hempty⟩ := Finset.mem_filter.mp hf
      obtain ⟨hnum, _, _, _, hcorners⟩ := face_chart a k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnum, hcorners x hcorner,
        (pull_empty a H f (Finset.mem_range.mp hfr)).symm.trans hempty⟩
    · intro f hf g hg he
      have hf' := (face_chart a ⟨f, hbound f hf⟩).2.1
      have hg' := (face_chart a ⟨g, hbound g hg⟩).2.1
      exact hf'.symm.trans ((congrArg (reface (backward a)) he).trans hg')
  exact hle.trans (hi _ (vertex_chart a ⟨x, hx⟩).2)

def sideAxis (u : Fin 8) : Fin 5 := ⟨u.val / 2, by omega⟩
def sideBit (u : Fin 8) : Bool := u.val % 2 == 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem side_chart :
    (∀ (u : Fin 8) (k : Fin 80), OnSide u.val k.val → ∃ c : Fin 24,
      sendFace (sideAxis u) (number (horizontal c (sideBit u))) = k.val) ∧
    (∀ (u : Fin 8) (c : Fin 24) (i : Fin 4), movesIn i.val (dual c) = true →
      Moves (sendFace (sideAxis u) (number (horizontal c (sideBit u)))) (forward (sideAxis u) i.val)) ∧
    (∀ (u : Fin 8) (i : Fin 4), forward (sideAxis u) i.val < 5) ∧
    (∀ (c : Fin 24) (upper : Bool), number (horizontal c upper) < (squares 5).length) := by
  decide +kernel

/-- Every coordinate facet of Q5 inherits the four-cube classification. -/
theorem common_sides (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) : SideCommon H := by
  intro u
  let a := sideAxis u
  let upper := sideBit u
  obtain ⟨i, hh⟩ := common_horizontal (pull a H) (pull_allowed a H ha)
    (pull_incidence a H hi) upper
  refine ⟨⟨forward a i.val, side_chart.2.2.1 u i⟩, ?_⟩
  intro f hf hu he
  have hb : f < 80 := by rwa [face_total] at hf
  obtain ⟨c, hc⟩ := side_chart.1 u ⟨f, hb⟩ hu
  have hE : graphEmpty (pull a H) (number (horizontal c upper)) = true := by
    rw [pull_empty a H _ (side_chart.2.2.2 c upper), hc]
    exact he
  have hd := side_chart.2.1 u c i (hh c hE)
  rwa [hc] at hd

/-- A Q5 graph with all face sizes in 0,1,3 and at most two incident
empty squares at each vertex cannot have these two separated, disjoint
empty squares. The squares have moving directions 01 and 23. -/
theorem normalized_q5 (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H)
    (hl : graphEmpty H (number ⟨0,1,0⟩) = true)
    (hu : graphEmpty H (number ⟨2,3,16⟩) = true) : False :=
  DualPrismStars.normalized_disjoint_impossible H ha hi (common_sides H ha hi)
    (common_horizontal H ha hi false) (common_horizontal H ha hi true) hl hu

#print axioms valid_layer
#print axioms pull_incidence
#print axioms common_sides
#print axioms normalized_q5

end MathFleet.W58.FourFacetGraph
