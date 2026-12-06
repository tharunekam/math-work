import DualPrismCertificate
import NoTwoIncidenceCNF

/-! The horizontal and mixed faces of the five-cube, indexed by the
signed-coordinate pairs and base edges of the dual-prism certificate. -/

namespace MathFleet.W58.DualPrismGraph

open NoTwoIncidenceCNF DualPrismCertificate

def dual (c : Fin 24) : Nat × Nat := dualPairs[c.val]!

def horizontal (c : Fin 24) (upper : Bool) : Square :=
  let t := dual c
  let axes := (List.range 4).filter (fun i => movesIn i t)
  let pos (u : Nat) := if u % 2 = 1 then 2^(u/2) else 0
  ⟨axes[0]!, axes[1]!, pos t.1 + pos t.2 + (if upper then 16 else 0)⟩

def wall (e : Nat × Nat) : Square := ⟨e.2, 4, e.1⟩

def number (q : Square) : Nat := (squares 5).idxOf q

def boundaryEdge (c : Fin 24) (j : Fin 4) : Nat × Nat :=
  let q := horizontal c false
  match j.val with
  | 0 => (q.base, q.first)
  | 1 => (q.base, q.second)
  | 2 => (q.base + 2^q.first, q.second)
  | _ => (q.base + 2^q.second, q.first)

def side (j : Fin 4) : Fin 6 := ⟨j.val + 2, by omega⟩

def prismFace (c : Fin 24) (j : Fin 6) : Nat :=
  if h : j.val < 2 then number (horizontal c (j.val == 1))
  else number (wall (boundaryEdge c ⟨j.val - 2, by omega⟩))

def prismEndpoints (c : Fin 24) : List (Nat × Nat) :=
  squareEndpoints (horizontal c false) ++ squareEndpoints (horizontal c true) ++
    (corners (horizontal c false)).map (fun v => (v, v+16))

def slots (j : Fin 6) : List Nat :=
  match j.val with
  | 0 => [0,1,2,3]
  | 1 => [4,5,6,7]
  | 2 => [0,8,9,4]
  | 3 => [1,8,10,5]
  | 4 => [2,9,11,6]
  | _ => [3,10,11,7]

def cornerSite (e : Nat × Nat) (upper far : Bool) : Nat :=
  e.1 + (if far then 2^e.2 else 0) + (if upper then 16 else 0)

def OnSide (u f : Nat) : Prop :=
  let q := squareAt 5 f
  u/2 ≠ q.first ∧ u/2 ≠ q.second ∧ fixedAt q.base u = true

def Moves (f i : Nat) : Prop :=
  i = (squareAt 5 f).first ∨ i = (squareAt 5 f).second

instance (u f : Nat) : Decidable (OnSide u f) := by
  unfold OnSide
  infer_instance

instance (f i : Nat) : Decidable (Moves f i) := by
  unfold Moves
  infer_instance

/-- A common moving direction for the empty faces in each of the eight
four-dimensional side facets. This is the separate four-cube input. -/
def SideCommon (H : SimpleGraph (Cube 5)) : Prop :=
  ∀ u : Fin 8, ∃ i : Fin 5, ∀ f : Nat, f < (squares 5).length →
    OnSide u.val f → graphEmpty H f = true → Moves f i.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chart_faces :
    ∀ (c : Fin 24) (j : Fin 6), prismFace c j < (squares 5).length ∧
      squareEndpoints (squareAt 5 (prismFace c j)) =
        (slots j).map (fun i => (prismEndpoints c)[i]!) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chart_walls :
    ∀ (c : Fin 24) (j : Fin 4),
      let e := boundaryEdge c j
      let f := number (wall e)
      prismFace c (side j) = f ∧ f < (squares 5).length ∧
      squareAt 5 f = wall e ∧ e ∈ baseEdges ∧
      (fixedAt e.1 (dual c).1 && fixedAt e.1 (dual c).2 && movesIn e.2 (dual c)) = true ∧
      (∀ upper far : Bool, cornerSite e upper far < 32 ∧
        cornerSite e upper far ∈ corners (squareAt 5 f)) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chart_side_constraints :
    (∀ (c : Fin 24) (upper : Bool), let f := number (horizontal c upper)
      f < (squares 5).length ∧
      (∀ u : Fin 8, meets u.val (dual c) = true → OnSide u.val f) ∧
      (∀ i : Fin 5, Moves f i.val → i.val < 4 ∧ movesIn i.val (dual c) = true)) ∧
    (∀ (c : Fin 24) (j : Fin 4) (u : Fin 8), let e := boundaryEdge c j
      u.val / 2 ≠ e.2 → fixedAt e.1 u.val = true → OnSide u.val (number (wall e))) := by
  decide +kernel

def localFlags (b : Nat → Bool) (j : Fin 6) : List Bool := (slots j).map b

def localCount (b : Nat → Bool) (j : Fin 6) : Nat :=
  ((localFlags b j).map bitValue).sum

def localEmpty (b : Nat → Bool) (j : Fin 6) : Bool :=
  (localFlags b j).all fun t => !t

private theorem all_absent (bs : List Bool) :
    (bs.all fun t => !t) = true ↔ (bs.map bitValue).sum = 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [bitValue, ih]

private theorem local_empty_iff (b : Nat → Bool) (j : Fin 6) :
    localEmpty b j = true ↔ localCount b j = 0 := all_absent _

private theorem local_false (b : Nat → Bool) (j : Fin 6) (h : localCount b j ≠ 0) :
    localEmpty b j = false := by
  cases he : localEmpty b j with
  | false => rfl
  | true => exact (h ((local_empty_iff b j).mp he)).elim

/-- The two horizontal flags differ only when at least one mixed face
is empty. Each of the twelve prism edges is counted twice. -/
theorem side_empty_of_different (b : Nat → Bool) (ha : ∀ j, Allowed (localCount b j))
    (hd : localEmpty b 0 ≠ localEmpty b 1) :
    ∃ j : Fin 4, localEmpty b (side j) = true := by
  by_contra hn
  have hw (j : Fin 4) : localCount b (side j) = 1 ∨ localCount b (side j) = 3 := by
    rcases ha (side j) with h | h | h
    · exact (hn ⟨j, (local_empty_iff b _).mpr h⟩).elim
    · exact Or.inl h
    · exact Or.inr h
  have hw2 : localCount b 2 = 1 ∨ localCount b 2 = 3 := hw 0
  have hw3 : localCount b 3 = 1 ∨ localCount b 3 = 3 := hw 1
  have hw4 : localCount b 4 = 1 ∨ localCount b 4 = 3 := hw 2
  have hw5 : localCount b 5 = 1 ∨ localCount b 5 = 3 := hw 3
  have hboth : ¬ (localCount b 0 = 0 ∧ localCount b 1 = 0) := by
    rintro ⟨h, k⟩
    exact hd (((local_empty_iff b 0).mpr h).trans ((local_empty_iff b 1).mpr k).symm)
  have hneither : ¬ (localCount b 0 ≠ 0 ∧ localCount b 1 ≠ 0) := by
    rintro ⟨h, k⟩
    exact hd ((local_false b 0 h).trans (local_false b 1 k).symm)
  have he : localCount b 0 + localCount b 1 + localCount b 2 +
      localCount b 3 + localCount b 4 + localCount b 5 =
      2 * (([0,1,2,3,4,5,6,7,8,9,10,11] : List Nat).map (fun i => bitValue (b i))).sum := by
    simp [localCount, localFlags, slots]
    omega
  have h0 := ha 0
  have h1 := ha 1
  unfold Allowed at h0 h1
  omega

noncomputable def present (H : SimpleGraph (Cube 5)) (p : Nat × Nat) : Bool := by
  classical
  exact decide (H.Adj (vertex 5 p.1) (vertex 5 p.2))

noncomputable def localEdges (H : SimpleGraph (Cube 5)) (c : Fin 24) (i : Nat) : Bool :=
  present H (prismEndpoints c)[i]!

theorem graph_flags_eq (H : SimpleGraph (Cube 5)) (c : Fin 24) (j : Fin 6) :
    graphFlags H (prismFace c j) = localFlags (localEdges H c) j := by
  change (squareEndpoints (squareAt 5 (prismFace c j))).map (present H) = _
  rw [(chart_faces c j).2]
  change ((slots j).map (fun i => (prismEndpoints c)[i]!)).map (present H) =
    (slots j).map ((present H) ∘ (fun i => (prismEndpoints c)[i]!))
  rw [List.map_map]

theorem actual_empty_side (H : SimpleGraph (Cube 5)) (hH : GraphAllowed H)
    (c : Fin 24) (hd : graphEmpty H (number (horizontal c false)) ≠
      graphEmpty H (number (horizontal c true))) :
    ∃ j : Fin 4, graphEmpty H (number (wall (boundaryEdge c j))) = true := by
  have hg (j : Fin 6) : localEmpty (localEdges H c) j = graphEmpty H (prismFace c j) := by
    unfold localEmpty graphEmpty
    rw [graph_flags_eq]
  have hl (j : Fin 6) : Allowed (localCount (localEdges H c) j) := by
    have hf := hH _ (chart_faces c j).1
    simpa only [graph_flags_eq, localCount] using hf
  have hd' : localEmpty (localEdges H c) 0 ≠ localEmpty (localEdges H c) 1 := by
    rw [hg, hg]
    exact hd
  obtain ⟨j, hj⟩ := side_empty_of_different _ hl hd'
  exact ⟨j, by rwa [hg, (chart_walls c j).1] at hj⟩

/-- Actual horizontal empty incidences at a five-cube vertex. -/
noncomputable def horizontalIncidence (H : SimpleGraph (Cube 5)) (x : Nat) : Finset Nat :=
  (graphEmptyIncidence H x).filter fun f => (squareAt 5 f).second < 4

private theorem horizontal_capacity (H : SimpleGraph (Cube 5)) (hi : GraphIncidenceAtMostTwo H)
    (c : Fin 24) (j : Fin 4) (upper far : Bool)
    (hw : graphEmpty H (number (wall (boundaryEdge c j))) = true) :
    (horizontalIncidence H (cornerSite (boundaryEdge c j) upper far)).card ≤ 1 := by
  let e := boundaryEdge c j
  let f := number (wall e)
  let v := cornerSite e upper far
  have hchart := chart_walls c j
  obtain ⟨_, hf, hface, _, _, hc⟩ := hchart
  obtain ⟨hv, hvc⟩ := hc upper far
  have hin : f ∈ graphEmptyIncidence H v :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hvc, hw⟩
  have hout : f ∉ horizontalIncidence H v := by
    intro h
    have hlt := (Finset.mem_filter.mp h).2
    change (squareAt 5 (number (wall (boundaryEdge c j)))).second < 4 at hlt
    rw [hface] at hlt
    exact (Nat.lt_irrefl 4) hlt
  have hs : insert f (horizontalIncidence H v) ⊆ graphEmptyIncidence H v := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y
      exact hin
    · exact (Finset.mem_filter.mp h).1
  have hcard := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hout] at hcard
  have hbound := hi v hv
  change (horizontalIncidence H v).card ≤ 1
  omega

/-- For each signed side facet, all of its empty horizontal faces in
both layers admit the same base direction. -/
theorem side_admits_common_axis (H : SimpleGraph (Cube 5)) (hs : SideCommon H)
    (u : Fin 8) : ∃ i : Fin 4, ∀ (c : Fin 24) (upper : Bool),
      meets u.val (dual c) = true → graphEmpty H (number (horizontal c upper)) = true →
      movesIn i.val (dual c) = true := by
  obtain ⟨a, ha⟩ := hs u
  by_cases hx : ∃ (c : Fin 24) (upper : Bool),
      meets u.val (dual c) = true ∧ graphEmpty H (number (horizontal c upper)) = true
  · obtain ⟨c, upper, hm, he⟩ := hx
    have ht := chart_side_constraints.1 c upper
    have hlt := (ht.2.2 a (ha _ ht.1 (ht.2.1 u hm) he)).1
    refine ⟨⟨a.val, hlt⟩, ?_⟩
    intro k layer hk hke
    have hh := chart_side_constraints.1 k layer
    exact (hh.2.2 a (ha _ hh.1 (hh.2.1 u hk) hke)).2
  · refine ⟨0, ?_⟩
    intro c upper hm he
    exact (hx ⟨c, upper, hm, he⟩).elim

/-- A mixed empty face forces its base axis into every applicable
side-facet intersection of horizontal moving axes. -/
private theorem wall_permitted (H : SimpleGraph (Cube 5)) (hs : SideCommon H)
    (c : Fin 24) (j : Fin 4) (hw : graphEmpty H (number (wall (boundaryEdge c j))) = true) :
    ∀ (u : Fin 8) (k : Fin 24) (upper : Bool),
      u.val / 2 ≠ (boundaryEdge c j).2 → fixedAt (boundaryEdge c j).1 u.val = true →
      meets u.val (dual k) = true → graphEmpty H (number (horizontal k upper)) = true →
      movesIn (boundaryEdge c j).2 (dual k) = true := by
  intro u k upper hu hfix hm he
  obtain ⟨i, hi⟩ := hs u
  have hh := chart_side_constraints.1 k upper
  have hmv := hh.2.2 i (hi _ hh.1 (hh.2.1 u hm) he)
  have hwc := chart_walls c j
  have haxis := hi _ hwc.2.1 (chart_side_constraints.2 c j u hu hfix) hw
  unfold Moves at haxis
  rw [hwc.2.2.1] at haxis
  rcases haxis with hbase | htop
  · change i.val = (boundaryEdge c j).2 at hbase
    simpa only [hbase] using hmv.2
  · have hlt := hmv.1
    change i.val = 4 at htop
    omega

/-- The prism half of the dual-profile compatibility test, with the
witnessed side furnished by the actual graph and both eligibility checks. -/
theorem admissible_empty_wall (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (hs : SideCommon H) (c : Fin 24)
    (hd : graphEmpty H (number (horizontal c false)) ≠ graphEmpty H (number (horizontal c true))) :
    ∃ e ∈ baseEdges,
      (fixedAt e.1 (dual c).1 && fixedAt e.1 (dual c).2 && movesIn e.2 (dual c)) = true ∧
      graphEmpty H (number (wall e)) = true ∧
      (∀ upper far : Bool, (horizontalIncidence H (cornerSite e upper far)).card ≤ 1) ∧
      (∀ (u : Fin 8) (k : Fin 24) (upper : Bool),
        u.val / 2 ≠ e.2 → fixedAt e.1 u.val = true → meets u.val (dual k) = true →
        graphEmpty H (number (horizontal k upper)) = true → movesIn e.2 (dual k) = true) := by
  obtain ⟨j, hj⟩ := actual_empty_side H ha c hd
  obtain ⟨_, _, _, hbase, hboundary, _⟩ := chart_walls c j
  exact ⟨boundaryEdge c j, hbase, hboundary, hj, (fun upper far => horizontal_capacity H hi c j upper far hj),
    wall_permitted H hs c j hj⟩

#print axioms actual_empty_side
#print axioms side_admits_common_axis
#print axioms admissible_empty_wall

end MathFleet.W58.DualPrismGraph
