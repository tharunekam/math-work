import GrowthSearch

namespace W402.EdgeMinimal

private def matrixReasons (n matrix : ℕ) (x : Fin n) : Fin n → Exclusion :=
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402.BitTriangle.vertices 21 (row v)).length
  let candidates := W402.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2 ∨ 4 ≤ degree z))) then .saturated
    else match W402.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

/-- The low twenty bits select advice. The remaining bits hold a symmetric
adjacency matrix used to propose exclusions. Every exclusion still passes
the ordinary placement checker against the actual named edge list. -/
def matrixAddress (instruction matrix : ℕ) : ℕ :=
  (matrix <<< 20) ||| (instruction &&& 1048575)

private def insertMatrixEdge (matrix x y : ℕ) : ℕ :=
  matrix ||| (1 <<< (22*x+y)) ||| (1 <<< (22*y+x))

def decodeMatrixGrowth (bank : ℕ → ℕ) (n : ℕ) (_ : EdgeList) (address : ℕ) : GrowthNode n :=
  let i := address &&& 1048575
  if i = 0 then .invalid else
    let matrix := address >>> 20
    let advance := fun x y child => matrixAddress child (insertMatrixEdge matrix x y)
    let word := bank i
    let tag := word % 8
    let data := word / 8
    if tag = 1 then .terminal (.deletion (data &&& 2097151) ((data >>> 21) &&& 2097151))
    else
      let x := data % 32
      let y := (data / 32) % 32
      if hx : x < n then
        let v : Fin n := ⟨x,hx⟩
        let why := matrixReasons n matrix v
        if tag = 0 then
          if hy : y < n then .terminal (.high v ⟨y,hy⟩) else .invalid
        else if tag = 2 then .terminal (.shortage v why)
        else if tag = 3 then
          if hy : y < n then .known ⟨v,⟨y,hy⟩,why⟩ (advance x y (data >>> 10)) else .invalid
        else if tag = 4 then .grow v why (advance x n (data >>> 5))
        else if tag = 5 then .named v why (fun w => advance x w.val (growthChild data w.val))
        else if tag = 6 then .branch v why (fun w => advance x w.val (growthChild data w.val))
          (advance x n (growthChild data n))
        else .invalid
      else .invalid

/-- The caller supplies the original adjacency matrix and pivot. They guide the
search only. The correctness theorem also applies to inaccurate hints. -/
def initialMatrixAddress (program : ℕ → ℕ → ℕ) (matrix pivot : ℕ → ℕ) (i j : ℕ) : ℕ :=
  let instruction := program i j
  if instruction = 0 then 0 else
    matrixAddress instruction (insertMatrixEdge (matrix i) (pivot i) j)

end W402.EdgeMinimal

namespace Erdos64BoundedCycles

open SimpleGraph

def matrixGrowthGuard (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel bound i j k : ℕ) (E : EdgeList) : Bool :=
  W402.EdgeMinimal.growthOK bound (W402.EdgeMinimal.decodeMatrixGrowth bank) fuel k (program i j) E

theorem matrixGrowthGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (ok : matrixGrowthGuard program bank fuel bound i j k E = true) : Dyadic G := by
  let q : W402.Placement G a b xs k E := ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  exact W402.EdgeMinimal.growth_tree_sound G q floor ordinary atA atB near independent cap smaller
    (W402.EdgeMinimal.decodeMatrixGrowth bank) fuel (program i j) ok

theorem matrix_growth_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => matrixGrowthGuard program bank fuel bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (matrixGrowthGuard_sound G state floor ordinary atA atB near independent cap smaller program bank fuel removed)
  · cases thing : advice i j with
    | full m c u v w z =>
      rw [thing] at pass
      exact full_neighbor_impossible G state near pass
    | ordinary w =>
      rw [thing] at pass
      cases w with
      | none => simp [localOK,metricOK] at pass
      | route route => exact route_guard_sound state distance.ge route pass
      | crowd m u v w => exact crowded_mark_impossible G state atA atB pass


#print axioms matrixGrowthGuard_sound
#print axioms matrix_growth_search_conclude

end Erdos64BoundedCycles
