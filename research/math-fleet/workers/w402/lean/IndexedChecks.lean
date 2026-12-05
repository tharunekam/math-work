import NeighborLocal

namespace W402

/-- The two directions of the new edge are added to the original triangular mask. -/
def extendedMaskAdj (n mask pivot j u v : ℕ) : Bool :=
  decide ((u = pivot ∧ v = j) ∨ (u = j ∧ v = pivot)) || maskAdj n mask u v

theorem extendedMaskAdj_eq (n mask pivot j : ℕ) :
    extendedMaskAdj n mask pivot j = edgeBit ((pivot,j)::unpackEdges mask n) := by
  funext u v
  have agree : extendedMaskAdj n mask pivot j u v = true ↔
      edgeBit ((pivot,j)::unpackEdges mask n) u v = true := by
    rw [extendedMaskAdj, maskAdj_eq_edgeBit]
    simp [edgeBit, Prod.mk.injEq] <;> aesop
  cases left : extendedMaskAdj n mask pivot j u v <;>
    cases right : edgeBit ((pivot,j)::unpackEdges mask n) u v <;> simp_all

def indexedCycle (adj : ℕ → ℕ → Bool) (k i j : ℕ) (path : List ℕ) : Bool :=
  decide (path.length = 4 ∨ path.length = 8 ∨ path.length = 16) && decide path.Nodup &&
  path.all (fun u => decide (u < k)) && decide (path.IsChain (fun u v => adj u v = true)) &&
  decide (path.head? = some i) && decide (path.getLast? = some j) && adj j i

def indexedCopy (adj : ℕ → ℕ → Bool) (k : ℕ) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun u => decide (u < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)

def indexedAction (db : ℕ → SearchRow) (idx k : ℕ) (adj : ℕ → ℕ → Bool) : Outcome → Bool
  | .ring i j path => indexedCycle adj k i j path
  | .copy child names => decide (child < idx) && indexedCopy adj k (db child) names
  | .previous child =>
    decide (child < idx ∧ (db child).order = k) && (db child).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && adj e.1 e.2

theorem indexedAction_eq (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) (out : Outcome) :
    indexedAction db idx k (edgeBit E) out = actionValid db idx k E out := by
  cases out <;> rfl

def indexedRoute (adj : ℕ → ℕ → Bool) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v::tail => adj u v && indexedRoute adj last v tail

theorem indexedRoute_eq (E : EdgeList) (last u : ℕ) (tail : List ℕ) :
    indexedRoute (edgeBit E) last u tail = followsTo E last u tail := by
  induction tail generalizing u with
  | nil => rfl
  | cons v tail ih => simp only [indexedRoute, followsTo, ih]

def indexedGuard (adj : ℕ → ℕ → Bool) (d k : ℕ) : LocalWitness → Bool
  | .ordinary .none => false
  | .ordinary (.route tail) => decide (tail.length < d) && indexedRoute adj 1 0 tail
  | .ordinary (.crowd mark u v w) =>
    decide (mark < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
      adj mark u && adj mark v && adj mark w
  | .full mark center u v w z =>
    decide (mark < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
      adj mark center && adj center u && adj center v && adj center w && adj center z

theorem indexedGuard_eq (E : EdgeList) (d k : ℕ) (w : LocalWitness) :
    indexedGuard (edgeBit E) d k w = localOK d k E w := by
  cases w with
  | full => rfl
  | ordinary w =>
    cases w with
    | none => rfl
    | crowd => rfl
    | route path => simp only [indexedGuard, localOK, metricOK, shortcutOK, indexedRoute_eq]

def indexedRow (db : ℕ → SearchRow) (witness : ℕ → ℕ → LocalWitness)
    (d bound i mask : ℕ) : Bool :=
  let row := db i
  let branch (j k : ℕ) :=
    let adj := extendedMaskAdj row.order mask row.pivot j
    indexedGuard adj d k (witness i j) || indexedAction db i k adj (row.action j)
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
    (List.range row.order).all (fun j => decide (j = row.pivot ∨ j ∈ row.seen) || branch j row.order) &&
    (decide (bound ≤ row.order) || branch row.order (row.order+1))

/-- The faster tests have exactly the ordinary checker's Boolean result. -/
theorem indexedRow_eq (db : ℕ → SearchRow) (witness : ℕ → ℕ → LocalWitness)
    (d bound i mask : ℕ) (graph : (db i).edges = unpackEdges mask (db i).order) :
    indexedRow db witness d bound i mask =
      guardedRowValid db (fun r j k E => localOK d k E (witness r j)) bound i := by
  simp only [indexedRow, guardedRowValid, extendedMaskAdj_eq, ← graph, indexedGuard_eq, indexedAction_eq]

end W402
