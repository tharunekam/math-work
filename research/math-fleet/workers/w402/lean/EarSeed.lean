import PathEars
import LocalDegree

namespace W402

open SimpleGraph

/-- Exterior names run in first-occurrence order. A set bit joins the ears
at the corresponding pair of consecutive path positions. -/
def earRank (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => earRank mask i + (if mask.testBit i then 0 else 1)

def earOrder (d mask : ℕ) : ℕ := d+2+earRank mask d

def earEdges (d mask : ℕ) : EdgeList :=
  namedPathEdges d ++ (List.range (d+1)).map fun i => (pathLabel d i,d+1+earRank mask i)

abbrev EarSeed {V : Type*} (G : SimpleGraph V) (a b : V) (d mask : ℕ) : Prop :=
  ∃ xs, Placement G a b xs (earOrder d mask) (earEdges d mask)

theorem ear_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d mask bound total root : ℕ} (distance : G.dist a b = d)
    (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b d mask) (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness)
    (labels : List ℕ) (within : root < total)
    (start : checkedCopy (earOrder d mask) (earEdges d mask) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨xs,placed⟩ := seed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases thing : advice i j with
  | full m c u v w z =>
    rw [thing] at pass
    exact full_neighbor_impossible G state near pass
  | ordinary w =>
    rw [thing] at pass
    cases w with
    | none => simp [localOK,metricOK] at pass
    | route route => exact route_guard_sound state distance.ge route pass
    | crowd m u v w => exact crowded_mark_impossible G state atA atB pass

end W402
