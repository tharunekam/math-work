import Init

namespace W402.ColumnCheck

structure SmallGraph where
  rows : List Nat
  marks : Nat

def SmallGraph.row (g : SmallGraph) (u : Nat) : Nat := g.rows[u]?.getD 0

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, bits => if bits = 0 then 0 else 1 + countBits fuel (bits &&& (bits-1))

def SmallGraph.degrees (g : SmallGraph) : List Nat := g.rows.map (countBits 21)

def SmallGraph.signature (g : SmallGraph) (degrees : List Nat) (u : Nat) : Nat :=
  (List.range g.rows.length).foldl (fun acc v =>
    if (g.row u).testBit v then
      let d := degrees[v]?.getD 0
      let flags := (if 1 ≤ d then 1 else 0) + (if 2 ≤ d then 64 else 0) +
        (if 3 ≤ d then 4096 else 0) + (if 4 ≤ d then 262144 else 0) +
        (if g.marks.testBit v then 16777216 else 0)
      acc + flags
    else acc) 0

def fits (lower upper : Nat) : Bool :=
  decide (((upper + 0x20820820 - lower) &&& 0x20820820) = 0x20820820)

structure Domain where
  vertex : Nat
  degree : Nat
  mask : Nat
  width : Nat

def SmallGraph.scalarDomains (s t : SmallGraph) (order : Nat) : List Domain :=
  let sd := s.degrees
  let td := t.degrees
  let xs := List.range s.rows.length
  let ys := List.range t.rows.length
  let ss := xs.map (s.signature sd)
  let ts := ys.map (t.signature td)
  xs.map fun i =>
    let degree := sd[i]?.getD 0
    let mask := ys.foldl (fun acc j =>
      if decide ((i < order ↔ j < order) ∧ degree ≤ td[j]?.getD 0) &&
          (!s.marks.testBit i || t.marks.testBit j) && fits (ss[i]?.getD 0) (ts[j]?.getD 0)
      then acc ||| 2^j else acc) 0
    ⟨i, degree, mask, countBits 21 mask⟩

structure Column where
  vertex : Nat
  degree : Nat
  marked : Bool
  signature : Nat
  bit : Nat

def SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=
  let sd := s.degrees
  let td := t.degrees
  let xs := List.range s.rows.length
  let ys := List.range t.rows.length
  let ss := xs.map (s.signature sd)
  let ts := ys.map (t.signature td)
  let cols : List Column := ys.map fun j =>
    ⟨j, td[j]?.getD 0, t.marks.testBit j, ts[j]?.getD 0, 2^j⟩
  xs.map fun i =>
    let degree := sd[i]?.getD 0
    let marked := s.marks.testBit i
    let sig := ss[i]?.getD 0
    let mask := cols.foldl (fun acc col =>
      if decide ((i < order ↔ col.vertex < order) ∧ degree ≤ col.degree) &&
          (!marked || col.marked) && fits sig col.signature
      then acc ||| col.bit else acc) 0
    ⟨i, degree, mask, countBits 21 mask⟩

theorem table_preserves_domains (s t : SmallGraph) (order : Nat) :
    s.domains t order = s.scalarDomains t order := by
  simp only [SmallGraph.domains, SmallGraph.scalarDomains, List.foldl_map]

end W402.ColumnCheck

#print axioms W402.ColumnCheck.table_preserves_domains
