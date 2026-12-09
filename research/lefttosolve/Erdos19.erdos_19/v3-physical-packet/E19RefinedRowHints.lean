import E19RowOrderHints

namespace E19RefinedRowHints
open E19ProceduralCensus E19LayerWitness E19Unordered E19PaletteTransport

private def get (xs : List Nat) (i : Nat) := (xs[i]?).getD 0

/-- Neighbor-label tokens end in a comma or at end of string; old color
tokens end in a colon. These differ at the decimal prefixes 1, 10, 11. -/
private def neighborDigit (a : Nat) :=
  if a < 2 then a else if a < 10 then a+2 else a-8

private def baseDigit (a : Nat) :=
  if a = 0 then 0 else if a < 10 then a+2 else a-9

private def profile (old : Nat) (neighbors : List Nat) : Nat :=
  let sorted := neighbors.mergeSort (fun a b => decide (a ≤ b))
  let digits := sorted.foldl (fun soFar k => 16*soFar + neighborDigit k + 1) (baseDigit old)
  digits * 16^(12 - neighbors.length)

private def rank (profiles : List Nat) : List Nat :=
  let values := (profiles.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  profiles.map values.idxOf

private def colored (parts : List (List Nat)) (self neighbors : List Nat) : List Nat :=
  rank (List.zipWith (fun old part => profile old (part.map (get neighbors))) self parts)

private def refine (rowSites siteRows : List (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0,rowColors,_ => rowColors
  | fuel+1,rowColors,siteColors =>
    let nextRows := colored rowSites rowColors siteColors
    if fuel = 0 then nextRows else
      refine rowSites siteRows fuel nextRows (colored siteRows siteColors nextRows)

/-- First three incidence refinements. The grouping is only a compression
heuristic and carries no assumption into the equivalence proof. -/
def groups (rows : Family) : Pool :=
  let sites := List.range (width rows)
  let indices := List.range rows.length
  let rowSites := rows.map (fun m => sites.filter m.testBit)
  let siteRows := sites.map (fun v => indices.filter (fun i => (get rows i).testBit v))
  let classes := refine rowSites siteRows 3 (List.replicate rows.length 0) (List.replicate sites.length 0)
  let labels := (classes.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  labels.map (fun c => (indices.filter (fun i => get classes i == c)).map (get rows))

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

/-- Successive tie groups consume only their actual factorial radix.
A singleton consumes no bits of the parent stream. -/
def read : Pool → Nat → Family × Nat
  | [],word => ([],word)
  | g :: gs,word =>
    let r := factorial g.length
    let rest := read gs (word/r)
    (E19RowOrderHints.unrank g.length g (word%r) ++ rest.1,rest.2)

def children (p : Family) : List Nat → Nat → Pool
  | [],_ => []
  | x :: xs,word =>
    let witness := read (groups (x :: p)) word
    child (fun _ => witness.1) p x :: children p xs witness.2

private theorem chosen {p : Family} {x : Nat} {xs : List Nat} (word : Nat) (hx : x ∈ xs) :
    ∃ q ∈ children p xs word, Equivalent 12 (x :: p) q := by
  induction xs generalizing word with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨_,List.mem_cons_self ..,child_equivalent _ _ _⟩
    · obtain ⟨q,hq,eq⟩ := ih (read (groups (a :: p)) word).2 tail
      exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

def emit (eligible : Family → List Nat) : Pool → List Nat → Pool
  | [],_ => []
  | p :: ps,words =>
    children p (eligible p) (words.headD 0) ++ emit eligible ps words.tail

def step (eligible : Family → List Nat) (parents : Pool) (words : List Nat) :=
  dedup (emit eligible parents words)

private theorem emitted (eligible : Family → List Nat) {parents : Pool} {p : Family} {x : Nat}
    (words : List Nat) (hp : p ∈ parents) (hx : x ∈ eligible p) :
    ∃ q ∈ emit eligible parents words, Equivalent 12 (x :: p) q := by
  induction parents generalizing words with
  | nil => simp at hp
  | cons first rest ih =>
    rcases List.mem_cons.mp hp with rfl | later
    · obtain ⟨q,hq,eq⟩ := chosen (words.headD 0) hx
      exact ⟨q,List.mem_append_left _ hq,eq⟩
    · obtain ⟨q,hq,eq⟩ := ih words.tail later
      exact ⟨q,List.mem_append_right _ hq,eq⟩

theorem covers (eligible : Family → List Nat) {parents : Pool} {p : Family} {x : Nat}
    (words : List Nat) (hp : p ∈ parents) (hx : x ∈ eligible p) :
    ∃ q ∈ step eligible parents words, Equivalent 12 (x :: p) q := by
  obtain ⟨q,hq,eq⟩ := emitted eligible words hp hx
  exact ⟨q,kept hq,eq⟩

end E19RefinedRowHints
#print axioms E19RefinedRowHints.covers
