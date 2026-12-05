import SaturatedLocal

namespace W402

/-- Direct adjacency lookup in the triangular bit field used by unpackEdges. -/
def maskAdj (n mask u v : ℕ) : Bool :=
  if u < v then decide (v < n) && mask.testBit (triangularIndex v u)
  else if v < u then decide (u < n) && mask.testBit (triangularIndex u v)
  else false

def maskNeighborhoods (n mask : ℕ) : Array (List ℕ) :=
  ((List.range n).map fun u => (List.range n).filter (maskAdj n mask u)).toArray

/-- Every triangular bit appears exactly at its canonical descending pair. -/
theorem mem_unpackEdges {mask n u v : ℕ} :
    (u,v) ∈ unpackEdges mask n ↔ u < n ∧ v < u ∧ mask.testBit (triangularIndex u v) = true := by
  constructor
  · intro mem
    obtain ⟨outer, range, found⟩ := List.mem_flatMap.mp mem
    obtain ⟨inner, filtered, eq⟩ := List.mem_map.mp found
    cases eq
    obtain ⟨position, bit⟩ := List.mem_filter.mp filtered
    exact ⟨List.mem_range.mp range, List.mem_range.mp position, bit⟩
  · rintro ⟨bound, lower, bit⟩
    exact List.mem_flatMap.mpr ⟨u, List.mem_range.mpr bound,
      List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr lower, bit⟩, rfl⟩⟩

theorem maskAdj_eq_edgeBit (n mask u v : ℕ) :
    maskAdj n mask u v = edgeBit (unpackEdges mask n) u v := by
  have same : maskAdj n mask u v = true ↔ edgeBit (unpackEdges mask n) u v = true := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [maskAdj, edgeBit, mem_unpackEdges, h, Nat.not_lt_of_ge h.le]
    · simp [maskAdj, edgeBit, mem_unpackEdges]
    · simp [maskAdj, edgeBit, mem_unpackEdges, h, Nat.not_lt_of_ge h.le]
  cases left : maskAdj n mask u v <;> cases right : edgeBit (unpackEdges mask n) u v <;> simp_all

theorem maskNeighborhoods_eq (n mask : ℕ) :
    maskNeighborhoods n mask = rowNeighborhoods n (unpackEdges mask n) := by
  unfold maskNeighborhoods rowNeighborhoods
  have eq : maskAdj n mask = edgeBit (unpackEdges mask n) := by
    funext u v
    exact maskAdj_eq_edgeBit n mask u v
  rw [eq]

/-- Read the rank of a path among the sorted neighbors at each position. -/
def rankedNeighborPath (neighbors : ℕ → List ℕ) (last : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, reversed => reversed.reverse ++ [last]
  | steps+1, rank, u, reversed =>
    let choices := (neighbors u).filter fun v => decide (v ≠ last ∧ v ∉ reversed)
    let next := choices[rank % choices.length]?.getD 0
    rankedNeighborPath neighbors last steps (rank / choices.length) next (next::reversed)

theorem rankedNeighborPath_eq (E : EdgeList) (n last steps rank u : ℕ) (reversed : List ℕ) :
    rankedNeighborPath (fun x => (List.range n).filter (edgeBit E x)) last steps rank u reversed =
      unpackPath E n last steps rank u reversed := by
  induction steps generalizing rank u reversed with
  | zero => rfl
  | succ steps ih =>
    have choices : ((List.range n).filter (edgeBit E u)).filter (fun v => decide (v ≠ last ∧ v ∉ reversed)) =
        (List.range n).filter (fun v => decide (v ≠ last ∧ v ∉ reversed) && edgeBit E u v) := by
      simp only [List.filter_filter]
      first | rfl | simp only [Bool.and_comm]
    rw [rankedNeighborPath, unpackPath, choices]
    apply ih

def extendedNeighbors (old : ℕ → List ℕ) (u v w : ℕ) : List ℕ :=
  if w = u then insertNeighbor v (old w)
  else if w = v then insertNeighbor u (old w)
  else old w

/-- The compact row uses one prefix bit for an eight-cycle and three for each
other stored action. Witness selection can use the decoded neighbor lists. -/
def neighborResidual (idx pivot j : ℕ) (old : ℕ → List ℕ) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    let (rank, rest) := variableField (bits/2)
    ((.ring pivot j (rankedNeighborPath old j 6 rank pivot [pivot]),.ordinary .none),rest)
  else
    let payload := bits/8
    if bits%8 = 3 then
      let (rank, rest) := variableField payload
      ((.ring pivot j (rankedNeighborPath old j 14 rank pivot [pivot]),.ordinary .none),rest)
    else if bits%8 = 7 then
      let length := payload%32
      let (rank, rest) := variableField (payload/32)
      let route := rankedNeighborPath (extendedNeighbors old pivot j) 1 (length-2) rank 0 [0]
      ((.previous 0,.ordinary (.route route.tail)),rest)
    else
      let (delta, rest) := variableField payload
      let child := idx-1-delta
      if bits%8 = 5 then ((.previous child,.ordinary .none),rest)
      else
        let count := rest%32
        let changes := (rest/32)%(2^count)
        let digits := (rest/32)/(2^count)
        let names := unpackImages count 0 changes digits
        let used := (belowMask changes count).length
        ((.copy child names,.ordinary .none),digits/(2^(5*used)))

def neighborActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::neighborActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::neighborActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := neighborResidual idx pivot j (fun u => old[u]?.getD []) bits
        act::neighborActions idx pivot old seen count (j+1) rest

/-- This parser selects the same row format for the ordinary guarded checker. -/
def decodeNeighborCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let actions := neighborActions idx pivot (maskNeighborhoods n fields.1) seen
    (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,unpackEdges fields.1 n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end W402
