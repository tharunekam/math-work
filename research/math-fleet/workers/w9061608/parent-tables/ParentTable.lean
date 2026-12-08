import LocalRules

/-! A topologically ordered table of local graph refutations. Every referenced
    row must be strictly earlier, and every child board is reconstructed. -/
namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable

deriving instance DecidableEq for PackedBoard

inductive Move where
  | reuse (prior word : Nat)
  | pivot (vertex : Nat) (paths : List (List Nat)) (children : List Nat)

def checkRow (n : Nat) (board : Nat → PackedBoard) (i : Nat) : Move → Bool
  | .reuse j word =>
      decide (j < i) && ((board j).included (board i) ||
        (board j).positiveEmbedding (board i) (coordinate word))
  | .pivot u paths children =>
      if inside : u < (board i).size then
        let pivot : Fin (board i).size := ⟨u,inside⟩
        decide ((board i).diagram.marked u = false ∧ ((board i).diagram.knownRow pivot).card < 3) &&
          (children.all (fun j => decide (j < i)) &&
            decide ((board i).fastChildren n pivot (fronts n u paths) = children.map board))
      else false

private theorem all_mapped {n : Nat} (board : Nat → PackedBoard) (children : List Nat)
    (each : ∀ j ∈ children, Excluded n (board j)) : AllExcluded n (children.map board) := by
  induction children with
  | nil => trivial
  | cons j js ih =>
    exact ⟨each j (by simp), ih (fun k hk => each k (List.mem_cons_of_mem _ hk))⟩

theorem row_sound (n : Nat) (board : Nat → PackedBoard) (i : Nat) (move : Move)
    (valid : checkRow n board i move = true)
    (previous : ∀ j, j < i → Excluded n (board j)) : Excluded n (board i) := by
  cases move with
  | reuse j word =>
    obtain ⟨lt, maps⟩ := Bool.and_eq_true_iff.mp valid
    exact copy n _ _ word maps (previous j (of_decide_eq_true lt))
  | pivot u paths children =>
    by_cases inside : u < (board i).size
    · simp only [checkRow, dif_pos inside, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
      obtain ⟨eligible, earlier, equal⟩ := valid
      apply split n (board i) ⟨u,inside⟩ paths eligible (children.map board) equal
      apply all_mapped
      intro j mem
      exact previous j (of_decide_eq_true (List.all_eq_true.mp earlier j mem))
    · simp [checkRow,inside] at valid

theorem table_sound (n count : Nat) (board : Nat → PackedBoard) (move : Nat → Move)
    (checked : ∀ i, i < count → checkRow n board i (move i) = true) :
    ∀ i, i < count → Excluded n (board i) := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro k ih bound
  exact row_sound n board k (move k) (checked k bound)
    (fun j earlier => ih j earlier (earlier.trans bound))

def pageRead (pages : Nat → Nat) (i : Nat) : Nat :=
  let page := pages (i/64)
  let width := page % 128
  (page >>> (7+width*(i%64))) % (2^width)

def extend (board : PackedBoard) (u target : Nat) : PackedBoard :=
  if target = 0 then ⟨board.size, board.edges, board.marks ||| (1 <<< u)⟩
  else
    let v := target-1
    ⟨max board.size (v+1), board.edges ||| (1 <<< (22*u+v)) ||| (1 <<< (22*v+u)), board.marks⟩

def recover (base : PackedBoard) (parent operation : Nat → Nat) : Nat → Nat → PackedBoard
  | 0, _ => base
  | fuel+1, i =>
      let key := parent i
      if key = 0 then base else
      let j := i + key/32
      extend (recover base parent operation fuel j) (((operation j) >>> 1) % 32) (key % 32)

def unpackSiblings (size : Nat → Nat) (start : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, cursor, acc =>
      if cursor ≤ start then acc else
      let child := cursor-1
      unpackSiblings size start fuel (cursor-size child) (child::acc)

def walkWord : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, prev, up, code =>
      if code ≤ 1 then 0 else
      if code % 2 = 0 then
        let v := if up then prev+1 else prev-1
        v ||| ((walkWord fuel v up (code >>> 1)) <<< 5)
      else if code % 4 = 1 then
        let v := if up then prev-1 else prev+1
        v ||| ((walkWord fuel v (!up) (code >>> 2)) <<< 5)
      else
        let v := (code >>> 2) % 32
        v ||| ((walkWord fuel v up (code >>> 7)) <<< 5)

def expandWord (packed : Nat) : Nat :=
  if packed % 2 = 0 then packed >>> 1 else walkWord 21 0 true (packed >>> 1)

def pathList (n width : Nat) (word : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | fuel+1, code =>
      if code = 0 then [] else
      let w := word (code%(2^width)-1)
      ((List.range n).map (coordinate w)) :: pathList n width word fuel (code >>> width)

def readMove (n width : Nat) (word size : Nat → Nat) (i op : Nat) : Move :=
  let body := op >>> 1
  if op % 2 = 1 then .reuse (i-(body >>> width)) (word (body % (2^width)))
  else .pivot (body % 32) (pathList n width word n (body >>> 5))
    (unpackSiblings size (i+1-size i) (n+2) i [])

def Span (test : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i = true

def chunk (test : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun d => test (start+d))

theorem chunk_sound (test : Nat → Bool) (start count : Nat) (valid : chunk test start count = true) :
    Span test start (start+count) := by
  intro i lo hi
  have dist : i-start < count := by omega
  have result := List.all_eq_true.mp valid (i-start) (List.mem_range.mpr dist)
  have index : start+(i-start) = i := by omega
  change test (start+(i-start)) = true at result
  simpa only [index] using result

theorem join {test : Nat → Bool} {lo mid hi : Nat}
    (a : Span test lo mid) (b : Span test mid hi) : Span test lo hi := by
  intro i lower upper
  by_cases cut : i < mid
  · exact a i lower cut
  · exact b i (Nat.le_of_not_lt cut) upper

end W402.LongestPath.Fixed.LocalCertificate.ParentTable
