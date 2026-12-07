import EnumGuided
namespace E19Enum
def packedKey (s : State) : Nat := s.foldl (fun z i => z*256+i) 0
private def seek (table : Array State) (k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => table.size
  | budget+1,lo,hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let z := packedKey (table[mid]?.getD [])
      if k == z then mid else if k < z then seek table k budget lo mid
      else seek table k budget (mid+1) hi
    else table.size
def findRow (table : Array State) (s : State) : Nat := seek table (packedKey s) 20 0 table.size
def imageMatches (table : Array State) (source p : List Nat) (row : Nat) : Bool :=
  permutationOK p && (table[row]? == some (orderedImage p source))
theorem imageMatches_sound {table : Array State} {s p : List Nat} {row : Nat}
    (h : imageMatches table s p row = true) :
    permutationOK p = true ∧ table[row]? = some (orderedImage p s) := by
  simpa only [imageMatches, Bool.and_eq_true, beq_iff_eq] using h
def coverStep (table : Array State) (s : State) (extra hint : Nat) : Bool :=
  let child := extra::s
  let p := guided child hint
  imageMatches table child p (findRow table (orderedImage p child))
theorem coverStep_sound {table : Array State} {s : State} {extra hint : Nat}
    (h : coverStep table s extra hint = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ table[row]? = some (orderedImage p (extra::s)) := by
  exact ⟨_, _, imageMatches_sound h⟩
def rowCheck (next : Array State) (s : State) (hint : Nat → Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun t => (used &&& pairMask t != 0) || coverStep next s t (hint t)
theorem rowCheck_sound {next : Array State} {s : State} {hint : Nat → Nat}
    (h : rowCheck next s hint = true) {t : Nat} (ht : t < 165) (valid : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hz : occupied s &&& pairMask t = 0 := by
    simpa only [allowed, ht, decide_true, Bool.true_and, beq_iff_eq] using valid
  have ha := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  apply coverStep_sound (hint := hint t)
  simpa [hz] using ha
def chunkCheck (cur next : Array State) (start len : Nat) (hint : Nat → Nat → Nat) : Bool :=
  (List.range len).all fun offset =>
    let j := start+offset
    rowCheck next (cur[j]?.getD []) (hint j)
theorem chunkCheck_sound {cur next : Array State} {start len : Nat} {hint : Nat → Nat → Nat}
    (h : chunkCheck cur next start len hint = true) {offset : Nat} (ho : offset < len)
    {s : State} (hs : cur[start+offset]? = some s) {t : Nat} (ht : t < 165)
    (hv : allowed s t = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧ next[row]? = some (orderedImage p (t::s)) := by
  have hh := List.all_eq_true.mp h offset (List.mem_range.mpr ho)
  have hr : rowCheck next s (hint (start+offset)) = true := by simpa [hs] using hh
  exact rowCheck_sound hr ht hv
end E19Enum
