import CountDelete

namespace W402.LongestPath.Adaptive

structure SmallGraph where
  rows : List Nat
  marks : Nat

def SmallGraph.row (g : SmallGraph) (u : Nat) : Nat := g.rows[u]?.getD 0

def SmallGraph.degrees (g : SmallGraph) : List Nat := g.rows.map (countBits 21)

def SmallGraph.signature (g : SmallGraph) (degrees : List Nat) (u : Nat) : Nat :=
  (List.range g.rows.length).foldl (fun acc v =>
    if (g.row u).testBit v then
      let d := degrees[v]?.getD 0
      let flags := (if 1 ≤ d then 1 else 0) + (if 2 ≤ d then 32 else 0) +
        (if 3 ≤ d then 1024 else 0) + (if 4 ≤ d then 32768 else 0) +
        (if g.marks.testBit v then 1048576 else 0)
      acc + flags
    else acc) 0

def fits (lower upper : Nat) : Bool :=
  (List.range 5).all fun k => decide ((lower >>> (5*k)) % 32 ≤ (upper >>> (5*k)) % 32)

private def nthBit : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, mask, rank, offset =>
    if mask % 2 = 1 then
      if rank = 0 then offset else nthBit fuel (mask/2) (rank-1) (offset+1)
    else nthBit fuel (mask/2) rank (offset+1)


namespace Original

abbrev SmallGraph := W402.LongestPath.Adaptive.SmallGraph

structure Domain where
  vertex : Nat
  degree : Nat
  mask : Nat

def SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=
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
    ⟨i, degree, mask⟩

private def narrower (a b : Domain) : Domain :=
  let m := countBits 21 a.mask
  let n := countBits 21 b.mask
  if n < m ∨ (n = m ∧ a.degree < b.degree) then b else a

def assignMap (s t : SmallGraph) : Nat → List Domain → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _+1, [], _, acc => acc
  | fuel+1, a::as, code, acc =>
    let chosen := as.foldl narrower a
    let width := countBits 21 chosen.mask
    let j := nthBit 21 chosen.mask (code%width) 0
    let targets := (a::as).filterMap fun d =>
      if d.vertex = chosen.vertex then none else
        let available := d.mask - (if d.mask.testBit j then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        some {d with mask := neighbors}
    assignMap s t fuel targets (code/width) (acc ||| (j <<< (5*chosen.vertex)))

def imageWord (s t : SmallGraph) (order code : Nat) : Nat :=
  assignMap s t 21 (s.domains t order) (code-2) 0

end Original

namespace Cached

abbrev SmallGraph := W402.LongestPath.Adaptive.SmallGraph

structure Domain where
  vertex : Nat
  degree : Nat
  mask : Nat
  width : Nat

def SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=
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

private def narrower (a b : Domain) : Domain :=
  if b.width < a.width ∨ (b.width = a.width ∧ a.degree < b.degree) then b else a

def assignMap (s t : SmallGraph) : Nat → List Domain → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _+1, [], _, acc => acc
  | fuel+1, a::as, code, acc =>
    let chosen := as.foldl narrower a
    let width := chosen.width
    let j := nthBit 21 chosen.mask (code%width) 0
    let targets := (a::as).filterMap fun d =>
      if d.vertex = chosen.vertex then none else
        let occupied := d.mask.testBit j
        let available := d.mask - (if occupied then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        let width := if neighbors = available then d.width - (if occupied then 1 else 0)
          else countBits 21 neighbors
        some {d with mask := neighbors, width := width}
    assignMap s t fuel targets (code/width) (acc ||| (j <<< (5*chosen.vertex)))

def imageWord (s t : SmallGraph) (order code : Nat) : Nat :=
  assignMap s t 21 (s.domains t order) (code-2) 0

end Cached

def pack (d : Original.Domain) : Cached.Domain :=
  ⟨d.vertex, d.degree, d.mask, countBits 21 d.mask⟩

def erase (d : Cached.Domain) : Original.Domain := ⟨d.vertex, d.degree, d.mask⟩

private theorem narrower_pack (a b : Original.Domain) :
    Cached.narrower (pack a) (pack b) = pack (Original.narrower a b) := by
  by_cases h : countBits 21 b.mask < countBits 21 a.mask ∨
      (countBits 21 b.mask = countBits 21 a.mask ∧ a.degree < b.degree) <;>
    simp [Cached.narrower, Original.narrower, pack, h]

private theorem choose_pack (xs : List Original.Domain) (a : Original.Domain) :
    (xs.map pack).foldl Cached.narrower (pack a) = pack (xs.foldl Original.narrower a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, narrower_pack, ih]

private def advanceOld (s t : SmallGraph) (chosen : Original.Domain) (j : Nat)
    (d : Original.Domain) : Option Original.Domain :=
  if d.vertex = chosen.vertex then none else
        let available := d.mask - (if d.mask.testBit j then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        some {d with mask := neighbors}

private def advanceNew (s t : SmallGraph) (chosen : Cached.Domain) (j : Nat)
    (d : Cached.Domain) : Option Cached.Domain :=
  if d.vertex = chosen.vertex then none else
        let occupied := d.mask.testBit j
        let available := d.mask - (if occupied then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        let width := if neighbors = available then d.width - (if occupied then 1 else 0)
          else countBits 21 neighbors
        some {d with mask := neighbors, width := width}

private theorem advance_pack (s t : SmallGraph) (a d : Original.Domain) (j : Nat) (cap : d.mask < 2^21) :
    advanceNew s t (pack a) j (pack d) = (advanceOld s t a j d).map pack := by
  let take := d.mask.testBit j
  let av := d.mask - (if take then 2^j else 0)
  let nb := if (s.row a.vertex).testBit d.vertex then av &&& t.row j else av
  by_cases chosen : d.vertex = a.vertex
  · simp [advanceOld, advanceNew, pack, chosen]
  · have absent : (pack d).vertex ≠ (pack a).vertex := chosen
    simp only [advanceNew, advanceOld, if_neg absent, if_neg chosen, Option.map_some]
    change some (Cached.Domain.mk d.vertex d.degree nb
        (if nb = av then countBits 21 d.mask - (if take then 1 else 0) else countBits 21 nb)) =
      some (Cached.Domain.mk d.vertex d.degree nb (countBits 21 nb))
    by_cases same : nb = av
    · rw [if_pos same, same]
      have card := countBits_delete 21 d.mask j cap
      change countBits 21 av = countBits 21 d.mask - (if take then 1 else 0) at card
      rw [card]
    · rw [if_neg same]

private theorem advance_bound (s t : SmallGraph) (a d e : Original.Domain) (j : Nat)
    (cap : d.mask < 2^21) (h : advanceOld s t a j d = some e) : e.mask < 2^21 := by
  unfold advanceOld at h
  split at h
  · contradiction
  · injection h with eq
    subst e
    dsimp
    split
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.sub_le ..) cap)
    · exact Nat.lt_of_le_of_lt (Nat.sub_le ..) cap

private theorem targets_pack (s t : SmallGraph) (a : Original.Domain) (xs : List Original.Domain)
    (j : Nat) (cap : ∀ d ∈ xs, d.mask < 2^21) :
    (xs.map pack).filterMap (advanceNew s t (pack a) j) =
      (xs.filterMap (advanceOld s t a j)).map pack := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := advance_pack s t a d j (cap d (by simp))
    have tail := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, hd]
    cases h : advanceOld s t a j d <;> simp [tail]

theorem assign_pack (s t : SmallGraph) (fuel : Nat) (xs : List Original.Domain) (code acc : Nat)
    (cap : ∀ d ∈ xs, d.mask < 2^21) :
    Cached.assignMap s t fuel (xs.map pack) code acc = Original.assignMap s t fuel xs code acc := by
  induction fuel generalizing xs code acc with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons a ds =>
      let chosen := ds.foldl Original.narrower a
      let width := countBits 21 chosen.mask
      let j := nthBit 21 chosen.mask (code%width) 0
      rw [List.map_cons, Cached.assignMap, Original.assignMap, choose_pack]
      change Cached.assignMap s t fuel
          (((a::ds).map pack).filterMap (advanceNew s t (pack chosen) j)) _ _ =
        Original.assignMap s t fuel ((a::ds).filterMap (advanceOld s t chosen j)) _ _
      rw [targets_pack s t chosen _ j cap]
      apply ih
      intro d hd
      obtain ⟨old, member, found⟩ := List.mem_filterMap.mp hd
      exact advance_bound s t chosen old d j (cap old member) found

theorem assign_cached (s t : SmallGraph) (fuel : Nat) (xs : List Cached.Domain) (code acc : Nat)
    (bounded : ∀ d ∈ xs, d.mask < 2^21) (valid : ∀ d ∈ xs, d.width = countBits 21 d.mask) :
    Cached.assignMap s t fuel xs code acc = Original.assignMap s t fuel (xs.map erase) code acc := by
  have restore : (xs.map erase).map pack = xs := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.cons.injEq]
      constructor
      · have hd := valid d (by simp)
        cases d
        simp_all [erase, pack]
      · exact ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
          (fun x hx => valid x (List.mem_cons_of_mem _ hx))
  calc
    _ = Cached.assignMap s t fuel ((xs.map erase).map pack) code acc :=
      congrArg (fun l => Cached.assignMap s t fuel l code acc) restore.symm
    _ = _ := by
      apply assign_pack
      intro d hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      exact bounded z hz

private theorem mask_fold_bound (p : Nat → Bool) (xs : List Nat) (a : Nat)
    (indices : ∀ j ∈ xs, j < 21) (small : a < 2^21) :
    xs.foldl (fun acc j => if p j then acc ||| 2^j else acc) a < 2^21 := by
  induction xs generalizing a with
  | nil => exact small
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih _ (fun j hj => indices j (List.mem_cons_of_mem _ hj))
    split
    · exact Nat.or_lt_two_pow small (Nat.pow_lt_pow_right (by decide) (indices x (by simp)))
    · exact small

private theorem domains_bound (s t : SmallGraph) (order : Nat) (size : t.rows.length ≤ 21) :
    ∀ d ∈ Original.SmallGraph.domains s t order, d.mask < 2^21 := by
  intro d hd
  unfold Original.SmallGraph.domains at hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  apply mask_fold_bound
  · intro j hj
    exact Nat.lt_of_lt_of_le (List.mem_range.mp hj) size
  · decide

theorem imageWord_eq (s t : SmallGraph) (order code : Nat) (size : t.rows.length ≤ 21) :
    Cached.imageWord s t order code = Original.imageWord s t order code := by
  have saved : Cached.SmallGraph.domains s t order = (Original.SmallGraph.domains s t order).map pack := by
    unfold Cached.SmallGraph.domains Original.SmallGraph.domains
    rw [List.map_map]
    rfl
  unfold Original.imageWord Cached.imageWord
  rw [saved]
  exact assign_pack s t 21 _ _ _ (domains_bound s t order size)

end W402.LongestPath.Adaptive

#print axioms W402.LongestPath.Adaptive.assign_cached
#print axioms W402.LongestPath.Adaptive.imageWord_eq
