import RowCertificate

namespace W402.ShortCycleBound

open SimpleGraph

private def clockwise (a b : ℕ) : ℕ := (b + 16 - a) % 16

private def exchange (p q : ℕ) : Bool := decide (16 ≤ p ∧ q < 16)

private def firstMark (p q : ℕ) : ℕ := if exchange p q then q else p

private def secondMark (p q : ℕ) : ℕ := if exchange p q then p else q

/-- One of eight separation lengths, one inside/outside pair, or two outside marks. -/
def markingCase (p q : ℕ) : ℕ :=
  let a := firstMark p q
  let b := secondMark p q
  if a < 16 then
    if b < 16 then min (clockwise a b) (clockwise b a) else 9
  else 10

def canonicalMarks (which : ℕ) : ℕ × ℕ :=
  if which ≤ 8 then (0, which) else if which = 9 then (0, 16) else (16, 17)

def canonicalNames (n which : ℕ) : List ℕ :=
  let marks := canonicalMarks which
  marks.1 :: marks.2 :: (List.range n).filter (fun i => decide (i ≠ marks.1 ∧ i ≠ marks.2))

def namedIndex (n which j : ℕ) : ℕ := (canonicalNames n which).idxOf j

def boundedRingEdges (n which : ℕ) : EdgeList :=
  (List.range 16).map fun j => (namedIndex n which j, namedIndex n which ((j+1)%16))

def sourcePosition (n p q i : ℕ) : ℕ :=
  let which := markingCase p q
  let j := name (canonicalNames n which) 0 i
  let a := firstMark p q
  let b := secondMark p q
  if j < 16 then
    if which = 10 then j
    else if which ≤ 8 ∧ 8 < clockwise a b then (a + 16 - j) % 16 else (a+j)%16
  else if which ≤ 8 then j
  else if which = 9 then if j = 16 then b else 33 - b
  else if j = 16 then a else b

def GoodLayout (n p q : ℕ) : Prop :=
  let d := markingCase p q
  let m := sourcePosition n p q
  1 ≤ d ∧ d ≤ 10 ∧ (d = 9 → 17 ≤ n) ∧ (d = 10 → 18 ≤ n) ∧
  ((m 0 = p ∧ m 1 = q) ∨ (m 0 = q ∧ m 1 = p)) ∧
  (∀ i : Fin n, m i.val < n) ∧ (∀ i j : Fin n, m i.val = m j.val → i = j) ∧
  ∀ j : Fin 16,
    let u := namedIndex n d j.val
    let v := namedIndex n d ((j.val+1)%16)
    u < n ∧ v < n ∧ m u < 16 ∧ m v < 16 ∧
      (cycleGraph 16).Adj ⟨m u % 16, Nat.mod_lt _ (by decide)⟩ ⟨m v % 16, Nat.mod_lt _ (by decide)⟩

instance (n p q : ℕ) : Decidable (GoodLayout n p q) := by
  unfold GoodLayout
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all16 : ∀ p q : Fin 16, p ≠ q → GoodLayout 16 p.val q.val := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all17 : ∀ p q : Fin 17, p ≠ q → GoodLayout 17 p.val q.val := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all18 : ∀ p q : Fin 18, p ≠ q → GoodLayout 18 p.val q.val := by decide +kernel

theorem all_bounded_layouts {n : ℕ} (lower : 16 ≤ n) (upper : n ≤ 18)
    (p q : Fin n) (different : p ≠ q) : GoodLayout n p.val q.val := by
  have alternatives : n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases alternatives with rfl | rfl | rfl
  · exact all16 p q different
  · exact all17 p q different
  · exact all18 p q different

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.all_bounded_layouts
