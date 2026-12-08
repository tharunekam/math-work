import ActualNatural

namespace Original

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.natural p.pathTree i
    let (xs,k) := p.codes n j
    (x::xs,k)

inductive Step where
  | copy (old image : Nat)
  | pivot (vertex : Nat) (routes : List Nat)
deriving DecidableEq

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then none else
    let (keep,_) := p.natural p.keepTree j
    if keep = 0 then none else some (keep-1)

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then
    let (slot,k) := p.natural p.oldTree j
    let (image,after) := p.natural p.mapTree k
    (.copy slot image, after)
  else
    let (_,k) := p.natural p.keepTree j
    if 75 ≤ op then (.pivot (op-75) [0], k)
    else if 50 ≤ op then
      let (count,h) := p.natural p.pathTree k
      let (routes,after) := p.codes count h
      (.pivot (op-50) routes, after)
    else if 26 ≤ op then
      let (route,after) := p.natural p.pathTree k
      (.pivot (op-26) [route], after)
    else (.pivot (op-2) [], k)

end Original

namespace Updated

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.natural p.pathTree i
    let (xs,k) := p.codes n j
    (x::xs,k)

inductive Step where
  | copy (old image : Nat)
  | pivot (vertex : Nat) (routes : List Nat)
deriving DecidableEq

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then none else
    let (keep,_) := p.natural p.keepTree j
    if keep = 0 then none else some (keep-1)

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then
    let (slot,k) := p.natural p.oldTree j
    let (image,after) := p.natural p.mapTree k
    (.copy slot image, after)
  else
    let (_,k) := p.natural p.keepTree j
    if 75 ≤ op then (.pivot (op-75) [0], k)
    else if 50 ≤ op then
      let (count,h) := p.natural p.pathTree k
      let (routes,after) := p.codes count h
      (.pivot (op-50) routes, after)
    else if 26 ≤ op then
      let (route,after) := p.natural p.pathTree k
      (.pivot (op-26) [route], after)
    else (.pivot (op-2) [], k)

end Updated

namespace PageWindow

def repack (a : Original.Packet) (pages : Nat → Nat) : Updated.Packet :=
  ⟨pages, a.opTree, a.oldTree, a.mapTree, a.pathTree, a.keepTree⟩

private theorem same_symbol (a : Original.Packet) (p : Nat → Nat) (h : ∀ i, p i = flip 9 (a.page i))
    (tree fuel offset node : Nat) :
    a.symbol tree fuel offset node = (repack a p).symbol tree fuel offset node :=
  symbol_exact a (repack a p) h tree fuel offset node

private theorem same_nat (a : Original.Packet) (p : Nat → Nat) (h : ∀ i, p i = flip 9 (a.page i))
    (tree offset : Nat) : a.natural tree offset = (repack a p).natural tree offset :=
  natural_exact a (repack a p) h tree offset

theorem same_codes (a : Original.Packet) (p : Nat → Nat) (h : ∀ i, p i = flip 9 (a.page i))
    (count offset : Nat) : a.codes count offset = (repack a p).codes count offset := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih =>
    simp only [Original.Packet.codes, Updated.Packet.codes, same_nat a p h, ih]
    rfl

theorem same_destination (a : Original.Packet) (p : Nat → Nat) (h : ∀ i, p i = flip 9 (a.page i))
    (position offset : Nat) :
    a.destination position offset = (repack a p).destination position offset := by
  simp only [Original.Packet.destination, Updated.Packet.destination, same_symbol a p h, same_nat a p h]
  rfl

def convert : Original.Step → Updated.Step
  | .copy x y => .copy x y
  | .pivot x ys => .pivot x ys

theorem same_step (a : Original.Packet) (p : Nat → Nat) (h : ∀ i, p i = flip 9 (a.page i))
    (position offset : Nat) :
    ((a.step position offset).1 |> convert, (a.step position offset).2) =
      (repack a p).step position offset := by
  simp only [Original.Packet.step, Updated.Packet.step, same_symbol a p h,
    same_nat a p h, same_codes a p h]
  have opTree : (repack a p).opTree = a.opTree := rfl
  have oldTree : (repack a p).oldTree = a.oldTree := rfl
  have mapTree : (repack a p).mapTree = a.mapTree := rfl
  have keepTree : (repack a p).keepTree = a.keepTree := rfl
  have pathTree : (repack a p).pathTree = a.pathTree := rfl
  simp only [opTree, oldTree, mapTree, keepTree, pathTree]
  generalize (repack a p).symbol a.opTree 32 offset 0 = record
  obtain ⟨op, rest⟩ := record
  dsimp only
  by_cases copy : op=23
  · simp only [if_pos copy] <;> rfl
  · simp only [if_neg copy]
    by_cases large : 75 ≤ op
    · simp only [if_pos large] <;> rfl
    · simp only [if_neg large]
      by_cases many : 50 ≤ op
      · simp only [if_pos many] <;> rfl
      · simp only [if_neg many]
        by_cases one : 26 ≤ op <;> simp only [one, if_true, if_false] <;> rfl

end PageWindow

#print axioms PageWindow.same_destination
#print axioms PageWindow.same_step
