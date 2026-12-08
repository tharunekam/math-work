import Init

namespace Erdos132.MixedGridCore
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

/-- Relabelled vertices compatible with a normalized center and three neighbors. -/
structure Case where
  star : Nat
  neighbors : List Nat
  compatible : List Nat
  edgeMasks : List Nat

abbrev indices (c : Case) := List.range c.neighbors.length

def contained (small large : Nat) : Bool := small &&& large == small

def vertexCount (c : Case) (mask : Nat) : Nat :=
  (indices c).countP (fun i => mask.testBit i)

def edgeCount (c : Case) (mask : Nat) : Nat :=
  c.edgeMasks.countP (fun e => contained e mask)

/-- One parallel round of minimum-degree-two peeling. -/
def peel (c : Case) (mask : Nat) : Nat :=
  (indices c).foldl (fun next i =>
    let m := mask &&& c.neighbors[i]!
    if mask.testBit i && m &&& (m-1) != 0 then next ||| (1 <<< i) else next) 0

def peelAtMost (c : Case) : Nat → Nat → Nat
  | 0, mask => mask
  | n+1, mask =>
    let next := peel c mask
    if next == mask then mask else peelAtMost c n next

def coreExcluded (c : Case) : Bool :=
  let mask := peelAtMost c c.neighbors.length ((1 <<< c.neighbors.length)-1)
  !contained c.star mask || decide (edgeCount c mask ≤ vertexCount c mask)

def isClique (c : Case) (mask : Nat) : Bool :=
  (indices c).all (fun i => !mask.testBit i || contained mask c.compatible[i]!)

def extendMasks : List Nat → Nat → List Nat
  | [], mask => [mask]
  | i::rest, mask => extendMasks rest mask ++ extendMasks rest (mask ||| (1 <<< i))

def starExtensions (c : Case) : List Nat :=
  extendMasks ((indices c).filter fun i => !c.star.testBit i) c.star

def eightEdges (c : Case) : Bool :=
  (starExtensions c).all (fun mask => !isClique c mask || decide (edgeCount c mask ≤ 8))

theorem eightEdges_sound {c : Case} (h : eightEdges c = true)
    {mask : Nat} (hm : mask ∈ starExtensions c) (hc : isClique c mask = true) :
    edgeCount c mask ≤ 8 := by
  have bound := (List.all_eq_true.mp h) mask hm
  simpa [hc] using bound

def selectMask (test : Nat → Bool) (indices : List Nat) (mask : Nat) : Nat :=
  indices.foldl (fun m i => if test i then m ||| (1 <<< i) else m) mask

theorem selectMask_mem (test : Nat → Bool) (is : List Nat) (mask : Nat) :
    selectMask test is mask ∈ extendMasks is mask := by
  induction is generalizing mask with
  | nil => exact List.Mem.head _
  | cons i rest ih =>
    change selectMask test rest (if test i then _ else mask) ∈ _ ++ _
    apply List.mem_append.mpr
    split
    · exact Or.inr (ih _)
    · exact Or.inl (ih _)

theorem eightEdges_any_choice (c : Case) (test : Nat → Bool) (h : eightEdges c = true) :
    let mask := selectMask test ((indices c).filter fun i => !c.star.testBit i) c.star
    isClique c mask = true → edgeCount c mask ≤ 8 := by
  exact eightEdges_sound h (selectMask_mem _ _ _)

#print axioms eightEdges_any_choice
#print axioms eightEdges_sound
end Erdos132.MixedGridCore
