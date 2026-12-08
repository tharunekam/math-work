import Std

namespace PentominoRowScan

abbrev Orientation := Bool × Bool

structure Band where
  current : Nat
  following : Nat
  last : Nat
  deriving DecidableEq, Repr

def orientations : List (Option Orientation) :=
  [none,some (false,false),some (false,true),some (true,false),some (true,true)]

theorem orientations_complete (choice : Option Orientation) : choice ∈ orientations := by
  cases choice with
  | none => decide
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> decide

def bitIndex (b : Bool) : Nat := if b then 2 else 0

def tile (j : Nat) (p : Orientation) : Band :=
  let thin := 2^(j+bitIndex p.2)
  let wide := 2^j ||| 2^(j+1) ||| 2^(j+2)
  if p.1 then ⟨thin,thin,wide⟩ else ⟨wide,thin,thin⟩

def free (x y : Band) : Bool :=
  (x.current &&& y.current == 0) && (x.following &&& y.following == 0) &&
  (x.last &&& y.last == 0)

def merge (x y : Band) : Band :=
  ⟨x.current ||| y.current,x.following ||| y.following,x.last ||| y.last⟩

def extend (j : Nat) (s : Band) : Option Orientation → Option Band
  | none => if s.current.testBit j then some s else none
  | some p =>
    let t := tile j p
    let u := merge s t
    if free s t && u.current.testBit j then some u else none

/-- The first uncovered transverse coordinate cannot be filled by any later
anchor. Each step clears one coordinate and retains the two later row masks. -/
def scan : Nat → Nat → Band → List Band
  | 0, _, s => [s]
  | fuel+1, j, s =>
    orientations.flatMap fun c =>
      match extend j s c with
      | none => []
      | some u => scan fuel (j+1) u

def execute (j : Nat) (s : Band) : List (Option Orientation) → Option Band
  | [] => some s
  | c::cs => (extend j s c).bind fun u => execute (j+1) u cs

/-- Any concrete list of disjoint selected anchored orientations that covers
each newly mandatory coordinate is included in the finite successor scan. -/
theorem execute_mem {choices : List (Option Orientation)} {j : Nat} {s out : Band}
    (ok : execute j s choices = some out) : out ∈ scan choices.length j s := by
  induction choices generalizing j s with
  | nil =>
    simp [execute] at ok
    subst s
    simp [scan]
  | cons c cs ih =>
    cases h : extend j s c with
    | none => simp [execute,h] at ok
    | some u =>
      have pass : execute (j+1) u cs = some out := by simpa [execute,h] using ok
      simp only [List.length_cons,scan,List.mem_flatMap]
      refine ⟨c,orientations_complete c,?_⟩
      simpa only [h] using ih pass

def input (d state holes : Nat) : Band :=
  let base := 2^(d+2)
  ⟨state/base ||| holes,state%base,0⟩

def output (d : Nat) (s : Band) := 2^(d+2)*s.following+s.last

def successors (d state holes : Nat) : List Nat :=
  if (state / 2^(d+2)) &&& holes = 0 then
    (scan d 0 (input d state holes)).map (output d)
  else []

theorem successor_mem {d state holes : Nat} {choices : List (Option Orientation)} {u : Band}
    (clear : (state / 2^(d+2)) &&& holes=0) (width : choices.length=d)
    (ok : execute 0 (input d state holes) choices=some u) :
    output d u ∈ successors d state holes := by
  unfold successors
  rw [if_pos clear]
  apply List.mem_map.mpr
  exact ⟨u,width ▸ execute_mem ok,rfl⟩

end PentominoRowScan

#print axioms PentominoRowScan.orientations_complete
#print axioms PentominoRowScan.execute_mem
#print axioms PentominoRowScan.successor_mem
