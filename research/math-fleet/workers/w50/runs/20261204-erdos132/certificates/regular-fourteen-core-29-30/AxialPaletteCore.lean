import Init

namespace Erdos132.AxialPalette

/-- A quadratic residue extension in the basis 1,sqrt(nonresidue).
A field element x+y*sqrt(nonresidue) is stored as x+p*y, 0≤x,y<p. -/
structure Model where
  prime : Nat
  nonresidue : Nat
  phase : Array Nat
  old : List Nat
deriving Repr

structure Site where
  axis : Nat
  scalar : Nat
deriving Repr

namespace Model

def pack (m : Model) (x y : Nat) : Nat :=
  x%m.prime + m.prime*(y%m.prime)

def add (m : Model) (u v : Nat) : Nat :=
  m.pack (u%m.prime+v%m.prime) (u/m.prime+v/m.prime)

def sub (m : Model) (u v : Nat) : Nat :=
  m.pack (u%m.prime+m.prime-v%m.prime) (u/m.prime+m.prime-v/m.prime)

def mul (m : Model) (u v : Nat) : Nat :=
  let a := u%m.prime
  let b := u/m.prime
  let c := v%m.prime
  let d := v/m.prime
  m.pack (a*c+m.nonresidue*b*d) (a*d+b*c)

def distance (m : Model) (u v : Site) : Nat :=
  let gap := (u.axis+m.phase.size-v.axis)%m.phase.size
  let c := (m.phase[gap]?).getD 0
  m.sub (m.add (m.mul u.scalar u.scalar) (m.mul v.scalar v.scalar))
        (m.mul (m.mul u.scalar v.scalar) c)

def distances (m : Model) (points : Array Site) : Array (Array Nat) :=
  points.map fun u => points.map fun v => m.distance u v

end Model

abbrev Matrix := Array (Array Nat)
def entry (M : Matrix) (i j : Nat) : Nat := ((M[i]?.getD #[])[j]?).getD 0

def edge (old row : List Nat) (extra : Nat) (M : Matrix) (i j : Nat) : Bool :=
  let d := entry M i j
  old.contains d || row.contains d || d==extra

inductive Witness where
  | paint (colors : Array Nat)
  | split (pin : Nat) (absent present : Witness)
deriving Repr

def hue (colors : Array Nat) (i : Nat) : Nat := (colors[i]?).getD 0

def accepted (adj : Nat → Nat → Bool) : Witness → List Nat → Nat → Bool
  | .paint colors, V, k =>
      (V.all fun i => decide (hue colors i < k)) &&
      (V.all fun i => V.all fun j =>
        decide (i=j ∨ adj i j=false ∨ hue colors i ≠ hue colors j))
  | .split pin absent present, V, k =>
      decide (0<k) &&
      (accepted adj absent (V.filter fun i => decide (i≠pin)) k &&
       accepted adj present (V.filter fun i => decide (i≠pin) && adj pin i) (k-1))

structure Trial where
  extra : Nat
  witness : Witness
deriving Repr

def trialsPass (m : Model) (row : List Nat) (M : Matrix) (K : Nat) (trials : List Trial) : Bool :=
  trials.all fun t => accepted (edge m.old row t.extra M) t.witness (List.range M.size) K

structure Group where
  row : List Nat
  points : Array Site
  trials : List Trial
deriving Repr

def groupPass (m : Model) (K : Nat) (g : Group) : Bool :=
  trialsPass m g.row (m.distances g.points) K g.trials

end Erdos132.AxialPalette
