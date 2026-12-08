import Std

namespace PentominoSigned.DoubleCorner10

structure Charge where
  r0 : Int
  r1 : Int
  c0 : Int
  c1 : Int
  deriving DecidableEq

def plus (a b : Charge) : Charge :=
  ⟨a.r0 + b.r0, a.r1 + b.r1, a.c0 + b.c0, a.c1 + b.c1⟩

def minus (a b : Charge) : Charge :=
  ⟨a.r0 - b.r0, a.r1 - b.r1, a.c0 - b.c0, a.c1 - b.c1⟩

def sign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def component (x y k : Nat) : Int :=
  (if x % 3 = k then sign y else 0) - (if x % 3 = 2 then sign y else 0)

def point (r c : Nat) : Charge :=
  ⟨component r c 0, component r c 1, component c r 0, component c r 1⟩

def offset (hi : Bool) (x : Nat) : Nat :=
  if hi then (6 - x % 6) % 6 else x % 6

def pattern (p : Fin 4) : (Nat × Nat) × (Nat × Nat) :=
  match p.val with
  | 0 => ((0,0),(0,2))
  | 1 => ((0,0),(2,0))
  | 2 => ((0,3),(3,2))
  | _ => ((2,3),(3,0))

def corner (hiR hiC : Bool) (p : Fin 4) : Charge :=
  plus (point (offset hiR (pattern p).1.1) (offset hiC (pattern p).1.2))
       (point (offset hiR (pattern p).2.1) (offset hiC (pattern p).2.2))

def corners (a b c d : Fin 4) : Charge :=
  plus (plus (corner false false a) (corner false true b))
       (plus (corner true false c) (corner true true d))

def target : Charge := ⟨1,0,1,0⟩
private def remaining : Charge := ⟨-2,0,-2,0⟩

private abbrev Axis (m x y : Int) :=
  -m ≤ x ∧ x ≤ m ∧ -m ≤ y ∧ y ≤ m ∧ -m ≤ x-y ∧ x-y ≤ m

private abbrev Bounded (m : Int) (s : Charge) :=
  Axis m s.r0 s.r1 ∧ Axis m s.c0 s.c1

private theorem add_axis {a b c d : Int} (h : Axis 1 a b) (j : Axis 1 c d) :
    Axis 2 (a+c) (b+d) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨j1,j2,j3,j4,j5,j6⟩ := j
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem minus_plus (a b : Charge) : minus (plus a b) a = b := by
  cases a
  cases b
  dsimp [minus,plus]
  congr 1 <;> omega

/-- Corner types in northwest, northeast, southwest, southeast order. -/
abbrev Chiral (a b c d : Fin 4) :=
  (a.val=2 ∧ b.val=3 ∧ c.val=3 ∧ d.val=2) ∨
  (a.val=3 ∧ b.val=2 ∧ c.val=2 ∧ d.val=3)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem one_site : ∀ r c : Fin 6, Bounded 1 (point r.val c.val) := by decide +kernel

private theorem viable_corners : ∀ a b c d : Fin 4,
    Bounded 2 (minus target (corners a b c d)) →
    Chiral a b c d ∧ minus target (corners a b c d) = remaining := by decide +kernel

private theorem two_sites : ∀ r s u v : Fin 6,
    plus (point r.val s.val) (point u.val v.val) = remaining →
    r.val=3 ∧ s.val=3 ∧ u.val=3 ∧ v.val=3 := by decide +kernel

theorem classify (a b c d : Fin 4) (r s u v : Fin 6)
    (balance : plus (corners a b c d) (plus (point r.val s.val) (point u.val v.val)) = target) :
    Chiral a b c d ∧ r.val=3 ∧ s.val=3 ∧ u.val=3 ∧ v.val=3 := by
  have residual : minus target (corners a b c d) = plus (point r.val s.val) (point u.val v.val) := by
    rw [← balance]
    exact minus_plus _ _
  have bnd : Bounded 2 (minus target (corners a b c d)) := by
    rw [residual]
    exact ⟨add_axis (one_site r s).1 (one_site u v).1,
           add_axis (one_site r s).2 (one_site u v).2⟩
  obtain ⟨shape, rest⟩ := viable_corners a b c d bnd
  exact ⟨shape, two_sites r s u v (residual.symm.trans rest)⟩

#print axioms PentominoSigned.DoubleCorner10.classify
end PentominoSigned.DoubleCorner10
