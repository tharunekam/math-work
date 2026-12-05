prelude
import Init.Data.Bool
import Init.Data.List.Basic
import Init.RCases
import Init.TacticsExtra

namespace MO515077.PellProjectors

inductive F4 where
  | z | o | u | v

open F4

/-- u²=u+1=v and uv=1. -/
def add : F4 → F4 → F4
  | z,a | a,z => a
  | o,o | u,u | v,v => z
  | o,u | u,o => v
  | o,v | v,o => u
  | u,v | v,u => o

def mul : F4 → F4 → F4
  | z,_ | _,z => z
  | o,a | a,o => a
  | u,u => v
  | v,v => u
  | u,v | v,u => o

def scale (k : F4) (w : F4 × F4) := (mul k w.1, mul k w.2)

def eigenvector (i : Bool) : F4 × F4 := (if i then v else u, o)

/-- The two possible reductions of Cₐ=[[a,1],[1,0]]. -/
def digit (odd : Bool) (w : F4 × F4) : F4 × F4 :=
  (if odd then add w.1 w.2 else w.2, w.1)

theorem digit_on_scaled_eigenvector (odd i : Bool) (k : F4) :
    digit odd (scale k (eigenvector i)) =
      scale (mul k (if i then v else u)) (eigenvector (i.xor (!odd))) := by
  cases odd <;> cases i <;> cases k <;> rfl

theorem eigenlines_distinct (i : Bool) (k l : F4) (hk : k ≠ z) :
    scale k (eigenvector i) ≠ scale l (eigenvector (!i)) := by
  intro h
  have second (c : F4) (b : Bool) : (scale c (eigenvector b)).2 = c := by
    cases c <;> rfl
  have hkl := congrArg Prod.snd h
  rw [second, second] at hkl
  subst l
  have first := congrArg Prod.fst h
  cases i <;> cases k <;> first | exact hk rfl | cases first

def totalSwap : List Bool → Bool
  | [] => false
  | h::t => h.xor (totalSwap t)

/-- A nonzero choice of diagonal eigenprojectors must follow these
transitions in cyclic order. -/
inductive Follows : Bool → List Bool → Bool → Prop where
  | nil (i : Bool) : Follows i [] i
  | cons {i k : Bool} (h : Bool) {t : List Bool} :
      Follows (i.xor h) t k → Follows i (h::t) k

theorem follows_endpoint {i k : Bool} {t : List Bool} (path : Follows i t k) :
    k = i.xor (totalSwap t) := by
  induction path with
  | nil i => cases i <;> rfl
  | @cons i k h t _ ih =>
    rw [ih]
    change (i.xor h).xor (totalSwap t) = i.xor (h.xor (totalSwap t))
    cases i <;> cases h <;> cases totalSwap t <;> rfl

theorem no_closed_projector_path {i : Bool} {t : List Bool}
    (odd : totalSwap t = true) : ¬ Follows i t i := by
  intro h
  have eq := follows_endpoint h
  rw [odd] at eq
  cases i <;> cases eq

/-- The i-th coordinate in the two-eigenvector basis, via its explicit inverse. -/
def component (i : Bool) (w : F4 × F4) : F4 :=
  add w.1 (mul (if i then u else v) w.2)

def project (i : Bool) (w : F4 × F4) : F4 × F4 :=
  scale (component i w) (eigenvector i)

theorem projected_eigenvector (i h : Bool) (k : F4) :
    project h (scale k (eigenvector i)) =
      scale (if h == i then k else z) (eigenvector i) := by
  cases i <;> cases h <;> cases k <;> rfl

theorem off_diagonal_component (i : Bool) (k : F4) :
    component i (scale k (eigenvector (!i))) = z := by
  cases i <;> cases k <;> rfl

/-- One pair gives the even-digit switch flag and the selected eigenprojector.
The action order is projection, digit, then the remaining matrix product. -/
def applyPath : List (Bool × Bool) → (F4 × F4) → (F4 × F4)
  | [], w => w
  | (swap, chosen)::t, w => applyPath t (digit (!swap) (project chosen w))

theorem physical_path_eigenline (l : List (Bool × Bool)) (i : Bool) (k : F4) :
    ∃ c : F4, applyPath l (scale k (eigenvector i)) =
      scale c (eigenvector (i.xor (totalSwap (l.map Prod.fst)))) := by
  induction l generalizing i k with
  | nil => exact ⟨k, by cases i <;> rfl⟩
  | cons head tail ih =>
    rcases head with ⟨swap, chosen⟩
    simp only [applyPath, projected_eigenvector, digit_on_scaled_eigenvector,
      Bool.not_not, List.map_cons, totalSwap]
    obtain ⟨c,hc⟩ := ih (i.xor swap)
      (mul (if chosen == i then k else z) (if i then v else u))
    refine ⟨c, ?_⟩
    rw [hc]
    cases i <;> cases swap <;> cases totalSwap (List.map Prod.fst tail) <;> rfl

/-- Literal trace in the displayed eigenvector basis. -/
def basisTrace (f : F4 × F4 → F4 × F4) : F4 :=
  add (component false (f (scale o (eigenvector false))))
    (component true (f (scale o (eigenvector true))))

theorem every_odd_projector_coefficient_zero (l : List (Bool × Bool))
    (odd : totalSwap (l.map Prod.fst) = true) : basisTrace (applyPath l) = z := by
  obtain ⟨a,ha⟩ := physical_path_eigenline l false o
  obtain ⟨b,hb⟩ := physical_path_eigenline l true o
  rw [odd] at ha hb
  unfold basisTrace
  rw [ha,hb]
  change add (component false (scale a (eigenvector (!false))))
    (component true (scale b (eigenvector (!true)))) = z
  rw [off_diagonal_component,off_diagonal_component]
  rfl

end MO515077.PellProjectors

#print axioms MO515077.PellProjectors.digit_on_scaled_eigenvector
#print axioms MO515077.PellProjectors.eigenlines_distinct
#print axioms MO515077.PellProjectors.follows_endpoint
#print axioms MO515077.PellProjectors.no_closed_projector_path

#print axioms MO515077.PellProjectors.every_odd_projector_coefficient_zero
