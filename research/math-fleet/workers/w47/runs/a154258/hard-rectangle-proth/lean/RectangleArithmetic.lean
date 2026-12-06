module
prelude
public import Init.Omega
public import Init.Data.Bool
public import Init.Data.List.Lemmas
public import Init.Data.Array.Lemmas

@[expose] public section
namespace SunA154258.HardRectangle

def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | k+1 => let z := fibPair k; (z.2,z.1+z.2)

def fastFib (k : Nat) := (fibPair k).1

def squares (modulus x : Nat) : Nat → Nat
  | 0 => x % modulus
  | r+1 => let y := squares modulus x r; y*y % modulus

def covered (n s t d : Nat) : Bool :=
  let f := fastFib s
  let g := fastFib t
  let residual := n - (f+g*g)
  (f%2==0 && g%2==0) || (2≤d && d<residual && residual%d==0)

def checkRow (n s : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | t, d :: rest => covered n s t d && checkRow n s (t+1) rest

theorem row_sound (n s : Nat) (ds : List Nat) (t j : Nat)
    (h : checkRow n s t ds = true) (hj : j < ds.length) :
    ∃ d, covered n s (t+j) d = true := by
  induction ds generalizing t j with
  | nil => simp at hj
  | cons d ds ih =>
    have both := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => exact ⟨d,by simpa using both.1⟩
    | succ j =>
      have smaller : j < ds.length := by simpa using hj
      obtain ⟨e,he⟩ := ih (t+1) j both.2 smaller
      exact ⟨e,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he⟩

end SunA154258.HardRectangle
