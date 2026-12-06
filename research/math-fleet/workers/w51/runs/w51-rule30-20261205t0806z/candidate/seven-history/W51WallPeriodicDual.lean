import W51WallPeriodicSpatial

/-! A full-line Rule 30 spacetime gives a bi-infinite orbit of a
one-sided map on temporal profiles. Conversely any such orbit decodes
to a unique Rule 30 spacetime. These are pointwise identities without
a periodicity assumption. The three labels record the center bit and
its disjunction with the eastern bit. -/
namespace W51.PeriodicDual

open W51.WallPeriodicSpatial

abbrev SpaceTime := Nat → Int → Bool
abbrev State := Nat → Nat

def center (v : Nat) : Bool := decide (v=2)
def mask (v : Nat) : Bool := decide (v≠0)
def label (X : SpaceTime) (c : Int) (t : Nat) := digit (X t c) (X t (c+1))
def move (s : State) (t : Nat) := digit (xor (center (s (t+1))) (mask (s t))) (center (s t))

private theorem bit_center (a b : Bool) : center (digit a b)=a := by
  cases a <;> cases b <;> decide

private theorem bit_mask (a b : Bool) : mask (digit a b)=(a || b) := by
  cases a <;> cases b <;> decide

private theorem undo (x y : Bool) : xor (xor x y) y=x := by
  cases x <;> cases y <;> rfl

theorem left_step {X : SpaceTime} (ex : W51.SevenHistory.Evolves X) (c : Int) :
    label X (c-1)=move (label X c) := by
  funext t
  simp only [label,move,bit_center,bit_mask,show c-1+1=c by omega]
  rw [ex t c,undo]

def Orbit (S : Int → State) := ∀ c, S (c-1)=move (S c)
def decode (S : Int → State) : SpaceTime := fun t c => center (S c t)

theorem reconstruct {S : Int → State} (orbit : Orbit S) (c : Int) :
    label (decode S) c=S c := by
  funext t
  have prev := congrFun (orbit (c+1)) t
  rw [show c+1-1=c by omega] at prev
  change S c t=digit _ (center (S (c+1) t)) at prev
  change digit (center (S c t)) (center (S (c+1) t))=S c t
  rw [prev,bit_center]

theorem physical {S : Int → State} (orbit : Orbit S) : W51.SevenHistory.Evolves (decode S) := by
  intro t c
  have rep := congrFun (reconstruct orbit c) t
  have disj : mask (S c t)=(decode S t c || decode S t (c+1)) := by
    rw [←rep]
    exact bit_mask _ _
  have west := congrArg center (congrFun (orbit c) t)
  change decode S t (c-1)=center (digit _ _) at west
  rw [bit_center] at west
  change decode S t (c-1)=xor (decode S (t+1) c) (mask (S c t)) at west
  rw [disj] at west
  rw [west,undo]

theorem recovered (X : SpaceTime) : decode (label X)=X := by
  funext t c
  exact bit_center _ _

theorem conjugacy :
    (∀ X : SpaceTime, W51.SevenHistory.Evolves X → Orbit (label X) ∧ decode (label X)=X) ∧
    (∀ S : Int → State, Orbit S → W51.SevenHistory.Evolves (decode S) ∧ label (decode S)=S) := by
  constructor
  · exact fun X ex => ⟨left_step ex,recovered X⟩
  · exact fun S o => ⟨physical o,funext (reconstruct o)⟩

#print axioms left_step
#print axioms reconstruct
#print axioms physical
#print axioms recovered
#print axioms conjugacy
end W51.PeriodicDual
