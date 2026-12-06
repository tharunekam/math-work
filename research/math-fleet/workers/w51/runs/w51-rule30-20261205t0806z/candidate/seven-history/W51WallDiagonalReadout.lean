import W51WallDiagonalAutomaton
import W51WallCascadePhysical

/-! An initial tail and the causal-diagonal class give the terminal
row directly. At each spatial cell its bit is the far initial bit XOR
the parity of all phase disjunctions. A finite initial row of width
at most the time depth consequently needs only its diagonal class. -/
namespace W51.WallDiagonalReadout

open W51.ForcedHalf W51.WallCascade W51.WallCascadePhysical
open W51.WallDiagonal W51.WallDiagonalAutomaton

def parity : List Pair → Bool
  | [] => false
  | p::ps => xor p.2 (parity ps)

def current : Nat → List Pair → Bool
  | 0,ps => (ps.headD (false,false)).1
  | n+1,ps => current n ps.tail

private theorem assoc (a b c : Bool) : xor (xor a b) c=xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem undo_bit (u v z : Bool) (eq : xor u v=z) : u=xor z v := by
  cases u <;> cases v <;> cases z <;> first | rfl | contradiction

theorem last_drive (k : Nat) (q : List Pair) (size : q.length=k+1) (b : Bool) :
    current k (drive q b)=xor b (parity q) := by
  induction k generalizing q b with
  | zero =>
    cases q with
    | nil => simp at size
    | cons p qs =>
      cases qs with
      | nil => rcases p with ⟨l,c⟩; cases b <;> cases c <;> rfl
      | cons t ts => simp at size
  | succ k ih =>
    cases q with
    | nil => simp at size
    | cons p qs =>
      have len : qs.length=k+1 := by change qs.length+1=(k+1)+1 at size; omega
      change current k (drive qs (xor b p.2))=xor b (xor p.2 (parity qs))
      exact (ih qs len (xor b p.2)).trans (assoc _ _ _)

def summary (w : Nat → Bool) (X : Nat → Nat → Bool) (a j k : Nat) :=
  diagonal k (tower w X a j k)

theorem moves {w X} (ex : Evolves w X) (a j k : Nat) :
    summary w X a (j+1) k=drive (summary w X a j k) (X (a+k) j) := by
  unfold summary
  rw [← advances ex a j k,commute]

theorem bottom {w X} (ex : Evolves w X) (a j k : Nat) :
    current k (summary w X a j (k+1))=X a (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change current k (diagonal (k+1) (dispatch (tower w X a j (k+1)) (X (a+(k+1)) j)))=_
    rw [advances ex]
    change current k (summary w X a (j+1) (k+1))=_
    rw [ih,show (j+1)+k=j+(k+1) by omega]

theorem terminal_bit {w X} (ex : Evolves w X) (a j k : Nat) :
    X (a+(k+1)) j=xor (X a (j+(k+1))) (parity (summary w X a j (k+1))) := by
  have size : (summary w X a j (k+1)).length=k+1 :=
    diagonal_length _ _ (by rw [tower_length] <;> exact Nat.le_refl _)
  have seen := bottom ex a (j+1) k
  rw [moves ex,last_drive k _ size,show (j+1)+k=j+(k+1) by omega] at seen
  exact undo_bit _ _ _ seen

/-- With a zero far tail the class evolves without an external input. -/
def drain : Nat → List Pair → List Pair
  | 0,q => q
  | n+1,q =>
    let old := drain n q
    drive old (parity old)

def output (q : List Pair) (j : Nat) := parity (drain j q)

theorem decode {w X} (ex : Evolves w X) (a k : Nat) (finite : ∀ j, k+1≤j → X a j=false) :
    X (a+(k+1))=output (summary w X a 0 (k+1)) := by
  have bit (j : Nat) : X (a+(k+1)) j=parity (summary w X a j (k+1)) := by
    rw [terminal_bit ex a j k,finite _ (by omega)] <;> cases parity (summary w X a j (k+1)) <;> rfl
  have track (j : Nat) : drain j (summary w X a 0 (k+1))=summary w X a j (k+1) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [drain,ih,moves ex,bit j]
  funext j
  change X (a+(k+1)) j=parity (drain j (summary w X a 0 (k+1)))
  rw [track]
  exact bit j

#print axioms last_drive
#print axioms moves
#print axioms bottom
#print axioms terminal_bit
#print axioms decode
end W51.WallDiagonalReadout
