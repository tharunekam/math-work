module
prelude
public import Init
public import MovingSignedGrid
public import FrontierCachedCollision
public import FrontierCandidates

@[expose] public section
namespace Erdos41.MovingSignedSearch
open FrontierCachedGrid

def origin : List Nat → Nat
  | [] => 0
  | x::xs => max x (origin xs)

theorem bounds (r : List Nat) : ∀x∈r,x≤origin r := by
  induction r with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih x hx) (Nat.le_max_right _ _)

/-- The origin follows each new maximum. A lower candidate, possible only
at an inconsistent starting order, reuses the generic exact search. -/
def empty (deadline : Nat → Nat) : Nat → Nat → List Nat → Nat → Grid → Bool
  | 0,_,_,_,_ => false
  | k+1,depth,row,m,s =>
    let cap := deadline (depth+1)
    let available := FrontierSearch.available (fun _ => s.a32 >>> (2*m)) cap row
    FrontierSearch.allBits (fun x => (s.a31 >>> m).testBit (2*x) ||
      if m≤x then empty deadline k (depth+1) (x::row) x (MovingSignedGrid.advance s m x)
      else FrontierCandidates.empty deadline k (depth+1) (x::row)) (cap.log2+1) 0 available

private theorem bool_eq {u v : Bool} (h : u=true ↔ v=true) : u=v := by
  cases u <;> cases v <;> simp_all

theorem empty_eq (deadline : Nat → Nat) (k depth : Nat) (row : List Nat) (m : Nat)
    (s : Grid) (valid : Matches s m row) (bound : ∀a∈row,a≤m) :
    empty deadline k depth row m s=FrontierCandidates.empty deadline k depth row := by
  induction k generalizing depth row m s with
  | zero => rfl
  | succ k ih =>
    have one : s.a32 >>> (2*m)=FrontierBitset.blocked row :=
      Nat.eq_of_testBit_eq (fun x => bool_eq (FrontierCachedCollision.one_iff s m x row valid bound))
    simp only [empty,FrontierCandidates.empty,one]
    apply congrArg (fun check => FrontierSearch.allBits check ((deadline (depth+1)).log2+1) 0
      (FrontierSearch.available (fun _ => FrontierBitset.blocked row) (deadline (depth+1)) row))
    funext x
    rw [bool_eq (FrontierCachedCollision.two_iff s m x row valid bound)]
    by_cases hx : m≤x
    · simp only [hx,↓reduceIte]
      have next : ∀a∈x::row,a≤x := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact Nat.le_refl _
        · exact Nat.le_trans (bound a ha) hx
      rw [ih (depth+1) (x::row) x (MovingSignedGrid.advance s m x)
        (MovingSignedGrid.advance_matches s row m x hx valid bound) next]
    · simp [hx]

def run (deadline : Nat → Nat) (k depth : Nat) (r : List Nat) : Bool :=
  let m := origin r
  empty deadline k depth r m (build m r)

theorem run_eq (deadline : Nat → Nat) (k depth : Nat) (r : List Nat) :
    run deadline k depth r=FrontierCandidates.empty deadline k depth r :=
  empty_eq _ _ _ _ _ _ (build_matches (origin r) r) (bounds r)

end Erdos41.MovingSignedSearch
#print axioms Erdos41.MovingSignedSearch.run_eq
