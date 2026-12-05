module
prelude
public import FrontierCachedCollision
public import FrontierCandidates

@[expose] public section
namespace Erdos41.FrontierCachedSearch

/-- Materialize signed coefficients along the search path. A choice beyond
the fixed ceiling can use the original search for the rest of that branch. -/
def empty (ceiling : Nat) (deadline : Nat → Nat) :
    Nat → Nat → List Nat → FrontierCachedGrid.Grid → Bool
  | 0, _, _, _ => false
  | k+1, depth, row, grid =>
    let cap := deadline (depth+1)
    let two := grid.a31 >>> ceiling
    let one := grid.a32 >>> (2*ceiling)
    let available := FrontierSearch.available (fun _ => one) cap row
    FrontierSearch.allBits (fun x => two.testBit (2*x) ||
      if x≤ceiling then empty ceiling deadline k (depth+1) (x::row)
        (FrontierCachedGrid.step grid x (ceiling-x))
      else FrontierCandidates.empty deadline k (depth+1) (x::row)) (cap.log2+1) 0 available

private theorem bool_eq {u v : Bool} (h : u=true ↔ v=true) : u=v := by
  cases u <;> cases v <;> simp_all

/-- The stored-coefficient search gives exactly the same Boolean answer as the
original exact algorithm, even for later deadlines exceeding the ceiling. -/
theorem empty_eq (ceiling : Nat) (deadline : Nat → Nat) (k depth : Nat) (r : List Nat)
    (s : FrontierCachedGrid.Grid) (valid : FrontierCachedGrid.Matches s ceiling r)
    (bound : ∀a∈r,a≤ceiling) :
    empty ceiling deadline k depth r s=FrontierCandidates.empty deadline k depth r := by
  induction k generalizing depth r s with
  | zero => rfl
  | succ k ih =>
    have one : s.a32 >>> (2*ceiling)=FrontierBitset.blocked r :=
      Nat.eq_of_testBit_eq (fun x => bool_eq (FrontierCachedCollision.one_iff s ceiling x r valid bound))
    simp only [empty,FrontierCandidates.empty,one]
    apply congrArg (fun check => FrontierSearch.allBits check ((deadline (depth+1)).log2+1) 0
      (FrontierSearch.available (fun _ => FrontierBitset.blocked r) (deadline (depth+1)) r))
    funext x
    rw [bool_eq (FrontierCachedCollision.two_iff s ceiling x r valid bound)]
    by_cases hx : x≤ceiling
    · simp only [hx,↓reduceIte]
      have next : ∀a∈x::r, a≤ceiling := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hx
        · exact bound a ha
      rw [ih (depth+1) (x::r) (FrontierCachedGrid.step s x (ceiling-x))
        (FrontierCachedGrid.step_matches s ceiling x r valid) next]
    · simp [hx]

/-- Direct entry point from a known seed. -/
def run (ceiling : Nat) (deadline : Nat → Nat) (k depth : Nat) (r : List Nat) : Bool :=
  empty ceiling deadline k depth r (FrontierCachedGrid.build ceiling r)

theorem run_eq (ceiling : Nat) (deadline : Nat → Nat) (k depth : Nat) (r : List Nat)
    (bound : ∀a∈r, a≤ceiling) :
    run ceiling deadline k depth r=FrontierCandidates.empty deadline k depth r :=
  empty_eq _ _ _ _ _ _ (FrontierCachedGrid.build_matches _ _) bound

end Erdos41.FrontierCachedSearch
#print axioms Erdos41.FrontierCachedSearch.run_eq
