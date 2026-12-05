import MaskSolver

namespace W40ColumnSolver
open W40MaskSolver (Models Good Plan truth flip)

structure Index where
  rows : Nat → Nat
  occurrences : Nat → Nat
  active : Nat
  padding : Nat

structure State where
  excluded : Nat
  active : Nat
  blocked : Nat

def get (xs : Array Nat) (i : Nat) (fallback : Nat) := (xs[i]?).getD fallback

def guide (g : Index) (s : State) (i : Nat) (next : Nat) : State :=
  let yes := g.occurrences (flip i)
  let gone := yes ||| (yes >>> 1) ||| (yes >>> 2) ||| (yes >>> 3)
  ⟨next, s.active ^^^ (s.active &&& gone), s.blocked ||| g.occurrences i⟩

def choose (s : State) : Nat :=
  let a := s.blocked
  let b := a >>> 1
  let c := a >>> 2
  let d := a >>> 3
  let ab := a &&& b
  let cd := c &&& d
  let bad := s.active &&& ab &&& cd
  if bad = 0 then s.active &&& ((ab &&& (c ||| d)) ||| (cd &&& (a ||| b))) else bad

def nextMask (s row : Nat) : Option Nat :=
  let f := W40MaskSolver.free row s
  if f = 0 then none else if f &&& (f-1) = 0 then some (s ||| (1 <<< flip f.log2)) else some s

theorem next_valid {v : Nat → Bool} {s row : Nat} (hg : Good v s) (hm : Models v row) :
    W40MaskSolver.Invariant v (nextMask s row) := by
  let f := W40MaskSolver.free row s
  obtain ⟨i,hi,ht⟩ := W40MaskSolver.free_model hg hm
  change f.testBit i = true at hi
  change W40MaskSolver.Invariant v (if f=0 then none else if f &&& (f-1)=0 then some (s ||| (1 <<< flip f.log2)) else some s)
  split
  next he => rw [he,Nat.zero_testBit] at hi; contradiction
  next nz =>
    split
    next unique =>
      obtain ⟨k,hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp unique
      have eq : i = f.log2 := by
        rw [hk,Nat.testBit_two_pow] at hi
        rw [hk,Nat.log2_two_pow]
        exact (of_decide_eq_true hi).symm
      rw [Nat.one_shiftLeft]
      exact W40MaskSolver.insert hg (fun opp => (W40MaskSolver.opposite _ _).mp opp (eq ▸ ht))
    next => exact hg

def propagate (g : Index) : Nat → State → Option State
  | 0,s => some s
  | n+1,s =>
    let w := choose s
    if w = 0 then some s else
    let i := (w ^^^ (w &&& (w-1))).log2 >>> 2
    match nextMask s.excluded (g.rows i) with
    | none => none
    | some next =>
      if next = s.excluded then some s else
      let bit := (next ^^^ s.excluded).log2
      propagate g n (guide g s bit next)

def Result (v : Nat → Bool) : Option State → Prop
  | none => False
  | some s => Good v s.excluded

theorem propagate_good {v : Nat → Bool} (g : Index) (rows : ∀ i, Models v (g.rows i))
    (n : Nat) (s : State) (good : Good v s.excluded) : Result v (propagate g n s) := by
  induction n generalizing s with
  | zero => exact good
  | succ n ih =>
    unfold propagate
    dsimp only
    split
    next => exact good
    next =>
      generalize hi : ((choose s ^^^ (choose s &&& (choose s-1))).log2 >>> 2) = i
      have step := next_valid good (rows i)
      cases eq : nextMask s.excluded (g.rows i) with
      | none => simp only [eq,W40MaskSolver.Invariant] at step
      | some next =>
        have gn : Good v next := by simpa only [eq,W40MaskSolver.Invariant] using step
        change Result v (if next = s.excluded then some s else propagate g n (guide g s (next ^^^ s.excluded).log2 next))
        split
        next => exact good
        next => exact ih (guide g s (next ^^^ s.excluded).log2 next) gn

def add (g : Index) (s : State) (i : Nat) := guide g s i (s.excluded ||| (1 <<< i))

def search (g : Index) (s : State) : Plan → Bool
  | .leaf => (propagate g 2081 s).isNone
  | .node i y n =>
    match propagate g 2081 s with
    | none => true
    | some t => search g (add g t (flip i)) y && search g (add g t i) n

theorem impossible {v : Nat → Bool} (g : Index) (rows : ∀ i, Models v (g.rows i))
    (s : State) (good : Good v s.excluded) (p : Plan) (ok : search g s p = true) : False := by
  induction p generalizing s with
  | leaf =>
    have hh := propagate_good g rows 2081 s good
    cases he : propagate g 2081 s with
    | none => simp only [he,Result] at hh
    | some v => simp [search,he] at ok
  | node i y n iy ino =>
    have hh := propagate_good g rows 2081 s good
    cases he : propagate g 2081 s with
    | none => simp only [he,Result] at hh
    | some t =>
      have gt : Good v t.excluded := by simpa only [he,Result] using hh
      simp only [search,he,Bool.and_eq_true] at ok
      by_cases hv : truth v i
      · apply iy _ _ ok.1
        change Good v (t.excluded ||| (1 <<< flip i))
        rw [Nat.one_shiftLeft]
        exact W40MaskSolver.insert gt (fun h => (W40MaskSolver.opposite _ _).mp h hv)
      · apply ino _ _ ok.2
        change Good v (t.excluded ||| (1 <<< i))
        rw [Nat.one_shiftLeft]
        exact W40MaskSolver.insert gt hv

def initial (g : Index) (ex : Nat) (hints : List Nat) : State :=
  hints.foldl (fun s i => guide g s i ex) ⟨ex,g.active,g.padding⟩

theorem start_good (g : Index) (ex : Nat) (hs : List Nat) : (initial g ex hs).excluded = ex := by
  have all (s : State) (hx : s.excluded = ex) : (hs.foldl (fun s i => guide g s i ex) s).excluded = ex := by
    induction hs generalizing s with
    | nil => exact hx
    | cons x xs ih => exact ih _ rfl
  exact all _ rfl

end W40ColumnSolver
#print axioms W40ColumnSolver.impossible
