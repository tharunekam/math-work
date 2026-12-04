/-
A natural thirteen-run certificate: retain the first leaf of each noninitial
run of each owner. Each target LCA is the maximum of the previous retained
run's physical tail gaps and the incoming gap of the next retained leaf.
-/
import W19FirstRunGraph
import Mathlib.Order.Fin.Basic
namespace W19FirstRunSemantics
open W19FirstRunGraph W19FirstRunInvariant
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def action (s : Fin 2) (g : Fin 4) := 4*s.val+g.val

theorem read_append (z : Nat) (u v : List Nat) :
    readPair z (u++v) = (readPair z u).bind (fun t => readPair t v) := by
  induction u generalizing z with
  | nil => rfl
  | cons a u ih =>
    cases e : pair z a with
    | none => simp [readPair,e]
    | some t => simp [readPair,e,ih]

/-- After consuming a head, two consecutive further gaps in that run
are equivalent to their maximum, for every possible residual state. -/
private theorem absorb : ∀ (z : Fin 56) (s : Fin 2) (h x y : Fin 4),
    readPair z.val [action s h,action s x,action s y] =
    readPair z.val [action s h,action s (max x y)] := by decide

def condensed : List (Fin 4) → List (Fin 4)
  | [] => []
  | g::gs => [gs.foldl max g]

/-- Arbitrarily long same-owner filler tails are retained exactly through
their maximum. No a priori bound on a run length is required. -/
theorem compress (z : Fin 56) (s : Fin 2) (h : Fin 4) (gs : List (Fin 4)) :
    readPair z.val ((h::gs).map (action s)) =
      readPair z.val ((h::condensed gs).map (action s)) := by
  cases gs with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      change readPair z.val ([action s h,action s x,action s y]++ys.map (action s)) = _
      rw [read_append,absorb,←read_append]
      exact ih (max x y)

structure Chunk where
  head : Fin 4
  tail : List (Fin 4)

def tailHeight : List (Fin 4) → Fin 5
  | [] => 0
  | x::xs => ⟨(xs.foldl max x).val+1,by omega⟩

def tailCode (t : Fin 5) : List (Fin 4) :=
  if t.val=0 then [] else [⟨t.val-1,by omega⟩]

private theorem condensed_code (w : List (Fin 4)) : condensed w = tailCode (tailHeight w) := by
  cases w with
  | nil => rfl
  | cons x xs =>
    simp [condensed,tailHeight,tailCode]

def side (r : Nat) : Fin 2 := ⟨r%2,by omega⟩
def cap (r s : Nat) : Nat :=
  let n := (r+1-s)/2-1
  if 0<n ∧ n<6-s then ((if s=0 then #[2,3,4,3,2] else #[1,1,1,1])[n-1]?).getD 0 else 0

def last (s : Fin 2) (x y : Fin 5) := if s.val=0 then x else y
def left' (s : Fin 2) (x t : Fin 5) := if s.val=0 then t else x
def right' (s : Fin 2) (y t : Fin 5) := if s.val=1 then t else y

def packed (r : Nat) (x y : Fin 5) :=
  4*r + (if 0 < cap r 0 ∧ x.val=cap r 0 then 1 else 0) +
        (if 0 < cap r 1 ∧ y.val=cap r 1 then 2 else 0)

/-- These are precisely the check at the next retained first leaf, and
the upper bound on its own tail until the following retained first leaf. -/
def AtRun (r : Nat) (x y : Fin 5) (h : Fin 4) (t : Fin 5) : Prop :=
  let s := side r
  (0<cap r s.val → max (last s x y).val (h.val+1) = cap r s.val) ∧
  (0<cap (r+1) s.val → t.val ≤ cap (r+1) s.val)
instance (r x y h t) : Decidable (AtRun r x y h t) :=
  inferInstanceAs (Decidable ((_ → _ = _) ∧ (_ → _ ≤ _)))

private theorem localStep : ∀ (r : Fin 13) (x y : Fin 5) (h : Fin 4) (t : Fin 5),
    AtRun r.val x y h t →
    readPair (packed r.val x y) ((h::tailCode t).map (action (side r.val))) =
      some (packed (r.val+1) (left' (side r.val) x t) (right' (side r.val) y t)) := by decide

private theorem bounded : ∀ (r : Fin 13) (x y : Fin 5), packed r.val x y<56 := by decide

/-- Arbitrary lists of actual physical gaps in every nonempty run. There are
thirteen runs, starting with X, ending with X. The two initial owner runs
have no retained leaf. Only the nine nontrivial adjacent-LCA conditions
and their implied pending upper bounds are used to witness this predicate. -/
inductive Layout : Nat → Fin 5 → Fin 5 → List Chunk → Prop where
  | done (x y : Fin 5) : Layout 13 x y []
  | cons (r : Nat) (x y : Fin 5) (a : Chunk) (rest : List Chunk)
      (hr : r<13) (geo : AtRun r x y a.head (tailHeight a.tail))
      (next : Layout (r+1) (left' (side r) x (tailHeight a.tail))
        (right' (side r) y (tailHeight a.tail)) rest) : Layout r x y (a::rest)

def encode : Nat → List Chunk → List Nat
  | _,[] => []
  | r,a::rs => (a.head::a.tail).map (action (side r)) ++ encode (r+1) rs

theorem layout_accepts {r x y chunks} (h : Layout r x y chunks) :
    readPair (packed r x y) (encode r chunks) = some 52 := by
  induction h with
  | done x y =>
    have e : ∀ x y : Fin 5, packed 13 x y=52 := by decide
    exact congrArg some (e x y)
  | cons r x y ch rest hr geom next ih =>
    let v : Fin 13 := ⟨r,hr⟩
    let z : Fin 56 := ⟨packed r x y,bounded v x y⟩
    have reduction := compress z (side r) ch.head ch.tail
    rw [condensed_code] at reduction
    have local_ := localStep v x y ch.head (tailHeight ch.tail) geom
    change readPair (packed r x y) ((ch.head::ch.tail).map (action (side r)) ++ _) = _
    rw [read_append]
    change (readPair z.val ((ch.head::ch.tail).map (action (side r)))).bind _ = _
    rw [reduction,local_]
    exact ih

theorem accepts {chunks} (h : Layout 0 0 0 chunks) : readPair 0 (encode 0 chunks) = some 52 :=
  layout_accepts h

def thirteen (q : Fin 13 → Chunk) : List Chunk := [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10,q 11,q 12]

/-- The nine actual adjacent-height equations: five in X and four in Y.
The expression max(tail, next head) is exactly the LCA of the two
retained first leaves in the intrinsic owner ordering. -/
def Nine (q : Fin 13 → Chunk) : Prop :=
  max (tailHeight (q 2).tail).val ((q 4).head.val+1) = 2 ∧
  max (tailHeight (q 3).tail).val ((q 5).head.val+1) = 1 ∧
  max (tailHeight (q 4).tail).val ((q 6).head.val+1) = 3 ∧
  max (tailHeight (q 5).tail).val ((q 7).head.val+1) = 1 ∧
  max (tailHeight (q 6).tail).val ((q 8).head.val+1) = 4 ∧
  max (tailHeight (q 7).tail).val ((q 9).head.val+1) = 1 ∧
  max (tailHeight (q 8).tail).val ((q 10).head.val+1) = 3 ∧
  max (tailHeight (q 9).tail).val ((q 11).head.val+1) = 1 ∧
  max (tailHeight (q 10).tail).val ((q 12).head.val+1) = 2

theorem nine_layout (q : Fin 13 → Chunk) (h : Nine q) : Layout 0 0 0 (thirteen q) := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  unfold thirteen
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h4
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h5
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h4
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h6
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h5
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h7
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h6
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h8
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h7
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h9
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h8
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h10
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h9
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h11
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h10
    · exact fun _ => (Nat.le_max_left _ _).trans_eq h12
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h11
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
  refine Layout.cons _ _ _ _ _ (by decide) ?_ ?_
  · constructor
    · exact fun _ => h12
    · intro impossible; exact (Nat.lt_irrefl 0 impossible).elim
  exact .done _ _

theorem nine_accept (q : Fin 13 → Chunk) (h : Nine q) :
    readPair 0 (encode 0 (thirteen q)) = some 52 := accepts (nine_layout q h)

end W19FirstRunSemantics
