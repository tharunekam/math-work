prelude
import Init.Data.List.Perm
import Init.Data.List.Nat.Range
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.TacticsExtra
open Classical
class RecoveryCost (A : Type) extends Add A, Neg A, LE A, OfNat A 0 where
  add_assoc (x y z : A) : (x+y)+z=x+(y+z)
  add_comm (x y : A) : x+y=y+x
  add_zero (x : A) : x+0=x
attribute [simp] RecoveryCost.add_zero
section
variable {A : Type} [RecoveryCost A]
local notation "ℝ" => A
local notation "ℕ" => Nat
open RecoveryCost
namespace OMA.S_mo_515627
structure Route (V : Type) where
  start : V
  middle : List V
  finish : V

def Route.vertices {V : Type} (r : Route V) := r.start :: (r.middle ++ [r.finish])

def walkCost {V : Type} (w : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => w x y
  | z :: zs, y => w x z + walkCost w z zs y

def Route.cost {V : Type} (r : Route V) (w : V → V → ℝ) :=
  walkCost w r.start r.middle r.finish

def shifted {V : Type} (w : V → V → ℝ) (p : V → ℝ) (u v : V) :=
  w u v + p u + p v

def completion {V : Type} (w : V → V → ℝ) (a : V) (r : Route V) :=
  r.cost w + w a r.start + w a r.finish

def minimumOn {V : Type} (U : List V) (f : Route V → ℝ) (r : Route V) :=
  r.vertices.Perm U ∧ ∀ q : Route V, q.vertices.Perm U → f r ≤ f q

def cycleFromPath : Prop :=
  ∀ {V : Type} (U : List V) (w : V → V → ℝ) (a : V) (r : Route V),
    minimumOn U (fun q => q.cost (shifted w (fun v => -w a v))) r ↔
    minimumOn U (completion w a) r
def tourCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => walkCost w x xs x

def admissibleTour (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → tourCost w t ≤ tourCost w s

def pathCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)


end OMA.S_mo_515627

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem route_of_list (xs : List Nat) (h : 2 ≤ xs.length) :
    ∃ r : Route Nat, r.vertices = xs := by
  cases xs with
  | nil => simp at h
  | cons a tail =>
    rcases List.eq_nil_or_concat tail with ht | ⟨mid,b,ht⟩
    · simp [ht] at h
    · exact ⟨⟨a,mid,b⟩,by simp [Route.vertices,ht,List.concat_eq_append]⟩

private theorem pathCost_walk (w : Nat → Nat → ℝ) (x : Nat) (xs : List Nat) (y : Nat) :
    pathCost w (x :: (xs ++ [y])) = walkCost w x xs y := by
  induction xs generalizing x with
  | nil => simp [pathCost,walkCost]
  | cons a xs ih =>
    change w x a + pathCost w (a :: (xs ++ [y])) = w x a + walkCost w a xs y
    rw [ih]

theorem pathCost_vertices (w : Nat → Nat → ℝ) (r : Route Nat) :
    pathCost w r.vertices = r.cost w :=
  pathCost_walk w r.start r.middle r.finish

private theorem walk_append (w : Nat → Nat → ℝ) (x : Nat) (l : List Nat)
    (a : Nat) (r : List Nat) (y : Nat) :
    walkCost w x (l ++ (a :: r)) y = walkCost w x l a + walkCost w a r y := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    change w x b + walkCost w b (l ++ (a :: r)) y =
      (w x b + walkCost w b l a) + walkCost w a r y
    rw [ih,add_assoc]

theorem route_ends (r : Route Nat) :
    r.vertices.head? = some r.start ∧ r.vertices.getLast? = some r.finish :=
  ⟨rfl,List.getLast?_concat (l := r.start :: r.middle) (a := r.finish)⟩

private theorem walk_reverse (w : Nat → Nat → ℝ) (symm : ∀ x y, w x y = w y x)
    (x : Nat) (xs : List Nat) (y : Nat) :
    walkCost w y xs.reverse x = walkCost w x xs y := by
  induction xs generalizing x y with
  | nil => exact symm y x
  | cons a xs ih =>
    rw [List.reverse_cons,walk_append]
    change walkCost w y xs.reverse a + w a x = w x a + walkCost w a xs y
    rw [ih,symm a x,add_comm]

theorem pathCost_reverse (w : Nat → Nat → ℝ) (symm : ∀ x y, w x y = w y x)
    (xs : List Nat) : pathCost w xs.reverse = pathCost w xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      obtain ⟨r,hr⟩ := route_of_list (x :: y :: ys) (by simp)
      rw [← hr,pathCost_vertices]
      change pathCost w (r.start :: (r.middle ++ [r.finish])).reverse = r.cost w
      rw [List.reverse_cons,List.reverse_append]
      change pathCost w (r.finish :: (r.middle.reverse ++ [r.start])) = r.cost w
      exact (pathCost_walk w r.finish r.middle.reverse r.start).trans
        (walk_reverse w symm r.start r.middle r.finish)

theorem tourCost_append_swap (w : Nat → Nat → ℝ) (xs ys : List Nat) :
    tourCost w (xs ++ ys) = tourCost w (ys ++ xs) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases ys with
    | nil => simp
    | cons y ys =>
      change walkCost w x (xs ++ (y :: ys)) x = walkCost w y (ys ++ (x :: xs)) y
      rw [walk_append,walk_append,add_comm]

theorem tourCost_prepend_vertices (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (a : Nat) (r : Route Nat) : tourCost w (a :: r.vertices) = completion w a r := by
  change w a r.start + walkCost w r.start (r.middle ++ [r.finish]) a =
    (r.cost w + w a r.start) + w a r.finish
  rw [walk_append]
  change w a r.start + (r.cost w + w r.finish a) = (r.cost w + w a r.start) + w a r.finish
  rw [symm r.finish a,← add_assoc,add_comm (w a r.start) (r.cost w)]

theorem cycle_of_optimal_shift (hc : cycleFromPath (A:=A)) (n : Nat) (hn : 3 ≤ n)
    (w : Nat → Nat → ℝ) (symm : ∀ a b, w a b = w b a) (path : List Nat)
    (perm : path.Perm (List.range (n-1)))
    (opt : ∀ s, s.Perm (List.range (n-1)) →
      pathCost (shifted w (fun v => -w (n-1) v)) path ≤
        pathCost (shifted w (fun v => -w (n-1) v)) s) :
    admissibleTour n w ((n-1) :: path) := by
  let a := n-1
  have ha : a+1=n := by dsimp [a]; omega
  have lp : path.length = a := by simpa using perm.length_eq
  obtain ⟨r,hr⟩ := route_of_list path (by dsimp [a] at lp; omega)
  have hp : minimumOn (List.range a) (fun q => q.cost (shifted w (fun v => -w a v))) r := by
    refine ⟨by simpa only [hr] using perm,?_⟩
    intro q hq
    change r.cost _ ≤ q.cost _
    rw [← pathCost_vertices _ r,← pathCost_vertices _ q,hr]
    exact opt q.vertices hq
  have best := (hc (List.range a) w a r).mp hp
  have full : (a :: List.range a).Perm (List.range n) := by
    rw [← ha,List.range_succ]
    exact (List.perm_append_singleton a (List.range a)).symm
  refine ⟨(perm.cons a).trans full,?_⟩
  intro s hs
  have amem : a ∈ s := hs.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨l,t,eq⟩ := List.mem_iff_append.mp amem
  have rot : (a :: (t++l)).Perm s := by
    rw [eq]
    exact List.perm_append_comm (l₁ := a::t) (l₂ := l)
  have order : (t++l).Perm (List.range a) :=
    List.Perm.cons_inv ((rot.trans hs).trans full.symm)
  have len : (t++l).length = a := by simpa using order.length_eq
  obtain ⟨q,hq⟩ := route_of_list (t++l) (by dsimp [a] at len; omega)
  have comp := best.2 q (by simpa only [hq] using order)
  rw [← tourCost_prepend_vertices w symm a r,← tourCost_prepend_vertices w symm a q,hr,hq] at comp
  change tourCost w (a :: path) ≤ tourCost w s
  rw [eq,tourCost_append_swap w l (a::t)]
  exact comp

end OMA.TspRecovery

end
#print axioms OMA.TspRecovery.cycle_of_optimal_shift
#print axioms OMA.TspRecovery.pathCost_reverse
#print axioms OMA.TspRecovery.route_ends
