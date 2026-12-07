module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.ByCases
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.FiniteAffinePathCount

def walk (f : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | n+1, x => (f x).bind (walk f n)

/-- Number of successful steps and the resulting site, capped at h. -/
def endpoint (f : α → Option α) : Nat → α → Nat × α
  | 0, x => (0,x)
  | n+1, x => match f x with
    | none => (0,x)
    | some y => let p := endpoint f n y; (p.1+1,p.2)

private theorem reached (f : α → Option α) (h : Nat) (x : α) :
    walk f (endpoint f h x).1 x = some (endpoint f h x).2 := by
  induction h generalizing x with
  | zero => rfl
  | succ n ih =>
    cases edge : f x with
    | none => simp [endpoint, edge, walk]
    | some y => simpa [endpoint,edge,walk] using ih y

private theorem stopped (f : α → Option α) (h : Nat) (x : α)
    (empty : walk f h x = none) :
    (endpoint f h x).1 < h ∧ f (endpoint f h x).2 = none := by
  induction h generalizing x with
  | zero => simp [walk] at empty
  | succ n ih =>
    cases edge : f x with
    | none => simp [endpoint,edge]
    | some y =>
      have hy := ih y (by simpa [walk,edge] using empty)
      simp only [endpoint,edge]
      exact ⟨by omega,hy.2⟩

private theorem same_start {f : α → Option α}
    (inj : ∀ x y z, f x = some z → f y = some z → x = y)
    (k : Nat) {x y z : α} (hx : walk f k x = some z)
    (hy : walk f k y = some z) : x=y := by
  induction k generalizing x y with
  | zero =>
    simp only [walk,Option.some.injEq] at hx hy
    exact hx.trans hy.symm
  | succ n ih =>
    cases ex : f x with
    | none => simp [walk,ex] at hx
    | some u =>
      cases ey : f y with
      | none => simp [walk,ey] at hy
      | some v =>
        have equal : u=v := ih (by simpa [walk,ex] using hx) (by simpa [walk,ey] using hy)
        exact inj x y v (equal ▸ ex) ey

private def tickets (ends : List α) : Nat → List (Nat × α)
  | 0 => []
  | n+1 => ends.map (fun x => (n,x)) ++ tickets ends n

private theorem ticket_mem {ends : List α} {y : α} (inside : y∈ends) (h k : Nat)
    (lower : k<h) : (k,y)∈tickets ends h := by
  induction h with
  | zero => omega
  | succ n ih =>
    by_cases eqv : k=n
    · subst k
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y,inside,rfl⟩)
    · exact List.mem_append_right _ (ih (by omega))

private theorem ticket_count (ends : List α) (h : Nat) :
    (tickets ends h).length=h*ends.length := by
  induction h with
  | zero => simp [tickets]
  | succ n ih => simp [tickets,ih,Nat.succ_mul,Nat.add_comm]

/-- Any finite set of distinct starts whose injective partial paths end
before h steps injects into h copies of its terminal sites. The terminal
cover can include additional sites. No cardinality or choice axiom is
used for the encoding itself. -/
theorem count (f : α → Option α) (starts ends : List α) (h : Nat)
    (distinct : starts.Nodup)
    (inj : ∀ x y z, f x=some z → f y=some z → x=y)
    (bound : ∀ x∈starts, walk f h x=none)
    (cover : ∀ x∈starts, (endpoint f h x).2∈ends) :
    starts.length ≤ h*ends.length := by
  have codes : (starts.map (endpoint f h)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro x y _ _ neq equal
    have hy := reached f h y
    rw [← equal] at hy
    exact neq (same_start inj _ (reached f h x) hy)
  have subset : (starts.map (endpoint f h)) ⊆ tickets ends h := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ticket_mem (cover x hx) h _ (stopped f h x (bound x hx)).1
  simpa only [List.length_map,ticket_count] using codes.length_le_of_subset subset

end Erdos41.FiniteAffinePathCount

#print axioms Erdos41.FiniteAffinePathCount.count
