import Init

namespace Erdos132.SevenAnchor

abbrev Table := Array (Array Nat)
abbrev Pair := Nat × Nat
def edge (m : Table) (x y : Nat) := (m[x]?.getD #[])[y]?.getD 4
def colour (perm : Array Nat) (c : Nat) := perm[c]?.getD 4

def compatible (s t : Table) (perm : Array Nat) (x y : Nat) (used : List Pair) : Bool :=
  used.all fun p => decide (edge s x p.1 = colour perm (edge t y p.2))

def closing (s t : Table) (perm : Array Nat) (missing : List Nat) (used : List Pair) (v : Nat) : Bool :=
  missing.any fun a => compatible s t perm a v used

/-- Search the remaining injections and retain only colour-compatible prefixes. -/
def search (s t : Table) (perm : Array Nat) (missing : List Nat) :
    List Nat → List Pair → List Nat → Bool
  | [], used, pool => pool.all (closing s t perm missing used)
  | x::xs, used, pool => pool.all fun y =>
      if compatible s t perm x y used then
        search s t perm missing xs ((x,y)::used) (pool.filter (fun b => b != y))
      else true

/-- Every labelled injection into an eight-site table follows a branch of
the finite search. A passing search reconstructs the outside star at every
anchor already used and every anchor still to be placed. -/
theorem sound (s t : Table) (perm : Array Nat) (missing : List Nat)
    (todo : List Nat) (used : List Pair) (pool : List Nat) (f : Nat → Nat) (v : Nat)
    (pass : search s t perm missing todo used pool=true) (outside : v∈pool)
    (present : ∀ x ∈ todo, f x∈pool)
    (separate : ∀ x ∈ todo, v≠f x)
    (distinct : ∀ x ∈ todo, ∀ y ∈ todo, x≠y → f x≠f y)
    (nodup : todo.Nodup)
    (against : ∀ x ∈ todo, ∀ p ∈ used, edge s x p.1=colour perm (edge t (f x) p.2))
    (inside : ∀ x ∈ todo, ∀ y ∈ todo, x≠y → edge s x y=colour perm (edge t (f x) (f y))) :
    ∃ a ∈ missing, (∀ x ∈ todo, edge s a x=colour perm (edge t v (f x))) ∧
      ∀ p ∈ used, edge s a p.1=colour perm (edge t v p.2) := by
  induction todo generalizing used pool with
  | nil =>
    have done := List.all_eq_true.mp pass v outside
    obtain ⟨a,ha,check⟩ := List.any_eq_true.mp done
    refine ⟨a,ha,by simp,?_⟩
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp check p hp)
  | cons x xs ih =>
    have hx : x∈x::xs := .head _
    have tail (y) (hy : y∈xs) : y∈x::xs := .tail _ hy
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nodup
    have ne (y) (hy : y∈xs) : y≠x := fun eq => absent (eq ▸ hy)
    have check : compatible s t perm x (f x) used=true :=
      List.all_eq_true.mpr (fun p hp => decide_eq_true (against x hx p hp))
    have branch := List.all_eq_true.mp pass (f x) (present x hx)
    simp only [check,if_true] at branch
    obtain ⟨a,ha,rest,prior⟩ := ih ((x,f x)::used) (pool.filter (fun b => b != f x)) branch
      (List.mem_filter.mpr ⟨outside, by simpa using separate x hx⟩)
      (fun y hy => List.mem_filter.mpr
        ⟨present y (tail y hy), by simpa using distinct y (tail y hy) x hx (ne y hy)⟩)
      (fun y hy => separate y (tail y hy))
      (fun y hy z hz => distinct y (tail y hy) z (tail z hz)) unique
      (by
        intro y hy p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact inside y (tail y hy) x hx (ne y hy)
        · exact against y (tail y hy) p hp)
      (fun y hy z hz => inside y (tail y hy) z (tail z hz))
    refine ⟨a,ha,?_,fun p hp => prior p (.tail _ hp)⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact prior _ (.head _)
    · exact rest y hy

end Erdos132.SevenAnchor
#print axioms Erdos132.SevenAnchor.sound
