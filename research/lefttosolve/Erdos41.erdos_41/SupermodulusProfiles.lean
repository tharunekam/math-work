module
prelude
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.List.Nat.Sum
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.SupermodulusProfiles

/-- Positive multiples in the upper half have exactly the extremal half-count. -/
theorem upper_half_count (H d : Nat) : H/d - H/2/d = (H/d+1)/2 := by
  have swap : H/2/d = H/d/2 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm 2 d]
  rw [swap]
  have round (q : Nat) : q-q/2=(q+1)/2 := by omega
  exact round _

def proper (H d : Nat) : List Nat :=
  (List.range (H+1)).filter (fun t => decide (d<t ∧ t%d=0))

def profile (H : Nat) (weight : Nat → Nat) (d : Nat) : Nat :=
  weight d + ((proper H d).map weight).sum

private theorem sum_eq (xs : List Nat) (f g : Nat → Nat)
    (equal : ∀ x∈xs,f x=g x) : (xs.map f).sum=(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,equal a List.mem_cons_self]
    rw [ih (fun x hx => equal x (List.mem_cons_of_mem a hx))]

/-- All divisor occupancies determine every individual positive quotient label.
The proof permits any natural multiplicities. -/
theorem injective (H : Nat) (f g : Nat → Nat)
    (same : ∀ d,0<d → d≤H → profile H f d=profile H g d) :
    ∀ d,0<d → d≤H → f d=g d := by
  have recover : ∀ k d : Nat,H-d=k → 0<d → d≤H → f d=g d := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro d diff pos bound
      have tail := sum_eq (proper H d) f g (by
        intro t ht
        obtain ⟨inside,allowed⟩ := List.mem_filter.mp ht
        have hi := List.mem_range.mp inside
        have lo := (of_decide_eq_true allowed).1
        exact ih (H-t) (by omega) t rfl (by omega) (by omega))
      have eq := same d pos bound
      unfold profile at eq
      omega
  exact fun d pos bound => recover (H-d) d rfl pos bound

end Erdos41.SupermodulusProfiles
#print axioms Erdos41.SupermodulusProfiles.upper_half_count
#print axioms Erdos41.SupermodulusProfiles.injective
