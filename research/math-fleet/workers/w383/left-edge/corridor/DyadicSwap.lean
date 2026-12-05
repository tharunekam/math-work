import Init

/-! Constructive dyadic pumping for the phase swap of a finite Rule 30 corridor.
This lemma applies to any length-labelled walks preserved by an involution. -/

namespace Rule30Corridor

inductive Walk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop
  | nil (a : V) : Walk edge 0 a a
  | step {a b c : V} {n : Nat} : edge a b → Walk edge n b c → Walk edge (n+1) a c

namespace Walk

theorem join {V : Type} {E : V → V → Prop} {a b c : V} {n m : Nat}
    (first : Walk E n a b) (second : Walk E m b c) : Walk E (n+m) a c := by
  induction first with
  | nil => simpa only [Nat.zero_add] using second
  | @step u v w k uv rest ih =>
    rw [show k+1+m=k+m+1 by omega]
    exact Walk.step uv (ih second)

theorem mapped {V : Type} {E : V → V → Prop} {a b : V} {n : Nat}
    (J : V → V) (h : ∀u v, E u v → E (J u) (J v)) (path : Walk E n a b) :
    Walk E n (J a) (J b) := by
  induction path with
  | nil => exact Walk.nil _
  | step uv rest ih => exact Walk.step (h _ _ uv) ih

theorem twice {V : Type} {E : V → V → Prop} {u v w : V} {e : Nat}
    (a : Walk E (2^e) u v) (b : Walk E (2^e) v w) : Walk E (2^(e+1)) u w := by
  rw [Nat.pow_succ,show 2^e*2=2^e+2^e by omega]
  exact a.join b

theorem loop_later {V : Type} {E : V → V → Prop} {u : V} {e : Nat}
    (base : Walk E (2^e) u u) (f : Nat) (le : e≤f) : Walk E (2^f) u u := by
  induction f with
  | zero =>
    have eq : e=0 := by omega
    simpa only [eq] using base
  | succ f ih =>
    by_cases last : e=f+1
    · simpa only [last] using base
    · have prev := ih (by omega)
      exact prev.twice prev

end Walk

/-- Once two different dyadic half-periods realize the same phase-swapped start,
every dyadic half-period from the second onward also realizes it. -/
theorem dyadic_swap_tail {V : Type} {E : V → V → Prop}
    (J : V → V) (sym : ∀u v, E u v → E (J u) (J v)) (u : V) (inv : J (J u)=u)
    {e f : Nat} (lt : e<f) (short : Walk E (2^e) u (J u))
    (long : Walk E (2^f) u (J u)) :
    ∀g, f≤g → Walk E (2^g) u (J u) := by
  have back := short.mapped J sym
  rw [inv] at back
  have loop := short.twice back
  intro g fg
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases last : f=g+1
    · simpa only [last] using long
    · have before : f≤g := by omega
      exact (loop.loop_later g (by omega)).twice (ih before)

end Rule30Corridor
#print axioms Rule30Corridor.Walk.join
#print axioms Rule30Corridor.Walk.mapped
#print axioms Rule30Corridor.Walk.twice
#print axioms Rule30Corridor.Walk.loop_later
#print axioms Rule30Corridor.dyadic_swap_tail
