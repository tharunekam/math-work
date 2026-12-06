import Std

namespace W163.IndependentLiftThreshold

def tri {V : Type} (g : V → V → Bool) (a b c : V) : Bool :=
  (g a b ^^ g a c) ^^ g b c

-- Equality of triangle syndromes determines an edge difference up to a cut.
theorem cut_from_equal_triangles (a b c x y z : Bool)
    (h : ((a ^^ b) ^^ c) = ((x ^^ y) ^^ z)) :
    (a ^^ x) = ((b ^^ y) ^^ (c ^^ z)) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

theorem equal_syndromes_cut {V : Type} (g h : V → V → Bool) (o : V)
    (ht : ∀ a b c, tri g a b c = tri h a b c) :
    ∀ a b, (g a b ^^ h a b) =
      ((g a o ^^ h a o) ^^ (g b o ^^ h b o)) := by
  intro a b
  exact cut_from_equal_triangles (g a b) (g a o) (g b o)
    (h a b) (h a o) (h b o) (ht a b o)

theorem cut_preserves_triangles (a b c u v w : Bool) :
    (((a ^^ (u ^^ v)) ^^ (b ^^ (u ^^ w))) ^^ (c ^^ (v ^^ w))) =
      ((a ^^ b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

theorem potential_extension {V : Type} (S : V → Prop) [DecidablePred S]
    (u : {x : V // S x} → Bool) :
    ∃ v : V → Bool, ∀ x : {x : V // S x}, v x.val = u x := by
  refine ⟨fun x => if h : S x then u ⟨x,h⟩ else false, ?_⟩
  intro x
  simp [x.property]

-- If a difference function is simultaneously a cut, then it is additive.
theorem xor_anchor_cancel (a b c : Bool) :
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem character_intersection {V : Type} (add : V → V → V)
    (o : V) (f u : V → Bool) (ho : ∀ x, add x o = x)
    (hc : ∀ x y, f (add x y) = (u x ^^ u y)) :
    ∀ x y, f (add x y) = (f x ^^ f y) := by
  intro x y
  have hx : f x = (u x ^^ u o) := by
    simpa only [ho] using hc x o
  have hy : f y = (u y ^^ u o) := by
    simpa only [ho] using hc y o
  rw [hc x y, hx, hy, xor_anchor_cancel]

-- Linear rank bookkeeping: two restrictions coupled on a common image.
theorem joint_codimension (e c e0 c0 : Nat)
    (hc : c ≤ e) (hc0 : c0 ≤ e0) (he : e0 ≤ e)
    (hsub : e0 - c0 ≤ e - c) (hcc : c0 ≤ c) :
    (2*e-e0) - (2*(e-c)-(e0-c0)) = 2*c-c0 := by omega

#print axioms cut_from_equal_triangles
#print axioms equal_syndromes_cut
#print axioms cut_preserves_triangles
#print axioms potential_extension
#print axioms xor_anchor_cancel
#print axioms character_intersection
#print axioms joint_codimension

end W163.IndependentLiftThreshold
