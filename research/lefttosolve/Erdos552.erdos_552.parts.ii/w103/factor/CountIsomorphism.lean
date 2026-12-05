import CanonicalCount

namespace Ramsey552.CountIsomorphism
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.CanonicalCount

theorem lengthInvariant {A : Type} (xs ys : Enumeration A) : xs.elems.length=ys.elems.length := by
  have sums (l : List A) : sumOn l (fun _ => 1)=l.length := by
    induction l with
    | nil => rfl
    | cons v vs ih => simp [sumOn,ih,Nat.add_comm]
  rw [← sums,← sums, enumerationSum xs ys]

private theorem popMap {A B I : Type} [DecidableEq I] (f : A → B) (p : B → I)
    (is : List A) (i : I) : pop (fun a => p (f a)) i is = pop p i (is.map f) := by
  induction is with
  | nil => rfl
  | cons a as ih => simp [pop,ih]

theorem mappedWalk {A B : Type} {E : A → A → Prop} {H : B → B → Prop}
    (f : A → B) (inj : ∀ a b, f a=f b → a=b) (onto : ∀ b, ∃ a, f a=b)
    (edge : ∀ a b, E a b ↔ H (f a) (f b)) (x y : A) :
    Walk E x y ↔ Walk H (f x) (f y) := by
  constructor
  · intro w
    induction w with
    | refl => exact .refl _
    | tail w e ih => exact .tail ih ((edge _ _).mp e)
  · have lift {v : B} (w : Walk H (f x) v) : ∃ r, f r=v ∧ Walk E x r := by
      induction w with
      | refl => exact ⟨x,rfl,.refl _⟩
      | @tail b c w e ih =>
        obtain ⟨r,hr,p⟩ := ih
        obtain ⟨z,hz⟩ := onto c
        rw [← hr,← hz] at e
        exact ⟨z,hz,.tail p ((edge _ _).mpr e)⟩
    intro g
    obtain ⟨r,eq,w⟩ := lift g
    rw [inj r y eq] at w
    exact w

/-- The numerical count on quotient components is invariant under a
bijection that preserves and reflects edges. Both enumerations are
arbitrary verified duplicate-free complete finite lists. -/
theorem oddIsomorphism {A B : Type} {E : A → A → Prop} {H : B → B → Prop}
    (sE : ∀ a b, E a b → E b a) (sH : ∀ a b, H a b → H b a)
    (f : A → B) (inj : ∀ a b, f a=f b → a=b) (onto : ∀ b, ∃ a, f a=b)
    (edge : ∀ a b, E a b ↔ H (f a) (f b)) (xs : Enumeration A) (ys : Enumeration B) :
    odd E sE xs = odd H sH ys := by
  classical
  let C := canonicalCode H sH
  let code : Coding A _ E :=
    ⟨fun a => C.owner (f a), fun a b => (mappedWalk f inj onto edge a b).trans (C.correct _ _)⟩
  let is := canonicalLabels H sH ys
  rw [agrees sE xs xs code is, agrees sH ys (mapEnum xs f inj onto) C is]
  unfold codedOdd
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  exact popMap f C.owner xs.elems i

#print axioms lengthInvariant
#print axioms mappedWalk
#print axioms oddIsomorphism
end Ramsey552.CountIsomorphism
