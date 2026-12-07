module
prelude
public import Init

@[expose] public section
namespace W868.SixWheel

universe u

abbrev V := Fin 6
abbrev Colour := Fin 4

def adjacent (i j : V) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  a != b && (a == 0 || b == a+1 || (a == 1 && b == 5))

def colour (i : V) : Colour := [3,0,1,0,1,2].getD i.val 0

def triangle (i j k : V) : Prop :=
  adjacent i j = true ∧ adjacent i k = true ∧ adjacent j k = true

instance (i j k : V) : Decidable (triangle i j k) := by unfold triangle; infer_instance

private theorem mono_close : ∀ i j : V, i ≠ j → colour i = colour j →
    ∃ u v : V, adjacent u v = true ∧ adjacent i u = true ∧ adjacent i v = true ∧
      adjacent j u = true ∧ adjacent j v = true := by decide

private theorem rainbow : ∀ i j k l : V,
    colour i = 0 → colour j = 1 → colour k = 2 → colour l = 3 →
    triangle i j k ∨ triangle i j l ∨ triangle i k l ∨ triangle j k l := by decide

/-- A five-wheel inside a K₄-free graph can be precoloured so that every
vertex outside the wheel misses a colour on its neighbors in the wheel. -/
theorem precolour {X : Type u} (R : V → V → Prop) (N : X → V → Prop)
    (irr : ∀ i, ¬ R i i)
    (free : ∀ i j k l, R i j → R i k → R i l → R j k → R j l → R k l → False)
    (external : ∀ x i j k, N x i → N x j → N x k → R i j → R i k → R j k → False)
    (p g : V → V) (right : ∀ i, p (g i) = i)
    (ring : ∀ i j, adjacent i j = true → R (p i) (p j)) :
    ∃ f : V → Colour, (∀ i j, R i j → f i ≠ f j) ∧
      ∀ x : X, ∃ c : Colour, ∀ i, N x i → f i ≠ c := by
  classical
  refine ⟨fun i => colour (g i), ?_, ?_⟩
  · intro i j adj same
    have different : g i ≠ g j := by
      intro eq
      have ij : i = j := (right i).symm.trans ((congrArg p eq).trans (right j))
      subst j
      exact irr i adj
    obtain ⟨u,v,uv,iu,iv,ju,jv⟩ := mono_close (g i) (g j) different same
    have ij : R (p (g i)) (p (g j)) := by simpa only [right] using adj
    exact free _ _ _ _ ij (ring _ _ iu) (ring _ _ iv) (ring _ _ ju) (ring _ _ jv) (ring _ _ uv)
  · intro x
    apply Classical.byContradiction
    intro no
    have seen (c : Colour) : ∃ i : V, N x (p i) ∧ colour i = c := by
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨c, ?_⟩
      intro i ni same
      exact miss ⟨g i, by simpa only [right] using ni, same⟩
    obtain ⟨i,ni,ci⟩ := seen 0
    obtain ⟨j,nj,cj⟩ := seen 1
    obtain ⟨k,nk,ck⟩ := seen 2
    obtain ⟨l,nl,cl⟩ := seen 3
    have bad (a b c : V) (na : N x (p a)) (nb : N x (p b)) (nc : N x (p c))
        (t : triangle a b c) : False :=
      external _ _ _ _ na nb nc (ring _ _ t.1) (ring _ _ t.2.1) (ring _ _ t.2.2)
    rcases rainbow i j k l ci cj ck cl with h | h | h | h
    · exact bad _ _ _ ni nj nk h
    · exact bad _ _ _ ni nj nl h
    · exact bad _ _ _ ni nk nl h
    · exact bad _ _ _ nj nk nl h

end W868.SixWheel

#print axioms W868.SixWheel.precolour
