prelude
import Init.Classical
import Init.Tactics

namespace Erdos132.SixPinCoverage

inductive Pin where
  | a | b | c | d | e | f

def Three (P : Pin → Prop) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P i ∧ P j ∧ P k

def Four (P : Pin → Prop) : Prop :=
  ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ P i ∧ P j ∧ P k ∧ P l

def FrameIn (F : Pin → Pin → Pin → Prop) (P : Pin → Prop) : Prop :=
  ∃ i j k, F i j k ∧ P i ∧ P j ∧ P k

/-- Every two-class cover of six labeled probes contains four in the first class
or three in the second. Each branch explicitly supplies its distinct indices. -/
theorem four_or_three {P Q : Pin → Prop} (h : ∀ i, P i ∨ Q i) : Four P ∨ Three Q :=
  match h .a, h .b, h .c, h .d, h .e, h .f with
  | .inl h0, .inl h1, .inl h2, .inl h3, _, _ => .inl ⟨.a, .b, .c, .d, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h2, h3⟩
  | .inl h0, .inl h1, .inl h2, _, .inl h4, _ => .inl ⟨.a, .b, .c, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h2, h4⟩
  | .inl h0, .inl h1, .inl h2, _, _, .inl h5 => .inl ⟨.a, .b, .c, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h2, h5⟩
  | .inl h0, .inl h1, _, .inl h3, .inl h4, _ => .inl ⟨.a, .b, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h3, h4⟩
  | .inl h0, .inl h1, _, .inl h3, _, .inl h5 => .inl ⟨.a, .b, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h3, h5⟩
  | .inl h0, .inl h1, _, _, .inl h4, .inl h5 => .inl ⟨.a, .b, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h4, h5⟩
  | .inl h0, _, .inl h2, .inl h3, .inl h4, _ => .inl ⟨.a, .c, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h3, h4⟩
  | .inl h0, _, .inl h2, .inl h3, _, .inl h5 => .inl ⟨.a, .c, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h3, h5⟩
  | .inl h0, _, .inl h2, _, .inl h4, .inl h5 => .inl ⟨.a, .c, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h4, h5⟩
  | .inl h0, _, _, .inl h3, .inl h4, .inl h5 => .inl ⟨.a, .d, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h3, h4, h5⟩
  | _, .inl h1, .inl h2, .inl h3, .inl h4, _ => .inl ⟨.b, .c, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h3, h4⟩
  | _, .inl h1, .inl h2, .inl h3, _, .inl h5 => .inl ⟨.b, .c, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h3, h5⟩
  | _, .inl h1, .inl h2, _, .inl h4, .inl h5 => .inl ⟨.b, .c, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h4, h5⟩
  | _, .inl h1, _, .inl h3, .inl h4, .inl h5 => .inl ⟨.b, .d, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h3, h4, h5⟩
  | _, _, .inl h2, .inl h3, .inl h4, .inl h5 => .inl ⟨.c, .d, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h2, h3, h4, h5⟩
  | .inr h0, .inr h1, .inr h2, _, _, _ => .inr ⟨.a, .b, .c, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h2⟩
  | .inr h0, .inr h1, _, .inr h3, _, _ => .inr ⟨.a, .b, .d, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h3⟩
  | .inr h0, .inr h1, _, _, .inr h4, _ => .inr ⟨.a, .b, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h4⟩
  | .inr h0, .inr h1, _, _, _, .inr h5 => .inr ⟨.a, .b, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h1, h5⟩
  | .inr h0, _, .inr h2, .inr h3, _, _ => .inr ⟨.a, .c, .d, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h3⟩
  | .inr h0, _, .inr h2, _, .inr h4, _ => .inr ⟨.a, .c, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h4⟩
  | .inr h0, _, .inr h2, _, _, .inr h5 => .inr ⟨.a, .c, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h2, h5⟩
  | .inr h0, _, _, .inr h3, .inr h4, _ => .inr ⟨.a, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h3, h4⟩
  | .inr h0, _, _, .inr h3, _, .inr h5 => .inr ⟨.a, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h3, h5⟩
  | .inr h0, _, _, _, .inr h4, .inr h5 => .inr ⟨.a, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h0, h4, h5⟩
  | _, .inr h1, .inr h2, .inr h3, _, _ => .inr ⟨.b, .c, .d, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h3⟩
  | _, .inr h1, .inr h2, _, .inr h4, _ => .inr ⟨.b, .c, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h4⟩
  | _, .inr h1, .inr h2, _, _, .inr h5 => .inr ⟨.b, .c, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h2, h5⟩
  | _, .inr h1, _, .inr h3, .inr h4, _ => .inr ⟨.b, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h3, h4⟩
  | _, .inr h1, _, .inr h3, _, .inr h5 => .inr ⟨.b, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h3, h5⟩
  | _, .inr h1, _, _, .inr h4, .inr h5 => .inr ⟨.b, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h1, h4, h5⟩
  | _, _, .inr h2, .inr h3, .inr h4, _ => .inr ⟨.c, .d, .e, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h2, h3, h4⟩
  | _, _, .inr h2, .inr h3, _, .inr h5 => .inr ⟨.c, .d, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h2, h3, h5⟩
  | _, _, .inr h2, _, .inr h4, .inr h5 => .inr ⟨.c, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h2, h4, h5⟩
  | _, _, _, .inr h3, .inr h4, .inr h5 => .inr ⟨.d, .e, .f, (fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e), h3, h4, h5⟩

/-- Every four reference locations contain a noncollinear triple. -/
def NoFourOnLine (F : Pin → Pin → Pin → Prop) : Prop :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    F i j k ∨ F i j l ∨ F i k l ∨ F j k l

theorem four_frame {F : Pin → Pin → Pin → Prop} {P : Pin → Prop}
    (nf : NoFourOnLine F) (h : Four P) : FrameIn F P :=
  match h with
  | ⟨i,j,k,l,ij,ik,il,jk,jl,kl,pi,pj,pk,pl⟩ =>
    match nf i j k l ij ik il jk jl kl with
    | .inl a => ⟨i,j,k,a,pi,pj,pk⟩
    | .inr (.inl b) => ⟨i,j,l,b,pi,pj,pl⟩
    | .inr (.inr (.inl c)) => ⟨i,k,l,c,pi,pk,pl⟩
    | .inr (.inr (.inr d)) => ⟨j,k,l,d,pj,pk,pl⟩

/-- A seventh site with at most one unnamed positive spoke is recovered from
a named noncollinear triple, or from three equal radii. -/
theorem named_or_circumcenter {C : Type} (spoke : Pin → C) (named : C → Prop)
    (F : Pin → Pin → Pin → Prop) (nf : NoFourOnLine F)
    (one : ∀ i j, ¬named (spoke i) → ¬named (spoke j) → spoke i = spoke j) :
    FrameIn F (fun i => named (spoke i)) ∨ ∃ c, Three (fun i => spoke i = c) :=
  match four_or_three (fun i => Classical.em (named (spoke i))) with
  | .inl h => .inl (four_frame nf h)
  | .inr ⟨i,j,k,ij,ik,jk,ni,nj,nk⟩ =>
    .inr ⟨spoke i,i,j,k,ij,ik,jk,rfl,one j i nj ni,one k i nk ni⟩

private theorem three_not_two {A : Type} (pin : Pin → A)
    (inj : ∀ i j, pin i = pin j → i = j) (x y : A) :
    ¬Three (fun i => pin i = x ∨ pin i = y) :=
  fun ⟨i,j,k,ij,ik,jk,a,b,c⟩ =>
    match a,b,c with
    | .inl ax,.inl bx,_ => ij (inj i j (ax.trans bx.symm))
    | .inr ay,.inr byy,_ => ij (inj i j (ay.trans byy.symm))
    | .inl ax,_,.inl cx => ik (inj i k (ax.trans cx.symm))
    | .inr ay,_,.inr cy => ik (inj i k (ay.trans cy.symm))
    | _,.inl bx,.inl cx => jk (inj j k (bx.trans cx.symm))
    | _,.inr byy,.inr cy => jk (inj j k (byy.trans cy.symm))

theorem unaffected_frame {A : Type} (pin : Pin → A)
    (inj : ∀ i j, pin i = pin j → i = j) (x y : A)
    (F : Pin → Pin → Pin → Prop) (nf : NoFourOnLine F) :
    FrameIn F (fun i => pin i ≠ x ∧ pin i ≠ y) := by
  have cover : ∀ i, (pin i ≠ x ∧ pin i ≠ y) ∨ (pin i = x ∨ pin i = y) := by
    intro i
    exact match Classical.em (pin i = x), Classical.em (pin i = y) with
    | .inl hx, _ => .inr (.inl hx)
    | _, .inl hy => .inr (.inr hy)
    | .inr hx, .inr hy => .inl ⟨hx,hy⟩
  exact four_frame nf ((four_or_three cover).resolve_right (three_not_two pin inj x y))

#print axioms four_or_three
#print axioms four_frame
#print axioms named_or_circumcenter
#print axioms unaffected_frame
end Erdos132.SixPinCoverage
