/- SPDX-License-Identifier: Apache-2.0
At the first maximum of the ternary left profile, failure of the checked
S(q) bounds exposes either a strict intermediate height in the left prefix
or an excessive preceding right height. The static last-maximum U(p) test
has the corresponding failure disjunction. The S(q) branch gives a genuine
triangle when the right profile is bounded by the last X height and the first
X height is above the bottom of the ternary terrain.
-/
import W19CrossHostTriangle
import W19FirstHostTriangle
namespace W19FourHeights
open W19AlignedPhysicalTrees W19ExactChoices W19ExactWord W19GapSchedule

theorem noFour (a b c d : Height) (ab : val a<val b) (bc : val b<val c) (cd : val c<val d) : False := by
  have low : 1≤val a := by cases a <;> decide
  have high : val d≤3 := by cases d <;> decide
  omega

/-- The three S(q) tests at q>0, with X=u::(U++h::S) and right prefix V. -/
def SBounds (u h w : Height) (U S V : List Height) : Prop :=
  (∀ t∈U,val t≤val u) ∧ (∀ t∈U++h::S,val t≤val h) ∧ ∀ t∈V,val t≤val w

/-- The three U(p) tests with the genuine last endpoint w. Here A=X[p+1:],
B=X[:-1], V=Y[p:]. This definition is independent of game realizability. -/
def UBounds (u h w : Height) (A B V : List Height) : Prop :=
  (∀ t∈A,val t≤val w) ∧ (∀ t∈B,val t≤val h) ∧ ∀ t∈V,val t≤val u

private theorem failedBounds (u h w : Height) (A B V : List Height)
    (earlier : ∀ t∈A,val t<val h) (global : ∀ t∈B,val t≤val h)
    (failed : ¬((∀ t∈A,val t≤val u) ∧ (∀ t∈B,val t≤val h) ∧ ∀ t∈V,val t≤val w)) :
    (∃ t∈A,val u<val t ∧ val t<val h) ∨ ∃ y∈V,val w<val y := by
  by_cases fits : ∀ t∈A,val t≤val u
  · right
    by_contra! safe
    exact failed ⟨fits,global,safe⟩
  · left
    push Not at fits
    obtain ⟨t,ht,lo⟩ := fits
    exact ⟨t,ht,lo,earlier t ht⟩

theorem firstMaximumFailure (u h w : Height) (U S V : List Height)
    (first : ∀ t∈U,val t<val h) (global : ∀ t∈U++h::S,val t≤val h)
    (failed : ¬SBounds u h w U S V) :
    (∃ t∈U,val u<val t ∧ val t<val h) ∨ ∃ y∈V,val w<val y :=
  failedBounds u h w U _ V first global failed

theorem lastMaximumFailure (u h w : Height) (A B V : List Height)
    (last : ∀ t∈A,val t<val h) (global : ∀ t∈B,val t≤val h)
    (failed : ¬UBounds u h w A B V) :
    (∃ t∈A,val w<val t ∧ val t<val h) ∨ ∃ y∈V,val u<val y :=
  failedBounds w h u A B V last global failed

/-- The mirrored four-height conclusion is a theorem about the static U(p)
bounds at the last maximum. Only the stated Y suffix is needed here. -/
theorem lastMaximumBounds (u h w : Height) (A B V : List Height)
    (last : ∀ t∈A,val t<val h) (global : ∀ t∈B,val t≤val h)
    (lower : ∃ a : Height,val a<val w) (fit : ∀ y∈V,val y≤val u) : UBounds u h w A B V := by
  by_contra failed
  obtain ⟨a,aw⟩ := lower
  rcases lastMaximumFailure u h w A B V last global failed with ⟨t,_,wt,th⟩|⟨y,hy,uy⟩
  · exact noFour a w t h aw wt th
  · exact (Nat.not_lt_of_ge (fit y hy)) uy

/-- In a triangle-avoiding win the S(q) condition at a genuine first
maximum must fail. This transfers the static failure disjunction to the game. -/
theorem avoidedFirstMaximum (g : Family) (u h v w : Height) (U V S R beforeLast : List Height)
    (align : U.length=V.length) (size : S.length=R.length) (last : beforeLast++[w]=u::(U++h::S))
    (first : ∀ t∈U,val t<val h) (global : ∀ t∈U++h::S,val t≤val h)
    (hl : g.leftRecord=architectRecord (true,(u::(U++h::S)).map val))
    (hr : g.rightRecord=architectRecord (true,(v::(V++R)).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ExactTriangle g) :
    (∃ t∈U,val u<val t ∧ val t<val h) ∨ ∃ y∈v::V,val w<val y := by
  apply firstMaximumFailure u h w U S (v::V) first global
  rintro ⟨p,b,q⟩
  exact avoid (W19CrossHostTriangle.triangle g u h v w U V S R beforeLast align size last p b q hl hr floor win)

private theorem firstMax (u : Height) (xs : List Height) :
    ∃ P h S, u::xs=P++h::S ∧ (∀ a∈P,val a<val h) ∧ (∀ a∈u::xs,val a≤val h) := by
  induction xs generalizing u with
  | nil => exact ⟨[],u,[],rfl,by simp,by simp⟩
  | cons v xs ih =>
    obtain ⟨P,h,S,eq,past,bound⟩ := ih v
    by_cases le : val h≤val u
    · refine ⟨[],u,v::xs,rfl,by simp,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      · exact (bound a ha).trans le
    · refine ⟨u::P,h,S,congrArg (List.cons u) eq,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · exact past _ ha
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · exact bound a ha

/-- One ternary height below u suffices; that height need not occur in Y. -/
theorem endpointTriangle (g : Family) (u w : Height) (xs Y beforeLast : List Height)
    (size : xs.length=Y.length) (last : beforeLast++[w]=u::xs) (lower : ∃ a : Height,val a<val u)
    (fit : ∀ y∈Y,val y≤val w) (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,au⟩ := lower
  obtain ⟨P,h,S,eq,earlier,global⟩ := firstMax u xs
  cases P with
  | nil =>
    obtain ⟨head,_⟩ := List.cons.inj eq
    subst h
    exact W19FirstHostTriangle.triangle g u xs Y size.symm
      (fun t ht => global t (List.mem_cons_of_mem _ ht)) hl hr floor win
  | cons p U =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    subst p
    subst xs
    cases Y with
    | nil => simp at size
    | cons v ys =>
      have lens : U.length+S.length=ys.length := by simp at size;omega
      let V := ys.take U.length
      let R := ys.drop U.length
      have spl : V++R=ys := List.take_append_drop ..
      have align : U.length=V.length := by simp [V,←lens]
      have rest : S.length=R.length := by simp [R,←lens]
      by_contra avoid
      have attempt := avoidedFirstMaximum g u h v w U V S R beforeLast align rest last
        (fun t ht => earlier t (List.mem_cons_of_mem _ ht))
        (fun t ht => global t (List.mem_cons_of_mem _ ht)) hl (by simpa [spl] using hr) floor win avoid
      rcases attempt with ⟨t,_,ut,th⟩|⟨y,hy,wy⟩
      · exact noFour a u t h au ut th
      · have incl : y∈v::ys := by
          rw [←spl]
          rcases List.mem_cons.mp hy with rfl|hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ hy)
        exact (Nat.not_lt_of_ge (fit y incl)) wy

/-- The stated conditional four-height theorem: nonempty Y, strictly below
the first height of X, and bounded by its last height. -/
theorem conditionalFourHeight (g : Family) (u w : Height) (xs Y beforeLast : List Height)
    (size : xs.length=Y.length) (last : beforeLast++[w]=u::xs) (nonempty : Y≠[])
    (belowFirst : ∀ y∈Y,val y<val u) (fitLast : ∀ y∈Y,val y≤val w)
    (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil Y nonempty
  exact endpointTriangle g u w xs Y beforeLast size last ⟨a,belowFirst a ha⟩ fitLast hl hr floor win
end W19FourHeights
