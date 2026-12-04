/- SPDX-License-Identifier: Apache-2.0
Arbitrary-height outside completion after the common middle leaf. The
third owner discloses its two independent root quotas at its turn.
Its first-only leaves can continue through arbitrarily many live returns.
Adapted from @aliuyar1234's accepted Erdős 591 outside completion.
-/
import W19OutsideAbsorption
import W19OutsideRoot

namespace W19OutsideTermination
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19CursorTransfer W19ControlShape W19LateCursorStack W19MarkedCuts W19WeaveTokens
  W19OutsideAbsorption W19OutsideAdvance W19NestedFirstCut

structure Context (A B C : Type) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : Option (A × B × Bool) → Prop
  Q : Option (A × C × Bool) → Prop
  R : Option (B × C × Bool) → Prop
  badQ : ¬ Q none
  badR : ¬ R none
  outsideQ : Outside Q
  y : Script B
  y' : Script B
  share : Transfers f y y'

def Context.promise {A B C} (g : Context A B C) (t : Option (A × C × Bool)) : Prop :=
  g.Q t ∧ pairProperty (fun x => Force g.f (fun y => g.P (some (x,y,false))) g.y) (fun _ => True) t

def Context.closed {A B C} (g : Context A B C) : Prop :=
  ∃ x y z side, g.P (some (x,y,false)) ∧ g.Q (some (x,z,false)) ∧ g.R (some (y,z,side))

theorem walkLeft {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop) (bad : ¬P none)
    (q : Script B) (goal : Prop) (p : Script A) (a : ℕ) (win : PairTurn f P true p q a)
    (doneCase : ∀ x b, PairTurn f P true (.done x) q b → goal)
    (cutCase : ∀ x b, PairTurn f P false x q b → goal) : goal := by
  induction p generalizing a with
  | done x => exact doneCase x a win
  | cut x => exact cutCase x a win
  | architect t ih =>
    obtain ⟨i,hi⟩ := win
    exact ih i a hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := (leftTurnBuilder f P bad q t a win).exists
    exact ih _ _ hi

theorem finishForce {A L : Type} (p : Script A) (k : A → Option L)
    (P : Option L → Prop) (hb : ¬ P none) (f : ℕ → ℕ) (last : ℕ)
    (h : ((increasing (p.finish k none) last).score P).outcome f true) :
    Force f (fun x => P (k x)) p := by
  induction p generalizing last with
  | done => exact h
  | cut => exact False.elim (hb h)
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i last hi⟩
  | builder t ih =>
    change ∀ᶠ i in atTop, ((if last < f i then increasing ((t (f i)).finish k none) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h] with i hi
    split at hi
    · exact ih _ _ hi
    · exact False.elim (hb hi)

private theorem forceWitness {A : Type} (f : ℕ → ℕ) (p : Script A) (U : A → Prop)
    (h : Force f U p) : ∃ a, U a := by
  induction p with
  | done x => exact ⟨x,h⟩
  | cut p ih => exact ih h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih i hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    exact ih _ hi

private theorem forceMono {A : Type} (f : ℕ → ℕ) (p : Script A) (U V : A → Prop)
    (h : Force f U p) (imp : ∀ x, U x → V x) : Force f V p := by
  induction p with
  | done x => exact imp x h
  | cut p ih => exact ih h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i hi⟩
  | builder t ih => exact h.mono fun _ hi => ih _ hi

/-- If A has completed, preserve both its incident payoffs on the still
live BC play. The BC root and its current turn may be arbitrary. -/
theorem leftDone {A B C} (g : Context A B C) (x : A) (z z' : Script C)
    (share : Transfers g.f z z') (active : Bool) (a b : ℕ)
    (ac : PairTurn g.f g.promise true (.done x) z a) (bc : PairTurn g.f g.R active g.y' z' b) :
    g.closed := by
  let U := fun y => g.P (some (x,y,false))
  let V := fun w => g.Q (some (x,w,false))
  have promise := finishForce z (fun w => some (x,w,false)) g.promise (fun h => g.badQ h.1) g.f a ac
  obtain ⟨w,hw⟩ := forceWitness _ _ _ promise
  have uy : Keep g.f U g.y' := g.share _ hw.2.1
  have vz : Keep g.f V z' := share _ (forceMono _ _ _ _ promise (fun v h => h.1))
  have joined := retain g.f g.y' z' active b g.R U V uy vz bc
  obtain ⟨y,w',side,_,_,_,ok,_⟩ := completePairPosition g.f _ (fun h => g.badR h.1)
    (if active then g.y' else .cut g.y') z' b joined
  exact ⟨x,y,w',side,ok.2.1,ok.2.2,ok.1⟩

/-- Continue through all exclusive C cuts that AC still requires. Its
first-view script rank decreases on each recursive call. -/
theorem suffix {A B H} (g : Context A B (Value H)) (z : Port H) (x : Script A) (a b : ℕ)
    (ac : PairTurn g.f g.promise false x (z.view false) a)
    (bc : PairTurn g.f g.R false g.y' (z.view true) b) : g.closed := by
  have bad : ¬g.promise none := fun h => g.badQ h.1
  have dir : Outside g.promise := fun u v c h => g.outsideQ u v c h.1
  let L := PairTurn g.f g.promise false x
  let R := PairTurn g.f g.R false g.y'
  have al : ArchitectStep L := fun _ _ h => h
  rcases advance z g.f g.mono L R (rightTurnBuilder _ _ bad _) (rightTurnBuilder _ _ g.badR _)
    al a b (max a b) ac bc with quiet|⟨q,_,dec,hl,hr⟩
  · exact (rightActiveImpossible _ _ bad dir _ _ quiet a ac).elim
  · apply walkLeft g.f g.promise bad (q.view false) g.closed x q.value hl
    · intro u aa win
      exact leftDone g u _ _ (transfer q.stack g.f false true q.value) false aa q.value win hr
    · intro p aa win
      exact suffix g q p aa q.value win hr
termination_by W19BalancedDescent.rank (z.view false)
decreasing_by exact dec

/-- Once the middle shared leaf has handed control back to A in AB and
to the untouched root C in BC, complete all three genuine outside wins.
This is uniform in the third owner's physical height and all quotas. -/
theorem fromShared {A B : Type} (d : ℕ) (g : Context A B (Value (d+1)))
    (Pbad : ¬g.P none) (Pout : Outside g.P)
    (x x' : Script A) (shareA : Transfers g.f x x') (quiet : Plain g.y) (a b c : ℕ)
    (ab : PairTurn g.f g.P true x g.y a)
    (ac : PairTurn g.f g.Q true x' (root d) b) (bc : PairTurn g.f g.R false g.y' (root d) c) :
    g.closed := by
  have bad : ¬g.promise none := fun h => g.badQ h.1
  have dir : Outside g.promise := fun u v bit h => g.outsideQ u v bit h.1
  have keep : PairTurn g.f g.promise true x' (root d) b :=
    absorb _ _ _ Pbad Pout _ _ _ _ quiet shareA true a b ab ac
  apply walkLeft g.f g.promise bad (root d) g.closed x' b keep
  · intro u aa win
    exact leftDone g u _ _ (W19OutsideRoot.rootTransfer g.f d) false aa c win bc
  · intro p aa live
    obtain ⟨n,hn⟩ := live
    obtain ⟨m,hm⟩ := bc
    cases n with
    | zero => exact (rightActiveImpossible _ _ bad dir p _ (subFalsePlain (d+1)) aa hn).elim
    | succ n =>
      let L := PairTurn g.f g.promise false p
      let R := PairTurn g.f g.R false g.y'
      have al : ArchitectStep L := fun _ _ h => h
      obtain ⟨z,_,l,r⟩ := W19OutsideRoot.first g.f g.mono L R (rightTurnBuilder _ _ bad _)
        (rightTurnBuilder _ _ g.badR _) al n m aa c (max aa c) hn hm
      apply walkLeft g.f g.promise bad (z.view false) g.closed p z.value l
      · intro u i h
        exact leftDone g u _ _ (transfer z.stack g.f false true z.value) false i z.value h r
      · intro v i h
        exact suffix g z v i z.value h r

end W19OutsideTermination
