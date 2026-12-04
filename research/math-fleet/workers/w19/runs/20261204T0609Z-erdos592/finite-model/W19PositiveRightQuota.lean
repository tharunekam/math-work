/- SPDX-License-Identifier: Apache-2.0
Finite-depth right-root positivity in a triangle-free graph game. The
height-two quantifier argument is due to @aliuyar1234 (accepted Erdős
591, 618a8ba165fb9d0097808c5bf546444d1790f289, Apache 2.0). Here the
root depth is arbitrary, the two positive wings may have distinct
adaptive decorations or even different value types, and arbitrary
winning terminal predicates are carried to a common triangle witness.
-/
import W19PlainWingFanning
namespace W19PositiveRightQuota
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19ScriptHeader W19DormantTransfer W19PlainWingFanning

private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done x => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

private theorem finishForce {A L : Type} (p : Script A) (k : A → Option L)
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

private theorem wingForce {A B : Type} (f : ℕ → ℕ) (hf : StrictMono f) (P : Option (A × B × Bool) → Prop)
    (x : Script A) (y : Script B) (hy : Plain y) (n : ℕ) (wing : PairTurn f P false x y n) :
    Force f (fun v => ∀ m, finishAgainst f P v x m) y := by
  have h : Live f P (rightView x) (y.bind done) n := by rw [bindDone]; exact wing
  exact plainPrefixForce f hf P (rightView x) y hy done n h


private theorem forceKeepWitness {A : Type} (f : ℕ → ℕ) (p : Script A) (P Q : A → Prop)
    (h : Force f P p) (hq : Keep f Q p) : ∃ x, P x ∧ Q x := by
  induction p with
  | done a => exact ⟨a,h,hq⟩
  | cut _ ih => exact ih h hq
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih _ hi (hq i)
  | builder t ih =>
    obtain ⟨i,hi,qi⟩ := (h.and hq).exists
    exact ih _ hi qi

/-- At arbitrary previously reached B/C positions, two plain right
handoffs into the left A decorations provide all the unary restrictions
needed to close an unrelated still-winning BC game. -/
theorem commonNeighborFromPlainHandoffs {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (x x' : Script A) (tx : Transfers f x x') (y y' : Script B) (z z' : Script C)
    (py : Plain y) (pz : Plain z) (ty : Transfers f y y') (tz : Transfers f z z')
    (P : Option (A × B × Bool) → Prop) (Q : Option (A × C × Bool) → Prop)
    (R : Option (B × C × Bool) → Prop) (badP : ¬P none) (badQ : ¬Q none) (badR : ¬R none)
    (a b c : ℕ) (active : Bool) (ab : PairTurn f P false x y a)
    (ac : PairTurn f Q false x' z b) (bc : PairTurn f R active y' z' c) :
    ∃ u v w side, P (some (u,v,true)) ∧ Q (some (u,w,true)) ∧ R (some (v,w,side)) := by
  let U := fun v => ∀ n, finishAgainst f P v x n
  let V := fun w => ∀ n, finishAgainst f Q w x' n
  obtain ⟨v,w,side,good,uv,vw⟩ := primaryWithRestrictions f hf R badR U V
    y y' z z' py pz (wingForce f hf P x y py a ab) (wingForce f hf Q x' z pz b ac)
    ty tz active c bc
  obtain ⟨u,qw,pv⟩ := forceKeepWitness f x' _ _
    (finishForce x' _ Q badQ f 0 (vw 0)) (tx _ (finishForce x _ P badP f 0 (uv 0)))
  exact ⟨u,v,w,side,pv,qw,good⟩

/-- Two independent actual winning right-unmarked handoffs can close
although the two earlier left residuals still have arbitrary nested
Architect choices and cuts. Only their one-way unary transfer is used. -/
theorem commonNeighborOfTransfer {A : Type} (f : ℕ → ℕ) (hf : StrictMono f) (d e : ℕ)
    (x x' : Script A) (tx : Transfers f x x')
    (P : Option (A × Value (d+1) × Bool) → Prop) (Q : Option (A × Value (e+1) × Bool) → Prop)
    (R : Option (Value (d+1) × Value (e+1) × Bool) → Prop)
    (badP : ¬P none) (badQ : ¬Q none) (badR : ¬R none)
    (a b c : ℕ) (active : Bool)
    (ab : PairTurn f P false x (sub (d+1) false) a) (ac : PairTurn f Q false x' (sub (e+1) false) b)
    (bc : PairTurn f R active (W19ControlShape.root d) (W19ControlShape.root e) c) :
    ∃ u v w side, P (some (u,v,true)) ∧ Q (some (u,w,true)) ∧ R (some (v,w,side)) := by
  exact commonNeighborFromPlainHandoffs f hf x x' tx _ _ _ _ (W19MarkedCuts.subFalsePlain (d+1))
    (W19MarkedCuts.subFalsePlain (e+1)) (unmarkedToRoot f d) (unmarkedToRoot f e)
    P Q R badP badQ badR a b c active ab ac bc

/-- A triangle-free graph excludes the zero-right-quota branch on any
self-transferable left residual. The positive conclusion concerns a
genuine winning continuation at the same clock and same subsequence. -/
theorem positiveQuotaAtCut (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (noTri : ∀ x y z, E x y → E x z → E y z → False)
    (floor : ℕ) (active : Bool)
    (rootWin : PairTurn f (edge E) active (W19ControlShape.root d) (W19ControlShape.root d) floor)
    (x : Script (Value (d+1))) (tx : Transfers f x x) (a : ℕ)
    (h : PairTurn f (edge E) false x (W19ControlShape.root d) a) :
    (¬ PairTurn f (edge E) false x (node 0 (sub d)) a) ∧
    ∃ r, PairTurn f (edge E) false x (node (r+1) (sub d)) a := by
  have noZero : ¬ PairTurn f (edge E) false x (node 0 (sub d)) a := by
    intro wing
    obtain ⟨u,v,w,_,ab,ac,bc⟩ := commonNeighborOfTransfer f hf d d x x tx (edge E) (edge E) (edge E)
      (fun h => h) (fun h => h) (fun h => h) a a floor active wing wing rootWin
    exact noTri u v w ab ac bc
  refine ⟨noZero,?_⟩
  obtain ⟨r,hr⟩ := h
  cases r with
  | zero => exact (noZero hr).elim
  | succ r => exact ⟨r,hr⟩

/-- In a triangle-free graph whose root pair is winning, the
iterated eventual quantifier of any single vertex neighborhood is false.
This is the quantitative alternative to choosing a first root mark. -/
theorem smallNeighborhood (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (noTri : ∀ x y z, E x y → E x z → E y z → False)
    (floor : ℕ) (active : Bool)
    (rootWin : PairTurn f (edge E) active (W19ControlShape.root d) (W19ControlShape.root d) floor)
    (u : Value (d+1)) : ¬ quant f (d+1) (E u) := by
  intro h
  have up := (subForce f (d+1) false (E u)).mpr h
  have pd := W19MarkedCuts.subFalsePlain (d+1)
  obtain ⟨v,w,_,bc,ab,ac⟩ := primaryWithRestrictions f hf (edge E) (fun h => h) (E u) (E u)
    _ _ _ _ pd pd up up (unmarkedToRoot f d) (unmarkedToRoot f d) active floor rootWin
  exact noTri u v w ab ac bc

private theorem forceWitness {A : Type} (f : ℕ → ℕ) (p : Script A) (P : A → Prop)
    (h : Force f P p) : ∃ x, P x := by
  induction p with
  | done a => exact ⟨a,h⟩
  | cut _ ih => exact ih h
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ih n hn
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    exact ih (f i) hi

private theorem rootForceQuant (f : ℕ → ℕ) (d : ℕ) (U : Value (d+1) → Prop)
    (h : Force f U (W19ControlShape.root d)) : quant f (d+1) U := by
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (subForce f (d+1) false U).mp hn
  | succ n => exact (subForce f (d+1) true U).mp ⟨n,hn⟩

/-- A winning full-root graph pair excludes a left source with no
Architect or cut remaining, regardless of its prior physical history. -/
theorem noPlainOpening (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (noTri : ∀ x y z, E x y → E x z → E y z → False) (a : ℕ)
    (h : PairTurn f (edge E) true (W19ControlShape.root d) (W19ControlShape.root d) a)
    (p : Script (Value (d+1))) (hp : Plain p) (floor : ℕ) :
    ¬ PairTurn f (edge E) true p (W19ControlShape.root d) floor := by
  intro z
  let right := W19ControlShape.root d
  let v := leftView (A := Value (d+1)) right
  have h0 : Live f (edge E) v (p.bind done) floor := by rw [bindDone]; exact z
  obtain ⟨u,hu⟩ := forceWitness f _ _ (plainPrefixForce f hf (edge E) v p hp done floor h0)
  have hu' : ((increasing (right.finish (fun y => some (u,y,false)) none) 0).score (edge E)).outcome f true := hu 0
  exact smallNeighborhood f hf d E noTri a true h u
    (rootForceQuant f d (E u) (finishForce right _ (edge E) (fun h => h) f 0 hu'))

/-- Arbitrarily high (finite) trees do not need a positive first root
assumption either: every successful first root digit is positive when
the other endpoint has a completely unrestricted root. -/
theorem positiveOpening (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (noTri : ∀ x y z, E x y → E x z → E y z → False) (a : ℕ)
    (h : PairTurn f (edge E) true (W19ControlShape.root d) (W19ControlShape.root d) a) :
    (¬ PairTurn f (edge E) true (node 0 (sub d)) (W19ControlShape.root d) a) ∧
    ∃ r, PairTurn f (edge E) true (node (r+1) (sub d)) (W19ControlShape.root d) a := by
  have noZero : ¬ PairTurn f (edge E) true (node 0 (sub d)) (W19ControlShape.root d) a :=
    noPlainOpening f hf d E noTri a h _ (W19MarkedCuts.subFalsePlain (d+1)) a
  refine ⟨noZero,?_⟩
  obtain ⟨r,hr⟩ := h
  cases r with
  | zero => exact (noZero hr).elim
  | succ r => exact ⟨r,hr⟩
end W19PositiveRightQuota
