/-
Once the shared right vertex is plain, close the other two games using
unary endpoint restrictions transferred to the still-active AB decorations.
Force, Keep, Transfers and the private witness lemmas are from the accepted
Erdős 591 proof @aliuyar1234, Apache 2.0, upstream commit
618a8ba165fb9d0097808c5bf546444d1790f289. The final theorem is new w19 work.
-/
import W19PlainFinish
namespace W19FinishTransfer
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script

def Force {A : Type} (f : ℕ → ℕ) (P : A → Prop) : Script A → Prop
  | .done x => P x
  | .architect t => ∃ n, Force f P (t n)
  | .builder t => ∀ᶠ k in atTop, Force f P (t (f k))
  | .cut p => Force f P p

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

def Keep {A : Type} (f : ℕ → ℕ) (P : A → Prop) : Script A → Prop
  | .done x => P x
  | .architect t => ∀ n, Keep f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keep f P (t (f k))
  | .cut p => Keep f P p

private def Keeps {A : Type} (f : ℕ → ℕ) (P : A → Prop) : LabelledGame A → Prop
  | .terminal x => P x
  | .architect t => ∀ n, Keeps f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keeps f P (t (f k))

private theorem keepsFinish {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (k : A → B) (bad : B) (hb : Q bad) (h : Keep f P p)
    (hk : ∀ x, P x → Q (k x)) : Keeps f Q (p.finish k bad) := by
  induction p with
  | done x => exact hk x h
  | cut => exact hb
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

private theorem keepsUntil {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (q : Script A) (stop : A → LabelledGame B) (resume : Script A → LabelledGame B)
    (hs : ∀ x, P x → Keeps f Q (stop x))
    (hr : ∀ t, Keep f P t → Keeps f Q (resume t)) (h : Keep f P q) :
    Keeps f Q (q.untilCut stop resume) := by
  induction q with
  | done x => exact hs x h
  | cut t => exact hr t h
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

private def pairProperty {A B : Type} (P : A → Prop) (Q : B → Prop) :
    Option (A × B × Bool) → Prop
  | none => True
  | some (x,y,_) => P x ∧ Q y

private theorem keepsInterleave {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (q : Script B) (hp : Keep f P p) (hq : Keep f Q q) :
    Keeps f (pairProperty P Q) (p.interleave q) := by
  induction p generalizing q with
  | done x => exact keepsFinish _ _ _ _ _ _ trivial hq fun _ hy => ⟨hp,hy⟩
  | architect t ih => exact fun n => ih n q (hp n) hq
  | builder t ih => exact hp.mono fun n hn => ih _ q hn hq
  | cut t ih =>
    apply keepsUntil f Q _ q _ _ _ _ hq
    · intro y hy
      exact keepsFinish _ _ _ _ _ _ trivial hp fun _ hx => ⟨hx,hy⟩
    · exact fun r hr => ih r hp hr

private theorem keepsIncreasing {A : Type} (f : ℕ → ℕ) (P : Option A → Prop)
    (hb : P none) (t : LabelledGame (Option A)) (last : ℕ) (h : Keeps f P t) :
    Keeps f P (increasing t last) := by
  induction t generalizing last with
  | terminal => exact h
  | architect t ih => exact fun n => ih n last (h n)
  | builder t ih =>
    apply h.mono
    intro i hi
    change Keeps f P (if last < f i then _ else _)
    split
    · exact ih _ _ hi
    · exact hb

private theorem winningWitness {A : Type} (t : LabelledGame A) (f : ℕ → ℕ) (P Q : A → Prop)
    (h : (t.score P).outcome f true) (hq : Keeps f Q t) : ∃ a, P a ∧ Q a := by
  induction t with
  | terminal a => exact ⟨a,h,hq⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ih _ hi (hq i)
  | builder t ih =>
    obtain ⟨i,hi,qi⟩ := (h.and hq).exists
    exact ih _ hi qi

def Transfers {A : Type} (f : ℕ → ℕ) (p q : Script A) : Prop :=
  ∀ P, Force f P p → Keep f P q

/-- Early C closure, while AB may still have any number of strict cuts. The
two physical left-vertex residual pairs must carry genuine unary Transfers.
The AB completion's Boolean belongs to P; for an inside payoff P forces true.
No equality of the two decorations is required. -/
theorem closeAfterRightPlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × B × Bool) → Prop) (Q : Option (A × C × Bool) → Prop)
    (R : Option (B × C × Bool) → Prop) (badP : ¬ P none) (badQ : ¬ Q none) (badR : ¬ R none)
    (x x' : Script A) (y y' : Script B) (z : Script C) (hz : Plain z)
    (tx : Transfers f x x') (ty : Transfers f y y') (active : Bool)
    (a b c floor : ℕ) (ab : PairTurn f P active x' y' a)
    (ac : PairTurn f Q false x z b) (bc : PairTurn f R false y z c) :
    ∃ (u : A) (v : B) (w : C) (side : Bool),
      P (some (u,v,side)) ∧ Q (some (u,w,true)) ∧ R (some (v,w,true)) := by
  obtain ⟨w,last,_,au,bv⟩ := handoffRightPlain f hf Q R badQ badR x y z hz b c floor ac bc
  let U := fun u : A => Q (some (u,w,true))
  let V := fun v : B => R (some (v,w,true))
  have hu : Keep f U x' := tx U (finishForce x _ Q badQ f _ au)
  have hv : Keep f V y' := ty V (finishForce y _ R badR f _ bv)
  let p := if active then x' else .cut x'
  have hpu : Keep f U p := by cases active <;> exact hu
  obtain ⟨l,hl,hv'⟩ := winningWitness (increasing (p.interleave y') a) f P (pairProperty U V)
    ab (keepsIncreasing _ _ trivial _ _ (keepsInterleave f U V p y' hpu hv))
  cases l with
  | none => exact (badP hl).elim
  | some t =>
    obtain ⟨u,v,side⟩ := t
    exact ⟨u,v,w,side,hl,hv'.1,hv'.2⟩

end W19FinishTransfer
