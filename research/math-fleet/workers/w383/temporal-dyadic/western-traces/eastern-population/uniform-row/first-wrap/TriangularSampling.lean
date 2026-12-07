prelude
import RightFrontCriterion

namespace Rule30FrontSampling
open Rule30FirstWrap (front front_tick)
open Rule30PairSeparation (RuleLaw)

/-- A right-front prefix in increasing order of distance from its right edge. -/
def Word : Nat → Type
  | 0 => Unit
  | n+1 => Word n × Bool

def edge : (n : Nat) → Word n → Bool × Bool
  | 0, _ => (false,false)
  | n+1, (w,b) => (b,(edge n w).1)

def step : (n : Nat) → Word n → Word n
  | 0, _ => ()
  | n+1, (w,b) => (step n w,b ^^ ((edge n w).1 || (edge n w).2))

def advance (n : Nat) : Nat → Word n → Word n
  | 0, w => w
  | t+1, w => step n (advance n t w)

theorem advance_prefix (n t : Nat) (w : Word n) (b : Bool) :
    (advance (n+1) t (w,b)).1 = advance n t w := by
  induction t with
  | zero => rfl
  | succ t ih => change step n _ = step n _; rw [ih]

private theorem rotate (b c f:Bool) : ((b ^^ c) ^^ f)=(b ^^ (c ^^ f)) := by
  cases b <;> cases c <;> cases f <;> rfl

/-- For a fixed shorter prefix the outermost input bit acts by XOR at every observation time. -/
theorem advance_last (n t : Nat) (w : Word n) (b : Bool) :
    (advance (n+1) t (w,b)).2 = (b ^^ (advance (n+1) t (w,false)).2) := by
  induction t with
  | zero => cases b <;> rfl
  | succ t ih =>
    change ((advance (n+1) t (w,b)).2 ^^ _) = (b ^^ ((advance (n+1) t (w,false)).2 ^^ _))
    rw [ih,advance_prefix,advance_prefix,rotate]

/-- Sample successive sites at arbitrarily prescribed, independently chosen nonnegative times. -/
def sample (time : Nat → Nat) : (n : Nat) → Word n → Word n
  | 0, _ => ()
  | n+1, (w,b) => (sample time n w,(advance (n+1) (time n) (w,b)).2)

def recover (time : Nat → Nat) : (n : Nat) → Word n → Word n
  | 0, _ => ()
  | n+1, (v,c) =>
    let w := recover time n v
    (w,c ^^ (advance (n+1) (time n) (w,false)).2)

private theorem cancel (b c:Bool) : ((b ^^ c) ^^ c)=b := by cases b <;> cases c <;> rfl

theorem recover_sample (time : Nat → Nat) (n : Nat) (w : Word n) :
    recover time n (sample time n w) = w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    rcases w with ⟨v,b⟩
    simp only [sample,recover,ih,advance_last n (time n) v b,cancel]
    rfl

theorem sample_recover (time : Nat → Nat) (n : Nat) (v : Word n) :
    sample time n (recover time n v) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases v with ⟨w,c⟩
    change (sample time n (recover time n w),_) = (w,c)
    rw [ih,advance_last,cancel]

/-- There is exactly one initial prefix for each prescribed vector of site-time samples. -/
theorem unique_initial (time : Nat → Nat) (n : Nat) (v : Word n) :
    ∃ w : Word n, sample time n w = v ∧ ∀ u, sample time n u = v → u = w := by
  refine ⟨recover time n v,sample_recover time n v,?_⟩
  intro u hu
  rw [←hu,recover_sample]

/-- The concrete prefix of a spacetime satisfying the usual Rule 30 convention. -/
def frontWord (x : Nat → Int → Bool) (t : Nat) : (n : Nat) → Word n
  | 0 => ()
  | n+1 => (frontWord x t n,front x (n:Int) t)

private theorem prefix_edge (x : Nat → Int → Bool)
    (vac : ∀ t : Nat, ∀ j : Int, j < 0 → front x j t=false) (t n : Nat) :
    edge n (frontWord x t n)=(front x ((n:Int)-1) t,front x ((n:Int)-2) t) := by
  induction n with
  | zero => simp [edge,vac]
  | succ n ih =>
    change (front x (n:Int) t,(edge n (frontWord x t n)).1)=_
    rw [ih]
    simp only [show (((n+1:Nat):Int)-1)=(n:Int) by omega,
      show (((n+1:Nat):Int)-2)=(n:Int)-1 by omega]

theorem step_prefix (x : Nat → Int → Bool) (ux : RuleLaw x)
    (vac : ∀ t : Nat, ∀ j : Int, j < 0 → front x j t=false) (t n : Nat) :
    step n (frontWord x t n)=frontWord x (t+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step n (frontWord x t n),_) = (frontWord x (t+1) n,front x (n:Int) (t+1))
    rw [ih,front_tick x ux,prefix_edge x vac]

theorem advance_actual (x : Nat → Int → Bool) (ux : RuleLaw x)
    (vac : ∀ t : Nat, ∀ j : Int, j < 0 → front x j t=false) (m n t : Nat) :
    advance n t (frontWord x m n)=frontWord x (m+t) n := by
  induction t with
  | zero => rfl
  | succ t ih => change step n _ = _; rw [ih,step_prefix x ux vac]; rfl

def observed (x : Nat → Int → Bool) (m : Nat) (time : Nat → Nat) :
    (n : Nat) → Word n
  | 0 => ()
  | n+1 => (observed x m time n,front x (n:Int) (m+time n))

/-- The bijective finite sampling map applies directly to the actual right-front orbit. -/
theorem sample_actual (x : Nat → Int → Bool) (ux : RuleLaw x)
    (vac : ∀ t : Nat, ∀ j : Int, j < 0 → front x j t=false)
    (m : Nat) (time : Nat → Nat) (n : Nat) :
    sample time n (frontWord x m n) = observed x m time n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (sample time n (frontWord x m n),(advance (n+1) (time n) (frontWord x m (n+1))).2)=_
    rw [ih,advance_actual x ux vac]; rfl

end Rule30FrontSampling
#print axioms Rule30FrontSampling.advance_last
#print axioms Rule30FrontSampling.recover_sample
#print axioms Rule30FrontSampling.sample_recover
#print axioms Rule30FrontSampling.unique_initial
#print axioms Rule30FrontSampling.advance_actual
#print axioms Rule30FrontSampling.sample_actual
