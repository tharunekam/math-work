prelude
import ControlSubstitution

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def readANF : Support → Observation → Bool
  | [], f => f (fun _ => false)
  | false::ss, f => readANF ss (fun t => f (prepend false t))
  | true::ss, f => readANF ss (fun t => f (prepend false t) ⊻ f (prepend true t))

private theorem shuffle (a b c d : Bool) :
    (a ⊻ b) ⊻ (c ⊻ d) = (a ⊻ c) ⊻ (b ⊻ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem read_zero : ∀ m, readANF m (fun _ => false) = false
  | [] => rfl
  | false::m => read_zero m
  | true::m => read_zero m

theorem read_add : ∀ (m : Support) (f g : Observation),
    readANF m (fun x => f x ⊻ g x) = readANF m f ⊻ readANF m g
  | [],f,g => rfl
  | false::m,f,g => read_add m _ _
  | true::m,f,g => by
    change readANF m (fun x => (f (prepend false x) ⊻ g (prepend false x)) ⊻
      (f (prepend true x) ⊻ g (prepend true x))) = _
    have eq : (fun x => (f (prepend false x) ⊻ g (prepend false x)) ⊻ (f (prepend true x) ⊻ g (prepend true x))) =
        (fun x => (f (prepend false x) ⊻ f (prepend true x)) ⊻ (g (prepend false x) ⊻ g (prepend true x))) :=
      funext fun _ => shuffle _ _ _ _
    rw [eq]
    exact read_add m _ _

private theorem repeated (b : Bool) : b ⊻ b = false := by cases b <;> rfl
private theorem xor_left_zero (b : Bool) : false ⊻ b = b := by cases b <;> rfl

theorem read_monomial : ∀ (m s : Support), m.length=s.length →
    readANF m (value s) = decide (m=s)
  | [],[],_ => rfl
  | [],_::_,h => by simp at h
  | _::_,[],h => by simp at h
  | false::m,false::s,h => by
    change readANF m (value s) = _
    rw [read_monomial m s (Nat.succ.inj h)]
    simp
  | false::m,true::s,_ => by
    change readANF m (fun _ => false) = _
    rw [read_zero]
    simp
  | true::m,false::s,_ => by
    change readANF m (fun x => value s x ⊻ value s x) = _
    simp only [repeated,read_zero]
    simp
  | true::m,true::s,h => by
    change readANF m (fun x => false ⊻ value s x) = _
    simp only [xor_left_zero]
    rw [read_monomial m s (Nat.succ.inj h)]
    simp

def valueList : List Support → Observation
  | [] => fun _ => false
  | m::ms => fun a => value m a ⊻ valueList ms a

private theorem altlen (b : Bool) (n : Nat) : (alternating b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) (ih (!b))

theorem alternating_invariant_basis (m : Support) (i : Nat) (s : Support)
    (hw : i+1+s.length=m.length) (hm : legal m) (hs : legal s) :
    let k := alternating true m.length
    readANF k (fun x => value m (lowerShear i s x)) = readANF k (value m) := by
  intro k
  have iden : (fun x => value m (lowerShear i s x) ⊻ value m x) =
      optionalValue (impact m i s) := funext (impact_semantics m i s hw)
  have charge := congrArg (readANF k) iden
  rw [read_add] at charge
  have zero : readANF k (optionalValue (impact m i s)) = false := by
    cases he : impact m i s with
    | none => exact read_zero k
    | some u =>
      have hc := impact_changes m i s u hw hs he
      have hl : k.length=u.length := (altlen true m.length).trans (change_length m u hc)
      have hu := (legal_impact m i s u hw hm hs he).2
      exact (read_monomial k u hl).trans (decide_eq_false (fun eq => hu eq.symm))
  rw [zero] at charge
  cases a : readANF k (fun x => value m (lowerShear i s x)) <;>
    cases b : readANF k (value m) <;> simp_all

#print axioms read_monomial
#print axioms alternating_invariant_basis

end Rule30Control
