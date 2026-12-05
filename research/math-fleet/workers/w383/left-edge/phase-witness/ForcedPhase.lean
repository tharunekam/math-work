import Init

namespace Rule30ForcedPhase

def Update (a b c : Nat → Bool) : Prop := ∀t, c (t+1)=xor (a t) (b t || c t)

/-- Once the two drivers agree, an agreement of their driven bits persists. -/
theorem continue_eq {a b c A B C : Nat → Bool} {S : Nat}
    (actual : Update a b c) (model : Update A B C)
    (ea : ∀t, S≤t → a t=A t) (eb : ∀t, S≤t → b t=B t) (start : c S=C S) :
    ∀t, S≤t → c t=C t := by
  have reach (d : Nat) : c (S+d)=C (S+d) := by
    induction d with
    | zero => exact start
    | succ d ih =>
      change c ((S+d)+1)=C ((S+d)+1)
      rw [actual,model,ea _ (by omega),eb _ (by omega),ih]
  intro t ht
  rw [show t=S+(t-S) by omega]
  exact reach _

/-- The first positive driver resets the next true lattice column to its proposed word. -/
theorem reset_to_word {a b c A B C : Nat → Bool} {S q : Nat}
    (actual : Update a b c) (model : Update A B C)
    (ea : ∀t, S≤t → a t=A t) (eb : ∀t, S≤t → b t=B t) (sq : S≤q) (on : B q=true) :
    ∀t, q+1≤t → c t=C t := by
  apply continue_eq actual model (fun t h=>ea t (by omega)) (fun t h=>eb t (by omega))
  simp [actual q,model q,ea q sq,eb q sq,on]

private theorem neg_xor (a b : Bool) : !(xor a b)=xor a (!b) := by
  cases a <;> cases b <;> rfl

/-- With an identically white middle input, the two complementary phases exhaust
the possibilities even if their preceding transient is unknown. -/
theorem white_driver_two_phases {a b c A C : Nat → Bool} {S : Nat}
    (actual : Update a b c) (model : Update A (fun _=>false) C)
    (ea : ∀t, S≤t → a t=A t) (off : ∀t,S≤t → b t=false) :
    (∀t,S≤t → c t=C t) ∨ (∀t,S≤t → c t = !(C t)) := by
  by_cases eq : c S=C S
  · exact Or.inl (continue_eq actual model ea off eq)
  · have neg : c S = !(C S) := by
      cases e : c S <;> cases h : C S <;> simp_all
    have complement : Update A (fun _=>false) (fun t=> !(C t)) := by
      intro t
      change !(C (t+1))=xor (A t) (false || !(C t))
      rw [model]
      exact neg_xor _ _
    exact Or.inr (continue_eq actual complement ea off neg)

def parity (a : Nat → Bool) (S : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (a (S+n)) (parity a S n)

/-- Odd left-word weight toggles the driven bit after exactly p steps. -/
theorem white_driver_parity {a b c : Nat → Bool} {S : Nat}
    (actual : Update a b c) (off : ∀t, S≤t → b t=false) (p : Nat) :
    c (S+p)=xor (parity a S p) (c S) := by
  induction p with
  | zero => change c S=xor false (c S); cases c S <;> rfl
  | succ p ih =>
    change c ((S+p)+1)=xor (xor (a (S+p)) (parity a S p)) (c S)
    rw [actual,off _ (by omega),Bool.false_or,ih]
    cases a (S+p) <;> cases parity a S p <;> cases c S <;> rfl

end Rule30ForcedPhase
#print axioms Rule30ForcedPhase.continue_eq
#print axioms Rule30ForcedPhase.reset_to_word
#print axioms Rule30ForcedPhase.white_driver_two_phases
#print axioms Rule30ForcedPhase.white_driver_parity
