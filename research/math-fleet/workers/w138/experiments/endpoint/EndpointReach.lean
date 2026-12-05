namespace Erdos107Endpoint

/-- One sign change is permitted across the four triples of an ordered quadruple. -/
def Packet (a b c d : Bool) : Prop :=
  (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)

def Implies (x y : Bool) : Prop := x = true → y = true

theorem left_true (a b c : Bool) :
    Packet a b c true ↔ Implies a b ∧ Implies b c := by
  unfold Packet Implies
  cases a <;> cases b <;> cases c <;> decide

theorem left_false (a b c : Bool) :
    Packet a b c false ↔ Implies c b ∧ Implies b a := by
  unfold Packet Implies
  cases a <;> cases b <;> cases c <;> decide

theorem right_true (a b c : Bool) :
    Packet true a b c ↔ Implies c b ∧ Implies b a := by
  unfold Packet Implies
  cases a <;> cases b <;> cases c <;> decide

theorem right_false (a b c : Bool) :
    Packet false a b c ↔ Implies a b ∧ Implies b c := by
  unfold Packet Implies
  cases a <;> cases b <;> cases c <;> decide

theorem avoid_opposite (x y : Bool) :
    (¬ (x = true ∧ y = false)) ↔ Implies x y := by
  unfold Implies
  cases x <;> cases y <;> decide

/-- Reachable endpoint signs are forced by a positive pin followed by implications. -/
inductive Reach {V : Type u} (pos : V → Prop) (edge : V → V → Prop) : V → Prop where
  | pin {v} : pos v → Reach pos edge v
  | step {a b} : Reach pos edge a → edge a b → Reach pos edge b

def Feasible {V : Type u} (pos neg : V → Prop) (edge : V → V → Prop) : Prop :=
  ∃ sign : V → Bool, (∀ v, pos v → sign v = true) ∧ (∀ v, neg v → sign v = false) ∧
    ∀ a b, edge a b → Implies (sign a) (sign b)

theorem feasible_iff {V : Type u} (pos neg : V → Prop) (edge : V → V → Prop) :
    Feasible pos neg edge ↔ ∀ v, neg v → ¬ Reach pos edge v := by
  constructor
  · rintro ⟨sign, hp, hn, he⟩ v hv h
    have forced {x} (hx : Reach pos edge x) : sign x = true := by
      induction hx with
      | pin h => exact hp _ h
      | step _ h ih => exact he _ _ h ih
    have bad : false = true := (hn v hv).symm.trans (forced h)
    cases bad
  · intro h
    classical
    refine ⟨fun v => decide (Reach pos edge v), ?_, ?_, ?_⟩
    · exact fun v hv => decide_eq_true (Reach.pin hv)
    · exact fun v hv => decide_eq_false (h v hv)
    · intro a b hab ha
      exact decide_eq_true (Reach.step (of_decide_eq_true ha) hab)

#print axioms left_true
#print axioms left_false
#print axioms right_true
#print axioms right_false
#print axioms avoid_opposite
#print axioms feasible_iff

end Erdos107Endpoint
