import ControlShearSemantics

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def impact : Support → Nat → Support → Option Support
  | [], _, _ => none
  | false::_, 0, _ => none
  | true::xs, 0, s => some (false::join xs s)
  | b::xs, i+1, s => (impact xs i s).map (List.cons b)

theorem impact_changes : ∀ (m : Support) (i : Nat) (s u : Support),
    i+1+s.length=m.length → legal s → impact m i s = some u → changes m u
  | [], _, _, _, _, _, he => by simp [impact] at he
  | false::xs, 0, _, _, _, _, he => by simp [impact] at he
  | true::xs, 0, s, _, hl, hs, he => by
    cases he
    exact Or.inl ⟨rfl,rfl,s,by simp only [List.length_cons] at hl; omega,hs,rfl⟩
  | b::xs, i+1, s, u, hl, hs, he => by
    cases hm : impact xs i s with
    | none => simp [impact,hm] at he
    | some v =>
      simp only [impact,hm,Option.map_some,Option.some.injEq] at he
      subst u
      refine Or.inr ⟨rfl, impact_changes xs i s v ?_ hs hm⟩
      simp only [List.length_cons] at hl
      omega

def optionalValue : Option Support → Observation
  | none => fun _ => false
  | some m => value m

private theorem split_xor (t p q : Bool) :
    (t && p) ⊻ (t && q) = (t && (p ⊻ q)) := by
  cases t <;> cases p <;> cases q <;> rfl

private theorem set_pivot (a b c : Bool) :
    ((a ⊻ b) && c) ⊻ (a && c) = (c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem impact_semantics : ∀ (m : Support) (i : Nat) (s : Support),
    i+1+s.length=m.length → ∀ x,
    value m (lowerShear i s x) ⊻ value m x = optionalValue (impact m i s) x
  | [], _, _, h, _ => by simp at h
  | false::m, 0, s, _, x => by
    change value m (tail x) ⊻ value m (tail x) = false
    cases value m (tail x) <;> rfl
  | true::m, 0, s, h, x => by
    change (((x 0 ⊻ value s (tail x)) && value m (tail x)) ⊻ (x 0 && value m (tail x))) =
      value (join m s) (tail x)
    rw [set_pivot,join_value m s (by simp only [List.length_cons] at h; omega)]
  | b::m, i+1, s, h, x => by
    change (((!b || x 0) && value m (lowerShear i s (tail x))) ⊻
      ((!b || x 0) && value m (tail x))) = _
    rw [split_xor,impact_semantics m i s (by simp only [List.length_cons] at h; omega)]
    cases hv : impact m i s with
    | none => simp [impact,hv,optionalValue]
    | some u => simp [impact,hv,optionalValue,value]

theorem legal_impact (m : Support) (i : Nat) (s u : Support)
    (hw : i+1+s.length=m.length) (hm : legal m) (hs : legal s)
    (he : impact m i s=some u) :
    legal u ∧ u ≠ alternating true m.length := by
  have hc := impact_changes m i s u hw hs he
  refine ⟨stable m u hc hm,?_⟩
  intro eq
  exact alternating_not_changed m.length m hm (eq ▸ hc)

#print axioms impact_changes
#print axioms impact_semantics
#print axioms legal_impact

end Rule30Control
