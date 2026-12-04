import ShortCore

namespace Erdos77KillerClosure

open Erdos77ShortCore

variable {P : Type*}

def negLit (a : P × Bool) : P × Bool := (a.1, !a.2)

@[simp] theorem negLit_negLit (a : P × Bool) : negLit (negLit a) = a := by
  rcases a with ⟨p,b⟩
  cases b <;> rfl

theorem opposite_false (paint : P → Bool) (a : P × Bool)
    (ha : paint a.1 = a.2) (hb : paint (negLit a).1 = (negLit a).2) : False := by
  rcases a with ⟨p,b⟩
  cases b <;> simp_all [negLit]

theorem path_append {F : Bool → P → P → Prop} {a b d : P × Bool}
    (hab : ImpPath F a b) (hbd : ImpPath F b d) : ImpPath F a d := by
  induction hab with
  | refl => exact hbd
  | step h _ ih => exact ImpPath.step h (ih hbd)

theorem short_imp_contra {F : Bool → P → P → Prop} {a b : P × Bool}
    (h : ShortImp F a b) : ShortImp F (negLit b) (negLit a) := by
  rcases a with ⟨p,c⟩
  rcases b with ⟨q,d⟩
  cases c <;> cases d <;> simp_all [ShortImp, negLit, or_comm]

theorem path_contra {F : Bool → P → P → Prop} {a b : P × Bool}
    (h : ImpPath F a b) : ImpPath F (negLit b) (negLit a) := by
  induction h with
  | refl => exact ImpPath.refl _
  | step hab _ ih =>
    exact path_append ih (ImpPath.step (short_imp_contra hab) (ImpPath.refl _))

theorem pins_extend (F : Bool → P → P → Prop) (old : P → Bool)
    (hsafe : ∀ c p q, F c p q → ¬ (old p = c ∧ old q = c))
    (T : P × Bool → Prop)
    (hcompat : ∀ a, T a → ∀ b, T b → ¬ ImpPath F a (negLit b)) :
    ∃ paint : P → Bool,
      (∀ c p q, F c p q → ¬ (paint p = c ∧ paint q = c)) ∧
      (∀ a, T a → paint a.1 = a.2) := by
  classical
  let H : P × Bool → Prop := fun b => ∃ a, T a ∧ ImpPath F a b
  have hclosed : ∀ a b, H a → ImpPath F a b → H b := by
    intro a b ha hab
    obtain ⟨u,hu,hua⟩ := ha
    exact ⟨u,hu,path_append hua hab⟩
  have hconsistent : ∀ a, H a → ¬ H (negLit a) := by
    intro a ha hn
    obtain ⟨u,hu,hua⟩ := ha
    obtain ⟨v,hv,hva⟩ := hn
    have hav : ImpPath F a (negLit v) := by
      simpa only [negLit_negLit] using path_contra hva
    exact hcompat u hu v hv (path_append hua hav)
  let paint : P → Bool := fun p =>
    if H (p,true) then true else if H (p,false) then false else old p
  have hforce : ∀ a, H a → paint a.1 = a.2 := by
    rintro ⟨p,b⟩ hp
    cases b
    · have hn : ¬ H (p,true) := by
        simpa [negLit] using hconsistent (p,false) hp
      simp [paint, hn, hp]
    · simp [paint, hp]
  have hunchanged : ∀ a, ¬ H a → ¬ H (negLit a) → paint a.1 = old a.1 := by
    rintro ⟨p,b⟩ ha hb
    cases b <;> simp [negLit] at hb <;> simp [paint, ha, hb]
  have hnotopp : ∀ a, paint a.1 = a.2 → ¬ H (negLit a) := by
    intro a ha hn
    exact opposite_false paint a ha (hforce _ hn)
  have hstep : ∀ a b, ShortImp F a b → paint a.1 = a.2 → paint b.1 = b.2 := by
    intro a b hab ha
    have hp : ImpPath F a b := ImpPath.step hab (ImpPath.refl _)
    by_cases hHa : H a
    · exact hforce b (hclosed a b hHa hp)
    have hnHa := hnotopp a ha
    have hoa : old a.1 = a.2 := by
      rw [← hunchanged a hHa hnHa]
      exact ha
    have hob := short_implication_sound F old hsafe hab hoa
    by_cases hHb : H b
    · exact hforce b hHb
    have hnHb : ¬ H (negLit b) := by
      intro hn
      exact hnHa (hclosed _ _ hn (path_contra hp))
    rw [hunchanged b hHb hnHb]
    exact hob
  refine ⟨paint, ?_, ?_⟩
  · intro c p q hF hbad
    have h := hstep (p,c) (q,!c) ⟨Or.inl hF,rfl⟩ hbad.1
    exact opposite_false paint (q,c) hbad.2 h
  · intro a ha
    exact hforce a ⟨a,ha,ImpPath.refl _⟩

theorem pins_compatible_iff (F : Bool → P → P → Prop) (old : P → Bool)
    (hsafe : ∀ c p q, F c p q → ¬ (old p = c ∧ old q = c))
    (T : P × Bool → Prop) :
    (∃ paint : P → Bool,
      (∀ c p q, F c p q → ¬ (paint p = c ∧ paint q = c)) ∧
      (∀ a, T a → paint a.1 = a.2)) ↔
    (∀ a, T a → ∀ b, T b → ¬ ImpPath F a (negLit b)) := by
  constructor
  · rintro ⟨paint,hs,ht⟩ a ha b hb hp
    exact opposite_false paint b (ht b hb) (short_path_sound F paint hs hp (ht a ha))
  · exact pins_extend F old hsafe T

theorem kill_long_of_compatible {I : Type*} (F : Bool → P → P → Prop)
    (old : P → Bool)
    (hsafe : ∀ c p q, F c p q → ¬ (old p = c ∧ old q = c))
    (K : I → P → Prop) (color : I → Bool) (kill : I → P)
    (hmem : ∀ i, K i (kill i))
    (hcompat : ∀ i j,
      ¬ ImpPath F (kill i, !(color i)) (negLit (kill j, !(color j)))) :
    ∃ paint : P → Bool,
      (∀ c p q, F c p q → ¬ (paint p = c ∧ paint q = c)) ∧
      (∀ i, ¬ ∀ p, K i p → paint p = color i) := by
  let T : P × Bool → Prop := fun a => ∃ i, a = (kill i, !(color i))
  have hc : ∀ a, T a → ∀ b, T b → ¬ ImpPath F a (negLit b) := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    exact hcompat i j
  obtain ⟨paint,hs,ht⟩ := pins_extend F old hsafe T hc
  refine ⟨paint,hs,?_⟩
  intro i h
  exact opposite_false paint (kill i,color i) (h _ (hmem i))
    (ht (kill i,!(color i)) ⟨i,rfl⟩)

end Erdos77KillerClosure

#print axioms Erdos77KillerClosure.negLit_negLit
#print axioms Erdos77KillerClosure.opposite_false
#print axioms Erdos77KillerClosure.path_append
#print axioms Erdos77KillerClosure.short_imp_contra
#print axioms Erdos77KillerClosure.path_contra
#print axioms Erdos77KillerClosure.pins_extend
#print axioms Erdos77KillerClosure.pins_compatible_iff
#print axioms Erdos77KillerClosure.kill_long_of_compatible
