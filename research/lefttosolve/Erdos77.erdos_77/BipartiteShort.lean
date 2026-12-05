import ForestShort

namespace Erdos77BipartiteShort

variable {V : Type*}

/-- Reachability after the bipartite phase change. -/
inductive Reach (A : V → V → Prop) : V → V → Prop where
  | refl (v) : Reach A v v
  | tail {u v w} : Reach A u v → A v w → Reach A u w

theorem reach_preserves (A : V → V → Prop) (x : V → Bool)
    (h : ∀ u v, A u v → x u = true → x v = true)
    {u v : V} (r : Reach A u v) : x u = true → x v = true := by
  induction r with
  | refl => exact id
  | tail _ hedge ih => exact fun hu => h _ _ hedge (ih hu)

/-- A monotone implication system with units is feasible exactly when
no positive unit reaches a negative unit, including paths of length zero. -/
theorem monotone_feasible_iff (A : V → V → Prop) (Pos Neg : V → Prop) :
    (∃ x : V → Bool, (∀ v, Pos v → x v = true) ∧
      (∀ v, Neg v → x v = false) ∧
      (∀ u v, A u v → x u = true → x v = true)) ↔
    (∀ u v, Pos u → Neg v → ¬ Reach A u v) := by
  classical
  constructor
  · rintro ⟨x, hp, hn, ha⟩ u v hu hv hr
    have ht := reach_preserves A x ha hr (hp u hu)
    rw [hn v hv] at ht
    contradiction
  · intro h
    let x : V → Bool := fun v => if ∃ u, Pos u ∧ Reach A u v then true else false
    refine ⟨x, ?_, ?_, ?_⟩
    · intro v hv
      have he : ∃ u, Pos u ∧ Reach A u v := ⟨v, hv, Reach.refl v⟩
      simp only [x, if_pos he]
    · intro v hv
      have he : ¬ ∃ u, Pos u ∧ Reach A u v := by
        rintro ⟨u, hu, hr⟩
        exact h u v hu hv hr
      simp only [x, if_neg he]
    · intro u v huv hu
      have he : ∃ s, Pos s ∧ Reach A s u := by
        by_contra hh
        simp [x, hh] at hu
      obtain ⟨s, hs, hr⟩ := he
      have hv : ∃ s, Pos s ∧ Reach A s v := ⟨s, hs, Reach.tail hr huv⟩
      simp only [x, if_pos hv]

def phasePaint (a x : Bool) : Bool := if x then a else !a

/-- An opposite-phase binary prohibition becomes one directed implication. -/
theorem binary_phase_iff {a b x y : Bool} (hab : a ≠ b) :
    (¬ (phasePaint a x = a ∧ phasePaint b y = a)) ↔
      (x = true → y = true) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [phasePaint]

theorem positive_unit_iff (a x : Bool) :
    (¬ (phasePaint a x = !a ∧ phasePaint a x = !a)) ↔ x = true := by
  cases a <;> cases x <;> simp [phasePaint]

theorem negative_unit_iff (a x : Bool) :
    (¬ (phasePaint a x = a ∧ phasePaint a x = a)) ↔ x = false := by
  cases a <;> cases x <;> simp [phasePaint]

theorem phase_involution (a x : Bool) :
    phasePaint a (phasePaint a x) = x := by
  cases a <;> cases x <;> simp [phasePaint]

end Erdos77BipartiteShort

#print axioms Erdos77BipartiteShort.reach_preserves
#print axioms Erdos77BipartiteShort.monotone_feasible_iff
#print axioms Erdos77BipartiteShort.binary_phase_iff
#print axioms Erdos77BipartiteShort.positive_unit_iff
#print axioms Erdos77BipartiteShort.negative_unit_iff
#print axioms Erdos77BipartiteShort.phase_involution
