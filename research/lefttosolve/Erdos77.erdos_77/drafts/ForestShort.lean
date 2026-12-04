import ShortCore

namespace Erdos77ForestShort

theorem triangle_defect_forces {p q r c : Bool}
    (h₁ : ¬ (p = c ∧ q = c)) (h₂ : ¬ (p = c ∧ r = c))
    (h₃ : ¬ (q = !c ∧ r = !c)) : p = !c := by
  cases p <;> cases q <;> cases r <;> cases c <;> simp_all

/-- Glue a local Boolean relation onto an existing assignment when the
two variable supports overlap in at most one variable, and every local
variable separately allows either value. No independence of the local
variables is assumed. -/
theorem extend_flexible_local {V : Type*} [DecidableEq V]
    (S T : Finset V) (paint : V → Bool) (F : (V → Bool) → Prop)
    (hlocal : ∀ v ∈ T, ∀ b : Bool, ∃ q : V → Bool, F q ∧ q v = b)
    (hnonempty : ∃ q : V → Bool, F q)
    (hinter : ∀ x ∈ S, x ∈ T → ∀ y ∈ S, y ∈ T → x = y)
    (hdepends : ∀ q q' : V → Bool, (∀ v ∈ T, q v = q' v) → F q → F q') :
    ∃ result : V → Bool, F result ∧ ∀ v ∈ S, result v = paint v := by
  classical
  obtain ⟨q, hq, hm⟩ : ∃ q : V → Bool, F q ∧
      ∀ v ∈ S, v ∈ T → q v = paint v := by
    by_cases h : ∃ v, v ∈ S ∧ v ∈ T
    · obtain ⟨v, hvS, hvT⟩ := h
      obtain ⟨q, hq, hqv⟩ := hlocal v hvT (paint v)
      refine ⟨q, hq, ?_⟩
      intro x hxS hxT
      have heq : x = v := hinter x hxS hxT v hvS hvT
      simpa only [heq] using hqv
    · obtain ⟨q, hq⟩ := hnonempty
      refine ⟨q, hq, ?_⟩
      intro v hvS hvT
      exact (h ⟨v, hvS, hvT⟩).elim
  let result : V → Bool := fun v => if v ∈ T then q v else paint v
  refine ⟨result, ?_, ?_⟩
  · apply hdepends q result _ hq
    intro v hv
    simp [result, hv]
  · intro v hv
    by_cases hvT : v ∈ T
    · simpa only [result, if_pos hvT] using hm v hv hvT
    · simp [result, hvT]

/-- One-step preservation of all previously satisfied constraints whose
combined support is S. Iterating in a rooted forest gives flexible-star
gluing because each new star meets earlier stars only in its parent edge. -/
theorem glue_flexible_local {V : Type*} [DecidableEq V]
    (S T : Finset V) (Old F : (V → Bool) → Prop)
    (hold : ∃ paint : V → Bool, Old paint)
    (hlocal : ∀ v ∈ T, ∀ b : Bool, ∃ q : V → Bool, F q ∧ q v = b)
    (hnonempty : ∃ q : V → Bool, F q)
    (hinter : ∀ x ∈ S, x ∈ T → ∀ y ∈ S, y ∈ T → x = y)
    (holdDepends : ∀ q q' : V → Bool, (∀ v ∈ S, q v = q' v) → Old q → Old q')
    (hdepends : ∀ q q' : V → Bool, (∀ v ∈ T, q v = q' v) → F q → F q') :
    ∃ result : V → Bool, Old result ∧ F result := by
  obtain ⟨paint, hp⟩ := hold
  obtain ⟨result, hr, hpres⟩ :=
    extend_flexible_local S T paint F hlocal hnonempty hinter hdepends
  exact ⟨result, holdDepends paint result (fun v hv => (hpres v hv).symm) hp, hr⟩

end Erdos77ForestShort

#print axioms Erdos77ForestShort.triangle_defect_forces
#print axioms Erdos77ForestShort.extend_flexible_local
#print axioms Erdos77ForestShort.glue_flexible_local
