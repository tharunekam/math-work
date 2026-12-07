module
prelude
public import ListTripleBridge
public import Init.Omega

@[expose] public section
namespace Erdos41.FourierBlockPairing

private theorem support {P : Nat → Prop} {x y z : Nat} (h : P x ∧ P y ∧ P z) :
    ∀a∈[x,y,z],P a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem pairings (P : Nat → Prop) (u : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (sum : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p := u [a,a,b] [a,c,d] (support ⟨ha,ha,hb⟩) (support ⟨ha,hc,hd⟩)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have m := p.cons_inv.mem_iff.mp (show a∈[a,b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  omega

/-- Distinct signed blocks contributing to two squared norms have just the
diagonal intersection. No pair-square cross term survives. -/
theorem disjoint_blocks (P L R : Nat → Prop) (u : ListTripleBridge.Unique P)
    (left : ∀x,L x → P x) (right : ∀x,R x → P x)
    (apart : ∀x,L x → R x → False)
    {a b c d : Nat} (ha : L a) (hb : L b) (hc : R c) (hd : R d) :
    (a+c=b+d ↔ a=b ∧ c=d) ∧ a+b≠c+d := by
  have h₁ := apart a ha
  have h₂ := apart b hb
  constructor
  · constructor
    · intro e
      rcases pairings P u (left _ ha) (right _ hc) (left _ hb) (right _ hd) e with z|z
      · exact z
      · exact False.elim (h₁ (z.1.symm ▸ hd))
    · intro eq
      rw [eq.1,eq.2]
  · intro e
    rcases pairings P u (left _ ha) (left _ hb) (right _ hc) (right _ hd) e with z|z
    · exact h₁ (z.1.symm ▸ hc)
    · exact h₂ (z.2.symm ▸ hc)

end Erdos41.FourierBlockPairing
#print axioms Erdos41.FourierBlockPairing.pairings
#print axioms Erdos41.FourierBlockPairing.disjoint_blocks

