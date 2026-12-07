module
prelude
public import FourierBlockPairing
public import Init.Omega

@[expose] public section
namespace Erdos41.ShellMixedPairings

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a,b,c], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- With two summands in the first shell and one in the disjoint second shell,
the second-shell sites coincide and only the two first-shell pairings remain. -/
theorem mixed (P L R : Nat → Prop) (u : ListTripleBridge.Unique P)
    (left : ∀ x, L x → P x) (right : ∀ x, R x → P x)
    (disjoint : ∀ x, L x → R x → False)
    {a b c d e f : Nat} (ha : L a) (hb : L b) (hc : R c)
    (hd : L d) (he : L e) (hf : R f) :
    a+b+c=d+e+f ↔ c=f ∧ ((a=d ∧ b=e) ∨ (a=e ∧ b=d)) := by
  constructor
  · intro eq
    have perm := u [a,b,c] [d,e,f]
      (supported (left _ ha) (left _ hb) (right _ hc))
      (supported (left _ hd) (left _ he) (right _ hf))
      rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have member := perm.mem_iff.mp (show c ∈ [a,b,c] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    have same : c=f := by
      rcases member with cd | ce | cf
      · exact False.elim (disjoint d hd (cd ▸ hc))
      · exact False.elim (disjoint e he (ce ▸ hc))
      · exact cf
    exact ⟨same, FourierBlockPairing.pairings P u (left _ ha) (left _ hb)
      (left _ hd) (left _ he) (by omega)⟩
  · rintro ⟨same, h | h⟩ <;> omega

/-- A triple with one site in each of three pairwise disjoint shells has a
unique representation with its prescribed order of colors. -/
theorem three (P A B C : Nat → Prop) (u : ListTripleBridge.Unique P)
    (aP : ∀ x, A x → P x) (bP : ∀ x, B x → P x) (cP : ∀ x, C x → P x)
    (ab : ∀ x, A x → B x → False) (ac : ∀ x, A x → C x → False)
    (bc : ∀ x, B x → C x → False) {a b c d e f : Nat}
    (ha : A a) (hb : B b) (hc : C c) (hd : A d) (he : B e) (hf : C f) :
    a+b+c=d+e+f ↔ a=d ∧ b=e ∧ c=f := by
  let L := fun x => A x ∨ B x
  have lp : ∀ x, L x → P x := by
    intro x hx
    rcases hx with h | h
    · exact aP x h
    · exact bP x h
  have lc : ∀ x, L x → C x → False := by
    intro x hx h
    rcases hx with z | z
    · exact ac x z h
    · exact bc x z h
  constructor
  · intro eq
    rcases (mixed P L C u lp cP lc (Or.inl ha) (Or.inr hb) hc
      (Or.inl hd) (Or.inr he) hf).mp eq with ⟨cf,pairs⟩
    rcases pairs with z | z
    · exact ⟨z.1,z.2,cf⟩
    · exact False.elim (ab e (z.1 ▸ ha) he)
  · rintro ⟨ad,be,cf⟩
    omega

end Erdos41.ShellMixedPairings
#print axioms Erdos41.ShellMixedPairings.mixed
#print axioms Erdos41.ShellMixedPairings.three

