module
prelude
public import ListTripleBridge
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.ComplementaryGapSplit

/-- The full positive-difference witness without a cutoff on its sites. -/
def Gap (P : Nat → Prop) (d : Nat) : Prop := ∃ x, P x ∧ P (x+d)

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a,b,c], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- If both complementary pieces of the gap occur anywhere in the
unbounded old row, one of its two proposed subdivision sites belongs to
the original interval and realizes the two pieces consecutively. -/
theorem iff_middle {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {a s t : Nat} (left : P a) (right : P (a+s+t)) (hs : 0<s) (ht : 0<t) :
    Gap P s ∧ Gap P t ↔ P (a+s) ∨ P (a+t) := by
  constructor
  · rintro ⟨⟨u,hu,hU⟩,⟨v,hv,hV⟩⟩
    have perm : ([u+s,v+t,a] : List Nat).Perm [a+s+t,u,v] :=
      unique _ _ (supported hU hV left) (supported right hu hv) rfl rfl
        (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have hits := perm.mem_iff.mpr (show a+s+t ∈ [a+s+t,u,v] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hits
    rcases hits with first | second | last
    · exact Or.inr ((by omega : u=a+t) ▸ hu)
    · exact Or.inl ((by omega : v=a+s) ▸ hv)
    · omega
  · intro middle
    rcases middle with h | h
    · exact ⟨⟨a,left,h⟩,⟨a+s,h,right⟩⟩
    · exact ⟨⟨a+t,h,(by omega : a+s+t = a+t+s) ▸ right⟩,⟨a,left,h⟩⟩

/-- A prescribed integral proportion of an old gap has its complementary
proportion in the spectrum exactly through one of two affine sites. -/
theorem rational_grid {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    (a u v d : Nat) (hu : 0<u*d) (hv : 0<v*d)
    (left : P a) (right : P (a+(u+v)*d)) :
    Gap P (u*d) ∧ Gap P (v*d) ↔ P (a+u*d) ∨ P (a+v*d) :=
  iff_middle unique left (by simpa only [Nat.add_mul, Nat.add_assoc] using right) hu hv

end Erdos41.ComplementaryGapSplit

#print axioms Erdos41.ComplementaryGapSplit.iff_middle
#print axioms Erdos41.ComplementaryGapSplit.rational_grid
