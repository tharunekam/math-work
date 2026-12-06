module
prelude
public import PositiveGapGeometry
public import Init.ByCases

@[expose] public section
namespace Erdos41.GapCharacterization

/-- Nonzero directed differences uniquely identify both endpoints. -/
def UniqueGaps (P : Nat → Prop) : Prop :=
  ∀ {a b c d : Nat}, P a → P b → P c → P d →
    a ≠ b → a+d=c+b → a=c ∧ b=d

/-- Three positive gaps adding as x+y=z must be the three arcs of one
ascending path of length two. The two shorter arcs may occur in either order. -/
def PathGaps (P : Nat → Prop) : Prop :=
  ∀ {a b c d e f : Nat}, P a → P b → P c → P d → P e → P f →
    a<b → c<d → e<f → b+d+e=a+c+f →
    (e=a ∧ b=c ∧ d=f) ∨ (e=c ∧ d=a ∧ b=f)

private theorem pair {P : Nat → Prop} (pin : UniqueGaps P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (sum : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_cases h : a=c
  · exact Or.inl ⟨h,by omega⟩
  · have h' := pin ha hc hd hb h (by omega)
    exact Or.inr ⟨h'.1,h'.2.symm⟩

private def Matched (a b c d e f : Nat) : Prop :=
  (a=d ∧ b=e ∧ c=f) ∨ (a=d ∧ b=f ∧ c=e) ∨
  (a=e ∧ b=d ∧ c=f) ∨ (a=f ∧ b=d ∧ c=e) ∨
  (a=e ∧ b=f ∧ c=d) ∨ (a=f ∧ b=e ∧ c=d)

private theorem perm {a b c d e f : Nat} (h : Matched a b c d e f) :
    ([a,b,c] : List Nat).Perm [d,e,f] := by
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · exact .refl _
  · exact .cons _ (.swap _ _ [])
  · exact .swap _ _ _
  · exact .trans (.swap _ _ _) (.cons _ (.swap _ _ []))
  · exact .trans (.cons _ (.swap _ _ [])) (.swap _ _ _)
  · exact .trans (.swap _ _ _) (.trans (.cons _ (.swap _ _ [])) (.swap _ _ _))

/-- Cancel a matching coordinate, or orient the three nonzero coordinate
differences. The two with matching sign have sum equal to the remaining one. -/
theorem entries {P : Nat → Prop} (pin : UniqueGaps P) (path : PathGaps P)
    {a b c d e f : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) (sum : a+b+c=d+e+f) :
    ([a,b,c] : List Nat).Perm [d,e,f] := by
  apply perm
  unfold Matched
  by_cases ad : a=d
  · have h := pair pin hb hc he hf (by omega)
    rcases h with ⟨eq₁,eq₂⟩ | ⟨eq₁,eq₂⟩ <;> simp_all
  by_cases be : b=e
  · have h := pair pin ha hc hd hf (by omega)
    rcases h with ⟨eq₁,eq₂⟩ | ⟨eq₁,eq₂⟩ <;> simp_all
  by_cases cf : c=f
  · have h := pair pin ha hb hd he (by omega)
    rcases h with ⟨eq₁,eq₂⟩ | ⟨eq₁,eq₂⟩ <;> simp_all
  by_cases u : a<d <;> by_cases v : b<e <;> by_cases w : c<f
  · omega
  · have h := path ha hd hb he hf hc (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · have h := path ha hd hc hf he hb (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · have h := path he hb hf hc ha hd (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · have h := path hb he hc hf hd ha (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · have h := path hd ha hf hc hb he (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · have h := path hd ha he hb hc hf (by omega) (by omega) (by omega) (by omega)
    rcases h with ⟨eq₁,eq₂,eq₃⟩ | ⟨eq₁,eq₂,eq₃⟩ <;> simp_all
  · omega

private theorem as_three : ∀ (row : List Nat), row.length=3 → ∃ a b c, row=[a,b,c]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_,_], h => by simp at h
  | [a,b,c], _ => ⟨a,b,c,rfl⟩
  | _::_::_::_::_, h => by simp only [List.length_cons] at h; omega

/-- Exact inverse criterion for ordinary B₃. No finiteness or density
assumption is needed, and repeated sites in either triple are permitted. -/
theorem iff_unique_path (P : Nat → Prop) :
    ListTripleBridge.Unique P ↔ UniqueGaps P ∧ PathGaps P := by
  constructor
  · intro h
    exact ⟨PositiveGapGeometry.gap_unique h, PositiveGapGeometry.schur_chain h⟩
  · rintro ⟨pin,path⟩ l r hl hr nl nr sum
    obtain ⟨a,b,c,rfl⟩ := as_three l nl
    obtain ⟨d,e,f,rfl⟩ := as_three r nr
    apply entries pin path (hl _ (.head _)) (hl _ (.tail _ (.head _)))
      (hl _ (.tail _ (.tail _ (.head _)))) (hr _ (.head _)) (hr _ (.tail _ (.head _)))
      (hr _ (.tail _ (.tail _ (.head _))))
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at sum
    omega

end Erdos41.GapCharacterization

#print axioms Erdos41.GapCharacterization.entries
#print axioms Erdos41.GapCharacterization.iff_unique_path
