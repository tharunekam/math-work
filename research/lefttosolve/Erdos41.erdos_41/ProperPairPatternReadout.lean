module
prelude
public import ListTripleBridge
public import Init.Omega

@[expose] public section
namespace Erdos41.ProperPairPatternReadout

open ListTripleBridge

private theorem sites {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ z ∈ [a,b,c], P z := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

/-- For fixed offsets and a specified site in the first pair, its partner
and the origin of a proper occurrence are determined, even among all possible competitors. -/
theorem read_origin {P : Nat → Prop} (hB : Unique P)
    {x x' u v z b b' c d c' d' : Nat}
    (hb : P b) (hb' : P b') (hc : P c) (hd : P d) (hc' : P c') (hd' : P d')
    (sep₁ : b ≠ c) (sep₂ : b ≠ d)
    (left : x+u=z+b) (left' : x'+u=z+b')
    (right : x+v=c+d) (right' : x'+v=c'+d') : b=b' ∧ x=x' := by
  have perm := hB [c,d,b'] [c',d',b] (sites hc hd hb') (sites hc' hd' hb) rfl rfl (by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega)
  have mem := perm.mem_iff.mpr (show b ∈ [c',d',b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h
  · exact False.elim (sep₁ h)
  · exact False.elim (sep₂ h)
  · exact ⟨h,by omega⟩

/-- The sum of a site-disjoint pair label and one arbitrary site
determines both the pair index and the extra site. -/
theorem disjoint_pair_direct {P : Nat → Prop} (hB : Unique P)
    {I : Type u} (l r : I → Nat)
    (hl : ∀ i, P (l i)) (hr : ∀ i, P (r i)) (proper : ∀ i, l i ≠ r i)
    (sep : ∀ i j, i ≠ j →
      l i ≠ l j ∧ l i ≠ r j ∧ r i ≠ l j ∧ r i ≠ r j)
    {i j : I} {a b : Nat} (ha : P a) (hb : P b)
    (eq : l i+r i+a=l j+r j+b) : i=j ∧ a=b := by
  have perm := hB [l i,r i,a] [l j,r j,b] (sites (hl i) (hr i) ha)
    (sites (hl j) (hr j) hb) rfl rfl (by
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega)
  have same : i=j := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨ll,lr,rl,rr⟩ := sep i j ne
    have h := perm.mem_iff.mp (show l i ∈ [l i,r i,a] by simp)
    have k := perm.mem_iff.mp (show r i ∈ [l i,r i,a] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
    have first : l i=b := h.resolve_left ll |>.resolve_left lr
    have second : r i=b := k.resolve_left rl |>.resolve_left rr
    exact proper i (first.trans second.symm)
  subst j
  exact ⟨rfl,by omega⟩

end Erdos41.ProperPairPatternReadout
#print axioms Erdos41.ProperPairPatternReadout.read_origin
#print axioms Erdos41.ProperPairPatternReadout.disjoint_pair_direct
