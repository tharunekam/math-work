module
prelude
public import SignedFullGapSlices

@[expose] public section
namespace Erdos41.PositiveGapPaletteGame
open ListTripleBridge SignedFullGapSlices

private theorem triple {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a,b,c], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- The high site and two chosen low sites expose the entire positive column of the full gap set. -/
theorem pair_iff {P : Nat → Prop} (B : Unique P) {u v h a t : Nat}
    (hu : P u) (hv : P v) (hh : P h) (ha : P a) (positive : 0<t)
    (rep : h=t+u+v) : Hit P a (t:Int) ↔ a=u ∨ a=v := by
  constructor
  · rintro ⟨d,⟨_,l,hl,hld⟩,eq⟩
    have perm := B [h,l,a] [l+d,u,v] (triple hh hl ha) (triple hld hu hv)
      rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have hm := perm.mem_iff.mp (show h∈[h,l,a] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    have same : h=l+d := by omega
    rw [same] at perm
    have am := perm.cons_inv.mem_iff.mp (show a∈[l,a] by simp)
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using am
  · rintro (rfl | rfl)
    · refine ⟨h-v,⟨by omega,v,hv,?_⟩,by omega⟩
      exact (show v+(h-v)=h by omega).symm ▸ hh
    · refine ⟨h-u,⟨by omega,u,hu,?_⟩,by omega⟩
      exact (show u+(h-u)=h by omega).symm ▸ hh

/-- Two distinct anchors hit at a positive label exactly when their common high site belongs to P. -/
theorem double_iff {P : Nat → Prop} (B : Unique P) {a b t : Nat}
    (ha : P a) (hb : P b) (distinct : a≠b) (positive : 0<t) :
    Hit P a (t:Int) ∧ Hit P b (t:Int) ↔ P (t+a+b) := by
  constructor
  · rintro ⟨⟨d,⟨_,l,hl,hld⟩,eq⟩,hit⟩
    have rep : l+d=t+a+l := by omega
    have possibilities := (pair_iff B ha hl hld hb positive rep).mp hit
    have site : l+d=t+a+b := by omega
    exact site ▸ hld
  · intro high
    exact ⟨(pair_iff B ha hb high ha positive rfl).mpr (Or.inl rfl),
      (pair_iff B ha hb high hb positive rfl).mpr (Or.inr rfl)⟩

/-- Every prescribed two-site or singleton column recurs above every cutoff. -/
theorem cofinal_pair {P : Nat → Prop} (B : Unique P) (unbounded : ∀ n,∃ h,n<h ∧ P h)
    {u v : Nat} (hu : P u) (hv : P v) (cutoff : Nat) :
    ∃ t : Nat,cutoff<t ∧ ∀ a,P a → (Hit P a (t:Int) ↔ a=u ∨ a=v) := by
  obtain ⟨h,big,hh⟩ := unbounded (cutoff+u+v)
  refine ⟨h-(u+v),by omega,?_⟩
  intro a ha
  exact pair_iff B hu hv hh ha (by omega) (by omega)

/-- A pair supported outside a finite test family realizes the empty column as well. -/
theorem cofinal_empty {P : Nat → Prop} (B : Unique P) (unbounded : ∀ n,∃ h,n<h ∧ P h)
    (anchors : List Nat) (old : ∀ a∈anchors,P a) {u : Nat} (hu : P u)
    (fresh : u∉anchors) (cutoff : Nat) :
    ∃ t : Nat,cutoff<t ∧ ∀ a∈anchors,¬Hit P a (t:Int) := by
  obtain ⟨t,big,exactHit⟩ := cofinal_pair B unbounded hu hu cutoff
  refine ⟨t,big,?_⟩
  intro a mem hit
  obtain eq | eq := (exactHit a (old a mem)).mp hit
  · exact fresh (eq ▸ mem)
  · exact fresh (eq ▸ mem)

end Erdos41.PositiveGapPaletteGame
#print axioms Erdos41.PositiveGapPaletteGame.pair_iff
#print axioms Erdos41.PositiveGapPaletteGame.double_iff
#print axioms Erdos41.PositiveGapPaletteGame.cofinal_pair
#print axioms Erdos41.PositiveGapPaletteGame.cofinal_empty
