module
prelude
public import ProperPairShadow
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.TwoShellPairTransfer

open ListTripleBridge ProperPairShadow

/-- Two unordered pairs have a common physical endpoint. -/
def Touch (a b c d : Nat) : Prop := a=c ∨ a=d ∨ b=c ∨ b=d

private theorem anchored {S E Q : Nat → Prop} (unique : Unique S)
    (early : ∀ x, E x → S x) (late : ∀ x, Q x → S x)
    (apart : ∀ x, E x → Q x → False)
    {a b c d u v w z : Nat}
    (ha : E a) (hb : E b) (hc : E c) (hd : E d)
    (hu : Q u) (hv : Q v) (hw : Q w) (hz : Q z)
    (shift : ((u+v : Nat) : Int) - (a+b : Nat) = ((w+z : Nat) : Int) - (c+d : Nat))
    (same : Touch a b c d) : a+b=c+d ∧ u+v=w+z := by
  have partner : ∀ {i j : Nat}, E i → E j →
      ((u+v : Nat) : Int)-i=((w+z : Nat) : Int)-j → i=j ∧ u+v=w+z := by
    intro i j hi hj eq
    exact signed_injective unique (late _ hu) (late _ hv) (late _ hw) (late _ hz)
      (early _ hi) (early _ hj)
      (fun h => apart u (h ▸ hi) hu) (fun h => apart v (h ▸ hi) hv) eq
  rcases same with h|h|h|h
  · obtain ⟨eq,out⟩ := partner hb hd (by omega)
    exact ⟨by omega,out⟩
  · obtain ⟨eq,out⟩ := partner hb hc (by omega)
    exact ⟨by omega,out⟩
  · obtain ⟨eq,out⟩ := partner ha hd (by omega)
    exact ⟨by omega,out⟩
  · obtain ⟨eq,out⟩ := partner ha hc (by omega)
    exact ⟨by omega,out⟩

/-- At fixed translation, a common endpoint on either side forces both pair labels to agree. -/
theorem labels_of_touch {S E Q : Nat → Prop} (unique : Unique S)
    (early : ∀ x, E x → S x) (late : ∀ x, Q x → S x)
    (apart : ∀ x, E x → Q x → False)
    {a b c d u v w z : Nat}
    (ha : E a) (hb : E b) (hc : E c) (hd : E d)
    (hu : Q u) (hv : Q v) (hw : Q w) (hz : Q z)
    (shift : ((u+v : Nat) : Int) - (a+b : Nat) = ((w+z : Nat) : Int) - (c+d : Nat))
    (same : Touch a b c d ∨ Touch u v w z) : a+b=c+d ∧ u+v=w+z := by
  rcases same with h|h
  · exact anchored unique early late apart ha hb hc hd hu hv hw hz shift h
  · have rev := anchored unique late early (fun x hq he => apart x he hq)
      hu hv hw hz ha hb hc hd (by omega) h
    exact ⟨rev.2,rev.1⟩

/-- Flattening the four endpoints of every item in one alignment cell
gives a list without repetitions, across both shells and all items. -/
theorem cell_sites_nodup {S E Q : Nat → Prop} (unique : Unique S)
    (early : ∀ x, E x → S x) (late : ∀ x, Q x → S x)
    (apart : ∀ x, E x → Q x → False) {I : Type}
    (cell : List I) (distinct : cell.Nodup) (a b c d : I → Nat)
    (ha : ∀ i ∈ cell, E (a i)) (hb : ∀ i ∈ cell, E (b i))
    (hc : ∀ i ∈ cell, Q (c i)) (hd : ∀ i ∈ cell, Q (d i))
    (strictE : ∀ i ∈ cell, a i ≠ b i) (strictQ : ∀ i ∈ cell, c i ≠ d i)
    (key : ∀ i ∈ cell, ∀ j ∈ cell, a i+b i=a j+b j → i=j)
    (shift : Int) (align : ∀ i ∈ cell, ((c i+d i : Nat) : Int) - (a i+b i : Nat)=shift) :
    (cell.flatMap (fun i => [a i,b i,c i,d i])).Nodup := by
  have disj : ∀ {x y}, E x → Q y → x ≠ y := by
    intro x y hx hy eq
    exact apart y (eq ▸ hx) hy
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    have ab := strictE i hi
    have cd := strictQ i hi
    have ac := disj (ha i hi) (hc i hi)
    have ad := disj (ha i hi) (hd i hi)
    have bc := disj (hb i hi) (hc i hi)
    have bd := disj (hb i hi) (hd i hi)
    simp [ab,cd,ac,ad,bc,bd]
  · apply distinct.imp_of_mem
    intro i j hi hj neq x hx y hy eq
    subst y
    have no : ¬ (Touch (a i) (b i) (a j) (b j) ∨ Touch (c i) (d i) (c j) (d j)) := by
      intro touch
      have read := labels_of_touch unique early late apart (ha i hi) (hb i hi) (ha j hj)
        (hb j hj) (hc i hi) (hd i hi) (hc j hj) (hd j hj)
        ((align i hi).trans (align j hj).symm) touch
      exact neq (key i hi j hj read.1)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    have ai := ha i hi
    have bi := hb i hi
    have ci := hc i hi
    have di := hd i hi
    have aj := ha j hj
    have bj := hb j hj
    have cj := hc j hj
    have dj := hd j hj
    rcases hx with h|h|h|h <;> rcases hy with h'|h'|h'|h'
    · exact no (.inl (.inl (h.symm.trans h')))
    · exact no (.inl (.inr (.inl (h.symm.trans h'))))
    · exact disj ai cj (h.symm.trans h')
    · exact disj ai dj (h.symm.trans h')
    · exact no (.inl (.inr (.inr (.inl (h.symm.trans h')))))
    · exact no (.inl (.inr (.inr (.inr (h.symm.trans h')))))
    · exact disj bi cj (h.symm.trans h')
    · exact disj bi dj (h.symm.trans h')
    · exact disj aj ci (h'.symm.trans h)
    · exact disj bj ci (h'.symm.trans h)
    · exact no (.inr (.inl (h.symm.trans h')))
    · exact no (.inr (.inr (.inl (h.symm.trans h'))))
    · exact disj aj di (h'.symm.trans h)
    · exact disj bj di (h'.symm.trans h)
    · exact no (.inr (.inr (.inr (.inl (h.symm.trans h')))))
    · exact no (.inr (.inr (.inr (.inr (h.symm.trans h')))))

end Erdos41.TwoShellPairTransfer
#print axioms Erdos41.TwoShellPairTransfer.cell_sites_nodup
