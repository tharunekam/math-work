module
prelude
public import ListTripleBridge
public import TripleOrbitCounts
@[expose] public section

namespace Erdos41.TripleOrbitCounts

private theorem pair_order {a b y z : Nat} (p : [a,b].Perm [y,z]) :
    y = a ∧ z = b ∨ y = b ∧ z = a := by
  have belongs : y ∈ [a,b] := p.mem_iff.mpr (.head _)
  have s := p.sum_nat
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
  rcases belongs with h | h
  · exact Or.inl ⟨h,by omega⟩
  · exact Or.inr ⟨h,by omega⟩

private theorem orbit_of_perm {a b c x y z : Nat} (p : [a,b,c].Perm [x,y,z]) :
    images a b c x y z := by
  have belongs : x ∈ [a,b,c] := p.mem_iff.mpr (.head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
  rcases belongs with h | h | h
  · subst x
    rcases pair_order p.cons_inv with ⟨hb,hc⟩ | ⟨hc,hb⟩
    · exact Or.inl ⟨rfl,hb,hc⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hc,hb⟩)))
  · subst x
    have reordered : [b,a,c].Perm [b,y,z] := (List.Perm.swap a b [c]).trans p
    rcases pair_order reordered.cons_inv with ⟨ha,hc⟩ | ⟨hc,ha⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,ha,hc⟩))))
    · exact Or.inr (Or.inl ⟨rfl,hc,ha⟩)
  · subst x
    have first : [c,a,b].Perm [a,c,b] := List.Perm.swap a c [b]
    have second : [a,c,b].Perm [a,b,c] := (List.Perm.swap b c []).cons a
    rcases pair_order (first.trans (second.trans p)).cons_inv with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,ha,hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hb,ha⟩))))

/-- On a true B₃ support the three-slot orbit indicator detects precisely
all integer collisions, including all multiplicities of repeated entries. -/
theorem sum_iff {P : Nat → Prop} (unique : Erdos41.ListTripleBridge.Unique P)
    {a b c x y z : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hx : P x) (hy : P y) (hz : P z) :
    a+b+c = x+y+z ↔ images a b c x y z := by
  constructor
  · intro s
    apply orbit_of_perm
    apply unique
    · intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl | rfl <;> assumption
    · intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl | rfl <;> assumption
    · rfl
    · rfl
    · simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  · intro h
    rcases h with h | h | h | h | h | h <;> rcases h with ⟨hx,hy,hz⟩ <;> omega

/-- Pointwise kernel version of the corrected six-permutation expansion.
Summing over two arbitrary Cartesian products gives the polarized formula. -/
theorem corrected_sum {P : Nat → Prop} (unique : Erdos41.ListTripleBridge.Unique P)
    {a b c x y z : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hx : P x) (hy : P y) (hz : P z) :
    tick (a+b+c=x+y+z) + evenCount a b c x y z * oddCount a b c x y z =
      evenCount a b c x y z + oddCount a b c x y z +
      4 * tick (a=b ∧ b=c ∧ x=a ∧ y=a ∧ z=a) := by
  have h := sum_iff unique ha hb hc hx hy hz
  have ie : tick (a+b+c=x+y+z) = tick (images a b c x y z) := by
    unfold tick
    simp only [h]
  exact ie ▸ corrected a b c x y z

end Erdos41.TripleOrbitCounts
#print axioms Erdos41.TripleOrbitCounts.sum_iff
#print axioms Erdos41.TripleOrbitCounts.corrected_sum
