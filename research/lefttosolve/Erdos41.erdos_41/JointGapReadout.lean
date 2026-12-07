module
prelude
public import PositiveGapGeometry

@[expose] public section
namespace Erdos41.JointGapReadout

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x, x∈[a,b,c] → P x := by
  intro x h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl <;> assumption

theorem three_minus_one {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d u v : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hu : P u) (hv : P v) (da : d≠a) (db : d≠b) (dc : d≠c) : a+b+c≠d+u+v := by
  intro eq
  have perm := hP [a,b,c] [d,u,v] (support ha hb hc) (support hd hu hv) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have h := perm.mem_iff.mpr (show d∈[d,u,v] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem mixed_both {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d u v : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hu : P u) (hv : P v)
    (da : d≠a) (db : d≠b) (dc : d<c) (ca : c≠a) (cb : c≠b) :
    a+b+(c-d)≠u+v ∧ a+b≠u+v+(c-d) := by
  have plus := three_minus_one hP ha hb hc hd hu hv da db (by omega)
  have minus := three_minus_one hP ha hb hd hc hu hv ca cb (by omega)
  omega

/-- Two globally low-to-high selected edges have a sum that is not any original gap. -/
theorem no_native_sum {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {l h l' h' u v : Nat} (hl : P l) (hh : P h) (hl' : P l') (hh' : P h') (hu : P u) (hv : P v)
    (one : l<h) (two : l'<h') (out : u<v) (disjoint : h≠l') (other : h'≠l) :
    (h-l)+(h'-l')≠v-u := by
  intro eq
  have chain := PositiveGapGeometry.schur_chain hP hl hh hl' hh' hu hv one two out (by omega)
  omega

end Erdos41.JointGapReadout
