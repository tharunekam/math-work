module

prelude
public import PrefixTransplant

@[expose] public section

namespace Erdos41.DyadicDifferences

/-- A positive directed difference may be witnessed by any two elements. -/
def Occurs (P : Nat → Prop) (d : Nat) : Prop :=
  ∃ x y, P x ∧ P y ∧ x=y+d

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    PrefixTransplant.Supported P [a,b,c] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- Among the positive differences of a B₃ set, a difference and its double
cannot both occur. The two competing triples each have a repeated summand. -/
theorem excludes_double {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    {d : Nat} (hd : 0<d) (h : Occurs P d) : ¬Occurs P (2*d) := by
  rintro ⟨c,e,hc,he,hce⟩
  obtain ⟨a,b,ha,hb,hab⟩ := h
  have neq : b≠a := by omega
  have perm := hp [a,a,e] [b,b,c] (supported ha ha he) (supported hb hb hc) rfl rfl (by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega)
  have count := perm.count_eq a
  by_cases hca : c=a <;> by_cases hea : e=a <;> simp_all [List.count_cons]

/-- A fixed pair of old elements whose difference is twice `d` excludes the
whole translate `P+d` from a B₃ set. -/
theorem shift_excludes {P : Nat → Prop} (hp : PrefixTransplant.B3 P)
    {d b x : Nat} (hd : 0<d) (ht : Occurs P (2*d)) (hb : P b) (hx : x=b+d) : ¬P x :=
  fun hp' => excludes_double hp hd ⟨x,b,hp',hb,hx⟩ ht

end Erdos41.DyadicDifferences
#print axioms Erdos41.DyadicDifferences.excludes_double
#print axioms Erdos41.DyadicDifferences.shift_excludes
