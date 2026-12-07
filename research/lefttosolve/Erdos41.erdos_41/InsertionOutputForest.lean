module
prelude
public import ListTripleBridge
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.InsertionOutputForest
open ListTripleBridge

private theorem support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x∈[a,b,c], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- Two distinct output triples for the equation x+y+z=d cannot share an
input in a positive integer B₃ row. -/
theorem disjoint_inputs {P : Nat → Prop} (B : Unique P) {a b c d b' c' d' : Nat}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (pb : P b) (pc : P c) (pd : P d) (pb' : P b') (pc' : P c') (pd' : P d')
    (e : a+b+c=d) (e' : a+b'+c'=d') : d=d' := by
  have perm := B [b',c',d] [b,c,d'] (support pb' pc' pd) (support pb pc pd') rfl rfl (by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega)
  have mem := perm.mem_iff.mp (show d∈[b',c',d] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  omega

/-- At most one old output has two positive old inputs summing to it. -/
theorem unique_pair_output {P : Nat → Prop} (B : Unique P)
    {a b d a' b' d' : Nat} (ha : 0<a) (hb : 0<b)
    (pa : P a) (pb : P b) (pd : P d) (pa' : P a') (pb' : P b') (pd' : P d')
    (e : a+b=d) (e' : a'+b'=d') : d=d' := by
  have perm := B [a',b',d] [a,b,d'] (support pa' pb' pd) (support pa pb pd') rfl rfl (by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega)
  have mem := perm.mem_iff.mp (show d∈[a',b',d] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  omega

/-- Integer form of the deletion budget for e nonunary triples, t nonempty
unary chains and u unary edges among N sites. -/
theorem forest_budget (N e t u : Nat) (h₁ : u+t≤N) (h₂ : u+2*e≤N) :
    3*u+t+4*e≤3*N := by omega

end Erdos41.InsertionOutputForest

#print axioms Erdos41.InsertionOutputForest.disjoint_inputs
#print axioms Erdos41.InsertionOutputForest.unique_pair_output
#print axioms Erdos41.InsertionOutputForest.forest_budget
