module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.PrimitiveGapExclusion
open ListTripleBridge

def FourProper (a b c e : Nat) : Prop :=
  a≠b ∧ c≠e ∧ a≠c ∧ a≠e ∧ b≠c ∧ b≠e

def Witness (P : Nat → Prop) (d : Nat) : Prop :=
  ∃ a b c e, P a ∧ P b ∧ P c ∧ P e ∧ FourProper a b c e ∧ a+b=c+e+d

private theorem supported {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ z, z∈[a,b,c] → P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

/-- A four-distinct pair-sum difference can never be an actual site gap. -/
theorem excludes {P : Nat → Prop} (B : Unique P) {d u v : Nat}
    (proof : Witness P d) (hu : P u) (hv : P v) (gap : v=u+d) : False := by
  obtain ⟨a,b,c,e,ha,hb,hc,he,proper,eq⟩ := proof
  obtain ⟨ab,_,ac,ae,bc,be⟩ := proper
  have perm := B [a,b,u] [c,e,v] (supported ha hb hu) (supported hc he hv)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have ma := perm.mem_iff.mp (show a∈[a,b,u] from .head _)
  have mb := perm.mem_iff.mp (show b∈[a,b,u] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
  omega

/-- A complete proper discrepancy interval separates every pair of sites
in the eventual B3 extension, regardless of which sites are newly added. -/
theorem uniform_gap {P Q : Nat → Prop} (B : Unique Q) (included : ∀ x, P x→Q x)
    {D : Nat} (complete : ∀ d, 0<d → d≤D → Witness P d)
    {u v : Nat} (hu : Q u) (hv : Q v) (order : u<v) : u+D<v := by
  rcases Nat.lt_or_ge (u+D) v with yes|no
  · exact yes
  · let d := v-u
    have pos : 0<d := by dsimp [d]; omega
    have bound : d≤D := by dsimp [d]; omega
    obtain ⟨a,b,c,e,ha,hb,hc,he,dis,eq⟩ := complete d pos bound
    have w : Witness Q d := ⟨a,b,c,e,included _ ha,included _ hb,included _ hc,
      included _ he,dis,eq⟩
    exact False.elim (excludes B w hu hv (by dsimp [d]; omega))

end Erdos41.PrimitiveGapExclusion
#print axioms Erdos41.PrimitiveGapExclusion.excludes
#print axioms Erdos41.PrimitiveGapExclusion.uniform_gap
