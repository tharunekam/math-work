module
prelude
public import CrossPairProgressions
public import Init.ByCases

@[expose] public section
namespace Erdos41.CensoredPairRecords
open CrossPairProgressions ListTripleBridge

/-- No original pair of sites is separated by this positive shift. -/
def Absent (P : Nat → Prop) (d : Nat) : Prop := ∀ v,P v → ¬P (v+d)

def FirstTwo (P : Nat → Prop) (a b : Nat) : Prop :=
  P a ∧ P b ∧ a<b ∧ ∀ x,P x → x=a ∨ b≤x

theorem ordered {P : Nat → Prop} {s : Nat} (old : InTwo P s) :
    ∃ u,P u ∧ ∃ v,P v ∧ u≤v ∧ u+v=s := by
  obtain ⟨u,v,hu,hv,eq⟩ := old
  by_cases le : u≤v
  · exact ⟨u,hu,v,hv,le,eq⟩
  · exact ⟨v,hv,u,hu,by omega,by omega⟩

/-- On one role, two pair-sum records at a nonnative shift cannot share a site. -/
theorem disjoint_bottom {P : Nat → Prop} (B : Unique P) {u v w d : Nat}
    (hu : P u) (hv : P v) (hw : P w) (absent : Absent P d)
    (first : InTwo P (u+v+d)) (second : InTwo P (u+w+d)) : v=w := by
  by_cases same : v=w
  · exact same
  · obtain ⟨z,hz,zv,_⟩ := adjacency B hv hw same first second (by omega)
    exact False.elim (absent u hu ((show z=u+d by omega) ▸ hz))

/-- A positive observed shift at cutoff X+b guarantees that the least site is within X. -/
theorem cutoff {P : Nat → Prop} {a b X s d : Nat} (ab : FirstTwo P a b)
    (first : InTwo P s) (second : InTwo P (s+d)) (cap : s+d≤X+b) (pos : 0<d) : a≤X := by
  by_cases enough : a≤X
  · exact enough
  · have singleton {n : Nat} (pair : InTwo P n) (small : n≤X+b) : n=a+a := by
      obtain ⟨u,v,hu,hv,eq⟩ := pair
      have firstU := ab.2.2.2 u hu
      have firstV := ab.2.2.2 v hv
      have lt := ab.2.2.1
      omega
    have one := singleton first (by omega)
    have two := singleton second cap
    omega

/-- Every sum up to X+b has an endpoint in the physical prefix through X when X contains a. -/
theorem early {P : Nat → Prop} {a b X u v : Nat} (ab : FirstTwo P a b) (ha : a≤X)
    (hv : P v) (sorted : u≤v) (cap : u+v≤X+b) : u≤X := by
  have firstV := ab.2.2.2 v hv
  omega

end Erdos41.CensoredPairRecords
#print axioms Erdos41.CensoredPairRecords.disjoint_bottom
#print axioms Erdos41.CensoredPairRecords.cutoff
#print axioms Erdos41.CensoredPairRecords.early
