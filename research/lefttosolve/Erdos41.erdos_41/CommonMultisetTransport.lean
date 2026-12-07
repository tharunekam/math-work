module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.CommonMultisetTransport

/-- The common count of one site across the anchor and an arbitrary
finite list of pattern representations. -/
def common : Nat → List Nat → Nat
  | u, [] => u
  | u, v::vs => min v (common u vs)

private theorem bound_anchor (u : Nat) (vs : List Nat) : common u vs≤u := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

private theorem bound_entry {u v : Nat} {vs : List Nat} (hv : v∈vs) : common u vs≤v := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    rcases List.mem_cons.mp hv with rfl|inside
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih inside)

private theorem greatest {x u : Nat} {vs : List Nat} (anchor : x≤u)
    (all : ∀v∈vs,x≤v) : x≤common u vs := by
  induction vs with
  | nil => exact anchor
  | cons v vs ih =>
    have head := all v (.head _)
    have tail := ih (fun w hw => all w (.tail _ hw))
    change x≤min v (common u vs)
    omega

/-- Equality of the h-bounded mixed multiset sums gives the same
coordinatewise transfer on the anchor and every pattern representation.
Exactly the common intersection can be replaced. -/
theorem coordinate (w w' : Nat) (u : List Nat)
    (valid : ∀v∈u,w≤v+w') :
    let i := common w u
    let j := i+w'-w
    w+j=w'+i ∧ (∀v∈u,w≤v+w' ∧ (v-i)+j=v+w'-w) := by
  let i := common w u
  let j := i+w'-w
  have removed : w-w'≤i := greatest (Nat.sub_le _ _) (by
    intro v hv
    have keep := valid v hv
    omega)
  have base : w+j=w'+i := by dsimp only [j]; omega
  refine ⟨base,?_⟩
  intro v hv
  have vb := bound_entry (u:=w) hv
  change i≤v at vb
  have keep := valid v hv
  exact ⟨keep,by dsimp only [j]; omega⟩

/-- Conversely every common-intersection replacement gives the same
signed coordinate translation simultaneously for all representations. -/
theorem replace (w j : Nat) (u : List Nat) :
    let i := common w u
    let w' := w-i+j
    ∀v∈u, (v-i+j)+w=v+w' := by
  intro v hv
  have va := bound_entry (u:=w) hv
  have wa := bound_anchor w u
  dsimp only
  omega

end Erdos41.CommonMultisetTransport
#print axioms Erdos41.CommonMultisetTransport.coordinate
#print axioms Erdos41.CommonMultisetTransport.replace
