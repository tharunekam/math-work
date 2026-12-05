module
prelude
public import ListTripleBridge
public import Init.Data.Int.Order
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Nat.Basic
public import Init.Omega

@[expose] public section
namespace Erdos41.HarmonicSignedRows

/-- The two positive slots are sorted; the subtracted vertex may lie on
either side or between them, but cannot coincide with either of them. -/
structure Row where
  a : Nat
  b : Nat
  c : Nat

def Row.valid (r : Row) (P : Nat → Prop) : Prop :=
  P r.a ∧ P r.b ∧ P r.c ∧ r.a ≤ r.b ∧ r.c ≠ r.a ∧ r.c ≠ r.b

def Row.value (r : Row) : Int := (r.a : Int)+r.b-r.c

private theorem supported (P : Nat → Prop) {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) :
    ∀ v, v ∈ [a,b,c] → P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- One signed integer has at most one valid representation over a B₃ set,
simultaneously for all three possible relative positions of its negative slot. -/
theorem all_orientations_injective (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (r s : Row) (hr : r.valid P) (hs : s.valid P) (he : r.value=s.value) : r=s := by
  obtain ⟨a,b,c⟩ := r
  obtain ⟨u,v,w⟩ := s
  change P a ∧ P b ∧ P c ∧ a ≤ b ∧ c ≠ a ∧ c ≠ b at hr
  change P u ∧ P v ∧ P w ∧ u ≤ v ∧ w ≠ u ∧ w ≠ v at hs
  obtain ⟨ha,hb,hc,hab,hca,hcb⟩ := hr
  obtain ⟨hu,hv,hw,huv,hwu,hwv⟩ := hs
  change (a : Int)+b-c=(u : Int)+v-w at he
  have perm : [a,b,w].Perm [u,v,c] :=
    uniq _ _ (supported _ ha hb hw) (supported _ hu hv hc) rfl rfl
      (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have cm := perm.mem_iff.mpr (show c ∈ [u,v,c] by simp)
  have am := perm.mem_iff.mp (show a ∈ [a,b,w] by simp)
  have um := perm.mem_iff.mpr (show u ∈ [u,v,c] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cm am um
  have cw : c=w := by omega
  have au : a=u := by omega
  have bv : b=v := by omega
  cases cw; cases au; cases bv; rfl

/-- The exact denominator gain behind the harmonic pair c−d,c+d, written
without division using x=c−d. -/
theorem harmonic_pair_identity (x d : Nat) :
    x*(x+2*d)+d*d=(x+d)*(x+d) := by
  simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm d x]
  omega

/-- The single middle-point hinge is supported by an exact square. -/
theorem hinge_square (b c : Int) :
    (2*b-c)^2-(5*b-3*c)*(c-b)=(3*b-2*c)^2 := by
  grind

end Erdos41.HarmonicSignedRows
#print axioms Erdos41.HarmonicSignedRows.all_orientations_injective
#print axioms Erdos41.HarmonicSignedRows.harmonic_pair_identity
#print axioms Erdos41.HarmonicSignedRows.hinge_square
