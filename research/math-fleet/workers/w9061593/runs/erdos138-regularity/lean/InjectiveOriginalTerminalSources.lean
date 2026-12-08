import OriginalQuarticGridTree
import InjectiveOriginalPositiveGrid

namespace E138Regularity.Higher
open Finset

noncomputable def OriginalQuarticGridTree.middleSite {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J)
    (j : ↥(D.next i).J) (z : ZMod (D.next i).child) : ZMod D.child :=
  let A := D.next i
  let K₂ := 3*(2*A.L)
  originalPhysicalWindowStart (A.a+A.q*((j.val.val*K₂:ℕ):ZMod D.child)) A.b A.v+A.q*(z.val:ZMod D.child)

/-- All terminal sites in the actual double zero extension, together with
both original selected block indices. -/
def OriginalQuarticGridTree.GenuineTerminalSites {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') :=
  (i : ↥D.J) × (j : ↥(D.next i).J) × {z : ZMod (D.next i).child //
    z.val<3*(2*(D.next i).L) ∧ (D.middleSite i j z).val<4*(2*D.L)}

noncomputable def OriginalQuarticGridTree.terminalSource {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β')
    (u : D.GenuineTerminalSites) : ZMod p :=
  let K₁ := 4*(2*D.L)
  originalPhysicalWindowStart (D.a+D.q*((u.1.val.val*K₁:ℕ):ZMod p)) D.b D.v+
    D.q*((D.middleSite u.1 u.2.1 u.2.2.val).val:ZMod p)

/-- Actual terminal sources cannot overlap across different selected
cubic or quartic parents, nor within one parent's genuine primal sites. -/
theorem OriginalQuarticGridTree.terminalSource_injective {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') :
    Function.Injective D.terminalSource := by
  classical
  let _ : Fact D.child.Prime := ⟨D.prime⟩
  rintro ⟨i,j,z⟩ ⟨i',j',z'⟩ eq
  let K₁ := 4*(2*D.L)
  have kp : 0<K₁ := by have h := D.positive; dsimp only [K₁]; omega
  let y : Fin K₁ := ⟨(D.middleSite i j z.val).val,z.property.2⟩
  let y' : Fin K₁ := ⟨(D.middleSite i' j' z'.val).val,z'.property.2⟩
  have parent : (i,y)=(i',y') := original_positive_grid_embedding kp D.a D.q D.step_ne D.b D.v D.J eq
  have hi : i=i' := congrArg Prod.fst parent
  subst i'
  have midVal : (D.middleSite i j z.val).val=(D.middleSite i j' z'.val).val :=
    congrArg (fun t : ↥D.J × Fin K₁ => t.2.val) parent
  have mid : D.middleSite i j z.val=D.middleSite i j' z'.val := by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ => (t:ZMod D.child)) midVal
  let A := D.next i
  let _ : Fact A.child.Prime := ⟨A.child_prime⟩
  let K₂ := 3*(2*A.L)
  have lp : 0<K₂ := by have h := A.positive; dsimp only [K₂]; omega
  let v : Fin K₂ := ⟨z.val.val,z.property.1⟩
  let v' : Fin K₂ := ⟨z'.val.val,z'.property.1⟩
  have child : (j,v)=(j',v') := original_positive_grid_embedding lp A.a A.q A.step_ne A.b A.v A.J mid
  have hj : j=j' := congrArg Prod.fst child
  subst j'
  have zv : z.val.val=z'.val.val := congrArg (fun t : ↥A.J × Fin K₂ => t.2.val) child
  have eqZ : z.val=z'.val := by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ => (t:ZMod A.child)) zv
  have zz : z=z' := Subtype.ext eqZ
  subst z'
  rfl

end E138Regularity.Higher
