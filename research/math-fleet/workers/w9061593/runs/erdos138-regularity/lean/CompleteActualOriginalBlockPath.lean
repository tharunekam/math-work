import OriginalQuarticGridTree
import CompleteOriginalCyclicGridWithTail
import ExactOriginalTwoStageWindow
import RecoverActualCompletedGridVertex

namespace E138Regularity.Higher
open Finset

/-- The optional indices stop exactly at an unselected or residual grid
block. Every point, including those outside the positive inverse family,
therefore has one path formed from the actual translated complete grids. -/
abbrev OriginalBlockPath := ℕ × Option (ℕ × Option ℕ)

private def activeBlockIndex {p K : ℕ} (J : Finset (Fin (p/K)))
    (x : Fin (p/K+1)) : Option ↥J :=
  if full : x.val<p/K then
    let j : Fin (p/K) := ⟨x.val,full⟩
    if here : j∈J then some ⟨j,here⟩ else none
  else none

private theorem active_block_selected {p K : ℕ} (J : Finset (Fin (p/K))) (i : ↥J) (j : Fin K) :
    activeBlockIndex J (completeGridFullIndex i.val j).1=some i := by
  simp [activeBlockIndex,completeGridFullIndex,i.val.isLt,i.property]

private theorem complete_full_local_value {p K : ℕ} (i : Fin (p/K)) (j : Fin K) :
    (completeGridFullIndex i j).2.val=j.val := rfl

noncomputable def OriginalQuarticGridTree.blockPath {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β')
    (x : ZMod p) : OriginalBlockPath := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  let K := 4*(2*D.L)
  have kp : 0<K := by dsimp only [K]; have h := D.positive; omega
  let outer := (complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart D.a D.b D.v) D.q D.step_ne).symm x
  let full := outer.1.val
  match activeBlockIndex D.J outer.1 with
  | none => exact (full,none)
  | some i =>
    let A := D.next i
    letI : Fact A.child.Prime := ⟨A.child_prime⟩
    let L := 3*(2*A.L)
    have lp : 0<L := by dsimp only [L]; have h := A.positive; omega
    let z : ZMod D.child := (outer.2.val : ZMod D.child)
    let middle := (complete_cyclic_grid_with_tail lp (originalPhysicalWindowStart A.a A.b A.v) A.q A.step_ne).symm z
    match activeBlockIndex A.J middle.1 with
    | none => exact (full,some (middle.1.val,none))
    | some j =>
      let leaf := A.leaf j
      have np : 0<leaf.N := by
        have h : (0:ℝ)<leaf.N := (Real.exp_pos _).trans_le leaf.length_lower
        exact_mod_cast h
      let y : ZMod A.child := (middle.2.val : ZMod A.child)
      let terminal := (complete_cyclic_grid_with_tail np leaf.a leaf.r leaf.step_ne).symm y
      exact (full,some (middle.1.val,some terminal.1.val))

/-- The nonempty path fibers partition the entire requested subset of the
old prime by a literal bijection. This applies in particular to the original
one-indexed support, with all stopped, inactive and residual paths included. -/
noncomputable def OriginalQuarticGridTree.fullFiberPartition {p : ℕ} [Fact p.Prime]
    {f : ZMod p → ℝ} {C E C' E' : ℕ} {β β' : ℝ}
    (D : OriginalQuarticGridTree f C E C' E' β β') (S : Finset (ZMod p)) :
    ((t : ↥(S.image D.blockPath)) × {x : ↥S // D.blockPath x.val=t.val}) ≃ ↥S where
  toFun i := i.2.val
  invFun x := ⟨⟨D.blockPath x.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩,⟨x,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨t,ht⟩,⟨x,hx⟩⟩
    subst t
    rfl
  right_inv _ := rfl

/-- For any actual retained terminal point, reading the three completed
grids from its old ambient source recovers both selected labels and its
actual terminal slot, including the residual slot. -/
theorem OriginalQuarticGridTree.blockPath_at_original_terminal {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J)
    (j : ↥(D.next i).J) (z : ZMod (D.next i).child) :
    let A := D.next i
    letI : Fact A.child.Prime := ⟨A.child_prime⟩
    let G := A.leaf j
    let K₁ := 4*(2*D.L)
    let K₂ := 3*(2*A.L)
    let a₂ := originalPhysicalWindowStart (A.a+A.q*((j.val.val*K₂:ℕ):ZMod D.child)) A.b A.v
    let y := a₂+A.q*(z.val:ZMod D.child)
    let a₁ := originalPhysicalWindowStart (D.a+D.q*((i.val.val*K₁:ℕ):ZMod p)) D.b D.v
    let x := a₁+D.q*(y.val:ZMod p)
    let npos : 0<G.N := by exact_mod_cast (Real.exp_pos _).trans_le G.length_lower
    let slot := (complete_cyclic_grid_with_tail npos G.a G.r G.step_ne).symm z
    z.val<K₂ → y.val<K₁ → D.blockPath x=(i.val.val,some (j.val.val,some slot.1.val)) := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  intro A _inst G K₁ K₂ a₂ y a₁ x npos slot hz hy
  have pk : 0<K₁ := by have h := D.positive; dsimp only [K₁]; omega
  have pm : 0<K₂ := by have h := A.positive; dsimp only [K₂]; omega
  let outerJ : Fin K₁ := ⟨y.val,hy⟩
  let innerJ : Fin K₂ := ⟨z.val,hz⟩
  have outer : (complete_cyclic_grid_with_tail pk (originalPhysicalWindowStart D.a D.b D.v) D.q D.step_ne).symm x=
      completeGridFullIndex i.val outerJ :=
    complete_grid_recovers_actual_vertex pk D.a D.q D.step_ne D.b D.v i.val outerJ
  have middle : (complete_cyclic_grid_with_tail pm (originalPhysicalWindowStart A.a A.b A.v) A.q A.step_ne).symm y=
      completeGridFullIndex j.val innerJ :=
    complete_grid_recovers_actual_vertex pm A.a A.q A.step_ne A.b A.v j.val innerJ
  have yval : (outerJ.val:ZMod D.child)=y := ZMod.natCast_zmod_val y
  have zval : (innerJ.val:ZMod A.child)=z := ZMod.natCast_zmod_val z
  simp only [OriginalQuarticGridTree.blockPath,outer,active_block_selected,complete_full_local_value,yval,
    middle,zval]
  rfl

end E138Regularity.Higher
