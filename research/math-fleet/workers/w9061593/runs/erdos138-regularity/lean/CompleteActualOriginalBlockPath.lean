import OriginalQuarticGridTree
import CompleteOriginalCyclicGridWithTail
import ExactOriginalTwoStageWindow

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

end E138Regularity.Higher
