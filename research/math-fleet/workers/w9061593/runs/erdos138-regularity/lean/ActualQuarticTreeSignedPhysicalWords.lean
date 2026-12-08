import OriginalQuarticGridTree
import DisjointNormalizedPhysicalWords
import ExactOriginalTwoStageWindow

namespace E138Regularity.Higher
open E138Regularity.Straightening

/-- The lifted affine map of an actual original window, with the true
ambient modulus, true frozen-vertex translation and true positive stride. -/
noncomputable def originalPositivePhysicalLevel {p : ℕ} [Fact p.Prime] (K : ℕ) (a q : ZMod p)
    (drift : 8*K*q.val≤p) : PositivePhysicalLevel where
  primeSize := p
  translation := a.val
  stride := q.val
  width := K
  modulus_pos := by exact_mod_cast (Fact.out : p.Prime).pos
  translation_range := ⟨by positivity,by exact_mod_cast a.val_lt⟩
  stride_nonnegative := by positivity
  drift := by
    have whole : 8*(K*q.val)≤p := by simpa only [Nat.mul_assoc] using drift
    have small : K*q.val≤p := by omega
    exact_mod_cast (show q.val*K≤p by simpa only [Nat.mul_comm q.val K] using small)

theorem original_level_cyclic_value {p : ℕ} [Fact p.Prime] (K : ℕ) (a q : ZMod p)
    (drift : 8*K*q.val≤p) (x : ℤ) :
    (originalPositivePhysicalLevel K a q drift).cyclic x=((a+q*(x:ZMod p)).val:ℤ) := by
  change ((a.val:ℤ)+(q.val:ℤ)*x)%(p:ℤ)=_
  rw [←ZMod.val_intCast]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

noncomputable def OriginalQuarticGridTree.outerPhysicalLevel {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J) :
    PositivePhysicalLevel :=
  let K := 4*(2*D.L)
  originalPositivePhysicalLevel K (originalPhysicalWindowStart (D.a+D.q*((i.val.val*K:ℕ):ZMod p)) D.b D.v) D.q D.drift

noncomputable def OriginalCubicGridFamily.innerPhysicalLevel {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ}
    {C E : ℕ} {β : ℝ} (A : OriginalCubicGridFamily g C E β) (j : ↥A.J) : PositivePhysicalLevel :=
  let K := 3*(2*A.L)
  originalPositivePhysicalLevel K (originalPhysicalWindowStart (A.a+A.q*((j.val.val*K:ℕ):ZMod p)) A.b A.v) A.q A.drift

/-- For the two concrete ancestor windows of any genuine terminal quadratic
grid, the at-most-four signed words cover every true double zero extension
exactly once, even after an arbitrary cut in the actual old prime. -/
theorem OriginalQuarticGridTree.terminal_normalized_fibers {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J)
    (j : ↥(D.next i).J) (x low high : ℤ) :
    let A := D.next i
    letI : Fact D.child.Prime := ⟨D.prime⟩
    let K₁ := 4*(2*D.L)
    let K₂ := 3*(2*A.L)
    let t₂ := originalPhysicalWindowStart (A.a+A.q*((j.val.val*K₂:ℕ):ZMod D.child)) A.b A.v
    let t₁ := originalPhysicalWindowStart (D.a+D.q*((i.val.val*K₁:ℕ):ZMod p)) D.b D.v
    let y := t₂+A.q*(x:ZMod D.child)
    let z := t₁+D.q*(y.val:ZMod p)
    let levels := [A.innerPhysicalLevel j,D.outerPhysicalLevel i]
    (∃! ns, ns∈physicalLiftCandidates 2 ∧ NormalizedPhysicalWord levels x low high ns) ↔
      (0≤x ∧ x<(K₂:ℤ)) ∧ y.val<K₁ ∧ low≤(z.val:ℤ) ∧ (z.val:ℤ)≤high := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  intro A _inst K₁ K₂ t₂ t₁ y z levels
  change (∃! ns, ns∈physicalLiftCandidates levels.length ∧ NormalizedPhysicalWord levels x low high ns) ↔ _
  rw [unique_normalized_candidate_iff]
  have inner : (A.innerPhysicalLevel j).cyclic x=(y.val:ℤ) := original_level_cyclic_value _ _ _ _ _
  have outer : (D.outerPhysicalLevel i).cyclic (y.val:ℤ)=(z.val:ℤ) := by
    simpa only [Int.cast_natCast] using original_level_cyclic_value K₁ t₁ D.q D.drift (y.val:ℤ)
  change ((0≤x ∧ x<(K₂:ℤ)) ∧ (0≤(A.innerPhysicalLevel j).cyclic x ∧
      (A.innerPhysicalLevel j).cyclic x<(K₁:ℤ)) ∧ True) ∧
      low≤(D.outerPhysicalLevel i).cyclic ((A.innerPhysicalLevel j).cyclic x) ∧
      (D.outerPhysicalLevel i).cyclic ((A.innerPhysicalLevel j).cyclic x)≤high ↔ _
  rw [inner,outer]
  omega

end E138Regularity.Higher
