import BlockRepair

/-! A concrete dense-window surrogate for the full primorial height. -/
namespace W388DenseWindow

open WheelAdmissible W388BlockRepair

def reserve (x : ℕ) : Finset ℕ := (Nat.primesLE (2*x)) \ Nat.primesLE x

def dense (x H : ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (reserve x).card < (residual a x 0 H).card

noncomputable def threshold (x : ℕ) : ℕ := sInf {H | dense x H}

theorem dense_at_doubled_height (x : ℕ) : dense x (Erdos687.Y (2*x)+1) := by
  classical
  intro a
  let w := Erdos687.Y (2*x)+1
  let S := residual a x 0 w
  by_contra! few
  have small : (S.card) < 1*((reserve x).card+1) := by
    change S.card ≤ (reserve x).card at few
    omega
  have outside : ∀ j ∈ Finset.Icc 1 w, j ∉ S → Hits a x j := by
    intro j hj absent
    by_contra missed
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    exact absent (mem_residual.mpr ⟨by omega,by simpa only [Nat.zero_add] using hi,missed⟩)
  have fresh : ∀ p ∈ reserve x, x < p ∧ p ≤ 2*x ∧ p.Prime := by
    intro p member
    obtain ⟨large,missing⟩ := Finset.mem_sdiff.mp member
    obtain ⟨hi,prime⟩ := Nat.mem_primesLE.mp large
    exact ⟨lt_of_not_ge (fun old => missing (Nat.mem_primesLE.mpr ⟨old,prime⟩)),hi,prime⟩
  have bad : w ≤ Erdos687.Y (2*x) :=
    complete_block (u := x) (z := 2*x) (H := w) (S := S) (P := reserve x) (a := a)
      (T := 1) (w := w) (by omega) (by simp) outside fresh small
  dsimp [w] at bad
  omega

theorem threshold_bounds (x : ℕ) :
    Erdos687.Y x < threshold x ∧ threshold x ≤ Erdos687.Y (2*x)+1 := by
  classical
  have witness := dense_at_doubled_height x
  have att : dense x (threshold x) := Nat.sInf_mem (s := {H | dense x H}) ⟨_,witness⟩
  have nonempty : Set.Nonempty {n : ℕ | Green46.IsCoveredByResidues x n} := by
    refine ⟨0,fun _ => 0,?_⟩
    intro j hj
    have facts := Finset.mem_Icc.mp hj
    omega
  have bounded : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x,fun j hj => (Erdos687.lt_primorial_of_isCoveredByResidues hj).le⟩
  obtain ⟨a,cover⟩ := Nat.sSup_mem
    (s := {n : ℕ | Green46.IsCoveredByResidues x n}) nonempty bounded
  refine ⟨?_,Nat.sInf_le (s := {H | dense x H}) witness⟩
  by_contra! short
  have empty : residual a x 0 (threshold x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j member
    obtain ⟨lo,hi,miss⟩ := mem_residual.mp member
    apply miss
    apply cover j (Finset.mem_Icc.mpr ⟨by omega,?_⟩)
    change j ≤ sSup {n : ℕ | Green46.IsCoveredByResidues x n}
    change threshold x ≤ sSup {n : ℕ | Green46.IsCoveredByResidues x n} at short
    omega
  have pos := att a
  rw [empty,Finset.card_empty] at pos
  omega

#print axioms dense_at_doubled_height
#print axioms threshold_bounds
end W388DenseWindow
