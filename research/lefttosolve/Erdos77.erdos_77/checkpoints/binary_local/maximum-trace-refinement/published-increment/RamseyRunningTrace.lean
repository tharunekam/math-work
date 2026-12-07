import RamseyMaximalTrace
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

namespace Erdos77SplitTrace

open Finset SimpleGraph

/-- Profile size at old order n+1, minimized over all genuine (n+2)-
critical graphs and all maximal old avoiding sets inside those graphs. -/
open scoped Classical in
def RealizedProfile (n t : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin (diagonalRamsey (n+2)-1)))
    (M : Finset (Fin (diagonalRamsey (n+2)-1))),
    G.CliqueFree (n+2) ∧ Gᶜ.CliqueFree (n+2) ∧ AvoidsOn G M (n+1) (n+1) ∧
    (∀ v∉M,¬AvoidsOn G (insert v M) (n+1) (n+1)) ∧
    ((Finset.univ \ M).image (trace G M)).card=t

private theorem exists_profile (n : ℕ) : ∃ t,RealizedProfile n t := by
  classical
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (k:=n+2) (by omega)
  obtain ⟨M,old,top⟩ := exists_maximal_old G (n+1) (n+1) (by omega) (by omega)
  exact ⟨_,G,M,red,blue,old,top,rfl⟩

open scoped Classical in
noncomputable def minimalProfile (n : ℕ) : ℕ := Nat.find (exists_profile n)

theorem minimalProfile_attained (n : ℕ) : RealizedProfile n (minimalProfile n) := by
  classical
  exact Nat.find_spec (exists_profile n)

theorem minimalProfile_le_of_realized {n t : ℕ} (h : RealizedProfile n t) : minimalProfile n≤t := by
  classical
  exact Nat.find_min' (exists_profile n) h

theorem minimalProfile_bounds (n : ℕ) :
    diagonalRamsey (n+2) ≤ diagonalRamsey (n+1) + (n+1)*minimalProfile n ∧
    minimalProfile n < diagonalRamsey (n+2) := by
  classical
  obtain ⟨G,M,red,blue,old,top,realized⟩ := minimalProfile_attained n
  let O:=Finset.univ \ M
  have size : M.card < diagonalRamsey (n+1) := by
    by_contra! large
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (n+1) (n+1) M large with
      ⟨C,sub,hit⟩|⟨C,sub,hit⟩
    · exact old.1 C sub hit
    · exact old.2 C sub hit
  have bound := maximal_trace_diversity G M (n+1) (n+1) old top red blue
  simp only [max_self,realized] at bound
  have sub : M.card≤diagonalRamsey (n+2)-1 := by simpa using Finset.card_le_univ M
  have nO : O.card=diagonalRamsey (n+2)-1-M.card := by
    dsimp only [O]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have outside : (O.image (trace G M)).card≤O.card := Finset.card_image_le
  change O.card≤minimalProfile n*(n+1) at bound
  change (O.image (trace G M)).card=minimalProfile n at realized
  rw [realized,nO] at outside
  rw [nO,Nat.mul_comm] at bound
  have pos := Erdos77Bounds.le_diagonalRamsey (n+2)
  exact ⟨by omega,by omega⟩

private theorem diagonal_mono {a b : ℕ} (hab : a≤b) : diagonalRamsey a≤diagonalRamsey b := by
  by_contra! smaller
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (show diagonalRamsey b<classicalRamsey a a from smaller)
  exact Erdos77Bounds.diagonalRamsey_property_of_card b (by simp) G ⟨red.mono hab,blue.mono hab⟩

noncomputable def runningProfile (n : ℕ) : ℕ := (Finset.range n).sup minimalProfile

/-- A polynomially exact two-sided comparison, valid for every finite
index. It completely preserves both exponential endpoints without
assuming that either of the two root sequences already converges. -/
theorem canonical_running_profile (n : ℕ) :
    runningProfile n ≤ diagonalRamsey (n+1) ∧
    diagonalRamsey (n+1) ≤ diagonalRamsey 1 + n^2*runningProfile n := by
  classical
  have lower : runningProfile n≤diagonalRamsey (n+1) := by
    apply Finset.sup_le
    intro j hj
    have lt := Finset.mem_range.mp hj
    exact (minimalProfile_bounds j).2.le.trans (diagonal_mono (show j+2≤n+1 by omega))
  have tel (m : ℕ) : diagonalRamsey (m+1) ≤ diagonalRamsey 1+
      ∑ j∈Finset.range m,(j+1)*minimalProfile j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have step := (minimalProfile_bounds m).1
      omega
  have each (j : ℕ) (hj : j∈Finset.range n) :
      (j+1)*minimalProfile j≤n*runningProfile n := by
    exact Nat.mul_le_mul (Finset.mem_range.mp hj) (Finset.le_sup hj)
  have sum : (∑ j∈Finset.range n,(j+1)*minimalProfile j)≤n^2*runningProfile n := calc
    _ ≤ ∑ _j∈Finset.range n,n*runningProfile n := Finset.sum_le_sum each
    _ = _ := by simp [pow_two,Nat.mul_assoc]
  exact ⟨lower,(tel n).trans (Nat.add_le_add_left sum _)⟩

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.minimalProfile_attained
#print axioms Erdos77SplitTrace.minimalProfile_le_of_realized
#print axioms Erdos77SplitTrace.minimalProfile_bounds
#print axioms Erdos77SplitTrace.canonical_running_profile
