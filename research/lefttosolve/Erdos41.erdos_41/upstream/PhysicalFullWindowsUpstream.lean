import PhysicalFullWindows
import CubicPriceFrequencyUpstream
import CrossPairCountingDirect

namespace Erdos41.PhysicalFullWindows
open Set

def originalCount (A : Set ℕ) (N : ℕ) := (A ∩ Icc 1 N).ncard

/-- Simultaneous small counts on a final multiplicative physical window,
with arbitrary integer price and arbitrary reciprocal starting fraction. -/
def OriginalFullWindows : Prop :=
  ∀A : Set ℕ, NtupleCondition A 3 → FinalWindows (originalCount A)

private theorem count_mono (A : Set ℕ) (i j : ℕ) (le : i≤j) :
    originalCount A i≤originalCount A j := by
  apply Set.ncard_le_ncard
  · intro x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans le⟩
  · exact (Set.finite_Icc 1 j).subset Set.inter_subset_right

/-- The literal original liminf is equivalent to cofinal entire physical
windows for all B₃ sets. Finite sets satisfy the window conclusion as well. -/
theorem root_iff_original_full_windows :
    (type_of% @Erdos41.erdos_41) ↔ OriginalFullWindows := by
  classical
  constructor
  · intro solved A B
    apply (equivalence (originalCount A) (count_mono A)).mp
    intro p pp n
    rcases A.finite_or_infinite with finite | infinite
    · let N := n+p*A.ncard^3+1
      have card : originalCount A N≤A.ncard :=
        Set.ncard_le_ncard Set.inter_subset_left finite
      have lower := Nat.mul_le_mul_left p (Nat.pow_le_pow_left card 3)
      exact ⟨N,by dsimp [N]; omega,by dsimp [N] at *; omega⟩
    · have noBound := CubicPriceFrequency.root_iff_no_cubic_bound.mp solved
      let f := Nat.nth (·∈A)
      have rising : StrictMono f := Nat.nth_strictMono infinite
      have sites : Set.range f=A := Nat.range_nth_of_infinite infinite
      have tr : NtupleCondition (Set.range f) 3 := sites.symm ▸ B
      have row : CubicPriceFrequency.StrictRow f := ⟨fun _ _ h => rising h,
        (Erdos41.list_B3_iff_upstream (fun x => ∃i,f i=x)).mpr tr⟩
      have high (k : ℕ) : ∃i,k<i ∧ p*(i+1)^3<1*f i := by
        let D := p+f k+1
        obtain ⟨i,over⟩ := noBound f row D
        have weight : 0<(i+1)^3 := Nat.pow_pos (by omega)
        have drow : D≤D*(i+1)^3 := Nat.le_mul_of_pos_right D weight
        have late : k<i := by
          by_contra! earlier
          have small := rising.monotone earlier
          dsimp [D] at drow over
          omega
        have cost := Nat.mul_le_mul_right ((i+1)^3) (by dsimp [D]; omega : p≤D)
        exact ⟨i,late,by simpa only [Nat.one_mul] using Nat.lt_of_le_of_lt cost over⟩
      obtain ⟨N,late,bound⟩ := CountingPriceBridge.counts A infinite p 1 pp high n
      exact ⟨N,late,by simpa only [originalCount,Nat.one_mul] using bound⟩
  · intro windows A B _
    exact CrossPairCountingDirect.zero_of_all_integer_bounds A
      ((equivalence (originalCount A) (count_mono A)).mpr (windows A B))

/-- One endpoint controls every test set of a prescribed positive fraction
of its positive physical interval, uniformly over the choice of test set. -/
def MacroscopicSubsets (A : Set ℕ) : Prop :=
  ∀p r : ℕ, 0<p → 0<r → ∀n : ℕ, ∃N : ℕ, n≤N ∧
    ∀ S : Set ℕ, S⊆Icc 1 N → N≤r*S.ncard → p*(A∩S).ncard^3<S.ncard

theorem subset_criterion (A : Set ℕ) :
    CofinalSmall (originalCount A) ↔ MacroscopicSubsets A := by
  constructor
  · intro small p r pp rp n
    obtain ⟨N,late,short⟩ := small (r*p) (Nat.mul_pos rp pp) n
    refine ⟨N,late,?_⟩
    intro S inside size
    have cover : A∩S ⊆ A∩Icc 1 N := fun _ hx => ⟨hx.1, inside hx.2⟩
    have cap : (A∩S).ncard ≤ originalCount A N :=
      Set.ncard_le_ncard cover ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
    have compare := Nat.mul_le_mul_left (r*p) (Nat.pow_le_pow_left cap 3)
    have scaled : r*(p*(A∩S).ncard^3) < r*S.ncard := by
      rw [← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt compare short) size
    apply Nat.lt_of_not_ge
    intro reversed
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left r reversed)) scaled
  · intro all p pp n
    obtain ⟨N,late,good⟩ := all p 1 pp (by decide) n
    have card : (Icc 1 N).ncard = N := by simp
    have h := good (Icc 1 N) (fun _ hx => hx) (by rw [card, Nat.one_mul])
    exact ⟨N,late,by simpa only [originalCount,card] using h⟩

theorem root_iff_macroscopic_subsets :
    (type_of% @Erdos41.erdos_41) ↔ ∀ A : Set ℕ, NtupleCondition A 3 → MacroscopicSubsets A := by
  rw [root_iff_original_full_windows]
  constructor
  · intro full A B
    exact (subset_criterion A).mp ((equivalence (originalCount A) (count_mono A)).mpr (full A B))
  · intro all A B
    exact (equivalence (originalCount A) (count_mono A)).mp ((subset_criterion A).mpr (all A B))

end Erdos41.PhysicalFullWindows
#print axioms Erdos41.PhysicalFullWindows.root_iff_original_full_windows
#print axioms Erdos41.PhysicalFullWindows.subset_criterion
#print axioms Erdos41.PhysicalFullWindows.root_iff_macroscopic_subsets
