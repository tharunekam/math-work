module
prelude
public import CountCubicTendsto
public import SoftPaletteZero
public import PaletteZeroDensity
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos41.UnfoldedPaletteCounting
open Set Filter
open scoped Topology

abbrev TripleCondition (A : Set Nat) : Prop :=
  ∀ I J : Multiset Nat, (∀ i ∈ I, i ∈ A) → (∀ j ∈ J, j ∈ A) →
    I.card = 3 → J.card = 3 → I.sum = J.sum → I = J

theorem list_unique (A : Set Nat) (B : TripleCondition A) :
    ListTripleBridge.Unique (fun x => x ∈ A) := by
  intro u v hu hv lu lv eq
  exact Multiset.coe_eq_coe.mp (B (u : Multiset Nat) (v : Multiset Nat) hu hv lu lv eq)

theorem counts_of_subrow (A : Set Nat)
    (bound : ∀ D : Nat, ∃ b : Nat, ∀ N, b ≤ N → ∀ sites : List Nat, sites.Nodup →
      (∀ x ∈ sites, x ∈ A ∧ x ≤ N) → D*sites.length^3 < N) (D : Nat) :
    ∃ b : Nat, ∀ N, b ≤ N → D*(A ∩ Icc 1 N).ncard^3 < N := by
  classical
  obtain ⟨b,late⟩ := bound D
  refine ⟨b,?_⟩
  intro N hN
  have finite : (A∩Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  let s := finite.toFinset
  have valid (x : Nat) (hx : x∈s.toList) : x∈A ∧ x≤N := by
    have mem : x∈A∩Icc 1 N := finite.mem_toFinset.mp (Finset.mem_toList.mp hx)
    exact ⟨mem.1,mem.2.2⟩
  have h := late N hN s.toList s.nodup_toList valid
  rw [Set.ncard_eq_toFinset_card _ finite]
  simpa only [Finset.length_toList,s] using h

theorem individual (A : Set Nat) (B : TripleCondition A)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x ∈ A)) :
    Tendsto (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CountCubicTendsto.zero _ (counts_of_subrow A
    (SoftPaletteZero.eventually_below _ (list_unique A B) sieve))

theorem global_palette (A : Set Nat) (B : TripleCondition A)
    (sieve : PaletteZeroDensity.UnboundedLoss (fun x => x ∈ A)) :
    Tendsto (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CountCubicTendsto.zero _ (counts_of_subrow A
    (PaletteZeroDensity.eventually_below _ (list_unique A B) sieve))

theorem individual_zero (A : Set Nat) (B : TripleCondition A)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x ∈ A)) :
    atTop.liminf (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 :=
  (individual A B sieve).liminf_eq

theorem global_zero (A : Set Nat) (B : TripleCondition A)
    (sieve : PaletteZeroDensity.UnboundedLoss (fun x => x ∈ A)) :
    atTop.liminf (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 :=
  (global_palette A B sieve).liminf_eq

end Erdos41.UnfoldedPaletteCounting
#print axioms Erdos41.UnfoldedPaletteCounting.list_unique
#print axioms Erdos41.UnfoldedPaletteCounting.counts_of_subrow
#print axioms Erdos41.UnfoldedPaletteCounting.individual
#print axioms Erdos41.UnfoldedPaletteCounting.global_palette
#print axioms Erdos41.UnfoldedPaletteCounting.individual_zero
#print axioms Erdos41.UnfoldedPaletteCounting.global_zero
