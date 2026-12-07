import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Erdos132.TerminalAnnulus
open Finset
open scoped Classical

noncomputable def terminals (J : Finset ℝ) : Finset ℝ := J.filter (fun d => 2*d ∉ J)
noncomputable def halfOpen (J : Finset ℝ) (t : ℝ) : Finset ℝ :=
  J.filter (fun d => t<d ∧ d≤2*t)
noncomputable def closed (J : Finset ℝ) (t : ℝ) : Finset ℝ :=
  J.filter (fun d => t≤d ∧ d≤2*t)

/-- Doubling injects every nonterminal element above t into the complement
of its initial annulus. Finite cardinal cancellation bounds that annulus
without choosing a maximal power of two. -/
theorem half_open_card (J : Finset ℝ) (t : ℝ) (positive : 0≤t) :
    (halfOpen J t).card≤(terminals J).card := by
  classical
  let U := J.filter (fun d => t<d)
  let H := halfOpen J t
  have sub : H ⊆ U := by
    intro d hd
    obtain ⟨hJ,lo,hi⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hJ,lo⟩
  have count : (U \ terminals J).card≤(U \ H).card := by
    apply card_le_card_of_injOn (fun d : ℝ => 2*d)
    · intro d hd
      obtain ⟨up,nonterminal⟩ := mem_sdiff.mp hd
      obtain ⟨member,lo⟩ := mem_filter.mp up
      have more : 2*d ∈ J := by
        by_contra missing
        exact nonterminal (mem_filter.mpr ⟨member,missing⟩)
      have dpos : 0≤d := positive.trans lo.le
      have twice_ge : d≤2*d := by rw [two_mul]; exact le_add_of_nonneg_right dpos
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨more,lo.trans_le twice_ge⟩,?_⟩
      intro small
      have upper : 2*d≤2*t := (mem_filter.mp small).2.2
      exact (not_lt_of_ge upper) (mul_lt_mul_of_pos_left lo zero_lt_two)
    · intro a _ b _ same
      exact mul_left_cancel₀ (two_ne_zero : (2:ℝ)≠0) same
  have rest := card_sdiff_add_card_inter U (terminals J)
  have inter : (U ∩ terminals J).card≤(terminals J).card := card_le_card inter_subset_right
  have included := card_le_card sub
  have right := card_sdiff_of_subset sub
  change H.card≤_
  omega

theorem closed_card (J : Finset ℝ) (t : ℝ) (positive : 0≤t) :
    (closed J t).card≤(terminals J).card+1 := by
  classical
  have sub : closed J t ⊆ insert t (halfOpen J t) := by
    intro d hd
    obtain ⟨member,lower,upper⟩ := mem_filter.mp hd
    rcases eq_or_lt_of_le lower with same | strict
    · exact mem_insert.mpr (Or.inl same.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨member,strict,upper⟩))
  have a := card_le_card sub
  have b := card_insert_le t (halfOpen J t)
  have c := half_open_card J t positive
  omega

end Erdos132.TerminalAnnulus

#print axioms Erdos132.TerminalAnnulus.half_open_card
#print axioms Erdos132.TerminalAnnulus.closed_card
