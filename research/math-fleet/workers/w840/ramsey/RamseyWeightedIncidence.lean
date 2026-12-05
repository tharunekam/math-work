import RamseyCellDensity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! Degree-weighted incidence bounds for arbitrary labels on individual Ramsey grid cells.
The finite neighborhood and cell-color interfaces come from the W16 RamseyCellGrid development. -/

namespace Erdos77WeightedCells

open Finset Erdos77CellRules Erdos77Deletion

theorem degree_times_choose_le (d L t : ℕ) (large : L + 1 ≤ d) :
    d * L.choose t ≤ (d.choose (t + 1)) * (t + 1) := by
  cases d with
  | zero => omega
  | succ d =>
    exact (Nat.mul_le_mul_left (d + 1) (Nat.choose_le_choose t (by omega : L ≤ d))).trans_eq
      (Nat.add_one_mul_choose_eq d t)

theorem weighted_fiber_sum {W : Type*} (Y : Finset W) (d : W → ℕ) (L t : ℕ)
    (large : ∀ w ∈ Y, L + 1 ≤ d w) :
    (∑ w ∈ Y, d w) * L.choose t ≤ (∑ w ∈ Y, (d w).choose (t + 1)) * (t + 1) := by
  simp only [Finset.sum_mul]
  exact sum_le_sum (fun w hw => degree_times_choose_le (d w) L t (large w hw))

theorem retained_degree_mass (N q L : ℕ) (d : Fin N → ℕ)
    (threshold : 2 * q * L ≤ N) (density : N * N ≤ q * ∑ w, d w) :
    N * N ≤ 2 * q * ∑ w ∈ univ.filter (fun w => L + 1 ≤ d w), d w := by
  let heavy := univ.filter (fun w => L + 1 ≤ d w)
  let light := univ.filter (fun w => ¬ L + 1 ≤ d w)
  have split : (∑ w ∈ heavy, d w) + (∑ w ∈ light, d w) = ∑ w, d w :=
    sum_filter_add_sum_filter_not univ (fun w => L + 1 ≤ d w) d
  have each (w : Fin N) (hw : w ∈ light) : d w ≤ L := by
    have h := (mem_filter.mp hw).2
    omega
  have size : light.card ≤ N := by
    simpa only [card_univ, Fintype.card_fin] using
      card_le_card (filter_subset (fun w : Fin N => ¬ L + 1 ≤ d w) univ)
  have sum_bound : (∑ w ∈ light, d w) ≤ N * L := by
    exact (show (∑ w ∈ light, d w) ≤ light.card * L by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum each).trans (Nat.mul_le_mul_right L size)
  have light_bound := Nat.mul_le_mul_left q sum_bound
  have budget := Nat.mul_le_mul_right N threshold
  rw [← split] at density
  change N * N ≤ 2 * q * ∑ w ∈ heavy, d w
  nlinarith only [density, light_bound, budget]

theorem density_forces_binomial_sum (N q L t M : ℕ) (d : Fin N → ℕ)
    (threshold : 2 * q * L ≤ N) (density : N * N ≤ q * ∑ w, d w)
    (margin : 2 * q * M * (t + 1) < (N * N) * L.choose t) :
    M < ∑ w ∈ univ.filter (fun w => L + 1 ≤ d w), (d w).choose (t + 1) := by
  let Y := univ.filter (fun w => L + 1 ≤ d w)
  have lower := Nat.mul_le_mul_right (L.choose t) (retained_degree_mass N q L d threshold density)
  have weighted := weighted_fiber_sum Y d L t (fun w hw => (mem_filter.mp hw).2)
  have bound := Nat.mul_le_mul_left (2 * q) weighted
  change (N * N) * L.choose t ≤ (2 * q * ∑ w ∈ Y, d w) * L.choose t at lower
  change M < ∑ w ∈ Y, (d w).choose (t + 1)
  by_contra! small
  have cap := Nat.mul_le_mul_left (2 * q) (Nat.mul_le_mul_right (t + 1) small)
  nlinarith only [lower, bound, cap, margin]

theorem clique_with_weighted_columns {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (S : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t k A B : ℕ} (ht : t≤A)
    (threshold : SimpleGraph.classicalRamsey t k≤A) (other : Gᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆S) (large : ∀w∈Y,A≤(nbr w).card)
    (mass : (B-1)*(S.card.choose t)*(A.choose t)<(∑w∈Y,(nbr w).card.choose t)) :
    ∃e⊆S,G.IsNClique t e ∧ B≤(Y.filter (fun w=>e⊆nbr w)).card :=by
  classical
  let F:=cliquesIn G S t
  have localcount (w : W) (hw : w∈Y) :
      (nbr w).card.choose t≤((F.filter (fun e=>e⊆nbr w)).card)*(A.choose t) :=by
    have eqn : F.filter (fun e=>e⊆nbr w)=cliquesIn G (nbr w) t :=by
      ext e
      simp only [F,mem_filter,mem_cliquesIn]
      constructor
      · rintro ⟨⟨_,hit⟩,sub⟩
        exact ⟨sub,hit⟩
      · rintro ⟨sub,hit⟩
        exact ⟨⟨sub.trans (inside w hw),hit⟩,sub⟩
    rw [eqn]
    exact clique_density G (nbr w) ht (large w hw) threshold other
  by_contra none
  have caps (e : Finset V) (he : e∈F) : (Y.filter (fun w=>e⊆nbr w)).card≤B-1 :=by
    have info:=(mem_cliquesIn G S e t).mp he
    by_contra! bad
    exact none ⟨e,info.1,info.2,by omega⟩
  have sizeF : F.card≤S.card.choose t :=by
    rw [←card_powersetCard t S]
    apply card_le_card
    intro e he
    have z:=(mem_cliquesIn G S e t).mp he
    exact mem_powersetCard.mpr ⟨z.1,z.2.card_eq⟩
  have total : (∑w∈Y,(F.filter (fun e=>e⊆nbr w)).card)≤(B-1)*(S.card.choose t) :=by
    rw [Erdos77Moments.sum_card_filter_swap Y F (fun w e=>e⊆nbr w)]
    calc
      _ ≤ ∑_e∈F,(B-1) :=sum_le_sum caps
      _ = (B-1)*F.card :=by simp [Nat.mul_comm]
      _ ≤ (B-1)*(S.card.choose t) :=Nat.mul_le_mul_left _ sizeF
  have lower : (∑w∈Y,(nbr w).card.choose t)≤(∑w∈Y,(F.filter (fun e=>e⊆nbr w)).card)*(A.choose t) :=by
    rw [sum_mul]
    exact sum_le_sum localcount
  exact (Nat.not_lt_of_ge (lower.trans (Nat.mul_le_mul_right _ total))) mass

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.degree_times_choose_le
#print axioms Erdos77WeightedCells.weighted_fiber_sum
#print axioms Erdos77WeightedCells.retained_degree_mass
#print axioms Erdos77WeightedCells.density_forces_binomial_sum
#print axioms Erdos77WeightedCells.clique_with_weighted_columns
