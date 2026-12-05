module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

public section

namespace W106.DiagonalTail

open Finset

/-- Integer form of (1+1/(2L))^h ≤ 1+h/L for h≤L.
No division, analytic functions or nonzero hypothesis are needed. -/
private theorem independent_row_weight (L h : Nat) (hh : h ≤ L) :
    L * (2*L+1)^h ≤ (L+h)*(2*L)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh' : h ≤ L := Nat.le_trans (Nat.le_succ h) hh
    have hdouble : L + h ≤ 2 * L := by
      simpa only [Nat.two_mul] using Nat.add_le_add_left hh' L
    have hstep : (L+h)*(2*L+1) ≤ (L+(h+1))*(2*L) := by
      calc
        _ = (L+h)*(2*L) + (L+h) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (L+h)*(2*L) + 2*L := Nat.add_le_add_left hdouble _
        _ = _ := by
          rw [← Nat.add_assoc L h 1]
          exact (Nat.succ_mul (L+h) (2*L)).symm
    calc
      _ = (L*(2*L+1)^h)*(2*L+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ ((L+h)*(2*L)^h)*(2*L+1) := Nat.mul_le_mul_right _ (ih hh')
      _ = ((L+h)*(2*L+1))*(2*L)^h := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((L+(h+1))*(2*L))*(2*L)^h := Nat.mul_le_mul_right _ hstep
      _ = _ := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Every covering assignment has a minimum multiplicative weight. -/
theorem weight_of_hits {ι : Type*} [Fintype ι] (h : ι → ℕ) (m L : ℕ)
    (hL : 0 < L) (cap : ∀ i, h i ≤ L) (cover : m ≤ ∑ i, h i) :
    L ^ Fintype.card ι * (2*L+1)^m ≤ (∏ i, (L+h i)) * (2*L)^m := by
  classical
  have hp : L ^ Fintype.card ι * (2*L+1)^(∑ i, h i) ≤
      (∏ i, (L+h i)) * (2*L)^(∑ i, h i) := by
    calc
      _ = ∏ i, L * (2*L+1)^(h i) := by
        simp only [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]
      _ ≤ ∏ i, (L+h i)*(2*L)^(h i) := prod_le_prod' fun i _ => independent_row_weight L (h i) (cap i)
      _ = _ := by simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le cover
  rw [hd] at hp
  simp only [pow_add] at hp
  have hmod : (2*L)^d ≤ (2*L+1)^d := Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_right (c := (2*L)^d)
  · calc
      _ ≤ (L ^ Fintype.card ι * (2*L+1)^m)*(2*L+1)^d := Nat.mul_le_mul_left _ hmod
      _ ≤ _ := by simpa only [Nat.mul_assoc] using hp
  · exact pow_pos (by omega : 0 < 2*L) _

/-- Finite upper certificate for the number of covers. Each row partitions m
sites among its colour classes, all of size at most L. A covering assignment has
total hit count at least m, with repetitions allowed. -/
theorem integer_tail_certificate {ι : Type*} [Fintype ι] {Colour : ι → Type*}
    [∀ i, Fintype (Colour i)] (H : (i : ι) → Colour i → ℕ)
    (covers : Finset ((i : ι) → Colour i)) (m L : ℕ) (hL : 0 < L)
    (cap : ∀ i c, H i c ≤ L) (mass : ∀ i, ∑ c, H i c = m)
    (cover : ∀ a ∈ covers, m ≤ ∑ i, H i (a i)) :
    covers.card * (2*L+1)^m * L^(Fintype.card ι) ≤
      (2*L)^m * ∏ i, (Fintype.card (Colour i)*L+m) := by
  classical
  let w (a : (i : ι) → Colour i) := ∏ i, (L+H i (a i))
  let N := L^(Fintype.card ι) * (2*L+1)^m
  let D := (2*L)^m
  have hpoint : ∀ a ∈ covers, N ≤ D*w a := by
    intro a ha
    simpa only [N, D, w, Nat.mul_comm] using
      weight_of_hits (fun i => H i (a i)) m L hL (fun i => cap i _) (cover a ha)
  have hsum : (∑ a : (i : ι) → Colour i, w a) =
      ∏ i, (Fintype.card (Colour i)*L+m) := by
    calc
      _ = ∏ i, ∑ c : Colour i, (L+H i c) := by
        exact (Fintype.prod_sum (fun i c => L + H i c)).symm
      _ = _ := by
        apply prod_congr rfl
        intro i _
        rw [sum_add_distrib, mass]
        simp
  calc
    _ = ∑ _a ∈ covers, N := by simp [N, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ ∑ a ∈ covers, D*w a := sum_le_sum hpoint
    _ ≤ ∑ a ∈ univ, D*w a := sum_le_sum_of_subset (subset_univ covers)
    _ = _ := by rw [← mul_sum, hsum]

/-- Direct residue-pattern version. Each site has one colour in each row;
selecting a colour in that row covers every site carrying that colour. -/
theorem residue_tail_certificate {ι : Type*} [Fintype ι] {Colour : ι → Type*}
    [∀ i, Fintype (Colour i)] [∀ i, DecidableEq (Colour i)]
    (m L : ℕ) (hL : 0 < L) (row : (i : ι) → Fin m → Colour i)
    (covers : Finset ((i : ι) → Colour i))
    (cap : ∀ i c, (univ.filter fun t => row i t = c).card ≤ L)
    (hc : ∀ a ∈ covers, ∀ t, ∃ i, row i t = a i) :
    covers.card * (2*L+1)^m * L^(Fintype.card ι) ≤
      (2*L)^m * ∏ i, (Fintype.card (Colour i)*L+m) := by
  classical
  let sites (i : ι) (c : Colour i) := (univ.filter fun t => row i t = c)
  apply integer_tail_certificate (fun i c => (sites i c).card) covers m L hL cap
  · intro i
    exact (sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m)) univ (row i)).trans (by simp)
  · intro a ha
    have hall : (univ : Finset (Fin m)) ⊆ univ.biUnion fun i => sites i (a i) := by
      intro t _
      obtain ⟨i, hi⟩ := hc a ha t
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    simpa only [card_univ, Fintype.card_fin] using (card_le_card hall).trans card_biUnion_le

#print axioms weight_of_hits
#print axioms integer_tail_certificate
#print axioms residue_tail_certificate

end W106.DiagonalTail
