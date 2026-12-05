import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Sharp least scatter of distinct nonnegative integers. The application
allows any selection of positive differences from a canonical Sidon ruler. -/

open scoped BigOperators

namespace W65.LagScatter

private theorem rank_gap {r : ℕ} (f : Fin r ↪o ℕ) (i j : Fin r) (hij : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  have step : ∀ (k : ℕ) (hk : i.val + k < r), f i + k ≤ f ⟨i.val + k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk' : i.val + k < r := by omega
      have hlt : f ⟨i.val + k, hk'⟩ < f ⟨i.val + k.succ, hk⟩ := by
        apply f.strictMono
        change i.val + k < i.val + k.succ
        omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hle : i.val ≤ j.val := hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hb : i.val + k < r := by rw [← hk]; exact j.isLt
  have hj : (⟨i.val + k, hb⟩ : Fin r) = j := Fin.ext hk.symm
  have e := step k hb
  rw [hj] at e
  omega

private theorem reflected_pair_le {r : ℕ} (f : Fin r ↪o ℕ) (i j : Fin r) (c : ℝ) :
    ((j.val : ℝ) - (i.val : ℝ)) ^ 2 ≤
      2 * (((f i : ℝ) - c) ^ 2 + ((f j : ℝ) - c) ^ 2) := by
  have ordered (u v : Fin r) (huv : u ≤ v) :
      ((v.val : ℝ) - (u.val : ℝ)) ^ 2 ≤
        2 * (((f u : ℝ) - c) ^ 2 + ((f v : ℝ) - c) ^ 2) := by
    have h : (f u : ℝ) + (v.val : ℝ) ≤ (f v : ℝ) + (u.val : ℝ) := by
      exact_mod_cast rank_gap f u v huv
    have h' : (u.val : ℝ) ≤ (v.val : ℝ) := by
      exact_mod_cast (show u.val ≤ v.val from huv)
    have hm := mul_nonneg
      (show 0 ≤ ((f v : ℝ) - (f u : ℝ)) - ((v.val : ℝ) - (u.val : ℝ)) by linarith)
      (show 0 ≤ ((f v : ℝ) - (f u : ℝ)) + ((v.val : ℝ) - (u.val : ℝ)) by linarith)
    nlinarith only [hm, sq_nonneg ((f u : ℝ) + (f v : ℝ) - 2*c)]
  rcases le_total i j with h | h
  · exact ordered i j h
  · nlinarith only [ordered j i h]

private theorem rank_sum (r : ℕ) (x : ℝ) :
    3 * (∑ i ∈ Finset.range r, (x - 2 * (i : ℝ)) ^ 2) =
      3 * (r : ℝ) * x^2 - 6 * x * r * (r-1 : ℝ) +
        2 * r * (r-1 : ℝ) * (2*r-1 : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith only [ih]

/-- An increasing list of distinct integers has at least the scatter of the
consecutive integers about their midpoint, for every choice of center. -/
theorem ordered_scatter {r : ℕ} (f : Fin r ↪o ℕ) (c : ℝ) :
    (r : ℝ) * ((r : ℝ)^2 - 1) ≤ 12 * ∑ i : Fin r, ((f i : ℝ) - c) ^ 2 := by
  let F (i : Fin r) : ℝ := ((f i : ℝ) - c) ^ 2
  have hp (i : Fin r) :
      ((r : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 ≤ 2 * (F i + F (Fin.revPerm i)) := by
    have h : i.rev.val + i.val + 1 = r := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    have hh : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = (r : ℝ) := by exact_mod_cast h
    calc
      _ = ((i.rev.val : ℝ) - (i.val : ℝ)) ^ 2 := by
        rw [show (i.rev.val : ℝ) = (r : ℝ) - 1 - (i.val : ℝ) by linarith]
        ring
      _ ≤ _ := reflected_pair_le f i i.rev c
  have hpSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  have hrev : (∑ i : Fin r, F (Fin.revPerm i)) = ∑ i : Fin r, F i :=
    Equiv.sum_comp Fin.revPerm F
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev] at hpSum
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r : ℝ) - 1 - 2 * (i : ℝ)) ^ 2)] at hpSum
  have hm := rank_sum r ((r : ℝ) - 1)
  change (r : ℝ) * ((r : ℝ)^2 - 1) ≤ 12 * ∑ i : Fin r, F i
  nlinarith only [hpSum, hm]

/-- For any finite set of distinct natural numbers and any real center, the
sum of squared deviations is at least card times (card squared minus one)/12. -/
theorem finset_scatter (S : Finset ℕ) (c : ℝ) :
    (S.card : ℝ) * ((S.card : ℝ)^2 - 1) ≤ 12 * ∑ x ∈ S, ((x : ℝ) - c) ^ 2 := by
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hsum : (∑ i : Fin S.card, ((f i : ℝ) - c) ^ 2) = ∑ x ∈ S, ((x : ℝ) - c) ^ 2 := by
    calc
      _ = ∑ x ∈ Finset.univ.map f.toEmbedding, ((x : ℝ) - c) ^ 2 := by
        simp only [Finset.sum_map, RelEmbedding.coe_toEmbedding]
      _ = _ := by rw [show Finset.univ.map f.toEmbedding = S from S.map_orderEmbOfFin_univ rfl]
  rw [← hsum]
  exact ordered_scatter f c

/-- The sharp variance test for any set of oriented pairs of distinct Sidon
marks, including a whole family of lags or an arbitrary subset of that family. -/
theorem sidon_difference_scatter (A : Finset ℕ) (hSidon : IsSidon (A : Set ℕ))
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1) (c : ℝ) :
    (P.card : ℝ) * ((P.card : ℝ)^2 - 1) ≤
      12 * ∑ p ∈ P, (((p.1 - p.2 : ℕ) : ℝ) - c) ^ 2 := by
  let g (p : ℕ × ℕ) := p.1 - p.2
  have hinj : Set.InjOn g (P : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    obtain ⟨ha, hb, hlt⟩ := hP p hp
    obtain ⟨ha', hb', hlt'⟩ := hP q hq
    have h := Finset.IsSidon.eq_of_tsub hSidon ha hb ha' hb' hlt hlt' he
    exact Prod.ext h.1 h.2
  have h := finset_scatter (P.image g) c
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image (fun p hp q hq he => hinj hp hq he)] at h
  exact h

#print axioms ordered_scatter
#print axioms finset_scatter
#print axioms sidon_difference_scatter

end W65.LagScatter
