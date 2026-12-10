import CrossNetworkEnvelope

/-! Finite weighted debt decomposition for same-axis deletion trajectories.
The graph identification and the pricing of literal repairs are separate. -/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.SameAxisRepairDebt

theorem telescope (b g w : ℕ → ℝ) (n : ℕ)
    (h : ∀ t, b (t + 1) = b t - g t - w t) :
    b n = b 0 - (∑ t ∈ Finset.range n, g t) -
      (∑ t ∈ Finset.range n, w t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show n.succ = n + 1 by rfl, h n, ih]
    ring

theorem debt_identity {E : Type*} [DecidableEq E] (D C : Finset E)
    (c₀ c : E → ℝ) (b₀ b_f b_C f gain : ℝ)
    (hCD : C ⊆ D)
    (hfinal : b_f = b₀ - gain - ∑ e ∈ D, c e)
    (hcut : b_C = b_f + ∑ e ∈ C, c₀ e) :
    b₀ - f - gain = (b_C - f) +
      (∑ e ∈ D \ C, c₀ e) + (∑ e ∈ D, (c e - c₀ e)) := by
  have hs : (∑ e ∈ D \ C, c₀ e) + (∑ e ∈ C, c₀ e) =
      ∑ e ∈ D, c₀ e := Finset.sum_sdiff hCD
  rw [Finset.sum_sub_distrib]
  linarith

theorem debt_bounds {E : Type*} [DecidableEq E] (D C : Finset E)
    (c₀ c : E → ℝ) (b₀ b_f b_C f gain : ℝ)
    (hCD : C ⊆ D)
    (hfinal : b_f = b₀ - gain - ∑ e ∈ D, c e)
    (hcut : b_C = b_f + ∑ e ∈ C, c₀ e)
    (hmin : f ≤ b_C)
    (hc : ∀ e ∈ D, 1 ≤ c₀ e)
    (hm : ∀ e ∈ D, c₀ e ≤ c e) :
    0 ≤ b₀ - f - gain ∧
      ((D \ C).card : ℝ) ≤ b₀ - f - gain ∧
      b_C - f ≤ b₀ - f - gain ∧
      (∑ e ∈ D, (c e - c₀ e)) ≤ b₀ - f - gain := by
  have hnonneg : 0 ≤ ∑ e ∈ D, (c e - c₀ e) :=
    Finset.sum_nonneg (fun e he => sub_nonneg.mpr (hm e he))
  have hcard : ((D \ C).card : ℝ) ≤ ∑ e ∈ D \ C, c₀ e := by
    calc
      ((D \ C).card : ℝ) = ∑ _e ∈ D \ C, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ D \ C, c₀ e :=
        Finset.sum_le_sum (fun e he => hc e (Finset.mem_sdiff.mp he).1)
  have hw : 0 ≤ ∑ e ∈ D \ C, c₀ e :=
    le_trans (Nat.cast_nonneg _) hcard
  have hid := debt_identity D C c₀ c b₀ b_f b_C f gain hCD hfinal hcut
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem zero_debt_capacities {E : Type*} [DecidableEq E] (D C : Finset E)
    (c₀ c : E → ℝ) (b₀ b_f b_C f gain : ℝ)
    (hCD : C ⊆ D)
    (hfinal : b_f = b₀ - gain - ∑ e ∈ D, c e)
    (hcut : b_C = b_f + ∑ e ∈ C, c₀ e)
    (hmin : f ≤ b_C)
    (hc : ∀ e ∈ D, 1 ≤ c₀ e)
    (hm : ∀ e ∈ D, c₀ e ≤ c e)
    (hz : b₀ - f - gain = 0) :
    b_C = f ∧ C = D ∧ ∀ e ∈ D, c e = c₀ e := by
  obtain ⟨_, hcard, hcg, hsum⟩ :=
    debt_bounds D C c₀ c b₀ b_f b_C f gain hCD hfinal hcut hmin hc hm
  rw [hz] at hcard hcg hsum
  have hzero : (D \ C).card = 0 := by
    have hh : ((D \ C).card : ℝ) = 0 := le_antisymm hcard (Nat.cast_nonneg _)
    exact_mod_cast hh
  have hd : D ⊆ C := by
    intro e he
    by_contra hn
    have hx : e ∈ D \ C := Finset.mem_sdiff.mpr ⟨he, hn⟩
    rw [Finset.card_eq_zero.mp hzero] at hx
    exact Finset.not_mem_empty e hx
  refine ⟨by linarith, Finset.Subset.antisymm hCD hd, ?_⟩
  intro e he
  have hx : c e - c₀ e ≤ ∑ x ∈ D, (c x - c₀ x) :=
    Finset.single_le_sum (fun x hx => sub_nonneg.mpr (hm x hx)) he
  linarith [hm e he]

#print axioms telescope
#print axioms debt_identity
#print axioms debt_bounds
#print axioms zero_debt_capacities

end MathFleet.W58.SameAxisRepairDebt
