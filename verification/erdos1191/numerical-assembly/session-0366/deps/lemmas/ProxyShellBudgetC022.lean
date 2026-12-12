import lemmas.AssignedProxyWeightCCA8
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Forward proxy weights from cumulative counts

The close-scale estimate in the weighted incidence argument of polarized-9c42
uses the profile developed by 6b31, following W96, 3727 and e7c4. Here the
constructive proxies and powers-of-four assignment of cca8 give a finite bound
using only prefix counts. The shell index of a point is the least exponent
whose power of four reaches it. Formalization by sess-20261210-0111-c022.
-/

namespace ProxyShellBudgetC022

open Finset AssignedProxyWeightCCA8

/-- On shell `j`, multiplying a proxy weight by `2^j` gives at most `2D`. -/
theorem shell_proxy_point (D c : ℕ) (hc : 0 < c) :
    2 ^ horizonIndex c * proxyWeight D c ≤ 2 * D := by
  have hp : ((2 : ℕ) ^ horizonIndex c) ^ 2 = 4 ^ horizonIndex c := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [mul_pow, hp, mul_pow]
  calc
    4 ^ horizonIndex c * proxyWeight D c ^ 2 ≤ 4 * c * proxyWeight D c ^ 2 :=
      Nat.mul_le_mul_right _ (horizon_index_bounds c hc).2.le
    _ = 4 * (c * proxyWeight D c ^ 2) := Nat.mul_assoc _ _ _
    _ ≤ 2 ^ 2 * D ^ 2 := Nat.mul_le_mul_left 4 (proxy_weight_upper D c)

/-- The prefix count bounds the mass of any subset of a single shell.
An empty subset costs nothing, including when its index is above `J`. -/
theorem shell_proxy_sum (P S : Finset ℕ) (D J j L C : ℕ)
    (hP : ∀ a ∈ P, 1 ≤ a ∧ a ≤ 4 ^ J)
    (hprefix : ∀ k ≤ J, L * (P.filter (fun c => c ≤ 4 ^ k)).card ≤ C * 2 ^ k)
    (hS : S ⊆ P) (hj : ∀ c ∈ S, horizonIndex c = j) :
    L * (∑ c ∈ S, proxyWeight D c) ≤ 2 * C * D := by
  by_cases hempty : S = ∅
  · simp [hempty]
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hxpos, hxcap⟩ := hP x (hS hx)
  have hjcap : j ≤ J := by
    rw [← hj x hx]
    exact (horizon_index_le_and_dvd hxpos hxcap).1
  have hsub : S ⊆ P.filter (fun c => c ≤ 4 ^ j) := by
    intro c hc
    refine mem_filter.mpr ⟨hS hc, ?_⟩
    rw [← hj c hc]
    exact (horizon_index_bounds c (hP c (hS hc)).1).1
  have hcard : L * S.card ≤ C * 2 ^ j :=
    (Nat.mul_le_mul_left L (card_le_card hsub)).trans (hprefix j hjcap)
  have hsum : 2 ^ j * (∑ c ∈ S, proxyWeight D c) ≤ S.card * (2 * D) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _c ∈ S, 2 * D := by
        refine sum_le_sum fun c hc => ?_
        rw [← hj c hc]
        exact shell_proxy_point D c (hP c (hS hc)).1
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := j))
  calc
    2 ^ j * (L * ∑ c ∈ S, proxyWeight D c) =
        L * (2 ^ j * ∑ c ∈ S, proxyWeight D c) := by ac_rfl
    _ ≤ L * (S.card * (2 * D)) := Nat.mul_le_mul_left L hsum
    _ = (L * S.card) * (2 * D) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (C * 2 ^ j) * (2 * D) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ j * (2 * C * D) := by ac_rfl

/-- The neighborhood `a < c ≤ 4^s a` meets at most `s + 1` shells. -/
theorem forward_proxy_scaled (P : Finset ℕ) (D J s L C : ℕ)
    (hP : ∀ a ∈ P, 1 ≤ a ∧ a ≤ 4 ^ J)
    (hprefix : ∀ j ≤ J, L * (P.filter (fun c => c ≤ 4 ^ j)).card ≤ C * 2 ^ j) :
    ∀ a ∈ P, L * (∑ c ∈ P with a < c ∧ c ≤ 4 ^ s * a, proxyWeight D c) ≤
      2 * (s + 1) * C * D := by
  intro a ha
  let N := P.filter fun c => a < c ∧ c ≤ 4 ^ s * a
  let T := Icc (horizonIndex a) (horizonIndex a + s)
  have hcover : ∀ c ∈ N, horizonIndex c ∈ T := by
    intro c hc
    obtain ⟨hcP, hac, hmul⟩ := mem_filter.mp hc
    have hapos := (hP a ha).1
    have hcpos := (hP c hcP).1
    refine mem_Icc.mpr ⟨(horizon_index_le_and_dvd hapos
      (hac.le.trans (horizon_index_bounds c hcpos).1)).1, ?_⟩
    have hupper : c ≤ 4 ^ (horizonIndex a + s) := by
      rw [pow_add, Nat.mul_comm]
      exact hmul.trans (Nat.mul_le_mul_left _ (horizon_index_bounds a hapos).1)
    exact (horizon_index_le_and_dvd hcpos hupper).1
  have hsize : T.card = s + 1 := by
    unfold T
    rw [Nat.card_Icc]
    omega
  change L * (∑ c ∈ N, proxyWeight D c) ≤ _
  rw [← sum_fiberwise_of_maps_to hcover (proxyWeight D), mul_sum]
  calc
    _ ≤ ∑ _j ∈ T, 2 * C * D := by
      refine sum_le_sum fun j _hj => ?_
      apply shell_proxy_sum P _ D J j L C hP hprefix
      · exact fun c hc => (mem_filter.mp (mem_filter.mp hc).1).1
      · exact fun c hc => (mem_filter.mp hc).2
    _ = (s + 1) * (2 * C * D) := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, hsize]
    _ = 2 * (s + 1) * C * D := by ac_rfl

/-- A single scalar allowance yields the forward-neighborhood premise of
the separated-mass criterion for these proxy weights. -/
theorem forward_proxy_budget (P : Finset ℕ) (D J s L C F : ℕ)
    (hP : ∀ a ∈ P, 1 ≤ a ∧ a ≤ 4 ^ J)
    (hprefix : ∀ j ≤ J, L * (P.filter (fun c => c ≤ 4 ^ j)).card ≤ C * 2 ^ j)
    (hL : 0 < L) (hF : 2 * (s + 1) * C * D ≤ L * F) :
    ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ 4 ^ s * a, proxyWeight D c) ≤ F := by
  intro a ha
  exact Nat.le_of_mul_le_mul_left
    ((forward_proxy_scaled P D J s L C hP hprefix a ha).trans hF) hL

end ProxyShellBudgetC022

#print axioms ProxyShellBudgetC022.shell_proxy_point
#print axioms ProxyShellBudgetC022.shell_proxy_sum
#print axioms ProxyShellBudgetC022.forward_proxy_scaled
#print axioms ProxyShellBudgetC022.forward_proxy_budget
