import Mathlib

/-! Finite product identities used for one component of the divisor graph of a
unitary perfect number. The roots have an external supplier; every internal
prime is assigned to one supplier inside the component. -/

namespace SeedForestProducts

open scoped BigOperators

/-- Multiplying each internal supplier's list of children and the list of roots
counts each simple prime exactly once. -/
theorem roots_mul_children (S : Finset ℕ) (supplier : ℕ → Option ℕ) (v : ℕ → ℚ)
    (closed : ∀ q ∈ S, ∀ p, supplier q = some p → p ∈ S) :
    (∏ q ∈ S.filter (fun q => supplier q = none), v q) *
      (∏ p ∈ S, ∏ q ∈ S.filter (fun q => supplier q = some p), v q) =
        ∏ q ∈ S, v q := by
  classical
  let group (o : Option ℕ) := ∏ q ∈ S.filter (fun q => supplier q = o), v q
  have maps : ∀ q ∈ S, supplier q ∈ insert none (S.image some) := by
    intro q hq
    cases e : supplier q with
    | none => exact Finset.mem_insert_self _ _
    | some p =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, closed q hq p e, rfl⟩)
  have hn : (none : Option ℕ) ∉ S.image some := by simp
  have hi : Set.InjOn some (S : Set ℕ) := fun _ _ _ _ h => Option.some.inj h
  change group none * (∏ p ∈ S, group (some p)) = _
  calc
    group none * (∏ p ∈ S, group (some p)) = ∏ o ∈ insert none (S.image some), group o := by
      rw [Finset.prod_insert hn, Finset.prod_image hi]
    _ = _ := Finset.prod_fiberwise_of_maps_to maps v

/-- When each numerator splits into a remaining factor and its simple children,
cancelling all children leaves precisely the seed in the denominator. -/
theorem component_product (S : Finset ℕ) (supplier : ℕ → Option ℕ) (power : ℕ → ℚ)
    (seed : ℚ) (positive : ∀ p ∈ S, p ≠ 0)
    (closed : ∀ q ∈ S, ∀ p, supplier q = some p → p ∈ S)
    (seed_eq : seed = ∏ q ∈ S.filter (fun q => supplier q = none), (q : ℚ))
    (factor : ∀ p ∈ S, (p : ℚ) + 1 =
      power p * ∏ q ∈ S.filter (fun q => supplier q = some p), (q : ℚ)) :
    seed * (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) = ∏ p ∈ S, power p := by
  classical
  let children := ∏ p ∈ S, ∏ q ∈ S.filter (fun q => supplier q = some p), (q : ℚ)
  have denom : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact_mod_cast positive p hp
  have cancel : seed * children = ∏ p ∈ S, (p : ℚ) := by
    rw [seed_eq]
    exact roots_mul_children S supplier (fun q => (q : ℚ)) closed
  have numer : (∏ p ∈ S, ((p : ℚ) + 1)) = (∏ p ∈ S, power p) * children := by
    calc
      _ = ∏ p ∈ S, (power p * ∏ q ∈ S.filter (fun q => supplier q = some p), (q : ℚ)) :=
        Finset.prod_congr rfl factor
      _ = _ := Finset.prod_mul_distrib
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff₀ denom, numer, ← cancel]
  ring

/-- The prime-power factors left by cancellation multiply by summing their
exponents, separately for the two distinguished primes. -/
theorem collect_powers (S : Finset ℕ) (k t : ℕ → ℕ) (r s : ℚ) :
    (∏ p ∈ S, r ^ k p * s ^ t p) = r ^ (∑ p ∈ S, k p) * s ^ (∑ p ∈ S, t p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, Finset.sum_insert hp, ih, pow_add, pow_add]
    ring

/-- Substitute the two component product formulas into the normalized
power interval. Here `D,B` are the two parts of the power of 2 and `H,J`
are the two parts of the power of 53. -/
theorem normalized_products {D B H J U V : ℚ}
    (dpos : 0 < D) (bpos : 0 < B) (hpos : 0 < H) (jpos : 0 < J)
    (u : (D * B + 1) * U = D * H) (v : (H * J + 1) * V = 2 * B * J) :
    (1 + 1 / (D * B)) * U = H / B ∧
    (1 + 1 / (H * J)) * ((H / B) * V) = 2 := by
  have h₁ : D * B + 1 ≠ 0 := by positivity
  have h₂ : H * J + 1 ≠ 0 := by positivity
  have hu : U = D * H / (D * B + 1) := (eq_div_iff₀ h₁).mpr ((mul_comm _ _).trans u)
  have hv : V = 2 * B * J / (H * J + 1) := (eq_div_iff₀ h₂).mpr ((mul_comm _ _).trans v)
  rw [hu, hv]
  constructor <;> field_simp [dpos.ne', bpos.ne', hpos.ne', jpos.ne', h₁, h₂] <;> ring

/-- Known prime subproducts of the two components bound the normalized power
strictly on both sides. -/
theorem normalized_interval {A B U V X eps delta : ℚ}
    (a : 1 ≤ A) (b : 1 ≤ B) (left : A ≤ U) (right : B ≤ V)
    (small : 0 < eps) (smaller : 0 < delta)
    (first : (1 + eps) * U = X) (second : (1 + delta) * (X * V) = 2) :
    A < X ∧ X < 2 / B := by
  have u : 0 < U := lt_of_lt_of_le zero_lt_one (a.trans left)
  have hux : U < X := by nlinarith [mul_pos small u]
  have x : 0 < X := u.trans hux
  have v : 0 < V := lt_of_lt_of_le zero_lt_one (b.trans right)
  have xb : X * B ≤ X * V := mul_le_mul_of_nonneg_left right x.le
  have xv : X * V < 2 := by nlinarith [mul_pos smaller (mul_pos x v)]
  exact ⟨left.trans_lt hux, (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one b)).mpr (xb.trans_lt xv)⟩

end SeedForestProducts
