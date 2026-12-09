import Mathlib

namespace ToeplitzAudit

open Finset Function

private theorem mem_inf_sets {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (s : Finset ι) (S : ι → Finset α) (x : α) :
    x ∈ s.inf S ↔ ∀ i ∈ s, x ∈ S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.inf_insert, Finset.inf_eq_inter, ih]

theorem ryser {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.permanent = ∑ s ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, M j i := by
  classical
  let bad (j : ι) : Finset (ι → ι) := univ.filter fun f => ∀ i, f i ≠ j
  let weight (f : ι → ι) : ℤ := ∏ i, M (f i) i
  have hgood : univ.inf (fun j => (bad j)ᶜ) = univ.filter Bijective := by
    ext f
    rw [mem_filter_univ, ← Finite.surjective_iff_bijective]
    simp [mem_inf_sets, bad, Surjective]
  have hfib (s : Finset ι) :
      s.inf bad = Fintype.piFinset (fun _ : ι => sᶜ) := by
    ext f
    simp only [mem_inf_sets, bad, mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset, mem_compl]
    grind
  have hperm : ∑ f ∈ univ.filter Bijective, weight f = M.permanent := by
    unfold Matrix.permanent
    exact sum_bij (fun f h => Equiv.ofBijective f (mem_filter.1 h).2)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun p _ => ⟨p, mem_filter.2 ⟨mem_univ _, p.bijective⟩, Equiv.coe_fn_injective rfl⟩)
      (fun _ _ => rfl)
  rw [← hperm, ← hgood, Finset.inclusion_exclusion_sum_inf_compl]
  apply sum_congr rfl
  intro s _
  rw [hfib, zsmul_eq_mul, show (∑ f ∈ Fintype.piFinset (fun _ : ι => sᶜ), weight f) =
      ∏ i, ∑ j ∈ sᶜ, M j i from Finset.sum_prod_piFinset sᶜ (fun i j => M j i)]
  norm_cast

theorem ryser_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℕ) :
    (M.permanent : ℤ) = ∑ s ∈ (Finset.univ : Finset ι).powerset,
      (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, (M j i : ℤ) := by
  simpa only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod]
    using ryser (fun i j => (M i j : ℤ))

example : Nat.nth Nat.Prime 12 = 41 := by
  have hp : Nat.Prime 41 := by decide
  have hc : Nat.count Nat.Prime 41 = 12 := by decide
  simpa only [hc] using Nat.nth_count hp

end ToeplitzAudit

#print axioms _root_.ToeplitzAudit.ryser
#print axioms _root_.ToeplitzAudit.ryser_nat
