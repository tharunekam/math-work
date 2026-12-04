module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Erdos132.LineOutliers
open Finset
open scoped Classical

/-- If each point of an ordered finite sample that survives a threshold contributes
at least two more units for each predecessor, the total charge grows quadratically. -/
theorem increasing_charges {α β : Type*} [LinearOrder β] (s : Finset α) (f : α → β)
    (inj : Set.InjOn f (s : Set α)) (w : α → ℕ) (t : ℕ) (ht : 1 ≤ t)
    (charge : ∀ a ∈ s, 2 * ((s.filter (fun x => f x < f a)).card + 2) ≤ 2*t + w a) :
    (s.card + 1 - t) * (s.card + 2 - t) ≤ ∑ x ∈ s, w x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain he | hn := s.eq_empty_or_nonempty
    · subst s
      simp [Nat.sub_eq_zero_of_le ht]
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hn
    let r := s.erase a
    have rs : r ⊆ s := erase_subset _ _
    have ri : Set.InjOn f (r : Set α) := fun _ hx _ hy eq => inj (rs hx) (rs hy) eq
    have rc : ∀ b ∈ r, 2 * ((r.filter (fun x => f x < f b)).card + 2) ≤ 2*t + w b := by
      intro b hb
      have sub := card_le_card (filter_subset_filter (fun x => f x < f b) rs)
      exact (by omega : 2 * ((r.filter (fun x => f x < f b)).card + 2) ≤
          2 * ((s.filter (fun x => f x < f b)).card + 2)).trans (charge b (rs hb))
    have past : s.filter (fun x => f x < f a) = r := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun he => (he ▸ hlt).false, hx⟩
      · intro hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact mem_filter.mpr ⟨hx, (hmax x hx).lt_of_ne (fun eq => hne (inj hx ha eq))⟩
    have old := ih r (erase_ssubset ha) ri rc
    have newCharge := charge a ha
    rw [past] at newCharge
    have size : r.card + 1 = s.card := card_erase_add_one ha
    have total : (∑ x ∈ r, w x) + w a = ∑ x ∈ s, w x := sum_erase_add _ _ ha
    by_cases tiny : s.card + 1 ≤ t
    · simp [Nat.sub_eq_zero_of_le tiny]
    have h1 : r.card + 2 - t = (r.card+1-t) + 1 := by omega
    have h2 : s.card + 1 - t = r.card+2-t := by omega
    have h3 : s.card + 2 - t = (r.card+2-t) + 1 := by omega
    have hweight : 2*(r.card+2-t) ≤ w a := by omega
    rw [h2,h3]
    rw [h1] at old hweight ⊢
    have step (n : ℕ) : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by
      rw [Nat.mul_succ, Nat.add_mul, one_mul]
      omega
    rw [step]
    omega
end Erdos132.LineOutliers

#print axioms Erdos132.LineOutliers.increasing_charges
