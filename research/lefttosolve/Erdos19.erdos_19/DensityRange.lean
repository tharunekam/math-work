import DeletionInduction
import MobileDensity
import MobileFamily

open Finset

namespace Erdos19Packing

/-- Keep the number t of lines that meet the deleted line as an integer
parameter. This preserves the dependence of both sides of the incidence
count on t. -/
theorem uniform_density_by_blocker_count {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hn : 0 < n) (hr : 2 ≤ r)
    (rank : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : ∀ t, n ≤ t → t ≤ r * ((n - r) / (r - 1)) → (K.card - 1 - t) * (r * r) <
      (2 * n - t) *
      (n + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1)))) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  let P (F : Finset (Finset (Fin n))) := F ⊆ K
  apply color_of_deletion_extension P hn (fun sub good => sub.trans good) _ K (Subset.rfl)
  intro F x c sub hx old
  have sz (A) (ha : A ∈ F) := rank A (sub ha)
  have lin (A) (ha : A ∈ F) (B) (hb : B ∈ F) := linear A (sub ha) B (sub hb)
  by_contra bad
  let T := (F.erase x).filter (fun A => (x ∩ A).Nonempty)
  obtain ⟨_, nt, S, st, many, forced⟩ := mobile_family F x c hx old bad
  have tm : T.card ≤ r * ((n - r) / (r - 1)) :=
    blocker_mass_bound F hx (sz x hx) hr (fun A hA => (sz A hA).ge) lin
  have ns : 2 * n - T.card ≤ S.card := by
    change 2 * n ≤ S.card + T.card at many
    omega
  have fcard := card_le_card sub
  have shrink : F.card - 1 - T.card ≤ K.card - 1 - T.card := by omega
  have geo := mobile_density_bound F S hx hr sz lin (fun Y hY => mem_filter.mp (st hY)) c (by
    intro Y hY i
    obtain ⟨A, hA, ai, meet⟩ := (forced Y hY).1 i
    exact ⟨A, hA, meet, ai⟩)
  exact (cutoff T.card nt tm).not_ge (((Nat.mul_le_mul_right _ ns).trans geo).trans
    (Nat.mul_le_mul_right _ shrink))

/-- A closed sufficient density bound, quadratic for each fixed r≥3. -/
theorem uniform_density_range {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (rank : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : (K.card - 1 - n) * (r * r) <
      (2 * n - r * ((n - r) / (r - 1))) *
      (n + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1)))) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  have hn : 0 < n := by
    by_contra! zero
    have nz : n = 0 := by omega
    simp [nz] at cutoff
  apply uniform_density_by_blocker_count K hn hr rank linear
  intro t lower upper
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) <|
    lt_of_lt_of_le cutoff (Nat.mul_le_mul_right _ (by omega))

end Erdos19Packing
