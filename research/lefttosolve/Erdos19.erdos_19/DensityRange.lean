import DeletionInduction
import MobileDensity
import MobileFamily

open Finset

namespace Erdos19Packing

/-- Uniform linear families below the mobile-blocker density threshold are
colorable by n colors. This suffices at quadratic sizes for each fixed r≥3. -/
theorem uniform_density_range {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 2 ≤ r)
    (rank : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : (K.card - 1 - n) * (r * r) <
      (2 * n - r * ((n - r) / (r - 1))) *
      (n + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1)))) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  have hn : 0 < n := by
    by_contra! zero
    have nz : n = 0 := by omega
    simp [nz] at cutoff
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
  have ns : 2 * n - r * ((n - r) / (r - 1)) ≤ S.card := by
    change 2 * n ≤ S.card + T.card at many
    omega
  have fcard := card_le_card sub
  have shrink : F.card - 1 - T.card ≤ K.card - 1 - n := by
    change n ≤ T.card at nt
    omega
  have geo := mobile_density_bound F S hx hr sz lin (fun Y hY => mem_filter.mp (st hY)) c (by
    intro Y hY i
    obtain ⟨A, hA, ai, meet⟩ := (forced Y hY).1 i
    exact ⟨A, hA, meet, ai⟩)
  exact cutoff.not_ge (((Nat.mul_le_mul_right _ ns).trans geo).trans
    (Nat.mul_le_mul_right _ shrink))

end Erdos19Packing
