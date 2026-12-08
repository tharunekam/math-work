import SidonWindowEndpoints
import SquareScheduleCounting

/-!
Each finite square-window witness bounds the number of its fast degrees.
A dyadic summation carries this restriction over to all realizable schedules.
-/

namespace DenseSidon.WindowEnergy
open Finset DenseSidon.Blocks
open scoped BigOperators

/-- Exactly the finite-realization part of the square-checkpoint hypothesis. -/
def Profiles (d : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ IsSidon (A : Set ℕ) ∧
    ∀ j : ℕ, grid j ≤ m → 2 < d j →
      (grid j)^(d j-2) ≤ (Set.Icc 1 (grid j) ∩ (A : Set ℕ)).ncard^(2*d j)

/-- The fast indices may occur anywhere in the window. The other checkpoints
need not satisfy a quantitative lower bound on d(j). -/
theorem few_fast_indices (d : ℕ → ℕ) (profiles : Profiles d)
    {J K r : ℕ} (start : 1≤J) (geo : K*K ≤ 2*(J*J)) :
    (active d r J K).card < 5*4^r := by
  classical
  let B := active d r J K
  let S := B.image (fun j => j-2)
  have good {j : ℕ} (hj : j ∈ B) :
      (J<j ∧ j≤K) ∧ 2<d j ∧ j*j≤r*d j := by
    obtain ⟨iv,h⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_Ioc.mp iv,h⟩
  have restore {n : ℕ} (hn : n ∈ S) : n+2 ∈ B := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    have lo := (good hj).1.1
    rwa [show j-2+2=j by omega]
  have ends (n : ℕ) (hn : n ∈ S) : J≤n+1 ∧ n+2≤K := by
    have h := (good (restore hn)).1
    omega
  obtain ⟨A,support,hs,hit⟩ := profiles (grid K)
  let a := fun n => (countPrefix A (grid (n+2))).card
  have pos (x : ℕ) (hx : x∈A) : 1≤x := (Finset.mem_Icc.mp (support hx)).1
  have degree (n : ℕ) (hn : n ∈ S) : 2<d (n+2) := (good (restore hn)).2.1
  have slope (n : ℕ) (hn : n ∈ S) : (n+2)*(n+2)≤r*d (n+2) := (good (restore hn)).2.2
  have localHit (n : ℕ) (hn : n ∈ S) : (grid (n+2))^(d (n+2)-2) ≤ (a n)^(2*d (n+2)) := by
    change _ ≤ ((countPrefix A (grid (n+2))).card)^_
    rw [prefix_card_eq_ncard A pos]
    apply hit _ _ (degree n hn)
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul (ends n hn).2 (ends n hn).2)
  have size := fast_schedule_size_five S a (fun n => d (n+2)) r
    (sidon_square_window_sharp A J K S geo ends support hs) degree slope localHit
  have inject : B.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => j-2)
    · intro j hj
      exact Finset.mem_image_of_mem _ hj
    · intro i hi j hj eq
      have l := (good hi).1.1
      have h := (good hj).1.1
      omega
  exact inject.trans_lt size

/-- For any fixed positive density scale, only logarithmically many indices
up to K can meet that scale, even with independently chosen horizon witnesses. -/
theorem profiles_log_count (d : ℕ → ℕ) (profiles : Profiles d) (r K : ℕ) :
    (active d r 4 K).card ≤ (15*4^r)*Nat.clog 2 K := by
  have bound := count_le_ceiling_log d r (5*4^r) (fun J K hJ _ geo =>
    few_fast_indices d profiles hJ (by simpa only [pow_two] using geo)) K
  simpa only [← Nat.mul_assoc] using bound

end DenseSidon.WindowEnergy
#print axioms DenseSidon.WindowEnergy.few_fast_indices
#print axioms DenseSidon.WindowEnergy.profiles_log_count
