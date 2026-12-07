import SidonBlockCounting
import DifferenceDensityBudget

namespace FourfoldSidonBudget

/-- A concrete Sidon set with a normalized population lower bound at R+1
fourfold scales uses at least this many different positive gaps in its blocks.
The block indexing need not start at zero or include every member of A. -/
theorem represented_differences (A Δ : Finset ℕ) (R : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (windows : ℕ → Finset ℕ) (points : ℕ → ℕ → Finset ℕ)
    (sid : IsSidon (A : Set ℕ))
    (size : ∀ r ≤ R, (windows r).card ≤ 4^r)
    (inside : ∀ r ≤ R, ∀ i ∈ windows r, points r i ⊆ A)
    (owner : ∀ r ≤ R, ∀ s ≤ R, ∀ i ∈ windows r, ∀ j ∈ windows s,
      ∀ a ∈ points r i, a ∈ points s j → r=s ∧ i=j)
    (covers : ∀ r ≤ R, ∀ i ∈ windows r,
      ∀ a ∈ points r i, ∀ b ∈ points r i, a<b → b-a ∈ Δ)
    (mass : ∀ r ≤ R, L ≤ DifferenceDensityBudget.cumulative (fun j =>
      (∑ i ∈ windows j, ((points j i).card : ℝ))/(2:ℝ)^j) r) :
    (((R:ℝ)+1)*L^2 - 4*A.card)/8 ≤ Δ.card := by
  classical
  let I := (Finset.range (R+1)).sigma windows
  let W := fun p : Σ _ : ℕ, ℕ => points p.1 p.2
  have mem {p : Σ _ : ℕ, ℕ} (hp : p ∈ I) : p.1 ≤ R ∧ p.2 ∈ windows p.1 := by
    simpa [I, Nat.lt_succ_iff] using hp
  have hb := SidonBlockCounting.occupancy_square_sum A I Δ W sid
    (fun p hp => inside _ (mem hp).1 _ (mem hp).2)
    (by
      rintro ⟨r,i⟩ hri ⟨s,j⟩ hsj a ha hb
      obtain ⟨rfl,rfl⟩ := owner _ (mem hri).1 _ (mem hsj).1 _ (mem hri).2 _ (mem hsj).2 a ha hb
      rfl)
    (fun p hp => covers _ (mem hp).1 _ (mem hp).2)
  have hp : (∑ j ∈ Finset.range (R+1), ∑ i ∈ windows j, (points j i).card^2) ≤
      A.card + 2*Δ.card := by
    simpa [I,W,Finset.sum_sigma] using hb
  let w := fun j : ℕ => (∑ i ∈ windows j, ((points j i).card:ℝ))/(2:ℝ)^j
  have he := DifferenceDensityBudget.multiscale_energy w R L hL mass
  have hs : (∑ r ∈ Finset.range (R+1), (w r)^2) ≤
      ∑ r ∈ Finset.range (R+1), ∑ i ∈ windows r, ((points r i).card:ℝ)^2 := by
    apply Finset.sum_le_sum
    intro r hr
    exact DifferenceDensityBudget.shell_square _ _ _ (size _ (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
  have hreal : (∑ r ∈ Finset.range (R+1), ∑ i ∈ windows r, ((points r i).card:ℝ)^2) ≤
      (A.card:ℝ) + 2*(Δ.card:ℝ) := by exact_mod_cast hp
  linarith

end FourfoldSidonBudget
