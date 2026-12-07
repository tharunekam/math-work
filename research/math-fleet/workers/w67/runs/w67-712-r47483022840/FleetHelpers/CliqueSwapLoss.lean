import FleetHelpers.CliqueSwaps
import Mathlib

namespace FleetHelpers.CliqueSwapLoss

variable {V : Type*} [DecidableEq V]

open FleetHelpers.CliqueSwaps

noncomputable def obstructions (F : Finset (Finset V)) (r : ℕ)
    (B : Finset V) (x : V) : Finset (Finset V) := by
  classical
  exact ((insert x B).powersetCard r).filter (fun e => e ∉ F)

noncomputable def goodSwaps (F : Finset (Finset V)) (r : ℕ)
    (B : Finset V) (x : V) : Finset V := by
  classical
  exact B.filter (fun y => Full F r (insert x (B.erase y)))

@[simp] theorem mem_goodSwaps {F : Finset (Finset V)} {r : ℕ} {B : Finset V} {x y : V} :
    y ∈ goodSwaps F r B x ↔ y ∈ B ∧ Full F r (insert x (B.erase y)) := by
  classical
  simp [goodSwaps]

theorem mem_obstructions {F : Finset (Finset V)} {r : ℕ} {B e : Finset V} {x : V} :
    e ∈ obstructions F r B x ↔ e ⊆ insert x B ∧ e.card = r ∧ e ∉ F := by
  classical
  simp [obstructions, Finset.mem_powersetCard, and_assoc]

theorem outsider_mem {F : Finset (Finset V)} {r : ℕ} {B e : Finset V} {x : V}
    (old : Full F r B) (he : e ∈ obstructions F r B x) : x ∈ e := by
  obtain ⟨sub, card, missing⟩ := mem_obstructions.mp he
  by_contra hx
  apply missing
  apply old
  refine Finset.mem_powersetCard.mpr ⟨?_, card⟩
  intro z hz
  rcases Finset.mem_insert.mp (sub hz) with eq | h
  · exact (hx (eq ▸ hz)).elim
  · exact h

theorem swap_iff {F : Finset (Finset V)} {r : ℕ} {B : Finset V} {x y : V}
    (out : x ∉ B) (inside : y ∈ B) :
    Full F r (insert x (B.erase y)) ↔ ∀ e ∈ obstructions F r B x, y ∈ e := by
  classical
  constructor
  · intro good e he
    obtain ⟨sub, card, missing⟩ := mem_obstructions.mp he
    by_contra absent
    apply missing
    apply good
    refine Finset.mem_powersetCard.mpr ⟨?_, card⟩
    intro z hz
    rcases Finset.mem_insert.mp (sub hz) with eq | old
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨fun same => absent (same ▸ hz), old⟩))
  · intro hit e he
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp he
    by_contra missing
    have enlarged : e ⊆ insert x B := by
      intro z hz
      rcases Finset.mem_insert.mp (sub hz) with eq | old
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase old))
    have hy := hit e (mem_obstructions.mpr ⟨enlarged, card, missing⟩)
    rcases Finset.mem_insert.mp (sub hy) with eq | h
    · exact out (eq ▸ inside)
    · exact (Finset.mem_erase.mp h).1 rfl

theorem goodSwaps_subset {F : Finset (Finset V)} {r : ℕ} {B e : Finset V} {x : V}
    (out : x ∉ B) (bad : e ∈ obstructions F r B x) :
    goodSwaps F r B x ⊆ e.erase x := by
  classical
  intro y hy
  obtain ⟨inside, good⟩ := mem_goodSwaps.mp hy
  exact Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ inside),
    (swap_iff out inside).mp good e bad⟩

theorem goodSwaps_card_le {F : Finset (Finset V)} {r : ℕ} {B e : Finset V} {x : V}
    (old : Full F r B) (out : x ∉ B) (bad : e ∈ obstructions F r B x) :
    (goodSwaps F r B x).card ≤ r - 1 := by
  have cut := Finset.card_le_card (goodSwaps_subset out bad)
  rw [Finset.card_erase_of_mem (outsider_mem old bad), (mem_obstructions.mp bad).2.1] at cut
  exact cut

theorem strict_of_distinct {F : Finset (Finset V)} {r : ℕ} {B e f : Finset V} {x : V}
    (old : Full F r B) (out : x ∉ B)
    (he : e ∈ obstructions F r B x) (hf : f ∈ obstructions F r B x) (hne : e ≠ f) :
    (goodSwaps F r B x).card < r - 1 := by
  by_contra! bound
  have eqCore : ∀ g ∈ obstructions F r B x, goodSwaps F r B x = g.erase x := by
    intro g hg
    apply Finset.eq_of_subset_of_card_le (goodSwaps_subset out hg)
    rw [Finset.card_erase_of_mem (outsider_mem old hg), (mem_obstructions.mp hg).2.1]
    exact bound
  apply hne
  calc
    e = insert x (e.erase x) := (Finset.insert_erase (outsider_mem old he)).symm
    _ = insert x (f.erase x) := congrArg (fun S : Finset V => insert x S)
      ((eqCore e he).symm.trans (eqCore f hf))
    _ = f := Finset.insert_erase (outsider_mem old hf)

theorem unique_obstruction {F : Finset (Finset V)} {r : ℕ} {B e : Finset V} {x : V}
    (out : x ∉ B) (bad : e ∈ obstructions F r B x)
    (unique : ∀ g ∈ obstructions F r B x, g = e) :
    goodSwaps F r B x = e.erase x := by
  apply Finset.Subset.antisymm (goodSwaps_subset out bad)
  intro y hy
  have yy := Finset.mem_erase.mp hy
  have inside : y ∈ B := (Finset.mem_insert.mp ((mem_obstructions.mp bad).1 yy.2)).resolve_left yy.1
  apply mem_goodSwaps.mpr
  refine ⟨inside, (swap_iff out inside).mpr ?_⟩
  intro g hg
  rw [unique g hg]
  exact yy.2

theorem clique_below_rank {F : Finset (Finset V)} {r : ℕ} {B : Finset V}
    (h : B.card < r) : Full F r B := by
  intro e he
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp he
  have := Finset.card_le_card sub
  omega

theorem clique_at_rank {F : Finset (Finset V)} {r : ℕ} {B : Finset V}
    (card : B.card = r) : Full F r B ↔ B ∈ F := by
  constructor
  · intro h
    exact h (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, card⟩)
  · intro h e he
    obtain ⟨sub, eq⟩ := Finset.mem_powersetCard.mp he
    have same : e = B := Finset.eq_of_subset_of_card_le sub (by omega)
    simpa only [same] using h

noncomputable def deletionPoints (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) : Finset V := by
  classical
  exact Q.filter (fun y => Full F r (Q.erase y))

theorem deletionPoints_subset {F : Finset (Finset V)} {r : ℕ} {Q e : Finset V}
    (size : e.card = r) (contained : e ⊆ Q) (missing : e ∉ F) :
    deletionPoints F r Q ⊆ e := by
  classical
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  by_contra absent
  apply missing
  apply h
  refine Finset.mem_powersetCard.mpr ⟨?_, size⟩
  intro z hz
  exact Finset.mem_erase.mpr ⟨fun same => absent (same ▸ hz), contained hz⟩

theorem swap_as_deletion {F : Finset (Finset V)} {r : ℕ} {B : Finset V} {x : V}
    (out : x ∉ B) :
    goodSwaps F r B x = (deletionPoints F r (insert x B)).erase x := by
  classical
  ext y
  by_cases same : y = x
  · subst y
    simp [mem_goodSwaps, out]
  · have comm : (insert x B).erase y = insert x (B.erase y) := by
      ext z
      simp [Finset.mem_erase, Finset.mem_insert] <;> aesop
    simp [mem_goodSwaps, deletionPoints, Finset.mem_erase, same, comm]

theorem swap_deletion_card {F : Finset (Finset V)} {r : ℕ} {B : Finset V} {x : V}
    (old : Full F r B) (out : x ∉ B) :
    (goodSwaps F r B x).card + 1 = (deletionPoints F r (insert x B)).card := by
  classical
  have hx : x ∈ deletionPoints F r (insert x B) := by
    simp [deletionPoints, out, old]
  rw [swap_as_deletion out, Finset.card_erase_of_mem hx]
  have hp := Finset.card_pos.mpr ⟨x, hx⟩
  omega

section Moments

variable {A : Type*}

/-- The exact variance kept in the clique-extension boundary count. -/
theorem boundary_variance (I : Finset A) (a : A → ℝ) (m mean : ℝ)
    (hmean : ∑ i ∈ I, a i = (I.card : ℝ) * mean) :
    (∑ i ∈ I, a i * (m - a i)) + (∑ i ∈ I, (a i - mean)^2) =
    (m - mean) * (∑ i ∈ I, a i) := by
  have point : ∀ i, a i * (m - a i) + (a i - mean)^2 =
      (m - 2 * mean) * a i + mean^2 := by intro i; ring
  rw [← Finset.sum_add_distrib]
  simp_rw [point]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hmean]
  ring

theorem boundary_deficit (I : Finset A) (a : A → ℝ)
    (m mean width degreeCount upperDeficit intersectionLoss : ℝ)
    (hmean : ∑ i ∈ I, a i = (I.card : ℝ) * mean)
    (htotal : ∑ i ∈ I, a i = degreeCount)
    (hboundary : ∑ i ∈ I, a i * (m - a i) =
      width * upperDeficit + intersectionLoss) :
    width * upperDeficit + intersectionLoss + (∑ i ∈ I, (a i - mean)^2) =
      (m - mean) * degreeCount := by
  have h := boundary_variance I a m mean hmean
  rwa [hboundary, htotal] at h

/-- A nonintegral mean forces a positive contribution to the sum of squares. -/
theorem floor_variance (I : Finset A) (a : A → ℤ) (lo : ℤ) (mean : ℝ)
    (hmean : ∑ i ∈ I, (a i : ℝ) = (I.card : ℝ) * mean) :
    (I.card : ℝ) * (mean - lo) * ((lo : ℝ) + 1 - mean) ≤
    ∑ i ∈ I, ((a i : ℝ) - mean)^2 := by
  have pos : ∀ i, (0 : ℝ) ≤ ((a i : ℝ) - lo) * ((a i : ℝ) - lo - 1) := by
    intro i
    by_cases h : a i ≤ lo
    · have h' : (a i : ℝ) ≤ lo := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (lo : ℝ) + 1 ≤ (a i : ℝ) := by
        exact_mod_cast (show lo + 1 ≤ a i by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have term : ∀ i, ((a i : ℝ) - mean)^2 =
      ((a i : ℝ) - lo) * ((a i : ℝ) - lo - 1) +
      ((2 * (lo : ℝ) + 1 - 2 * mean) * (a i : ℝ) +
        (mean^2 - (lo : ℝ)^2 - lo)) := by intro i; ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hmean]
  have hsum := Finset.sum_nonneg (s := I) (fun i _ => pos i)
  nlinarith only [hsum]
end Moments

end FleetHelpers.CliqueSwapLoss
