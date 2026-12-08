module
public import EndpointTriangle
public import Mathlib.Data.Finset.Sigma

@[expose] public section
namespace Erdos1191.RemoteLabels
open Finset EndpointTriangle

/-- Distinct short endpoint pairs from disjoint marked blocks pay into distinct
actual cells. The right side counts only labels whose lower endpoints are in W. -/
theorem block_budget {ι : Type*} (b : ℕ → ℕ) (h : Consistent b) (I : Finset ι)
    (E : ι → Finset ℕ) (W : Finset ℕ) (G : ℕ)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, Mark b x ∧ x∈W)
    (diam : ∀ i ∈ I, ∀ x ∈ E i, ∀ y ∈ E i, y-x≤G)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, x∈E j → i=j) :
    let D := (Icc 1 G).filter (fun d => b d∈W)
    let t := ∑ i ∈ I, (E i).card
    (∑ i ∈ I, (E i).card^2) ≤ t+2*D.card ∧ t^2 ≤ I.card*(t+2*D.card) := by
  classical
  intro D t
  let R (i : ι) := (Icc 1 G).filter (fun d => b d∈E i)
  have cell (i) (hi : i∈I) : (E i).card^2 ≤ (E i).card+2*(R i).card := by
    let w (x : ℕ) := if x∈E i then 1 else 0
    have bound := triangle_le_gap_sum b h (E i) G w (fun x hx => (marks i hi x hx).1) (diam i hi)
    have tri : triangle (E i) w = triangle (E i) (fun _ => 1) := by
      unfold triangle
      apply sum_congr rfl
      intro x hx
      simp [w,hx]
    have count : (∑ d ∈ Icc 1 G, w (b d))=(R i).card := by
      dsimp [w,R]
      rw [←sum_filter]; simp
    rw [tri,count] at bound
    have dbl := double_triangle (E i) (fun _ => 1) (by intros; rfl)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at dbl
    rw [pow_two]; omega
  have size : ∑ i ∈ I, (R i).card ≤ D.card := by
    have inj : (I.sigma R).card ≤ D.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : ι, ℕ => z.2)
      · rintro ⟨i,d⟩ hz
        obtain ⟨hi,hd⟩ := mem_sigma.mp hz
        obtain ⟨range,location⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨range,(marks i hi (b d) location).2⟩
      · rintro ⟨i,d⟩ hz ⟨j,e⟩ he eq
        change d=e at eq
        subst e
        obtain ⟨hi,hr⟩ := mem_sigma.mp hz
        obtain ⟨hj,hs⟩ := mem_sigma.mp he
        obtain rfl := apart i hi j hj (b d) (mem_filter.mp hr).2 (mem_filter.mp hs).2
        rfl
    simpa only [card_sigma] using inj
  have raw := sum_le_sum cell
  rw [sum_add_distrib,←mul_sum] at raw
  have cost : (∑ i ∈ I, (E i).card^2) ≤ t+2*D.card :=
    raw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) t)
  have cs : t^2 ≤ I.card*(∑ i ∈ I, (E i).card^2) := by
    simpa [t] using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) (fun i => (E i).card)
  exact ⟨cost,cs.trans (Nat.mul_le_mul_left _ cost)⟩

end Erdos1191.RemoteLabels

#print axioms Erdos1191.RemoteLabels.block_budget
