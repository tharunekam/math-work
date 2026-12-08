module
public import RemoteLabels
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1191.GapCells
open Finset EndpointTriangle RemoteLabels

/-- Cut any marked set at U into the actual quotient bins of width G. Their
pair labels read out their lower marks uniquely. -/
theorem cells (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (U G : ℕ) (pos : 0<G)
    (marked : ∀ x∈E, Mark b x ∧ x≤U) :
    E.card^2 ≤ (U/G+1)*(E.card+2*((Icc 1 G).filter (fun d => b d∈E)).card) := by
  classical
  let I := range (U/G+1)
  let C (i : ℕ) := E.filter (fun x => x/G=i)
  have lower (i) (_hi : i∈I) (x) (hx : x∈C i) : Mark b x ∧ x∈E := by
    obtain ⟨ex,_⟩ := mem_filter.mp hx
    exact ⟨(marked x ex).1,ex⟩
  have diam (i) (_hi : i∈I) (x) (hx : x∈C i) (y) (hy : y∈C i) : y-x≤G := by
    have same : y/G=x/G := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    have decompX := Nat.mod_add_div x G
    have decompY := Nat.mod_add_div y G
    rw [same] at decompY
    have small := Nat.mod_lt y pos
    omega
  have apart (i) (_hi : i∈I) (j) (_hj : j∈I) (x) (hx : x∈C i) (hy : x∈C j) : i=j :=
    (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have bound := (block_budget b h I C E G lower diam apart).2
  have eq : E.card=∑ i∈I,(C i).card := by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (marked x hx).2))
  rw [←eq] at bound
  simpa [I] using bound

/-- The normalized square charge of a disjoint family is dominated by the
number of short labels whose lower endpoint lies in its specified region.
The expression uses rationals only to state the different denominators. -/
theorem family_energy {ι : Type*} (b : ℕ → ℕ) (h : Consistent b) (G : ℕ) (pos : 0<G)
    (I : Finset ι) (E : ι → Finset ℕ) (U : ι → ℕ) (region : Finset ℕ)
    (cutoff : ∀ i∈I,G≤U i)
    (marked : ∀ i∈I, ∀ x∈E i, Mark b x ∧ x≤U i ∧ x∈region)
    (apart : ∀ i∈I, ∀ j∈I, ∀ x∈E i, x∈E j → i=j) :
    let D := (Icc 1 G).filter (fun d => b d∈region)
    (G:ℚ) * (∑ i∈I, ((E i).card:ℚ)^2/U i) ≤
      2*(∑ i∈I, ((E i).card:ℚ)) + 4*D.card := by
  classical
  intro D
  let R (i : ι) := (Icc 1 G).filter (fun d => b d∈E i)
  have single (i) (hi : i∈I) :
      (G:ℚ)*(((E i).card:ℚ)^2/U i) ≤ 2*((E i).card:ℚ)+4*(R i).card := by
    have core := cells b h (E i) (U i) G pos (fun x hx => ⟨(marked i hi x hx).1,(marked i hi x hx).2.1⟩)
    change (E i).card^2 ≤ (U i/G+1)*((E i).card+2*(R i).card) at core
    have size : G*(U i/G+1)≤2*U i := by
      have div := Nat.div_mul_le_self (U i) G
      rw [Nat.mul_comm] at div
      have lower := cutoff i hi
      rw [Nat.mul_add]; omega
    have work : G*(E i).card^2 ≤ U i*(2*(E i).card+4*(R i).card) := by
      calc _ ≤ G*((U i/G+1)*((E i).card+2*(R i).card)) := Nat.mul_le_mul_left G core
           _ = (G*(U i/G+1))*((E i).card+2*(R i).card) := by ring
           _ ≤ (2*U i)*((E i).card+2*(R i).card) := Nat.mul_le_mul_right _ size
           _ = _ := by ring
    have den : 0<(U i:ℚ) := by exact_mod_cast pos.trans_le (cutoff i hi)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    rw [mul_comm _ (U i:ℚ)]
    exact_mod_cast work
  have capacity : (∑ i∈I, (R i).card) ≤ D.card := by
    have inj : (I.sigma R).card ≤ D.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : ι, ℕ => z.2)
      · rintro ⟨i,d⟩ hz
        obtain ⟨hi,hd⟩ := mem_sigma.mp hz
        obtain ⟨range,member⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨range,(marked i hi _ member).2.2⟩
      · rintro ⟨i,d⟩ ha ⟨j,e⟩ hb eq
        change d=e at eq
        subst e
        obtain ⟨hi,hd⟩ := mem_sigma.mp ha
        obtain ⟨hj,he⟩ := mem_sigma.mp hb
        obtain rfl := apart i hi j hj _ (mem_filter.mp hd).2 (mem_filter.mp he).2
        rfl
    simpa only [card_sigma] using inj
  have cap : (∑ i∈I, ((R i).card:ℚ)) ≤ D.card := by exact_mod_cast capacity
  have all := sum_le_sum single
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at all
  linarith only [all,cap]

end Erdos1191.GapCells
#print axioms Erdos1191.GapCells.cells
#print axioms Erdos1191.GapCells.family_energy
