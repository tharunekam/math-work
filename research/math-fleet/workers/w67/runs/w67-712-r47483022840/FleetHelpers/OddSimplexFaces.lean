import FleetHelpers.OddSimplexBoundary
import FleetHelpers.CliqueSwaps

namespace FleetHelpers.OddSimplexFaces

open Finset FleetHelpers.CliqueSwaps

variable {V : Type*} [DecidableEq V]

def edgesOn (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) :=
  (Q.powersetCard r).filter (· ∈ F)

theorem erase_edges (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (i : V) :
    edgesOn F r (Q.erase i) = (edgesOn F r Q).filter (fun e => i ∉ e) := by
  ext e
  simp only [edgesOn, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, card⟩, mem⟩
    exact ⟨⟨⟨sub.trans (erase_subset _ _), card⟩, mem⟩, fun h => (mem_erase.mp (sub h)).1 rfl⟩
  · rintro ⟨⟨⟨sub, card⟩, mem⟩, away⟩
    exact ⟨⟨fun j hj => mem_erase.mpr ⟨fun e => away (e ▸ hj), sub hj⟩, card⟩, mem⟩

theorem erase_sum (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) :
    ∑ i ∈ Q, (edgesOn F r (Q.erase i)).card = (Q.card-r)*(edgesOn F r Q).card := by
  classical
  let K := edgesOn F r Q
  have outside (e) (he : e ∈ K) : (Q.filter (fun i => i ∉ e)).card = Q.card-r := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have eq : Q.filter (fun i => i ∉ e) = Q \ e := by ext i; simp
    rw [eq, card_sdiff_of_subset sub, size]
  calc
    _ = ∑ i ∈ Q, ∑ e ∈ K, if i ∉ e then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [erase_edges, ← card_filter]
    _ = ∑ e ∈ K, ∑ i ∈ Q, if i ∉ e then 1 else 0 := sum_comm
    _ = ∑ _e ∈ K, (Q.card-r) := by
      apply sum_congr rfl
      intro e he
      rw [← card_filter, outside e he]
    _ = _ := by simp [K, Nat.mul_comm]

theorem degree_sum (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (card : Q.card=r+2) :
    ∑ i ∈ Q, (edgesOn F r (Q.erase i)).card = 2*(edgesOn F r Q).card := by
  simpa only [card,show r+2-r=2 by omega] using erase_sum F r Q

theorem degree_cap (F : Finset (Finset V)) (r : ℕ) (P : Finset V) (card : P.card=r+1)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) : (edgesOn F r P).card ≤ r := by
  have cap : (P.powersetCard r).card = r+1 := by
    rw [card_powersetCard, card]
    simp
  have sub : edgesOn F r P ⊆ P.powersetCard r := filter_subset _ _
  by_contra! big
  have eq : edgesOn F r P = P.powersetCard r := eq_of_subset_of_card_le sub (by omega)
  apply safe
  refine ⟨P, card, ?_⟩
  intro e he
  rw [← eq] at he
  exact (mem_filter.mp he).2

theorem local_simplex (F : Finset (Finset V)) (r : ℕ) (odd : Odd r)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) (Q : Finset V) (card : Q.card=r+2) :
    2*(edgesOn F r Q).card ≤ r*(r+1) +
      ∑ i ∈ Q, (edgesOn F r (Q.erase i)).card * (r-(edgesOn F r (Q.erase i)).card) := by
  classical
  let b := fun i => (edgesOn F r (Q.erase i)).card
  let d := fun i => r-b i
  have bounded (i) (hi : i∈Q) : b i ≤ r := by
    apply degree_cap F r (Q.erase i) _ safe
    rw [card_erase_of_mem hi, card]
    omega
  have complementary : (∑ i ∈ Q, b i) + (∑ i ∈ Q, d i) = Q.card*r := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ Q, r := by
        apply sum_congr rfl
        intro i hi
        dsimp [d]
        have := bounded i hi
        omega
      _ = _ := by simp
  have total : 2*(edgesOn F r Q).card + (∑ i ∈ Q, d i) = r*(r+2) := by
    rw [← degree_sum F r Q card]
    simpa only [card, Nat.mul_comm] using complementary
  have localBound := OddSimplexBoundary.local_loss Q d r (∑ i ∈ Q, d i)
    (edgesOn F r Q).card odd (fun i hi => Nat.sub_le _ _) rfl total
  have same : (∑ i ∈ Q, d i*(r-d i)) = ∑ i ∈ Q, b i*(r-b i) := by
    apply sum_congr rfl
    intro i hi
    have hb := bounded i hi
    have hd : r-d i=b i := by dsimp [d]; omega
    rw [hd]
    exact Nat.mul_comm _ _
  rwa [same] at localBound

end FleetHelpers.OddSimplexFaces
