import FleetHelpers.PhysicalBoxDensity
import FleetHelpers.DensityError
import Mathlib.Data.Fintype.CardEmbedding

namespace FleetHelpers.CodegreeSampling
open Finset FleetHelpers.BoxProductMean FleetHelpers.BoxProductForcing FleetHelpers.PhysicalBoxDensity
noncomputable section

def link {n : ℕ} (F : Finset (Finset (Fin n))) (x y : Fin n) : Finset (Fin n) :=
  univ.filter fun z => ({x,y,z} : Finset (Fin n))∈F

theorem link_mean {n : ℕ} (hn : 0<n) (F : Finset (Finset (Fin n))) (x y : Fin n) :
    (uniform hn).avg (adjacency F x y) = ((link F x y).card:ℝ)/(n:ℝ) := by
  have card : (∑ z, adjacency F x y z) = ((link F x y).card:ℝ) := by
    calc
      _ = ∑ _z∈link F x y,(1:ℝ) := by simp only [link,Finset.sum_filter,adjacency]
      _ = _ := by simp
  rw [uniform_avg,card,div_eq_mul_inv,mul_comm]

/-- Ordered distinct choices of the five leaves of a fixed central pair. -/
theorem proper_count {n : ℕ} (F : Finset (Finset (Fin n))) (x y : Fin n) :
    Fintype.card (Fin 5 ↪ ↥(link F x y)) = (link F x y).card.descFactorial 5 := by
  rw [Fintype.card_embedding_eq]
  simp

theorem fifth_falling (d : ℕ) : d^5 ≤ d.descFactorial 5 + 10*d^4 := by
  by_cases hd : 5 ≤ d
  · have raw := FleetHelpers.Erdos712.falling_factorial_collision_bound d 5 hd
    have mul : d*(d^5) ≤ d*(d.descFactorial 5+10*d^4) := by
      norm_num at raw
      nlinarith only [raw]
    exact Nat.le_of_mul_le_mul_left mul (by omega)
  · have h : d ≤ 4 := by omega
    interval_cases d <;> decide

theorem normalized_loss {n d : ℕ} (hn : 0<n) (hd : d≤n) :
    ((d:ℝ)/(n:ℝ))^5 ≤ (d.descFactorial 5:ℝ)/(n:ℝ)^5+10/(n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have aux : (d:ℝ)^5 ≤ (d.descFactorial 5:ℝ)+10*(d:ℝ)^4 := by exact_mod_cast fifth_falling d
  have ord : (d:ℝ)^4 ≤ (n:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  calc
    _ = (d:ℝ)^5/(n:ℝ)^5 := div_pow _ _ _
    _ ≤ ((d.descFactorial 5:ℝ)+10*(n:ℝ)^4)/(n:ℝ)^5 :=
      div_le_div_of_nonneg_right (by linarith only [aux,ord]) (by positivity)
    _ = _ := by field_simp [hn'.ne'] <;> ring

def properStar {n : ℕ} (hn : 0<n) (F : Finset (Finset (Fin n))) : ℝ :=
  (prod (uniform hn) (uniform hn)).avg (fun p => ((link F p.1 p.2).card.descFactorial 5:ℝ)/(n:ℝ)^5)

theorem physical_fifth {n : ℕ} (hn : 0<n) (F : Finset (Finset (Fin n))) (hu : ∀ e∈F,e.card=3) :
    (6*(F.card:ℝ)/(n:ℝ)^3)^5 ≤ properStar hn F+10/(n:ℝ) := by
  let A := prod (uniform hn) (uniform hn)
  let d := fun p : Fin n × Fin n => (link F p.1 p.2).card
  let q := fun p : Fin n × Fin n => (d p:ℝ)/(n:ℝ)
  have edge_eq : edge (uniform hn) (adjacency F) = A.avg q := by
    unfold edge
    simp_rw [link_mean]
    all_goals rfl
  have begin_bound := pow_le_pow_left₀ (show 0 ≤ 6*(F.card:ℝ)/(n:ℝ)^3 by positivity)
    (edge_lower hn F hu) 5
  rw [edge_eq] at begin_bound
  have middle := jensen A q (fun p => by dsimp [q]; positivity) 5
  have pointwise (p : Fin n × Fin n) :
      (q p)^5 ≤ ((d p).descFactorial 5:ℝ)/(n:ℝ)^5+10/(n:ℝ) :=
    normalized_loss hn (by simpa only [card_univ,Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ (link F p.1 p.2))))
  have upper := A.mono _ _ pointwise
  rw [A.add,constant] at upper
  exact (begin_bound.trans middle).trans upper

end
end FleetHelpers.CodegreeSampling
