import FleetHelpers.BoxProductForcing
import FleetHelpers.OrderedTripleCount

namespace FleetHelpers.PhysicalBoxDensity
open Finset FleetHelpers.BoxProductMean FleetHelpers.BoxProductForcing
noncomputable section

def uniform {n : ℕ} (hn : 0<n) : Mean (Fin n) :=
  finite univ (fun _ => (n:ℝ)⁻¹) (fun _ _ => by positivity) (by
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [nsmul_eq_mul,h])

theorem uniform_avg {n : ℕ} (hn : 0<n) (f : Fin n → ℝ) :
    (uniform hn).avg f = (n:ℝ)⁻¹ * ∑ x, f x := by
  change (∑ x : Fin n, (n:ℝ)⁻¹*f x) = _
  rw [Finset.mul_sum]

theorem uniform_comm {n : ℕ} (hn : 0<n) : Comm (uniform hn) (uniform hn) := by
  unfold uniform
  apply finite_comm

theorem ordered_mean {n : ℕ} (hn : 0<n) (f : Fin n → Fin n → Fin n → ℝ) :
    edge (uniform hn) f = ((n:ℝ)⁻¹)^3 * ∑ t : Fin n × Fin n × Fin n, f t.1 t.2.1 t.2.2 := by
  unfold edge
  simp only [uniform_avg,Fintype.sum_prod_type,← Finset.mul_sum]
  ring

def adjacency {n : ℕ} (F : Finset (Finset (Fin n))) (x y z : Fin n) : ℝ :=
  if ({x,y,z} : Finset (Fin n))∈F then 1 else 0

theorem edge_lower {n : ℕ} (hn : 0<n) (F : Finset (Finset (Fin n))) (hu : ∀ e∈F,e.card=3) :
    6*(F.card:ℝ)/(n:ℝ)^3 ≤ edge (uniform hn) (adjacency F) := by
  classical
  let hit (t : Fin n × Fin n × Fin n) := ({t.1,t.2.1,t.2.2} : Finset (Fin n))∈F
  have counts := OrderedTripleCount.bound F hu
    (fun i j k => ({i,j,k} : Finset (Fin n))∈F) (fun _ _ _ h => h)
  have real_counts : 6*(F.card:ℝ) ≤ ((univ.filter hit).card:ℝ) := by exact_mod_cast counts
  have identity : (∑ t : Fin n × Fin n × Fin n, adjacency F t.1 t.2.1 t.2.2) =
      ((univ.filter hit).card:ℝ) := by
    calc
      _ = ∑ _t∈univ.filter hit, (1:ℝ) := by
        simp only [Finset.sum_filter,adjacency,hit]
      _ = _ := by simp
  rw [ordered_mean,identity]
  have scale := mul_le_mul_of_nonneg_right real_counts (show 0≤((n:ℝ)⁻¹)^3 by positivity)
  simpa only [div_eq_mul_inv,inv_pow,mul_comm] using scale

theorem registered_family {n : ℕ} (hn : 0<n) (F : Finset (Finset (Fin n))) (hu : ∀ e∈F,e.card=3)
    (a b c : ℕ) : (6*(F.card:ℝ)/(n:ℝ)^3)^(c*b*a) ≤ box (uniform hn) (adjacency F) a b c := by
  have up := pow_le_pow_left₀ (show 0≤6*(F.card:ℝ)/(n:ℝ)^3 by positivity) (edge_lower hn F hu) (c*b*a)
  apply up.trans
  apply forced _ (uniform_comm hn)
  intro x y z
  simp only [adjacency]
  split <;> norm_num

end
end FleetHelpers.PhysicalBoxDensity
