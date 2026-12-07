import FleetHelpers.AllRankStars

namespace FleetHelpers.AllRankStarDensity
open Finset FleetHelpers.BoxProductMean FleetHelpers.StarIncidence
open FleetHelpers.UnorderedStarDensity FleetHelpers.AllRankStars

/-- In any (r+1)-uniform family, mark r centres and k different leaves on an actual (r+k)-set.
Averaging these stars forces the kth power of the ordinary edge density up to the explicit
collision error. Every count is normalized by the exact number of choices. -/
theorem finite {n r k : ℕ} (hk : 0<k) (hn : r+k≤n) (F : Finset (Finset (Fin n)))
    (hu : ∀ e∈F,e.card=r+1) :
    ((F.card:ℝ)/(n.choose (r+1):ℝ))^k ≤
      (∑ T∈univ.powersetCard (r+k),((centres F T r k).card:ℝ)) /
        (((r+k).choose r:ℝ)*(n.choose (r+k):ℝ))+(k.choose 2:ℝ)/((n-r:ℕ):ℝ) := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard r
  let m := n-r
  let d := fun C : Finset (Fin n) => (leaves F C).card
  let q := fun C : Finset (Fin n) => (d C:ℝ)/(m:ℝ)
  have hI : I.card=n.choose r := by simp [I]
  have pos : 0<I.card := by rw [hI]; exact Nat.choose_pos (by omega)
  have hm : k≤m := by dsimp [m]; omega
  have hmpos : 0<m := by omega
  have pI : (0:ℝ)<I.card := by exact_mod_cast pos
  have pr : (0:ℝ)<n.choose (r+1) := by exact_mod_cast Nat.choose_pos (by omega : r+1≤n)
  have pr' : (0:ℝ)<((r+1:ℕ):ℝ) := by positivity
  have total : (∑ C∈I,(d C:ℝ))=((r+1:ℕ):ℝ)*(F.card:ℝ) := by
    exact_mod_cast sum_links r F hu
  have denominator : (m:ℝ)*(I.card:ℝ)=((r+1:ℕ):ℝ)*(n.choose (r+1):ℝ) := by
    have h := Nat.choose_mul (n:=n) (k:=r+1) (s:=r) (by omega)
    have eq : m*I.card=(r+1)*n.choose (r+1) := by
      simpa [m,hI,Nat.choose_succ_self_right,Nat.mul_comm] using h.symm
    exact_mod_cast eq
  have avg : (sample I pos).avg q=(F.card:ℝ)/(n.choose (r+1):ℝ) := by
    rw [sample_avg]
    simp only [q,← Finset.sum_div,total,div_div,denominator]
    field_simp [pr.ne',pr'.ne'] <;> ring
  have start := jensen (sample I pos) q (fun i => by dsimp [q]; positivity) k
  rw [avg,sample_avg] at start
  have point (C : Finset (Fin n)) (hC : C∈I) :
      (q C)^k ≤ ((d C).choose k:ℝ)/(m.choose k:ℝ)+(k.choose 2:ℝ)/(m:ℝ) := by
    apply normalized hmpos hm
    simpa only [Fintype.card_fin] using link_le r F (mem_powersetCard.mp hC).2
  have accum := Finset.sum_le_sum point
  apply start.trans
  apply (div_le_div_of_nonneg_right accum pI.le).trans_eq
  have stars : (∑ C∈I,((d C).choose k:ℝ)) =
      ∑ T∈univ.powersetCard (r+k),((centres F T r k).card:ℝ) := by
    exact_mod_cast (incidence F r k).symm
  have volume : (m.choose k:ℝ)*(I.card:ℝ)=((r+k).choose r:ℝ)*(n.choose (r+k):ℝ) := by
    have h := Nat.choose_mul (n:=n) (k:=r+k) (s:=r) (by omega)
    have eq : m.choose k*I.card=(r+k).choose r*n.choose (r+k) := by
      simpa [m,hI,Nat.mul_comm] using h.symm
    exact_mod_cast eq
  rw [Finset.sum_add_distrib,← Finset.sum_div,stars,Finset.sum_const,nsmul_eq_mul,add_div,div_div,volume]
  congr 1
  field_simp [pI.ne']

end FleetHelpers.AllRankStarDensity
