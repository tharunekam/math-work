import FleetHelpers.SharpStarCollision

namespace FleetHelpers.SharpStarDensity
open Finset FleetHelpers.BoxProductMean FleetHelpers.StarIncidence
open FleetHelpers.UnorderedStarDensity FleetHelpers.AllRankStars

theorem normalized {d m k : ℕ} (hd : d≤m) (hk : 0<k) (hkm : k≤m) :
    ((d:ℝ)/(m:ℝ))^k ≤
      ((m.descFactorial k:ℝ)/(m:ℝ)^k)*((d.choose k:ℝ)/(m.choose k:ℝ))+
      (1-(m.descFactorial k:ℝ)/(m:ℝ)^k)*((d:ℝ)/(m:ℝ)) := by
  have hm : (0:ℝ)<m := by exact_mod_cast (hk.trans_le hkm)
  have hp := pow_pos hm k
  have hb : (0:ℝ)<m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have relate : (m.descFactorial k:ℝ)*((d.choose k:ℝ)/(m.choose k:ℝ))=(d.descFactorial k:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp [hb.ne'] <;> ring
  have bound : (m:ℝ)*(d:ℝ)^k+(d:ℝ)*(m.descFactorial k:ℝ) ≤
      (m:ℝ)*(d.descFactorial k:ℝ)+(d:ℝ)*(m:ℝ)^k := by
    exact_mod_cast FleetHelpers.SharpStarCollision.sharp hd hk
  rw [div_pow]
  calc
    _ ≤ ((m:ℝ)*(d.descFactorial k:ℝ)+((m:ℝ)^k-(m.descFactorial k:ℝ))*(d:ℝ))/
          ((m:ℝ)*(m:ℝ)^k) := by
      apply (div_le_div_iff₀ hp (mul_pos hm hp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right bound hp.le]
    _ = _ := by
      rw [← relate]
      field_simp [hm.ne',hp.ne',hb.ne'] <;> ring

/-- Finite rank-uniform forcing, with the exact probability of a repeated-leaf draw and the
true edge density multiplying the entire repeated contribution. -/
theorem finite {n r k : ℕ} (hk : 0<k) (hn : r+k≤n) (F : Finset (Finset (Fin n)))
    (hu : ∀ e∈F,e.card=r+1) :
    ((F.card:ℝ)/(n.choose (r+1):ℝ))^k ≤
      (((n-r).descFactorial k:ℝ)/((n-r:ℕ):ℝ)^k)*
        ((∑ T∈univ.powersetCard (r+k),((centres F T r k).card:ℝ)) /
        (((r+k).choose r:ℝ)*(n.choose (r+k):ℝ)))+
      (1-((n-r).descFactorial k:ℝ)/((n-r:ℕ):ℝ)^k)*((F.card:ℝ)/(n.choose (r+1):ℝ)) := by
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
  let β := (m.descFactorial k:ℝ)/(m:ℝ)^k
  have point (C : Finset (Fin n)) (hc : C∈I) :
      (q C)^k ≤ β*(((d C).choose k:ℝ)/(m.choose k:ℝ))+(1-β)*q C := by
    apply normalized _ hk hm
    simpa only [Fintype.card_fin] using link_le r F (mem_powersetCard.mp hc).2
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
  have staravg : (∑ C∈I,((d C).choose k:ℝ)/(m.choose k:ℝ))/(I.card:ℝ)=
      (∑ T∈univ.powersetCard (r+k),((centres F T r k).card:ℝ))/
        (((r+k).choose r:ℝ)*(n.choose (r+k):ℝ)) := by rw [← Finset.sum_div,stars,div_div,volume]
  rw [sample_avg] at avg
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_div,
    mul_div_assoc,mul_div_assoc,staravg,avg]

end FleetHelpers.SharpStarDensity
