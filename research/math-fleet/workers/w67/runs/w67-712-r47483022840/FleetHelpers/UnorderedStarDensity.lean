import FleetHelpers.UnorderedCodegree

namespace FleetHelpers.UnorderedStarDensity
open Finset FleetHelpers.BoxProductMean FleetHelpers.StarIncidence FleetHelpers.UnorderedCodegree
noncomputable section

def sample {α : Type*} (I : Finset α) (hI : 0<I.card) : Mean α :=
  finite I (fun _ => (I.card:ℝ)⁻¹) (fun _ _ => by positivity) (by
    have h : (I.card:ℝ) ≠ 0 := by exact_mod_cast hI.ne'
    simp [nsmul_eq_mul,h])

theorem sample_avg {α : Type*} (I : Finset α) (hI : 0<I.card) (f : α → ℝ) :
    (sample I hI).avg f = (∑ i∈I,f i)/(I.card:ℝ) := by
  change (∑ i∈I,(I.card:ℝ)⁻¹*f i) = _
  rw [← Finset.mul_sum,div_eq_mul_inv,mul_comm]

/-- A finite five-leaf star inequality for uniformly sampled seven-sets. -/
theorem finite_star {n : ℕ} (hn : 7≤n) (F : Finset (Finset (Fin n)))
    (hu : ∀ e∈F,e.card=3) :
    ((F.card:ℝ)/(n.choose 3:ℝ))^5 ≤
      (∑ T∈univ.powersetCard 7,((centres F T 2 5).card:ℝ))/(21*(n.choose 7:ℝ))+
      10/((n-2:ℕ):ℝ) := by
  classical
  let I := (univ : Finset (Fin n)).powersetCard 2
  let m := n-2
  let d := fun C : Finset (Fin n) => (leaves F C).card
  let q := fun C : Finset (Fin n) => (d C:ℝ)/(m:ℝ)
  have hI : I.card = n.choose 2 := by simp [I]
  have pos : 0 < I.card := by rw [hI]; exact Nat.choose_pos (by omega)
  have hm : 5 ≤ m := by dsimp [m]; omega
  have pI : (0:ℝ)<I.card := by exact_mod_cast pos
  have p3 : (0:ℝ)<n.choose 3 := by exact_mod_cast Nat.choose_pos (by omega : 3≤n)
  have triples : (∑ C∈I,(d C:ℝ)) = 3*(F.card:ℝ) := by
    exact_mod_cast sum_codegrees F hu
  have denominator : (m:ℝ)*(I.card:ℝ) = 3*(n.choose 3:ℝ) := by
    have h := Nat.choose_mul (n:=n) (k:=3) (s:=2) (by decide)
    have eq : m*I.card = 3*n.choose 3 := by simpa [hI,m,Nat.mul_comm] using h.symm
    exact_mod_cast eq
  have avg : (sample I pos).avg q = (F.card:ℝ)/(n.choose 3:ℝ) := by
    rw [sample_avg]
    simp only [q,← Finset.sum_div,triples,div_div,denominator]
    field_simp [p3.ne'] <;> ring
  have start := jensen (sample I pos) q (fun x => by dsimp [q]; positivity) 5
  rw [avg,sample_avg] at start
  have pointwise (C : Finset (Fin n)) (hC : C ∈ I) :
      (q C)^5 ≤ ((d C).choose 5:ℝ)/(m.choose 5:ℝ)+10/(m:ℝ) := by
    apply binomial_fifth hm
    simpa only [Fintype.card_fin] using codegree_le F (mem_powersetCard.mp hC).2
  have all := Finset.sum_le_sum pointwise
  apply start.trans
  apply (div_le_div_of_nonneg_right all pI.le).trans_eq
  have stars : (∑ C∈I,((d C).choose 5:ℝ)) =
      ∑ T∈univ.powersetCard 7,((centres F T 2 5).card:ℝ) := by
    exact_mod_cast (incidence F 2 5).symm
  have volume : (m.choose 5:ℝ)*(I.card:ℝ) = 21*(n.choose 7:ℝ) := by
    have h := Nat.choose_mul (n:=n) (k:=7) (s:=2) (by decide)
    have eq : m.choose 5*I.card = 21*n.choose 7 := by simpa [hI,m,Nat.mul_comm] using h.symm
    exact_mod_cast eq
  rw [Finset.sum_add_distrib,← Finset.sum_div,stars,Finset.sum_const,nsmul_eq_mul,add_div,
    div_div,volume]
  congr 1
  field_simp [pI.ne']

end
end FleetHelpers.UnorderedStarDensity
