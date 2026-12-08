import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1
import Mathlib

/-! # Positive increments from discrepancy on a complete progression partition

The analytic child must account for every original interval site. The second
child obtains a positive long cell using the total signed discrepancy, the
absolute discrepancy, and the total number of sites in short cells.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1
open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∀ M P : ℕ, max (2^500) (1024*k*2^k) ≤ M →
    θ⁻¹ ≤ θ*(M:ℝ)^θ →
    (P+1).Prime → 2*M < P+1 → P+1 ≤ 4*M → ∀ ψ : ℕ → Fin 2,
    let δ : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M;
    let s := max 2 (if Odd k then k-2 else k-1);
    ¬ (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s)) →
    ∃ (c : ℕ) (b q m : Fin c→ℕ),
      (∀ i,0<q i) ∧
      (∃ cover : (Σ i : Fin c, Fin (m i)) ≃ ↥(Icc 1 M),
        ∀ i (j:Fin (m i)), (cover ⟨i,j⟩).val = b i+(j.val+1)*q i) ∧
      (∑ i,(if (m i:ℝ)<θ*(M:ℝ)^θ then (m i:ℝ) else 0)) ≤ θ*(M:ℝ) ∧
      6*θ*(M:ℝ) ≤ ∑ i,|(((Icc 1 (m i)).filter fun t => ψ (b i+t*q i)=0).card:ℝ)
          -δ*(m i:ℝ)|

def H2 : Prop :=
  ∀ (c:ℕ) (m:Fin c→ℕ) (v:Fin c→ℝ) (H L γ:ℝ),
    0<H → 0<γ → (∑ i,v i)=0 → (∑ i,(m i:ℝ))≤H →
    (∀ i,v i≤(m i:ℝ)) → (∑ i,(if (m i:ℝ)<L then (m i:ℝ) else 0))≤γ*H →
    6*γ*H≤∑ i,|v i| → ∃ i,L≤(m i:ℝ) ∧ γ*(m i:ℝ)≤v i

section PartitionSums

private theorem shifted_sum (n:ℕ) (F:ℕ→ℝ) :
    (∑ j∈range n,F (j+1))=∑ t∈Icc 1 n,F t := by
  refine sum_bij (fun j _=>j+1) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro j hj
    have lt:=mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  · intro i _ j _ e
    omega
  · intro t ht
    obtain ⟨lo,hi⟩:=mem_Icc.mp ht
    refine ⟨t-1,mem_range.mpr (by omega),by omega⟩

private theorem complete_sum {c M : ℕ} (b q m:Fin c→ℕ)
    (cover : (Σ i : Fin c, Fin (m i)) ≃ ↥(Icc 1 M))
    (site : ∀ i (j:Fin (m i)),(cover ⟨i,j⟩).val=b i+(j.val+1)*q i)
    (F:ℕ→ℝ) :
    (∑ i,∑ t∈Icc 1 (m i),F (b i+t*q i))=∑ t∈Icc 1 M,F t := by
  classical
  calc
    _ = ∑ i,∑ j : Fin (m i), F (cover ⟨i,j⟩).val := by
      apply sum_congr rfl
      intro i _
      simp_rw [site]
      rw [Fin.sum_univ_eq_sum_range]
      exact (shifted_sum (m i) (fun t=>F (b i+t*q i))).symm
    _ = ∑ z : (Σ i : Fin c, Fin (m i)), F (cover z).val := by rw [Fintype.sum_sigma]
    _ = ∑ z : ↥(Icc 1 M), F z.val := Equiv.sum_comp cover _
    _ = _ := Finset.sum_coe_sort (Icc 1 M) F

end PartitionSums

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1.H2 := by
  classical
  intro signed select k hk
  dsimp only
  intro M P floor reserve prime lower upper ψ
  dsimp only
  intro energy
  let θ : ℝ := ((2:ℝ)^(2^(3*2^(k+7)):ℕ))⁻¹
  let δ : ℝ := (((Icc 1 M).filter fun t=>ψ t=0).card:ℝ)/M
  have hM : 0<M := by
    have floor2 := (le_max_left (2^500) (1024*k*2^k)).trans floor
    exact lt_of_lt_of_le (by positivity) floor2
  have Mpos : (0:ℝ)<M := by exact_mod_cast hM
  have θpos : 0<θ := by dsimp [θ];positivity
  have δpos : 0≤δ := by dsimp [δ];positivity
  obtain ⟨c,b,q,m,step,⟨cover,site⟩,short,absolute⟩ :=
    signed k hk M P floor reserve prime lower upper ψ energy
  let red (i:Fin c) : ℝ := (((Icc 1 (m i)).filter fun t=>ψ (b i+t*q i)=0).card:ℝ)
  let v (i:Fin c) := red i-δ*(m i:ℝ)
  have full : (∑ i,(m i:ℝ))=(M:ℝ) := by
    simpa [Nat.card_Icc] using complete_sum b q m cover site (fun _=>1)
  have redsum : (∑ i,red i)=(((Icc 1 M).filter fun t=>ψ t=0).card:ℝ) := by
    simpa [red,sum_boole] using complete_sum b q m cover site (fun t=>if ψ t=0 then 1 else 0)
  have trueDen : (((Icc 1 M).filter fun t=>ψ t=0).card:ℝ)=δ*(M:ℝ) := by
    dsimp [δ]
    field_simp
  have balance : ∑ i,v i=0 := by
    simp only [v,sum_sub_distrib,←mul_sum,full,redsum,trueDen,sub_self]
  have cap (i:Fin c) : v i≤(m i:ℝ) := by
    have c0 : (((Icc 1 (m i)).filter fun t=>ψ (b i+t*q i)=0).card) ≤ m i :=
      (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have c1 : red i≤(m i:ℝ) := by exact_mod_cast c0
    have c2 := mul_nonneg δpos (Nat.cast_nonneg (m i): (0:ℝ)≤m i)
    dsimp [v]
    linarith
  obtain ⟨i,len,gain⟩ := select c m v M (θ*(M:ℝ)^θ) θ Mpos θpos balance full.le cap short absolute
  have mp : (0:ℝ)<m i := lt_of_lt_of_le (by positivity : 0<θ*(M:ℝ)^θ) len
  refine ⟨b i,q i,m i,step i,?_,len,(le_div_iff₀ mp).mpr ?_⟩
  · intro t lo hi
    let j : Fin (m i) := ⟨t-1,by omega⟩
    have inside := (cover ⟨i,j⟩).property
    rw [site] at inside
    have unshift : j.val+1=t := by dsimp [j];omega
    rw [unshift] at inside
    exact mem_Icc.mp inside
  · change θ*(m i:ℝ) ≤ red i-δ*(m i:ℝ) at gain
    change (δ+θ)*(m i:ℝ) ≤ red i
    rw [add_mul]
    linarith only [gain]

end OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1
