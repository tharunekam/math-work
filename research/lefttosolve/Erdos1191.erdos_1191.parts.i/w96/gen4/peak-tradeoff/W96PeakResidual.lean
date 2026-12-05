import W96PeakThin
import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1

/-! A research transport into the canonical near-extremal-scale obligation.
This module assumes exactly the residual range stated in Residual. -/

namespace W96PeakResidual

open Set W96PeakQuad W96PeakThin

/-- The canonical telescope with one extra strict upper bound on the
starting population. The lower trigger and the uniform finite horizon are
the same as in the parent. -/
def Residual : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    2 ^ j₀ < 4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 →
    1000*d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 < (1000*d-1)*2^j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

private theorem count_ncard {S : Finset ℕ} (pos : 0 ∉ S) (x : ℕ) :
    count S x = ((S : Set ℕ) ∩ Icc 1 x).ncard := by
  have eq : ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨ha,by omega,hi⟩
    · rintro ⟨ha,_,hi⟩
      exact ⟨ha,hi⟩
  exact (Set.ncard_coe_finset (S.filter (· ≤ x))).symm.trans (congrArg Set.ncard eq)

private theorem restricted_inter (S : Finset ℕ) {k K : ℕ} (hk : k ≤ K) :
    ((S.filter (· ≤ 2^K) : Finset ℕ) : Set ℕ) ∩ Icc 1 (2^k) =
    (S : Set ℕ) ∩ Icc 1 (2^k) := by
  have bound : (2:ℕ)^k ≤ 2^K := Nat.pow_le_pow_right (by decide) hk
  ext a
  simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
  constructor
  · rintro ⟨⟨ha,_⟩,hr⟩
    exact ⟨ha,hr⟩
  · rintro ⟨ha,lo,hi⟩
    exact ⟨⟨ha,hi.trans bound⟩,lo,hi⟩

/-- Discharging Residual suffices for the entire canonical registered child. -/
theorem residual_suffices (res : Residual) :
    OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1.H1 := by
  intro d hd
  obtain ⟨C,ordinary⟩ := res d hd
  let N := 64000*d+7
  refine ⟨max C (32*N), ?_⟩
  intro j hj
  obtain ⟨K,hK,thin⟩ := ordinary j hj
  refine ⟨max K (j+4*(j/8)), hK.trans (le_max_left ..), ?_⟩
  intro S sub sid peak unusual
  have pos : 0 ∉ S := fun h => by have := (sub h).1; omega
  let m := count S (2^j)
  have cm : m = ((S : Set ℕ) ∩ Icc 1 (2^j)).ncard := count_ncard pos _
  have big : max C (32*N) * 2^j < m^2*j := by rw [cm]; exact unusual
  by_cases high : (1000*d-1)*2^j ≤ 1000*d*m^2
  · have large : N ≤ j/8 := by
      by_contra! no
      have coeff : 4*j ≤ max C (32*N) := by
        have := le_max_right C (32*N)
        omega
      have sq : m^2 ≤ 4*2^j := count_sq sid pos (by positivity)
      have one := Nat.mul_le_mul_right j sq
      have two := Nat.mul_le_mul_right (2^j) coeff
      nlinarith only [one,two,big]
    obtain ⟨i,hi,small⟩ := near_peak_thin sid pos hd large high
    refine ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (le_max_right ..)⟩, ?_⟩
    simpa only [count_ncard pos] using small
  · let T := S.filter (· ≤ 2^K)
    have incl : (T : Set ℕ) ⊆ (S : Set ℕ) := fun _ ht => (Finset.mem_filter.mp ht).1
    have bounded : (T : Set ℕ) ⊆ Icc 1 (2^K) := fun _ ht =>
      ⟨(sub (incl ht)).1,(Finset.mem_filter.mp ht).2⟩
    have eq : (T : Set ℕ) ∩ Icc 1 (2^j) = (S : Set ℕ) ∩ Icc 1 (2^j) :=
      restricted_inter S hK
    have lower := Nat.mul_le_mul_right (2^j) (le_max_left C (32*N))
    obtain ⟨i,hi,small⟩ := thin T bounded (Set.IsSidon.subset sid incl)
      (by rwa [eq]) (by rw [eq,←cm]; exact lt_of_not_ge high) (by rw [eq,←cm]; omega)
    refine ⟨i,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (le_max_left ..)⟩, ?_⟩
    have endeq : (T : Set ℕ) ∩ Icc 1 (2^i) = (S : Set ℕ) ∩ Icc 1 (2^i) :=
      restricted_inter S (Finset.mem_Icc.mp hi).2
    rwa [←endeq]

end W96PeakResidual
