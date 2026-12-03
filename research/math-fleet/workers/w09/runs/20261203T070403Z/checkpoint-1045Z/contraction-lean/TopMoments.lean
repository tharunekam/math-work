import ComponentMerge
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Vandermonde

namespace MO121687.Full
open Finset

private theorem range_vandermonde (k g s : ℕ) :
    (∑ i ∈ range (s+1), (g.choose i:ℚ)*(k.choose (s-i):ℚ)) = ((k+g).choose s:ℚ) := by
  have H := Nat.add_choose_eq g k s
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.choose i*k.choose j)] at H
  rw [Nat.add_comm] at H
  exact_mod_cast H.symm

/-- Every factorial moment of the unnormalized top-group hypergeometric law. -/
theorem layerWeight_moment (k g s j : ℕ) (hj : j≤s) (hg : j≤g) :
    (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i.choose j:ℚ)) =
      (g.choose j:ℚ)*((k+g-j).choose (s-j):ℚ) := by
  have hsub : layerSupport k g s ⊆ range (s+1) := filter_subset _ _
  rw [sum_subset hsub]
  swap
  · intro i hi hn
    have h : g < i ∨ k < s-i := by
      by_contra! hc
      exact hn (mem_filter.mpr ⟨hi,hc.1,hc.2⟩)
    rcases h with h | h <;> simp [layerWeight,Nat.choose_eq_zero_of_lt h]
  let l := s-j
  have hct : s+1=j+(l+1) := by dsimp [l]; omega
  rw [hct, sum_range_add]
  have hz : (∑ i ∈ range j, layerWeight k g s i*(i.choose j:ℚ)) = 0 :=
    sum_eq_zero (fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  rw [hz,zero_add]
  have hterm (i : ℕ) : layerWeight k g s (j+i)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*(((g-j).choose i:ℚ)*(k.choose (l-i):ℚ)) := by
    have H := Nat.choose_mul (n:=g) (k:=j+i) (s:=j) (by omega)
    rw [show j+i-j=i by omega] at H
    have H' : (g.choose (j+i):ℚ)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*((g-j).choose i:ℚ) := by exact_mod_cast H
    unfold layerWeight
    rw [show s-(j+i)=l-i by dsimp [l]; omega]
    linear_combination (k.choose (l-i):ℚ)*H'
  simp_rw [hterm]
  rw [←mul_sum, range_vandermonde, show k+(g-j)=k+g-j by omega]

def layerProb (k g s i : ℕ) : ℚ := layerWeight k g s i/((k+g).choose s:ℚ)

theorem layerProb_nonneg (k g s i : ℕ) : 0≤layerProb k g s i := by
  unfold layerProb layerWeight
  positivity

theorem layerProb_mass (k g s : ℕ) (hs : s≤k+g) :
    ∑ i ∈ layerSupport k g s, layerProb k g s i = 1 := by
  have H := layerWeight_moment k g s 0 (by omega) (by omega)
  simp at H
  unfold layerProb
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,H,mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hs).ne')]

theorem layerProb_mean (k g s : ℕ) (hg : 0<g) (hs : s≤k+g) :
    (∑ i ∈ layerSupport k g s, layerProb k g s i*((i:ℚ)/g)) = (s:ℚ)/(k+g) := by
  by_cases h0 : s=0
  · subst s
    rw [Nat.cast_zero,zero_div]
    apply sum_eq_zero
    intro i hi
    have hh := mem_range_succ_iff.mp (mem_filter.mp hi).1
    have hz : i=0 := by omega
    simp [hz]
  have H := layerWeight_moment k g s 1 (by omega) hg
  simp only [Nat.choose_one_right] at H
  have hchoose : ((k+g:ℕ):ℚ)*((k+g-1).choose (s-1):ℚ) = ((k+g).choose s:ℚ)*s := by
    have hr := Nat.add_one_mul_choose_eq (k+g-1) (s-1)
    rw [Nat.sub_add_cancel (show 1≤k+g by omega),Nat.sub_add_cancel (show 1≤s by omega)] at hr
    exact_mod_cast hr
  have hd : ((k+g).choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  calc
    _ = (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i:ℚ)) / (((k+g).choose s:ℚ)*g) := by
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by unfold layerProb; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      rw [H]
      push_cast at hchoose
      field_simp
      linear_combination hchoose

end MO121687.Full

#print axioms MO121687.Full.layerWeight_moment
#print axioms MO121687.Full.layerProb_mean
