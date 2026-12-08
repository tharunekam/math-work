module
prelude
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases
import Init.ByCases
public section

namespace SunOffsetMoments

def incidence : List Nat → Nat := List.sum

def energy (a : List Nat) : Nat := (a.map (fun k => k*k)).sum

def overlaps (a : List Nat) : Nat := (a.map (fun k => k*(k-1))).sum

def hits (a : List Nat) : Nat := (a.filter (fun k => 0 < k)).length

def heavy (a : List Nat) (h : Nat) : Nat := (a.filter (fun k => h ≤ k)).length

private theorem double_product (w k : Nat) : 2*w*k ≤ k*k + w*w := by
  rcases Nat.le_total w k with hw|hk
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d w, Nat.two_mul]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d k, Nat.two_mul]
    omega

theorem incidence_le_hits_add_overlaps (a : List Nat) :
    incidence a ≤ hits a + overlaps a := by
  induction a with
  | nil => decide
  | cons k tl ih =>
    cases k with
    | zero => simpa [List.filter,incidence,hits,overlaps] using ih
    | succ k =>
      have hk : k ≤ (k+1)*k := by rw [Nat.add_mul,Nat.one_mul]; omega
      simp [List.filter,incidence,hits,overlaps] at ih ⊢
      omega

theorem hits_le_incidence (a : List Nat) : hits a ≤ incidence a := by
  induction a with
  | nil => decide
  | cons k tl ih =>
    cases k <;> simp [List.filter,incidence,hits] at ih ⊢ <;> omega

/-- A weighted second-moment inequality for counting entries above a specified cutoff.
The entries may be representation counts in any finite interval. -/
theorem heavy_count_bound (a : List Nat) (h w : Nat) :
    2*w*incidence a ≤ 2*w*h*a.length + energy a + w*w*heavy a h := by
  induction a with
  | nil => simp [List.filter,incidence,energy,heavy]
  | cons k tl ih =>
    by_cases hk : h ≤ k
    · have key := double_product w k
      simp [List.filter,incidence,energy,heavy,hk,Nat.mul_add] at ih ⊢
      omega
    · have key := Nat.mul_le_mul_left (2*w) (Nat.le_of_lt (Nat.lt_of_not_le hk))
      simp [List.filter,incidence,energy,heavy,hk,Nat.mul_add] at ih ⊢
      omega

def singles (a : List Nat) : Nat := (a.filter (fun k => k = 1)).length

theorem incidence_le_singles_add_overlaps (a : List Nat) :
    incidence a ≤ singles a + overlaps a := by
  induction a with
  | nil => decide
  | cons k tl ih =>
    cases k with
    | zero => simpa [List.filter,incidence,singles,overlaps] using ih
    | succ k =>
      cases k with
      | zero => simp [List.filter,incidence,singles,overlaps] at ih ⊢; omega
      | succ k =>
        have bound : k+1+1 ≤ (k+1+1)*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        simp [List.filter,incidence,singles,overlaps] at ih ⊢
        omega

theorem energy_identity (a : List Nat) : energy a = incidence a + overlaps a := by
  induction a with
  | nil => decide
  | cons k tl ih =>
    cases k with
    | zero => simpa [energy,incidence,overlaps] using ih
    | succ k =>
      have id : (k+1)*(k+1) = (k+1)*k+(k+1) := Nat.mul_succ _ _
      simp [energy,incidence,overlaps] at ih ⊢
      omega

#print axioms energy_identity
#print axioms incidence_le_singles_add_overlaps
#print axioms incidence_le_hits_add_overlaps
#print axioms hits_le_incidence
#print axioms heavy_count_bound
end SunOffsetMoments
