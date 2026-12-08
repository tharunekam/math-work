import BranchPathGain

/-! For a path from a supplier to its ancestors, the edge from v to its
parent has the form v ↦ m*v - 1. Here m includes both the power of two
and all side children. Division by the product of the edge multipliers
recovers the starting value, even when several vertices branch. -/
namespace BranchMultiplierInterval

open BranchPathGain

def factor (s : Step) : Nat := multiplier s * (s.sideExcess + 1)

def total : List Step → Nat
  | [] => 1
  | s :: ss => total ss * factor s

def deficit : List Step → Nat
  | [] => 0
  | _ :: ss => total ss + deficit ss

def sideProduct : List Step → Nat
  | [] => 1
  | s :: ss => (s.sideExcess + 1) * sideProduct ss

theorem two_le_factor (s : Step) : 2 ≤ factor s := by
  have h := Nat.mul_le_mul_left (multiplier s) (Nat.succ_le_succ (Nat.zero_le s.sideExcess))
  simpa [factor] using Nat.le_trans (two_le_multiplier s) (by simpa using h :
    multiplier s ≤ multiplier s * (s.sideExcess + 1))

theorem total_pos (ss : List Step) : 0 < total ss := by
  induction ss with
  | nil => decide
  | cons s ss ih => exact Nat.mul_pos ih (by have := two_le_factor s; omega)

private theorem step_restored (s : Step) {p : Nat} (hp : 0 < p) :
    next s p + 1 = factor s * p := by
  have pos := Nat.mul_pos (show 0 < factor s by have := two_le_factor s; omega) hp
  change factor s * p - 1 + 1 = factor s * p
  omega

theorem endpoint_add_deficit (ss : List Step) {p : Nat} (hp : 0 < p) :
    endpoint p ss + deficit ss = total ss * p := by
  induction ss generalizing p with
  | nil => simp [endpoint, total, deficit]
  | cons s ss ih =>
    have restored := step_restored s hp
    have hmul : 2 ≤ factor s * p := by
      calc
        2 ≤ factor s := two_le_factor s
        _ = factor s * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    have hnext : 0 < next s p := by omega
    change endpoint (next s p) ss + (total ss + deficit ss) = total ss * factor s * p
    calc
      _ = (endpoint (next s p) ss + deficit ss) + total ss := by omega
      _ = total ss * (next s p + 1) := by rw [ih hnext, Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [restored, Nat.mul_assoc]

theorem deficit_lt_total (ss : List Step) : deficit ss < total ss := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have lower := Nat.mul_le_mul_left (total ss) (two_le_factor s)
    change total ss + deficit ss < total ss * factor s
    omega

theorem endpoint_bounds (s : Step) (ss : List Step) {p : Nat} (hp : 0 < p) :
    total (s :: ss) * (p - 1) < endpoint p (s :: ss) ∧
      endpoint p (s :: ss) < total (s :: ss) * p := by
  have eqn := endpoint_add_deficit (s :: ss) hp
  have small := deficit_lt_total (s :: ss)
  have positive : 0 < deficit (s :: ss) := Nat.add_pos_left (total_pos ss) _
  have expand : total (s :: ss) * p = total (s :: ss) * (p - 1) + total (s :: ss) := by
    conv => lhs; rw [show p = (p - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

theorem recover_start (s : Step) (ss : List Step) {p : Nat} (hp : 0 < p) :
    endpoint p (s :: ss) / total (s :: ss) + 1 = p := by
  obtain ⟨lo,hi⟩ := endpoint_bounds s ss hp
  have q : endpoint p (s :: ss) / total (s :: ss) = p - 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa [Nat.mul_comm] using Nat.le_of_lt lo
    · simpa [show p - 1 + 1 = p by omega, Nat.mul_comm] using hi
  omega

theorem total_eq_scale_mul_sideProduct (ss : List Step) :
    total ss = scale ss * sideProduct ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [total, sideProduct, scale, factor, ih]
    ac_rfl

/-- For fixed start, endpoint and binary jumps, all branching cofactor
products occur in this explicit finite integer interval. -/
theorem sideProduct_interval (s : Step) (ss : List Step) {p : Nat} (hp : 1 < p) :
    let path := s :: ss
    endpoint p path / (scale path * p) + 1 ≤ sideProduct path ∧
      sideProduct path ≤ (endpoint p path - 1) / (scale path * (p - 1)) := by
  dsimp only
  let path := s :: ss
  have hs : 0 < scale path := by
    rw [scale_eq_pow_width]
    exact Nat.two_pow_pos _
  have hsp := Nat.mul_pos hs (show 0 < p by omega)
  have hsm := Nat.mul_pos hs (show 0 < p - 1 by omega)
  obtain ⟨lo,hi⟩ := endpoint_bounds s ss (show 0 < p by omega)
  change total path * (p - 1) < endpoint p path at lo
  change endpoint p path < total path * p at hi
  rw [total_eq_scale_mul_sideProduct] at lo hi
  have lo' : sideProduct path * (scale path * (p - 1)) < endpoint p path := by
    calc
      _ = (scale path * sideProduct path) * (p - 1) := by ac_rfl
      _ < _ := lo
  have hi' : endpoint p path < sideProduct path * (scale path * p) := by
    calc
      _ < (scale path * sideProduct path) * p := hi
      _ = _ := by ac_rfl
  refine ⟨(Nat.div_lt_iff_lt_mul hsp).2 hi', (Nat.le_div_iff_mul_le hsm).2 ?_⟩
  change sideProduct path * (scale path * (p - 1)) ≤ endpoint p path - 1
  omega


/-- For the three-edge support below the level-18 seed 146198757377,
the observed endpoint and binary width determine the product of all side
children, even without the intermediate vertices or their order. -/
theorem level18_seed_sideProduct (s : Step) (ss : List Step)
    (hE : endpoint 183593 (s :: ss) = 146198757377)
    (hScale : scale (s :: ss) = 32) :
    sideProduct (s :: ss) = 24885 := by
  have bounds := sideProduct_interval s ss (p := 183593) (by decide)
  dsimp only at bounds
  rw [hE, hScale] at bounds
  change 24885 ≤ sideProduct (s :: ss) ∧ sideProduct (s :: ss) ≤ 24885 at bounds
  exact Nat.le_antisymm bounds.2 bounds.1

/-- The recorded multipliers 40, 42 and 474 give an actual path satisfying
the hypotheses above. Each jump is written as the exponent of two minus one. -/
theorem level18_seed_realization :
    let path : List Step := [⟨2,4⟩, ⟨0,20⟩, ⟨0,236⟩]
    endpoint 183593 path = 146198757377 ∧ scale path = 32 ∧
      sideProduct path = 24885 := by decide

end BranchMultiplierInterval
