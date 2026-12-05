import UniformSpacingBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Summing the triangular bound on the number of short gaps. -/

namespace W91.SingerTriangularBlocks

open scoped BigOperators

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+(n+1)

theorem twice_tri (t : ℕ) : 2*tri t=t*(t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 2*(tri t+(t+1))=(t+1)*(t+1+1)
    nlinarith only [ih]

def mass (f : ℕ → ℕ) (m : ℕ) := ∑ h ∈ Finset.range (m+1), f h

private theorem extension (f : ℕ → ℕ) (t u : ℕ)
    (hc : ∀ h≤tri t+u, 2*h≤f h*(f h+1)) :
    mass f (tri t)+u*(t+1) ≤ mass f (tri t+u) := by
  have bound (j : ℕ) (hj : j<u) : t+1≤f (tri t+1+j) := by
    have hh := hc (tri t+1+j) (by omega)
    have ht := twice_tri t
    by_contra! he
    have hp := Nat.mul_le_mul (show f (tri t+1+j)≤t by omega)
      (show f (tri t+1+j)+1≤t+1 by omega)
    omega
  have hs : u*(t+1) ≤ ∑ j ∈ Finset.range u, f (tri t+1+j) := calc
    _ = ∑ _j ∈ Finset.range u, (t+1) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => bound j (Finset.mem_range.mp hj)
  unfold mass
  rw [show tri t+u+1=(tri t+1)+u by omega,Finset.sum_range_add]
  exact Nat.add_le_add_left hs _

private theorem complete_blocks (f : ℕ → ℕ) (t : ℕ)
    (hc : ∀ h≤tri t, 2*h≤f h*(f h+1)) :
    t*(t+1)*(2*t+1) ≤ 6*mass f (tri t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : tri (t+1)=tri t+(t+1) := rfl
    have hbase := ih (fun n hn => hc n (by rw [he]; omega))
    have htail := extension f t (t+1) (fun n hn => hc n (by rwa [he]))
    rw [he]
    nlinarith only [hbase,htail]

/-- The first t complete blocks contribute ∑_{j=1}^t j²; the next u entries
contribute at least (t+1)u. The factor six removes all division. -/
theorem sum_blocks (f : ℕ → ℕ) (t u : ℕ)
    (hc : ∀ h≤tri t+u, 2*h≤f h*(f h+1)) :
    t*(t+1)*(2*t+1)+6*(t+1)*u ≤ 6*mass f (tri t+u) := by
  have hb := complete_blocks f t (fun n hn => hc n (by omega))
  have hu := extension f t u hc
  nlinarith only [hb,hu]

theorem decompose (m : ℕ) : ∃ t u, m=tri t+u ∧ u≤t := by
  induction m with
  | zero => exact ⟨0,0,rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨t,u,he,hu⟩ := ih
    by_cases hf : u=t
    · refine ⟨t+1,0,?_,Nat.zero_le _⟩
      change m+1=tri t+(t+1)+0
      omega
    · exact ⟨t,u+1,by omega,by omega⟩

/-- The exact polynomial interpolation in UniformSpacingBridge gives a
strict numerical margin on every half-order up to 5,000,000. -/
theorem finite_margin (f : ℕ → ℕ) (m : ℕ) (hl : 2≤m) (hh : m≤5000000)
    (hc : ∀ h≤m, 2*h≤f h*(f h+1)) :
    (2*m)^2+5002*(2*m) < 10000*mass f m := by
  by_cases hm : m=2
  · subst m
    have hs : 18 ≤ 6*mass f 2 := sum_blocks f 1 1 hc
    omega
  obtain ⟨t,u,he,hu⟩ := decompose m
  have htt := twice_tri t
  have ht : 2≤t := by
    by_contra! bad
    rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
    · change m=0+u at he
      omega
    · change m=1+u at he
      omega
  have hm₂ : 2*m=t*(t+1)+2*u := by omega
  have ht' : t≤3329 := by
    by_contra! bad
    have hb := Nat.mul_le_mul (show 3330≤t by omega) (show 3331≤t+1 by omega)
    omega
  have hc' := sum_blocks f t u (fun n hn => hc n (by rwa [he]))
  rw [← he] at hc'
  have hb : (t:ℤ)*(t+1)*(2*t+1)+6*(t+1)*u ≤ 6*(mass f m:ℤ) := by exact_mod_cast hc'
  have hz : 2*(m:ℤ)=(t:ℤ)*(t+1)+2*u := by exact_mod_cast hm₂
  have hpos := W91.UniformSpacingBridge.block_positive (t := (t:ℤ)) (s := (u:ℤ))
    (by exact_mod_cast ht) (by exact_mod_cast ht') (Int.natCast_nonneg _)
    (by exact_mod_cast (show u≤t+1 by omega))
  dsimp only [W91.UniformSpacingBridge.margin] at hpos
  rw [← hz] at hpos
  have hfinal : (2*(m:ℤ))^2+5002*(2*m) < 10000*(mass f m:ℤ) := by
    nlinarith only [hpos,hb]
  exact_mod_cast hfinal

end W91.SingerTriangularBlocks
