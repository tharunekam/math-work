import MathFleet.W406.GlobalHorizonBounds
import MathFleet.W406.HorizonFreePrice

/-! A charge at a nonempty support bounds the necessary cutoff of an
arbitrary zero-three witness for TheBarLab's registered recurrence. -/
open Finset
namespace MathFleet.W406.ForcedForest
open MathFleet.W114

theorem price_forces_cutoff {b D z H e k q : ℕ} {X U : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b 0 D X z H e cost rate)
    (hk : 1 ≤ k) (subset : U ∈ X.powerset) (used : U.Nonempty)
    (equation : 2^k * 3^0 * (∏ f∈U,f) = q+1) (prime : q.Prime)
    (large : 1 - ((D:ℚ)/(3^(0+1)*(∏ f∈X,f):ℕ))/2 ≤ 2/((q:ℚ)-1)) : q < z := by
  by_contra! low
  have charge := MathFleet.W406.ForcedPrice.horizonFree row hk
    (show 0 ≤ 0 by decide) subset equation low prime (Or.inr used)
  simp only [Nat.cast_zero,zero_mul,zero_add] at charge
  have tail := tail_nonnegative row
  obtain ⟨_,lowH,_,_,floors,_,_,_,budget⟩ := row
  have hH : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  have hF : 0 ≤ 2 / ((H:ℚ)-1) := div_nonneg (by norm_num) (sub_pos.mpr hH).le
  have full : (∑ f∈U,cost f) ≤ ∑ f∈X,cost f :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp subset)
      (fun f member _ => hF.trans (floors f member))
  have base : (0:ℚ) ≤ 1 / (max 2097153 (min H (6*z-1)) : ℕ) := by positivity
  have eps : (0:ℚ) ≤ 1/(2:ℚ)^100 := by positivity
  simp only [Nat.cast_zero,zero_mul,zero_add] at budget
  linarith only [large,charge,full,base,tail,budget,eps]

theorem forced_by_integer_gap {b D z H e k q : ℕ} {X U : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b 0 D X z H e cost rate)
    (hk : 1 ≤ k) (subset : U ∈ X.powerset) (used : U.Nonempty)
    (equation : 2^k * 3^0 * (∏ f∈U,f) = q+1) (prime : q.Prime)
    (live : D < 6*(∏ f∈X,f))
    (bound : (q-1)*(6*(∏ f∈X,f)-D) ≤ 2*(6*(∏ f∈X,f))) : q < z := by
  let B : ℕ := 6*(∏ f∈X,f)
  let K : ℕ := 3^(0+1)*(∏ f∈X,f)
  have twice : B=2*K := by dsimp only [B,K]; ring
  have ltB : D < B := live
  have kpos : 0 < K := by omega
  have bpos : (0:ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have kp : (0:ℚ) < K := by exact_mod_cast kpos
  have factor : (B:ℚ)=2*(K:ℚ) := by exact_mod_cast twice
  have qpos : (1:ℚ) < q := by exact_mod_cast prime.one_lt
  have integral : (q-1)*(B-D) ≤ 2*B := bound
  have lifted : (((q-1)*(B-D):ℕ):ℚ) ≤ ((2*B:ℕ):ℚ) := by exact_mod_cast integral
  simp only [Nat.cast_mul,Nat.cast_sub prime.one_lt.le,
    Nat.cast_sub ltB.le,Nat.cast_one,Nat.cast_ofNat] at lifted
  apply price_forces_cutoff row hk subset used equation prime
  change 1-((D:ℚ)/(K:ℚ))/2 ≤ 2/((q:ℚ)-1)
  apply (le_div_iff₀ (sub_pos.mpr qpos)).2
  apply (mul_le_mul_iff_left₀ bpos).mp
  calc
    (B:ℚ)*((1-(D:ℚ)/K/2)*((q:ℚ)-1)) = ((q:ℚ)-1)*(B-D) := by
      rw [factor]
      field_simp [ne_of_gt kp] <;> ring
    _ ≤ B*2 := by linarith only [lifted]

/-- The finite integer test forces this exact registered child in every
derivation of the nonterminal parent, independently of its chosen prices. -/
theorem derives_forced_child {l b D k q : ℕ} {X U : Finset ℕ}
    (parent : Derives (l+1) b 0 D X)
    (hk : 1 ≤ k) (subset : U ∈ X.powerset) (used : U.Nonempty)
    (equation : 2^k * 3^0 * (∏ f∈U,f) = q+1) (prime : q.Prime)
    (above : b < q) (allowed : q ∉ ({23,137,547} : Finset ℕ))
    (live : D < 6*(∏ f∈X,f))
    (bound : (q-1)*(6*(∏ f∈X,f)-D) ≤ 2*(6*(∏ f∈X,f))) :
    Derives l q 0 (D*2^k) (insert q (X \ U)) := by
  change Row (Derives l) b 0 D X at parent
  rcases parent with terminal | ⟨z,H,e,cost,rate,bounds,edges⟩
  · exfalso
    apply (Nat.not_le_of_gt live)
    calc
      6*(∏ f∈X,f) = 2*(3^(0+1)*(∏ f∈X,f)) := by ring
      _ ≤ D := terminal
  · have hz := forced_by_integer_gap bounds hk subset used equation prime live bound
    have prodPos : 0 < 3^0*(∏ f∈U,f) := by
      by_contra! low
      have zero : 3^0*(∏ f∈U,f) = 0 := by omega
      rw [Nat.mul_assoc,zero,Nat.mul_zero] at equation
      omega
    have power : 2^k ≤ z+1 := calc
      2^k ≤ 2^k*(3^0*(∏ f∈U,f)) := Nat.le_mul_of_pos_right _ prodPos
      _ = q+1 := by simpa only [Nat.mul_assoc] using equation
      _ ≤ z+1 := by omega
    let ki : Fin ((z+1).log2+1) :=
      ⟨k,Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 power)⟩
    let ji : Fin (0+1) := 0
    have value : candidate ki.val ji.val U = q := by
      change 2^k*3^0*(∏ f∈U,f)-1=q
      omega
    have child := edges ki ji U subset
    dsimp only at child
    rw [value] at child
    exact child hk above hz prime allowed

end MathFleet.W406.ForcedForest
