import RamseyNativeTwinFive
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77AdaptiveTwins

/-- Integral growth gap between a C5 power and the quadratic twin-tree budget. -/
theorem five_packet_bound (m b d : ℕ) (packet : 2^b*4^d≤5^d) :
    2^(b*(m/d))*4^m≤5^m :=by
  let u:=m/d
  let z:=m%d
  have split : d*u+z=m:=by
    rw [Nat.add_comm]
    exact Nat.mod_add_div m d
  calc
    2^(b*u)*4^m = (2^b*4^d)^u*4^z :=by
      conv_lhs => rw [←split,pow_add]
      rw [mul_pow,←pow_mul,←pow_mul]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ (5^d)^u*5^z:=Nat.mul_le_mul (Nat.pow_le_pow_left packet _) (Nat.pow_le_pow_left (by decide) _)
    _ = 5^m:=by rw [←pow_mul,←pow_add,split]

private theorem diagonal_mono {a b : ℕ} (h : a≤b) :
    SimpleGraph.diagonalRamsey a≤SimpleGraph.diagonalRamsey b :=by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨G,red,blue⟩:=Erdos77Bounds.exists_ramseyFree_of_lt gt
  rcases Erdos77Bounds.classicalRamsey_attained b b G with bad|bad
  · exact bad.not_cliqueFree (red.mono h)
  · exact bad.not_cliqueFree (blue.mono h)

/-- This comparison works at every k, for seeds that may depend on k.
The arithmetic packet can be selected independently of both the graph and k. -/
theorem all_indices_seed_gap (n k b d : ℕ) (hk : 2≤k) (packet : 2^b*4^d≤5^d)
    (small : 4*n<2^(b*(Nat.log 2 (k-1)/d))) (T : ℕ→Tree) (G : ℕ→ℕ→Bool)
    (red : GlobalCap n T G true (k-1)) (blue : GlobalCap n T G false (k-1)) :
    sumN n (fun i=>leaves (T i))+1<SimpleGraph.diagonalRamsey k :=by
  let m:=Nat.log 2 (k-1)
  let p:=2^m
  have low : p≤k-1:=Nat.pow_log_le_self 2 (by omega)
  have high : k-1<2*p:=by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) (k-1)
    simpa only [m,p,pow_succ,Nat.mul_comm] using z
  have pair : p*p=4^m:=by
    change (2:ℕ)^m*2^m=4^m
    rw [←mul_pow]
    exact congrArg (fun x : ℕ=>x^m) (by decide : 2*2=4)
  have sq : (k-1)*(k-1)≤4*4^m :=by
    calc
      _ ≤ (2*p)*(2*p) :=Nat.mul_le_mul high.le high.le
      _ = 4*(p*p) :=by ring
      _ = _ :=by rw [pair]
  have order:=finite_seed_order n T G _ _ red blue
  have upper : sumN n (fun i=>leaves (T i))≤(4*n)*4^m :=by
    calc
      _ ≤ n*((k-1)*(k-1)) :=order
      _ ≤ n*(4*4^m) :=Nat.mul_le_mul_left _ sq
      _ = _ :=by ac_rfl
  have better : (4*n)*4^m<5^m :=
    (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))).trans_le (five_packet_bound m b d packet)
  have atIndex : 5^m<SimpleGraph.diagonalRamsey k :=
    (five_pow_lt_classicalRamsey m).trans_le (diagonal_mono (by change p+1≤k;omega))
  omega

/-- In particular all seed sizes up to (k−1)^(1/4)/8 fail at *every*
threshold k≥2, without using a probabilistic estimate on the Ramsey number. -/
theorem fourth_power_seed_gap (n k : ℕ) (hk : 2≤k) (small : (8*n)^4≤k-1)
    (T : ℕ→Tree) (G : ℕ→ℕ→Bool)
    (red : GlobalCap n T G true (k-1)) (blue : GlobalCap n T G false (k-1)) :
    sumN n (fun i=>leaves (T i))+1<SimpleGraph.diagonalRamsey k :=by
  let m:=Nat.log 2 (k-1)
  let j:=m/4
  have high : k-1<2^(m+1):=Nat.lt_pow_succ_log_self (by decide) _
  have next : m+1≤(j+1)*4:=by dsimp only [j];omega
  have range : k-1<((2:ℕ)^(j+1))^4:=by
    rw [←pow_mul]
    exact high.trans_le (Nat.pow_le_pow_right (by decide) next)
  have size : 8*n<2^(j+1):=by
    by_contra! le
    have h:=Nat.pow_le_pow_left le 4
    omega
  rw [pow_succ] at size
  apply all_indices_seed_gap n k 1 4 hk (by decide) _ T G red blue
  change 4*n<2^(1*j)
  rw [one_mul]
  omega

/-- Any forest that actually reaches the critical order must already
have at least the critical order divided by its two tree clique budgets. -/
theorem critical_seed_mass (n k : ℕ) (T : ℕ→Tree) (G : ℕ→ℕ→Bool)
    (red : GlobalCap n T G true (k-1)) (blue : GlobalCap n T G false (k-1))
    (reaches : SimpleGraph.diagonalRamsey k-1≤sumN n (fun i=>leaves (T i))) :
    SimpleGraph.diagonalRamsey k≤n*((k-1)*(k-1))+1 :=by
  have bound:=finite_seed_order n T G _ _ red blue
  omega

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.five_packet_bound
#print axioms Erdos77AdaptiveTwins.all_indices_seed_gap
#print axioms Erdos77AdaptiveTwins.fourth_power_seed_gap
#print axioms Erdos77AdaptiveTwins.critical_seed_mass
