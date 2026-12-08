import CubicBlockOrbit
import CubicRuns

namespace E138Regularity.Straightening
open Finset

/-- The terminal signed index can be cut by *any* inherited ordinary
parent support, including one that does not meet an endpoint. -/
theorem inherited_support_piece (L r W b v : ℕ) (x d n p lo hi : ℤ) :
    let S := (range W).filter (fun j : ℕ => v+r*(j+W*b) < L ∧
      n*p+lo ≤ x+(j:ℤ)*d ∧ x+(j:ℤ)*d ≤ n*p+hi)
    S = ∅ ∨ ∃ u z, u ≤ z ∧ z < W ∧ S = Icc u z := by
  classical
  intro S
  let T := (range W).filter (fun j : ℕ => v+r*(j+W*b) < L ∧
    n*p+1 ≤ (x-lo+1)+(j:ℤ)*d ∧ (x-lo+1)+(j:ℤ)*d ≤ n*p+(hi-lo+1))
  have eq : S = T := by
    ext j
    simp only [S, T, mem_filter]
    omega
  rw [eq]
  exact supported_piece L r W b v (x-lo+1) d n p (hi-lo+1)

/-- The three actual signed lifts are disjoint on every inherited
interval between zero and the previous prime. -/
theorem inherited_unique_lift {p lo hi x d Q j : ℤ} (primeSize : 0 < p)
    (lo0 : 0 ≤ lo) (hip : hi < p) (root : 0 ≤ x ∧ x < p)
    (index : 0 ≤ j ∧ j ≤ Q) (short : |d|*(Q+1) ≤ p) :
    lo ≤ (x+j*d)%p ∧ (x+j*d)%p ≤ hi ↔
      ∃! n : ℤ, -1 ≤ n ∧ n ≤ 1 ∧ lo ≤ x+j*d-n*p ∧ x+j*d-n*p ≤ hi := by
  have rem {v n : ℤ} (low : 0 ≤ v-n*p) (high : v-n*p < p) : v%p = v-n*p := by
    calc
      v%p = ((v-n*p)+n*p)%p := congrArg (fun w : ℤ => w%p) (by ring)
      _ = (v-n*p)%p := Int.add_mul_emod_self_right _ _ _
      _ = v-n*p := Int.emod_eq_of_lt low high
  constructor
  · intro valid
    obtain ⟨n, lower, upper, low, high⟩ := three_lifts primeSize root index short
    have represent := rem low high
    refine ⟨n, ⟨lower, upper, represent ▸ valid⟩, ?_⟩
    rintro k ⟨_, _, kl, kh⟩
    have same := rem (lo0.trans kl) (kh.trans_lt hip)
    exact mul_right_cancel₀ primeSize.ne' (by omega : k*p = n*p)
  · rintro ⟨n, ⟨_, _, low, high⟩, _⟩
    rw [rem (lo0.trans low) (high.trans_lt hip)]
    exact ⟨low, high⟩

/-- An arbitrary nonzero terminal cyclic step has a complete unique
coordinate partition with at most 6√L+6 candidate signed pieces. -/
theorem terminal_grid_rectification {p L : ℕ} (prime : p.Prime) (pos : 0 < L)
    (fit : L ≤ p) (c : ℕ) (cpos : 0 < c ∧ c < p) :
    let W := Nat.sqrt L
    ∃ r : ℕ, 0 < r ∧ r ≤ W ∧ ∃ t d : ℤ, d ≠ 0 ∧
      (r:ℤ)*c = t*p+d ∧ |d|*((W:ℤ)+1) ≤ p ∧
      3*(((L-1)/(r*W)+1)*r) ≤ 6*W+6 ∧
      ∀ j < L, ∃! z : ℕ × ℕ × ℕ, z.1 < (L-1)/(r*W)+1 ∧
        z.2.1 < r ∧ z.2.2 < W ∧ j = z.2.1+r*(z.2.2+W*z.1) := by
  intro W
  have wp : 0 < W := Nat.sqrt_pos.mpr pos
  have sized : L < (W+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self W)
  obtain ⟨r, rp, rwid, t, d, eqn, short⟩ := short_residue c p W prime.pos wp
  have small := rwid.trans_lt ((Nat.sqrt_le_sqrt fit).trans_lt (Nat.sqrt_lt_self prime.one_lt))
  have nz := residue_ne_zero prime ⟨rp, small⟩ cpos eqn
  have bound := blocks_card_bound wp rwid sized
  exact ⟨r, rp, rwid, t, d, nz, eqn, short, by omega,
    fun _ hj => block_coordinates rp wp hj⟩

end E138Regularity.Straightening
