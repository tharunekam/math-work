import TriangleEvaluator

noncomputable section
open scoped BigOperators
namespace WastlundQueueOccupationRow

/-- The discounted rate when r+1 particles are alive. -/
def rate (nu : ℕ) (t : ℂ) (r : ℕ) : ℂ :=
  (nu:ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*t

/-- Finite backward substitution through the positive-population states. -/
def descend (nu : ℕ) (t : ℂ) (e : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | length+1, r => (e r+((r:ℂ)+1+1)*descend nu t e length (r+1))/rate nu t r

def occupations (n nu : ℕ) (t : ℂ) (e : ℕ → ℂ) (r : ℕ) : ℂ :=
  descend nu t e (n-r) r

theorem outside {n r : ℕ} (hr : n ≤ r) (nu : ℕ) (t : ℂ) (e : ℕ → ℂ) :
    occupations n nu t e r = 0 := by
  simp [occupations, Nat.sub_eq_zero_of_le hr, descend]

theorem flow {n r : ℕ} (hr : r < n) (nu : ℕ) (t : ℂ) (e : ℕ → ℂ)
    (h : rate nu t r ≠ 0) :
    rate nu t r * occupations n nu t e r =
      e r+((r:ℂ)+1+1)*occupations n nu t e (r+1) := by
  unfold occupations
  have hd : n-r = (n-(r+1))+1 := by omega
  rw [hd, descend, mul_comm (rate nu t r), div_mul_cancel₀ _ h]

/-- Absorption at zero has incoming flux u₀ at all horizon rates, including zero. -/
def endpoint (nu : ℕ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => u 0
  | r+1 => (nu:ℂ)*u r

def price (n k i : ℕ) (z : ℂ) : ℂ := z / ((n-k+i:ℕ):ℂ)

/-- The equality of this queue rate with the original nonzero pivot uses only
the reindexing j=i-(r+1). -/
theorem pivotOnDisk {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hr : r < i) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-i) (price n k i z) r ≠ 0 := by
  let j := i-(r+1)
  have hj : j < i := by dsimp [j]; omega
  have h₁ : m-j = m-i+(r+1) := by dsimp [j]; omega
  have h₂ : i-j=r+1 := by dsimp [j]; omega
  have hp := WastlundTriangleEvaluator.rec_denom_ne_zero hk hm hn hi hj hz
  rw [h₁,h₂,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hp
  have hh : ((n-k+i : ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  intro he
  apply hp
  change ((m-i:ℕ):ℂ)+((r:ℂ)+1)-((r:ℂ)+1)*(z/((n-k+i:ℕ):ℂ))=0 at he
  field_simp [hh] at he
  linear_combination he

/-- Actual endpoint transforms, recursively from the single empty initial state. -/
def stages (m n k : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun r => if r = 0 then 1 else 0
  | i+1 => endpoint (m-(i+1))
      (occupations (i+1) (m-(i+1)) (price n k (i+1) z) (stages m n k z i))

def unscaled (m n k : ℕ) (z : ℂ) (i : ℕ) : ℕ → ℂ :=
  occupations i (m-i) (price n k i z) (stages m n k z (i-1))

theorem stageFlow {m n k i r : ℕ} {z : ℂ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hr : r < i) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    rate (m-i) (price n k i z) r * unscaled m n k z i r =
      stages m n k z (i-1) r + ((r:ℂ)+1+1) * unscaled m n k z i (r+1) :=
  flow hr _ _ _ (pivotOnDisk hk hm hn hi hr hz)

end WastlundQueueOccupationRow
