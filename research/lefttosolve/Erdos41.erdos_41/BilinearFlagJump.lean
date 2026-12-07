module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.BilinearFlagJump

/-- The dimension of the common kernel of r quotient maps is at least
m-rd. If every nonzero element there would force an impossible injection,
rank-nullity gives the uniform jump used below. -/
theorem kernel_forces_jump {m r d k oldDim : Nat}
    (lower : m ≤ k + r*d) (tooLarge : oldDim < m+r)
    (inject : 0<k → m+r ≤ oldDim) : m ≤ r*d := by
  have zero : k=0 := by
    by_cases h : 0<k
    · exact False.elim ((Nat.not_le_of_gt tooLarge) (inject h))
    · omega
  omega

/-- A terminal interval on which the excess is bounded by C cannot
start after (C+1)^2. Only dimensions within that interval are used. -/
theorem terminal_window {m C : Nat} (w : Nat → Nat)
    (lower : m ≤ w m)
    (band : ∀ i, m ≤ i → i ≤ m+C+1 → w i ≤ i+C)
    (jump : ∀ r, r ≤ C+1 → w m < m+r → m ≤ r*(w (m+r)-w m)) :
    m ≤ (C+1)*(C+1) := by
  let r := w m-m+1
  have h0 := band m (Nat.le_refl _) (by omega)
  have rle : r ≤ C+1 := by dsimp [r]; omega
  have rid : m+r=w m+1 := by dsimp [r]; omega
  have h1 := band (m+r) (by omega) (by omega)
  have inc : w (m+r)-w m ≤ C+1 := by omega
  exact Nat.le_trans (jump r rle (by omega)) (Nat.mul_le_mul rle inc)

/-- Uniform finite horizon. -/
theorem finite_horizon {N C : Nat} (w : Nat → Nat)
    (lower : ∀ i, i ≤ N → i ≤ w i)
    (bound : ∀ i, i ≤ N → w i ≤ i+C)
    (jump : ∀ i r, i+r ≤ N → w i < i+r → i ≤ r*(w (i+r)-w i)) :
    N ≤ (C+1)*(C+2) := by
  by_cases short : N ≤ C+1
  · calc
      N ≤ C+1 := short
      _ = (C+1)*1 := (Nat.mul_one _).symm
      _ ≤ (C+1)*(C+2) := Nat.mul_le_mul_left _ (by omega)
  · let m := N-(C+1)
    have eq : N=m+(C+1) := by dsimp [m]; omega
    have h := terminal_window (m:=m) (C:=C) w (lower m (by omega))
      (fun i _ last => bound i (by omega))
      (fun r last large => jump m r (by omega) large)
    rw [show C+2=(C+1)+1 by omega,Nat.mul_succ]
    omega

end Erdos41.BilinearFlagJump
