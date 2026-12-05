import PrimePowerDropCount
import LindstromProductEndpoint

namespace W91.ShortDyadicShell

open W91.DyadicDropCount W91.ExactDoublingObstruction

noncomputable def shortDrops (Y c : ℕ) : Finset ℕ :=
  (Finset.Ico Y (2*Y^2)).filter fun n => squareSize (2*n)+c < 2*squareSize n

/-- An additional surplus s forces a drop of size c+1 by any dyadic
multiplier satisfying m≤s(2^d s−1). -/
theorem surplus_witness (m s c d : ℕ) (hts : 2 ≤ 2^d*s) (hm : m ≤ s*(2^d*s-1))
    (hsur : m+s+c ≤ squareSize m) :
    ∃ j < d, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m) := by
  have hend : squareSize (2^d*m) < 2^d*(m+s) :=
    W91.LindstromProductEndpoint.product_endpoint_surplus (2^d) m s hts hm
  by_contra! hall
  have iterate (j : ℕ) (hj : j ≤ d) :
      2^j*(m+s)+c ≤ squareSize (2^j*m) := by
    induction j with
    | zero => simpa using hsur
    | succ j ih =>
      have prev := Nat.mul_le_mul_left 2 (ih (by omega))
      have step := hall j (by omega)
      have mul (x : ℕ) : 2^(j+1)*x = 2*(2^j*x) := by rw [pow_succ]; ring
      rw [mul (m+s),mul m]
      omega
  have hit := iterate d le_rfl
  omega

theorem short_witness (a m c : ℕ) (ha : 1 ≤ a)
    (hm : m < 2*2^a) (hsur : m+1+c ≤ squareSize m) :
    ∃ j < a+1, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m) := by
  have hY : 2 ≤ 2^a := (show (2:ℕ)^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
  have he : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ, Nat.mul_comm]
  refine surplus_witness m 1 c (a+1) ?_ ?_ hsur
  · rw [he,Nat.mul_one]
    omega
  · rw [he,Nat.mul_one,Nat.one_mul]
    omega

theorem starts_le_short (a c : ℕ) (ha : 1 ≤ a) :
    (starts (2^a) c).card ≤ (shortDrops (2^a) c).card := by
  classical
  let Y : ℕ := 2^a
  have hw (m : ℕ) (hm : m ∈ starts Y c) :
      ∃ j < a+1, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m) := by
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hm
    exact short_witness a m c ha (Finset.mem_Ico.mp hr).2 hs
  let idx (m : ℕ) := if hm : m ∈ starts Y c then (hw m hm).choose else 0
  have spec (m : ℕ) (hm : m ∈ starts Y c) :
      idx m < a+1 ∧ squareSize (2*(2^(idx m)*m))+c < 2*squareSize (2^(idx m)*m) := by
    simpa only [idx, dif_pos hm] using (hw m hm).choose_spec
  apply Finset.card_le_card_of_injOn (fun m => 2^(idx m)*m)
  · intro m hm
    have hr := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    obtain ⟨hj,hd⟩ := spec m hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hd⟩
    · calc
        Y ≤ m := hr.1
        _ = 1*m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (show 0 < (2:ℕ)^(idx m) by positivity))
    · have hp : (2:ℕ)^(idx m) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
      have hY : 0 < Y := by dsimp [Y]; positivity
      calc
        2^(idx m)*m ≤ 2^a*m := Nat.mul_le_mul_right _ hp
        _ = Y*m := rfl
        _ < Y*(2*Y) := Nat.mul_lt_mul_of_pos_left hr.2 hY
        _ = 2*Y^2 := by ring
  · intro m hm n hn he
    exact orbits_separate (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1) he

theorem covered_le_short (a : ℕ) (ha : 1 ≤ a) :
    (W91.PrimePowerDropCount.covered (2^a)).card ≤ (shortDrops (2^a) 0).card :=
  (Finset.card_le_card (W91.PrimePowerDropCount.covered_subset_starts a ha)).trans (starts_le_short a 0 ha)

end W91.ShortDyadicShell
