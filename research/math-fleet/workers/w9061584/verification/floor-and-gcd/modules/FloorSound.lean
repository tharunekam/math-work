import W9061584.FloorCacheSound
import W9061584.SmallSound
import SortedBounds

namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

def floorPrimes (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => floorPrimes i m ++ [primeAt (i+m)]

theorem floorPair_eq (i m : ℕ) :
    floorPair i m = ((floorPrimes i m).prod,
      ((floorPrimes i m).map (fun b => b-1)).prod) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [floorPair,floorPrimes,ih]

theorem floorPrimes_cons (i m : ℕ) :
    floorPrimes i (m+1) = primeAt i :: floorPrimes (i+1) m := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    change floorPrimes i (m+1) ++ [primeAt (i+(m+1))] =
      primeAt i :: (floorPrimes (i+1) m ++ [primeAt (i+1+m)])
    rw [ih,show i+(m+1)=i+1+m by omega]
    rfl

def window (i m : ℕ) : Prop := ∀ k < m, 2 ≤ primeAt (i+k)

theorem floorPrimes_positive {i m : ℕ} (hw : window i m) :
    0 < ((floorPrimes i m).map (fun b => b-1)).prod := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    have hh := hw m (by omega)
    have hs := ih (fun k hk => hw k (by omega))
    simpa [floorPrimes] using Nat.mul_pos hs (show 0 < primeAt (i+m)-1 by omega)

theorem floorPrimes_mono (table : ∀ p, p.Prime → PrimeBarrier p) {ps : List ℕ}
    (sorted : ps.Pairwise (· < ·)) (prime : ∀ p ∈ ps, Nat.Prime p) {i : ℕ}
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) (floorPrimes i ps.length) ps := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons p ps ih =>
    have hsp := List.pairwise_cons.mp sorted
    have hbase : 2 ≤ primeAt i := by simpa using hw 0 (by simp)
    have hout := table p (prime p (by simp)) i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hbase
    rw [List.length_cons,floorPrimes_cons]
    refine .cons ⟨by omega,hout.2⟩ (ih hsp.2 (fun q hq => prime q (by simp [hq])) ?_ ?_)
    · intro k hk q hq
      by_cases e : k=i
      · subst k; exact lt_of_le_of_lt hout.2 (hsp.1 q hq)
      · exact before k (by omega) q (by simp [hq])
    · intro k hk
      have := hw (k+1) (by simpa using hk)
      rwa [show i+(k+1)=i+1+k by omega] at this

theorem viable_of_rest (table : ∀ p, p.Prime → PrimeBarrier p) {n a i : ℕ}
    {ps : List ℕ} (h : Rest n a ps) (P : Problem n)
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    viable a (sigma 1 a) i ps.length = true := by
  have hf := floorPrimes_mono table h.sorted h.prime before hw
  have hx := h.excludes_floor P (floorPrimes_positive hw) hf
  unfold viable
  rw [fastFloor_eq, floorPair_eq]
  apply decide_eq_true
  change a*(floorPrimes i ps.length).prod < LIMIT ∧
    2*a*((floorPrimes i ps.length).map (fun b => b-1)).prod <
      sigma 1 a*(floorPrimes i ps.length).prod
  constructor
  · by_contra! hc; exact hx (Or.inl hc)
  · by_contra! hc; exact hx (Or.inr hc)

end W9061584.Search
