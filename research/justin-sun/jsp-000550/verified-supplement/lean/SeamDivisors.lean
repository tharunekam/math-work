import Transport

namespace JSP550Seams
open Finset JSP550Transport

/-- A term outside the block that divides its LCM divides the LCM of all
positive distances up to H, if H bounds the distance to the far endpoint. -/
theorem before {u n k H : ℕ} (hk : 0 < k) (hu : u ≤ n)
    (hH : n+k ≤ u+H) (h : u ∣ lcmInterval n k) : u ∣ lcmInterval 0 H := by
  have hHpos : 0 < H := by omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  obtain ⟨x,hx,hx',hxq⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp (hpe.trans h)
  apply (primePower_dvd_interval_iff 0 H p e hHpos hp).mpr
  exact ⟨x-u, by omega, by omega, Nat.dvd_sub hxq hpe⟩

theorem afterTerm {v n k H : ℕ} (hk : 0 < k) (hv : n+k < v)
    (hH : v ≤ n+1+H) (h : v ∣ lcmInterval n k) : v ∣ lcmInterval 0 H := by
  have hHpos : 0 < H := by omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  obtain ⟨x,hx,hx',hxq⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp (hpe.trans h)
  apply (primePower_dvd_interval_iff 0 H p e hHpos hp).mpr
  exact ⟨v-x, by omega, by omega, Nat.dvd_sub hpe hxq⟩

theorem disjoint_seams {n m k H : ℕ} (hk : 0 < k) (hsep : n+k ≤ m)
    (hH : m ≤ n+H) (h : lcmInterval n k = lcmInterval m k) :
    n+k ∣ lcmInterval 0 H ∧ m+1 ∣ lcmInterval 0 H := by
  constructor
  · apply before (n:=m) (k:=k) hk hsep (by omega)
    rw [←h]
    exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr (show n < n+k ∧ n+k ≤ n+k by omega))
  · apply afterTerm (n:=n) (k:=k) hk (by omega) (by omega)
    rw [h]
    exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr (show m < m+1 ∧ m+1 ≤ m+k by omega))

theorem overlap_seams {n m k : ℕ} (hshift : n < m) (hov : m < n+k)
    (h : lcmInterval n k = lcmInterval m k) :
    m ∣ lcmInterval 0 k ∧ n+k+1 ∣ lcmInterval 0 k := by
  have hk : 0 < k := by omega
  constructor
  · apply before (n:=m) (k:=k) hk (by omega) (by omega)
    rw [←h]
    exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr (show n < m ∧ m ≤ n+k by omega))
  · apply afterTerm (n:=n) (k:=k) hk (by omega) (by omega)
    rw [h]
    exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr (show m < n+k+1 ∧ n+k+1 ≤ m+k by omega))

#print axioms disjoint_seams
#print axioms overlap_seams
end JSP550Seams
