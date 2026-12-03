import SmallCaps

namespace A379773

def capPowers (r : ℕ) : List ℕ :=
  ([[4],
    [6,4],
    [7,4,3],
    [8,5,4,3],
    [8,5,4,3,3],
    [9,6,4,3,3,3],
    [9,6,4,4,3,3,3],
    [10,6,5,4,3,3,3,3],
    [10,7,5,4,3,3,3,3,3],
    [11,7,5,4,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3,3],
    [11,7,5,4,4,3,3,3,3,3,3,3,3],
    [12,8,5,5,4,4,3,3,3,3,3,3,3,3],
    [12,8,6,5,4,4,3,3,3,3,3,3,3,3,3],
    [12,8,6,5,4,4,3,3,3,3,3,3,3,3,3,3]] : List (List ℕ))[r-1]!

def capBounds (r : ℕ) : List ℕ := (capPowers r).map (fun t=>2*t+1)

private theorem capPowers_length (r : ℕ) (hlo : 1≤r) (hhi : r≤16) :
    (capPowers r).length=r := by
  have all : ∀ j : Fin 16, (capPowers (j.val+1)).length=j.val+1 := by decide +kernel
  simpa only [show r-1+1=r by omega] using all ⟨r-1,by omega⟩

theorem capBounds_length (r : ℕ) (hlo : 1≤r) (hhi : r≤16) : (capBounds r).length=r := by
  simp [capBounds,capPowers_length r hlo hhi]

private theorem short_power_bound (r j : ℕ) (hl : 1≤r) (hh : r≤16) (hj : j<r) :
    prime r * prime (r+1) < prime j ^ (capPowers r)[j]! := by
  have all : ∀ r j : Fin 16, j.val ≤ r.val →
      shortPrimes[r.val+1]! * shortPrimes[r.val+2]! <
        shortPrimes[j.val]! ^ (capPowers (r.val+1))[j.val]! := by decide +kernel
  have hrow := all ⟨r-1,by omega⟩ ⟨j,by omega⟩ (by dsimp; omega)
  rw [short_prime_table _ (by omega),short_prime_table _ (by omega),short_prime_table _ (by omega)]
  simpa only [show r-1+1=r by omega, show r-1+2=r+1 by omega] using hrow

theorem finite_capped_forall₂ (es : List ℕ) (hc : Capped es) (hl : 1≤es.length)
    (hu : es.length≤16) : List.Forall₂ (·≤·) es (capBounds es.length) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨(capBounds_length _ hl hu).symm,?_⟩
  intro j hj hk
  have hlen := capPowers_length _ hl hu
  have hpow := short_power_bound _ j hl hu hj
  have h := hc ⟨j,hj⟩ _ hpow
  have hidx : j < (capPowers es.length).length := by rwa [hlen]
  simpa [capBounds,List.getElem?_eq_getElem hidx] using h

end A379773
