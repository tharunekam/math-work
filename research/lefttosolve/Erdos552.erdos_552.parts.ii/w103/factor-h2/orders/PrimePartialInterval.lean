import PrimePartialShell

/-! The possible orders for a fixed prime form an entire interval. -/
namespace Ramsey552.PrimePartialInterval
open Ramsey552.RegularOrders Ramsey552.PrimePartialCoordinates

theorem interval {k n p : Nat} (two : 2≤k) (even : k%2=0) (odd : p%2=1)
    (prime : PrimeRuler.PrimeDivisor p)
    (labels : ∀ t, (room : k<t) → t<p → ∃ L : Fin t→Fin p,
      (∀i j,L i=L j → i=j) ∧ (∀i,(L i).val≠0) ∧ Pairs room L)
    (lo : (k+1)*p≤n) (hi : n≤p*p) : ExistsAt k n := by
  have pos : 0<p := by omega
  have room : k<n/p := (Nat.le_div_iff_mul_le pos).mpr lo
  have cap : n/p≤p := by
    have h := Nat.div_le_div_right (c:=p) hi
    simpa only [Nat.mul_div_cancel _ pos] using h
  have block : n/p*p+n%p=n := by simpa only [Nat.mul_comm p] using Nat.div_add_mod n p
  by_cases full : n%p=0
  · have order : n/p*p=n := by omega
    exact order ▸ PrimeFiberOrders.possible even room cap prime
  · have strict : n/p<p := by
      apply Nat.lt_of_le_of_ne cap
      intro e
      rw [e] at block
      omega
    obtain ⟨L,inj,nz,pairs⟩ := labels (n/p) room strict
    exact block ▸ PrimePartialShell.possible_of_labeling two even room pos odd prime
      (Nat.le_of_lt (Nat.mod_lt _ pos)) L inj nz pairs

#print axioms interval
end Ramsey552.PrimePartialInterval
