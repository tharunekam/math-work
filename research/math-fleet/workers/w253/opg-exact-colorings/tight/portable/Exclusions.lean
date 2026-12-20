import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.EricksonBoundary

/-- A small prime that divides the common modulus cannot exclude a marker
when the common congruence has been shifted by two. -/
theorem common_safe {q M d m : Nat} (prime : q.Prime) (div : q ∣ M)
    (offset : Nat.ModEq M (d+2) m) : ¬Nat.ModEq q (d+1) m := by
  intro collision
  have eq12 : Nat.ModEq q 1 2 :=
    Nat.ModEq.add_left_cancel' d (collision.trans (Nat.ModEq.of_dvd div offset).symm)
  by_cases h2 : q=2
  · subst q
    exact (by decide : ¬Nat.ModEq 2 1 2) eq12
  · have qlarge : 2<q := by have := prime.two_le; omega
    have one : 1<q := by omega
    change 1%q=2%q at eq12
    rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt qlarge] at eq12
    omega

theorem forbidden_difference {q d m : Nat} (hlt : d<m) (dvd : q ∣ m-1-d) :
    Nat.ModEq q (d+1) m := by
  have eq : d+1+(m-1-d)=m := by omega
  have r := (Nat.modEq_zero_iff_dvd.mpr dvd).add_left (d+1)
  simpa only [eq,Nat.add_zero] using r.symm

/-- Once every prime below the side size and the side-size prime itself
have been excluded, a count of i selected small-side vertices cannot work. -/
theorem no_divisor {g p c d m : Nat} (missing : ¬p ∣ g)
    (cg : c=m+g) (dm : d<m) (colors : p ∣ c-1-d)
    (below : ∀ q<p, q.Prime → ¬Nat.ModEq q (d+1) m) :
    ∀ i, 2≤i → i≤p → ¬i ∣ m-1-d := by
  intro i il iu hit
  let q := i.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : i≠1)
  have qi : q ∣ i := Nat.minFac_dvd i
  have qp : q ≤ p := (Nat.le_of_dvd (by omega) qi).trans iu
  have qhit : q ∣ m-1-d := qi.trans hit
  by_cases eq : q=p
  · have phit : p ∣ m-1-d := eq ▸ qhit
    have hh := Nat.dvd_sub colors phit
    have dif : c-1-d-(m-1-d)=g := by omega
    exact missing (dif ▸ hh)
  · exact below q (lt_of_le_of_ne qp eq) hq (forbidden_difference dm qhit)

#print axioms common_safe
#print axioms forbidden_difference
#print axioms no_divisor
end OMA.EricksonBoundary
