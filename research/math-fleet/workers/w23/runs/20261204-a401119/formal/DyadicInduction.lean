import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PrimeParity
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def onlyOrdinaryReciprocalFixed (n : ℕ) : Prop :=
  ∀ d∈(Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4),
    orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)

theorem onlyOrdinaryReciprocalFixed_two : onlyOrdinaryReciprocalFixed 2 := by
  intro d hd _
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hb : d=1 ∨ d=2 := by omega
  rcases hb with rfl | rfl <;> decide +kernel

theorem onlyOrdinaryReciprocalFixed_double {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (hprior : onlyOrdinaryReciprocalFixed m)
    (hgeometry : ∀ e : ℕ, e≠0 → Nat.gcd e (2^(2*m)-1)=1 → e%(2^m-1)=2^m-2 →
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) →
      diffUnif (2*m) e≤4 → e%(2^m+1)=1 ∨ e%(2^m+1)=2^m) :
    onlyOrdinaryReciprocalFixed (2*m) := by
  intro d hd hfix
  have hc := (Finset.mem_filter.mp hd).2.1
  have hdv : m ∣ 2*m := dvd_mul_left _ _
  have hsm := even_subfield_admissible_residue hm (by omega : 0<2*m) he hdv hd
  have hfs := parity_self_orbit_restricts hm (by omega : 0<2*m) hdv hc hfix
  have hproj := hprior _ hsm hfs
  obtain ⟨e,heorb,hebase,hesq⟩ := parity_inverse_projection_normalized_square hm hc hproj hfix
  obtain ⟨hR,hU,hD⟩ := Finset.mem_filter.mp
    (admissible_orbit_stable (by omega : 2≤2*m) d hd heorb)
  have hsg := hgeometry e (Nat.ne_of_gt (Finset.mem_Icc.mp hR).1) hU hebase hesq hD.le
  exact (orbit_eq_of_mem (by omega : 0<2*m) heorb).symm.trans
    (parity_normalized_sign_orbit hm (mersenne_orbit_member_lt (by omega) heorb) hebase hsg)

theorem all_dyadic_odd_of_fixed_direction_sieve
    (hgeometry : ∀ m : ℕ, 2 ≤ m → Even m → ∀ e : ℕ, e≠0 →
      Nat.gcd e (2^(2*m)-1)=1 → e%(2^m-1)=2^m-2 →
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) →
      diffUnif (2*m) e≤4 → e%(2^m+1)=1 ∨ e%(2^m+1)=2^m)
    (k : ℕ) : onlyOrdinaryReciprocalFixed (2^(k+1)) ∧ Odd (a (2^(k+1))) := by
  have hl (v : ℕ) : 2 ≤ 2^(v+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤v+1)
  have he (v : ℕ) : Even (2^(v+1)) := ⟨2^v,by rw [pow_succ]; omega⟩
  have hs (v : ℕ) : onlyOrdinaryReciprocalFixed (2^(v+1)) := by
    induction v with
    | zero => exact onlyOrdinaryReciprocalFixed_two
    | succ v ih =>
      have hh := onlyOrdinaryReciprocalFixed_double (hl v) (he v) ih
        (hgeometry _ (hl v) (he v))
      simpa only [pow_succ 2 (v+1),Nat.mul_comm (2^(v+1)) 2] using hh
  exact ⟨hs k,odd_a_of_elementwise_fixed_classification (hl k) (he k) (hs k)⟩

end MathFleet.W23.A401119
