import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.ReciprocalParity
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem mersenne_inverse_restrict {t n d : ℕ} (ht : 2≤t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    mersenneInverse t (d%(2^t-1)) = (mersenneInverse n d)%(2^t-1) := by
  let M := 2^t-1
  have hM : 0<M := by have h := mersenne_one_lt ht; dsimp [M]; omega
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ hM)
  have h := (mersenne_inverse_spec hc).of_dvd (subfield_mersenne_dvd hdiv)
  exact ((Nat.mod_modEq d M).mul (Nat.mod_modEq (mersenneInverse n d) M)).trans h

theorem reciprocal_orbit_restrict_commutes {t n : ℕ} (ht : 2≤t) (hn : 0<n)
    (hdiv : t ∣ n) (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit t (S.image (fun e => e%(2^t-1))) =
      (reciprocalPowerOrbit n S).image (fun e => e%(2^t-1)) := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  have hc := (Finset.mem_filter.mp hd).2.1
  unfold reciprocalPowerOrbit
  rw [Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact mersenne_inverse_restrict ht hdiv (orbit_member_coprime hn hc hx)

theorem restricted_reciprocal_fixed_is_admissible_fixed {t n : ℕ} (ht : 2≤t)
    (hn : 0<n) (he : Even t) (hdiv : t ∣ n) (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n)
    (hfix : reciprocalPowerOrbit n S=S) :
    (S.image (fun e => e%(2^t-1)) ∈ admissiblePowerOrbits t) ∧
    reciprocalPowerOrbit t (S.image (fun e => e%(2^t-1))) = S.image (fun e => e%(2^t-1)) := by
  constructor
  · exact even_subfield_admissible_orbit ht hn he hdiv S hS
  · rw [reciprocal_orbit_restrict_commutes ht hn hdiv S hS,hfix]

theorem involutive_cycles_trivial_of_output_count {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α→α) (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x)
    (hc : (s.filter (fun x => f x=x)).card +
      3*((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card ≤ s.card) :
    ∀ x∈s, f x=x := by
  classical
  have hp := stable_involution_pair_card s f hst hi
  intro x hx
  by_contra hne
  let T := (s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))
  have hxT : ({x,f x} : Finset α)∈T := Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hne⟩,rfl⟩
  have hpos : 0<T.card := Finset.card_pos.mpr ⟨_,hxT⟩
  change s.card=(s.filter (fun x => f x=x)).card+2*T.card at hp
  change (s.filter (fun x => f x=x)).card+3*T.card≤s.card at hc
  omega

end MathFleet.W23.A401119
