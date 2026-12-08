import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace RamseyPrimeWindow

/-- Counting residue values in intervals by the quotient and a fixed residue list. -/
theorem card_distances_le (S residues : Finset ℕ) (b p : ℕ)
    (hbound : ∀ j ∈ S, j ≤ b) (hres : ∀ j ∈ S, j%p ∈ residues) :
    S.card ≤ (b/p+1)*residues.card := by
  let target := (Finset.range (b/p+1)).product residues
  have into : Set.MapsTo (fun j : ℕ => (j/p, j%p)) (↑S : Set ℕ) (↑target : Set (ℕ × ℕ)) := by
    intro j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hbound j hj))), hres j hj⟩
  have inj : (↑S : Set ℕ).InjOn (fun j : ℕ => (j/p, j%p)) := by
    intro i _ j _ hij
    have hq : i/p = j/p := congrArg Prod.fst hij
    have hr : i%p = j%p := congrArg Prod.snd hij
    calc
      i = i%p + p*(i/p) := (Nat.mod_add_div i p).symm
      _ = j%p + p*(j/p) := by rw [hq,hr]
      _ = j := Nat.mod_add_div j p
  simpa only [target, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn _ into inj

/-- For two residues and half-distances at most h/2 there are at most h/p+2 possibilities. -/
theorem card_two_residue_half_distances (S : Finset ℕ) (h p a b : ℕ)
    (hbound : ∀ j ∈ S, j ≤ h/2) (hres : ∀ j ∈ S, j%p=a ∨ j%p=b) :
    S.card ≤ h/p+2 := by
  have hh : ∀ j ∈ S, j%p ∈ ({a,b} : Finset ℕ) := by
    intro j hj
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hres j hj
  have cap : ({a,b}:Finset ℕ).card ≤ 2 :=
    Finset.card_le_two
  have hc := card_distances_le S {a,b} (h/2) p hbound hh
  have hdiv : (h/2)/p = (h/p)/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2 p]
  calc
    S.card ≤ ((h/2)/p+1)*2 := hc.trans (Nat.mul_le_mul_left _ cap)
    _ ≤ h/p+2 := by rw [hdiv]; omega

end RamseyPrimeWindow

#print axioms RamseyPrimeWindow.card_distances_le
#print axioms RamseyPrimeWindow.card_two_residue_half_distances
