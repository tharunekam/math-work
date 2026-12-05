module

public import IntegralPrimeScale
public import FiberBudget
public import Mathlib.Data.Nat.Prime.Basic

public section
namespace A154258.Multiplicity

theorem odd_prime_supply (m : ℕ) (hm : 2 ≤ m) :
    ∃ ps : List ℕ, ps.Nodup ∧ 0 < ps.length ∧
      (∀ p ∈ ps, p.Prime ∧ Odd p ∧ p ≤ 2^m) ∧ 2^m ≤ 5*m*ps.length := by
  let X := 2^m
  let P := (Nat.primesLE X).erase 2
  have hX : 3 ≤ X := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hm)
  have h2 : 2 ∈ Nat.primesLE X := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have h3 : 3 ∈ P := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨hX,Nat.prime_three⟩⟩
  have hP : 0 < P.card := Finset.card_pos.mpr ⟨3,h3⟩
  have hp : Nat.primeCounting X = P.card+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (Finset.card_erase_add_one h2).symm
  have hraw := integral_prime_scale m
  change X ≤ (Nat.primeCounting X+2)*m+1 at hraw
  rw [hp] at hraw
  refine ⟨P.toList,P.nodup_toList,by simpa only [Finset.length_toList] using hP,?_,?_⟩
  · intro p h
    obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp h)
    obtain ⟨hmax,hp⟩ := Nat.mem_primesLE.mp hm
    exact ⟨hp,hp.odd_of_ne_two hn2,hmax⟩
  · rw [Finset.length_toList]
    exact prime_box_size (by omega) hP (by simpa only [Nat.add_assoc] using hraw)

end A154258.Multiplicity

#print axioms A154258.Multiplicity.odd_prime_supply
