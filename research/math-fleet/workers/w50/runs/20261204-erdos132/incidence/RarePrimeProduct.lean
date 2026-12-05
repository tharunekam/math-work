module

public import ResidueFieldDiameters
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Real.Archimedean

public section
namespace Erdos132.RarePrimeProduct

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Every realized rare length of an integer configuration has strictly
positive integral square, exactly recovered by its floor. -/
theorem rare_square_integral (A : Finset Plane) (coord : Plane → ℤ × ℤ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    {d : ℝ} (hd : d ∈ rareDistances A) :
    0 < ⌊d^2⌋ ∧ (⌊d^2⌋ : ℝ) = d^2 := by
  classical
  obtain ⟨⟨x,y⟩,hm,heq⟩ := mem_image.mp (mem_filter.mp hd).1
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
  let s : ℤ := ((coord x).1-(coord y).1)^2 + ((coord x).2-(coord y).2)^2
  have eq : (s : ℝ)=d^2 := calc
    (s : ℝ) = (x 0-y 0)^2 + (x 1-y 1)^2 := by
      simp only [s,Int.cast_add,Int.cast_pow,Int.cast_sub,(coordinates x hx).1,
        (coordinates x hx).2,(coordinates y hy).1,(coordinates y hy).2]
    _ = dist x y ^ 2 := (PlanarGram.sqDist_coords x y).symm
    _ = d^2 := congrArg (fun a : ℝ => a^2) heq
  have h : 0 < (s : ℝ) := by
    rw [eq]
    exact pow_pos (heq ▸ dist_pos.mpr hne) _
  have s_pos : 0 < s := by exact_mod_cast h
  simpa only [← eq,Int.floor_intCast] using And.intro s_pos (rfl : (s : ℝ) = s)

/-- The squared product of any finite list of small distinct inert primes
divides the product of all rare squared lengths. -/
theorem prime_product_dvd (A : Finset Plane) (coord : Plane → ℤ × ℤ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p % 4 = 3 ∧ p^2 < A.card) :
    (∏ p ∈ P, (p : ℤ)^2) ∣ ∏ d ∈ rareDistances A, ⌊d^2⌋ := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    have h := (Nat.coprime_primes (eligible p hp).1 (eligible q hq).1).mpr hne
    exact h.isCoprime.pow_left.pow_right
  · intro p hp
    obtain ⟨prime,inert,size⟩ := eligible p hp
    letI : Fact p.Prime := ⟨prime⟩
    obtain ⟨d,hd,s,hs,divides⟩ :=
      ResidueFieldDiameters.rare_integer_square_multiple A coord coordinates p inert size
    have floor_eq : ⌊d^2⌋ = s := by rw [← hs,Int.floor_intCast]
    have fd : (p : ℤ)^2 ∣ ⌊d^2⌋ := by rwa [floor_eq]
    exact fd.trans (dvd_prod_of_mem (fun d : ℝ => ⌊d^2⌋) hd)

/-- Finite prime-product lower bound, with an integer bound H on all
squares of the rare distances. Taking logarithms yields the height inequality. -/
theorem prime_product_le_height (A : Finset Plane) (coord : Plane → ℤ × ℤ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1)
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p % 4 = 3 ∧ p^2 < A.card)
    (H : ℤ) (height : ∀ d ∈ rareDistances A, ⌊d^2⌋ ≤ H) :
    (∏ p ∈ P, (p : ℤ)^2) ≤ H^(rareDistances A).card := by
  classical
  have pos (d : ℝ) (hd : d ∈ rareDistances A) : 0 < ⌊d^2⌋ :=
    (rare_square_integral A coord coordinates hd).1
  have hpos : 0 < ∏ d ∈ rareDistances A, ⌊d^2⌋ := Finset.prod_pos pos
  calc
    (∏ p ∈ P, (p : ℤ)^2) ≤ ∏ d ∈ rareDistances A, ⌊d^2⌋ :=
      Int.le_of_dvd hpos (prime_product_dvd A coord coordinates P eligible)
    _ ≤ ∏ _d ∈ rareDistances A, H := Finset.prod_le_prod (fun d hd => (pos d hd).le) height
    _ = H^(rareDistances A).card := by simp

end Erdos132.RarePrimeProduct

#print axioms Erdos132.RarePrimeProduct.rare_square_integral
#print axioms Erdos132.RarePrimeProduct.prime_product_dvd
#print axioms Erdos132.RarePrimeProduct.prime_product_le_height
