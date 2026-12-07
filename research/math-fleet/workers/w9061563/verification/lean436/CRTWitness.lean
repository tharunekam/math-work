import Mathlib

namespace Erdos13UpperSharp

open Finset

/-- A distinct prime at every point blocks all repeated sums of larger points. -/
theorem admissible_of_residue_profiles {r : ℕ} {A : Finset ℕ}
    (profiles : ∀ a ∈ A, ∃ p : ℕ, p ∣ a ∧ ¬ p ∣ r ∧
      ∀ x ∈ A, a < x → (x : ZMod p) = 1) :
    ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt divides
  obtain ⟨p, hp, hpr, hone⟩ := profiles a ha
  have hz := (ZMod.natCast_eq_zero_iff (∑ i, b i) p).2 (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = (r : ZMod p) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin r, (1 : ZMod p) :=
        Finset.sum_congr rfl (fun i _ => hone (b i) (hmem i) (hgt i))
      _ = _ := by simp
  exact hpr ((ZMod.natCast_eq_zero_iff r p).1 (he.symm.trans hz))

end Erdos13UpperSharp

namespace Erdos13UpperSharp.CRT

open Finset
open scoped BigOperators

/-- Every CRT profile occurs in each interval of product length, starting at
an arbitrary natural number. The endpoints below are inclusive on the left
and exclusive on the right. -/
theorem exists_in_product_block {k : ℕ} (q : Fin k → ℕ)
    (positive : ∀ i, 0 < q i)
    (coprime : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (start : ℕ) (value : (i : Fin k) → ZMod (q i)) :
    ∃ x : ℕ, start ≤ x ∧ x < start + (∏ i, q i) ∧
      ∀ i, (x : ZMod (q i)) = value i := by
  classical
  let offset (i : Fin k) : ℕ := (value i - (start : ZMod (q i))).val
  have hn : ∀ i ∈ (univ : Finset (Fin k)), q i ≠ 0 :=
    fun i _ => Nat.ne_of_gt (positive i)
  have hp : Set.Pairwise (univ : Finset (Fin k))
      (fun i j => Nat.Coprime (q i) (q j)) := fun _ _ _ _ hij => coprime hij
  let u := Nat.chineseRemainderOfFinset offset q univ hn hp
  have hu : (u : ℕ) < ∏ i, q i :=
    Nat.chineseRemainderOfFinset_lt_prod offset q hn hp
  refine ⟨start + (u : ℕ), by omega, Nat.add_lt_add_left hu start, ?_⟩
  intro i
  let _ : NeZero (q i) := ⟨Nat.ne_of_gt (positive i)⟩
  have hmod : Nat.ModEq (q i) (u : ℕ) (offset i) := u.property i (mem_univ i)
  have hcast := (ZMod.natCast_eq_natCast_iff (u : ℕ) (offset i) (q i)).mpr hmod
  calc
    ((start + (u : ℕ) : ℕ) : ZMod (q i)) =
        (start : ZMod (q i)) + ((offset i : ℕ) : ZMod (q i)) := by rw [Nat.cast_add, hcast]
    _ = (start : ZMod (q i)) + (value i - (start : ZMod (q i))) := by
      rw [show ((offset i : ℕ) : ZMod (q i)) = value i - (start : ZMod (q i)) from
        ZMod.natCast_zmod_val _]
    _ = value i := by abel

/-- Rows of the zero-diagonal, one-off-diagonal residue table represent
distinct naturals as long as each modulus is at least two. -/
theorem injective_of_profiles {k : ℕ} {q x : Fin k → ℕ}
    (large : ∀ i, 2 ≤ q i)
    (profile : ∀ i j, (x i : ZMod (q j)) = if j = i then 0 else 1) :
    Function.Injective x := by
  classical
  intro i j he
  by_contra hij
  have hz : (x i : ZMod (q i)) = 0 := by simpa using profile i i
  have ho : (x j : ZMod (q i)) = 1 := by simpa [hij] using profile j i
  rw [he] at hz
  have divides : q i ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (q i)).mp
    (by simpa only [Nat.cast_one] using ho.symm.trans hz)
  have small := Nat.le_of_dvd (by decide : 0 < 1) divides
  have big := large i
  omega

/-- A product that fits in the upper half yields an admissible set of exactly
`k` points, all at most `r`. Repeated summands are allowed. -/
theorem exists_upper_half_witness {r k : ℕ} (q : Fin k → ℕ)
    (large : ∀ i, 2 ≤ q i)
    (coprime : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (avoids : ∀ i, ¬q i ∣ r) (fits : (∏ i, q i) ≤ r / 2) :
    ∃ A : Finset ℕ, A ⊆ Ioc ((r+1)/2) r ∧ A.card = k ∧
      ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
        (∀ i, a < b i) → ¬a ∣ ∑ i, b i := by
  classical
  let start := (r+1)/2 + 1
  have positive (i : Fin k) : 0 < q i := by have h := large i; omega
  have rows (i : Fin k) :
      ∃ x : ℕ, start ≤ x ∧ x < start + (∏ j, q j) ∧
        ∀ j, (x : ZMod (q j)) = if j = i then 0 else 1 :=
    exists_in_product_block q positive coprime start (fun j => if j = i then 0 else 1)
  choose x hxlo hxhi profile using rows
  let A := univ.image x
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have lo := hxlo i
    have hi := hxhi i
    dsimp only [start] at lo hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · simpa only [A, card_univ, Fintype.card_fin] using
      card_image_of_injective (univ : Finset (Fin k)) (injective_of_profiles large profile)
  · apply Erdos13UpperSharp.admissible_of_residue_profiles
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    refine ⟨q i, (ZMod.natCast_eq_zero_iff (x i) (q i)).mp (by simpa using profile i i),
      avoids i, ?_⟩
    intro y hy hxy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hij : i ≠ j := by
      rintro rfl
      exact (Nat.lt_irrefl _) hxy
    simpa [hij] using profile j i

/-- Specializing the target inequality at `m = 1` turns the CRT witness into
an explicit lower bound for every valid additive constant. -/
theorem constant_lower_bound {r k C : ℕ} (q : Fin k → ℕ)
    (large : ∀ i, 2 ≤ q i)
    (coprime : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (avoids : ∀ i, ¬q i ∣ r) (fits : (∏ i, q i) ≤ r / 2)
    (bound : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) →
      (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
        (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
      (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
        r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C) :
    (r+1)*k - r ≤ C := by
  classical
  obtain ⟨A, sub, card, free⟩ := exists_upper_half_witness q large coprime avoids fits
  have inside : A ⊆ Icc 1 ((r+1)*1) := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Ioc.mp (sub hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h := bound 1 A inside free
  simp only [Nat.mul_one] at h
  have upper : A.filter (fun x => r+1 < 2*x) = A := by
    ext x
    constructor
    · exact fun hx => (mem_filter.mp hx).1
    · intro hx
      have lo := (mem_Ioc.mp (sub hx)).1
      exact mem_filter.mpr ⟨hx, by omega⟩
  have top : Ioc r (r+1) ∩ A = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨ht, ha⟩ := mem_inter.mp hx
      have lo := (mem_Ioc.mp ht).1
      have hi := (mem_Ioc.mp (sub ha)).2
      exact False.elim (by omega)
    · simp
  rw [upper, card, top] at h
  simp only [card_empty, Nat.add_zero] at h
  omega

end Erdos13UpperSharp.CRT


#print axioms Erdos13UpperSharp.CRT.constant_lower_bound
