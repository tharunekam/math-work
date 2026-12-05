import PlanarGram
import OMAStatements.S_erdos_132

namespace Erdos132.EisensteinRare

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

private theorem two_trits {a b m : ℤ}
    (ha : 0 ≤ a ∧ a < 3) (hb : 0 ≤ b ∧ b < 3) (hm : 0 ≤ m ∧ m < 3)
    (am : a ≠ m) (bm : b ≠ m) :
    (decide (a = (m+1)%3) ≠ decide (b = (m+1)%3)) ↔ a ≠ b := by
  by_cases ea : a=(m+1)%3 <;> by_cases eb : b=(m+1)%3 <;> simp [ea,eb] <;> omega

/-- At most b levels have a parent meeting all three residue children. Then
the Eisenstein model has at most 3^b times 2^R sites, where R is the number
of globally rare Euclidean lengths. The exceptional levels may contain
equilateral triangles. No coordinate-height restriction enters the bound. -/
theorem card_le_of_missing_trits (normSq : (Int × Int) → (Int × Int) → Int)
    (grade : Int → Nat) (tritAt : Nat → (Int × Int) → Int)
    (address : Nat → (Int × Int) → List Int)
    (trit_range : ∀ k z, 0≤tritAt k z ∧ tritAt k z<3)
    (grade_iff : ∀ k x y, normSq x y≠0 → (grade (normSq x y)=k ↔
      address k x=address k y ∧ tritAt k x≠tritAt k y))
    (block_bound : ∀ (A : Finset Plane) (group : Plane → List Int) (bit : Plane → Bool)
      (d : ℝ), 0 < d →
      (∀ x ∈ A, ∀ y ∈ A, group x=group y → bit x≠bit y → dist x y≤d) →
      (∀ x ∈ A, ∀ y ∈ A, dist x y=d → group x=group y ∧ bit x≠bit y) →
      pairMultiplicity A d ≤ A.card)
    (mult_of_realized : ∀ {A : Finset Plane} {d : ℝ},
      d ∈ A.offDiag.image (fun p => dist p.1 p.2) → 1 ≤ pairMultiplicity A d) (A : Finset Plane) (site : Plane → Int × Int) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → normSq (site x) (site y) ≠ 0)
    (models : ∀ x ∈ A, ∀ y ∈ A, square (dist x y) = normSq (site x) (site y))
    (bad : Finset ℕ) (missing : ℕ → List ℤ → ℤ)
    (missing_range : ∀ k g, 0 ≤ missing k g ∧ missing k g < 3)
    (omits : ∀ k ∉ bad, ∀ x ∈ A, tritAt k (site x) ≠ missing k (address k (site x))) :
    A.card ≤ 3 ^ bad.card * 2 ^ (rareDistances A).card := by
  classical
  let label (r : ℝ) := grade (square r)
  let D := A.offDiag.image fun p => dist p.1 p.2
  let J := (D.image label) \ bad
  let group (k : ℕ) (x : Plane) := address k (site x)
  let trit (k : ℕ) (x : Plane) := tritAt k (site x)
  let bit (k : ℕ) (x : Plane) := decide (trit k x = (missing k (group k x) + 1)%3)
  have level (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) (hne : x ≠ y) (k : ℕ) :
      label (dist x y)=k ↔ group k x=group k y ∧ trit k x≠trit k y := by
    dsimp only [label,group,trit]
    rw [models x hx y hy]
    exact grade_iff k (site x) (site y) (distinct x hx y hy hne)
  have block (k : ℕ) (hk : k ∉ bad) (x : Plane) (hx : x ∈ A)
      (y : Plane) (hy : y ∈ A) (hne : x ≠ y) :
      label (dist x y)=k ↔ group k x=group k y ∧ bit k x≠bit k y := by
    rw [level x hx y hy hne k]
    by_cases eq : group k x = group k y
    · have hiff : bit k x ≠ bit k y ↔ trit k x ≠ trit k y := by
        unfold bit
        rw [eq]
        have hm := omits k hk x hx
        change trit k x ≠ missing k (group k x) at hm
        rw [eq] at hm
        exact two_trits (trit_range k (site x)) (trit_range k (site y))
          (missing_range _ _) hm (omits k hk y hy)
      exact and_congr Iff.rfl hiff.symm
    · simp [eq]
  let digit3 (k : ℕ) (x : Plane) : Fin 3 :=
    ⟨(trit k x).toNat, by have h := trit_range k (site x); dsimp [trit]; omega⟩
  let code (x : Plane) : ((k : bad) → Fin 3) × ((k : J) → Bool) :=
    (fun k => digit3 k x, fun k => bit k x)
  have injective : Set.InjOn code (A : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    let k := label (dist x y)
    have dmem : dist x y ∈ D :=
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    by_cases kb : k ∈ bad
    · have digits := congrFun (congrArg Prod.fst eq) (⟨k,kb⟩ : bad)
      have dv := congrArg Fin.val digits
      change (tritAt k (site x)).toNat = (tritAt k (site y)).toNat at dv
      have tx := trit_range k (site x)
      have ty := trit_range k (site y)
      apply ((level x hx y hy ne k).mp rfl).2
      dsimp [trit]
      omega
    · have kj : k ∈ J := mem_sdiff.mpr ⟨mem_image_of_mem label dmem,kb⟩
      exact ((block k kb x hx y hy ne).mp rfl).2
        (congrFun (congrArg Prod.snd eq) (⟨k,kj⟩ : J))
  have cube : A.card ≤ 3 ^ bad.card * 2 ^ J.card := by
    have h := card_le_card_of_injOn (t := (univ :
      Finset (((k : bad) → Fin 3) × ((k : J) → Bool)))) code (fun _ _ => mem_univ _) injective
    simpa using h
  have rare_image : J ⊆ (rareDistances A).image label := by
    intro k hk
    obtain ⟨hj,kb⟩ := mem_sdiff.mp hk
    obtain ⟨d₀,hd₀,he₀⟩ := mem_image.mp hj
    let S := D.filter fun r => label r=k
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,he₀⟩⟩
    let d := S.max' hs
    have hmem : d ∈ S := max'_mem S hs
    obtain ⟨hd,hdlabel⟩ := mem_filter.mp hmem
    have mult_pos := mult_of_realized hd
    have pos : 0 < d := by
      obtain ⟨⟨x,y⟩, hxy, eq⟩ := mem_image.mp hd
      change dist x y = d at eq
      rw [← eq]
      exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
    have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (same : group k x=group k y) (diff : bit k x≠bit k y) : dist x y ≤ d := by
      have ne : x ≠ y := fun eq => diff (congrArg (bit k) eq)
      apply le_max' S
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,
        (block k kb x hx y hy ne).mpr ⟨same,diff⟩⟩
    have internal (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (eq : dist x y=d) : group k x=group k y ∧ bit k x≠bit k y := by
      have ne : x≠y := dist_pos.mp (by rwa [eq])
      exact (block k kb x hx y hy ne).mp ((congrArg label eq).trans hdlabel)
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,mult_pos,
      block_bound A (group k) (bit k) d pos upper internal⟩,hdlabel⟩
  have jbound := (card_le_card rare_image).trans card_image_le
  exact cube.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jbound))

end Erdos132.EisensteinRare

#print axioms Erdos132.EisensteinRare.card_le_of_missing_trits
