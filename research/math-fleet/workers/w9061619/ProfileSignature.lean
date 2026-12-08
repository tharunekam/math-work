import SquareCharges

namespace PentominoSigned

/-- Difference of stripe scores in residue `k` and in the reference residue 2. -/
def stripeDifference (isColumn : Bool) (k : Fin 3) (p : ℕ × ℕ) : ℤ :=
  if isColumn then colWeight k p - colWeight 2 p else rowWeight k p - rowWeight 2 p

theorem hole_difference {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : OMA.S_oeis_a214294.IsPacking n F) (isColumn : Bool) (k : Fin 3) :
    weight (stripeDifference isColumn k) (packingHoles n F) = excess n k - excess n 2 := by
  obtain ⟨kr,kc,profile⟩ := hole_profiles pack
  obtain ⟨rk,ck⟩ := profile k
  obtain ⟨r₂,c₂⟩ := profile 2
  cases isColumn with
  | false =>
    change (∑ p ∈ packingHoles n F, (rowWeight k p - rowWeight 2 p)) = _
    rw [Finset.sum_sub_distrib]
    change weight (rowWeight k) _ - weight (rowWeight 2) _ = _
    rw [rk, r₂]
    omega
  | true =>
    change (∑ p ∈ packingHoles n F, (colWeight k p - colWeight 2 p)) = _
    rw [Finset.sum_sub_distrib]
    change weight (colWeight k) _ - weight (colWeight 2) _ = _
    rw [ck, c₂]
    omega

/-- The score still required after a specified subset of the holes is known. -/
theorem residual_difference {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : OMA.S_oeis_a214294.IsPacking n F) {K : Finset (ℕ × ℕ)}
    (known : K ⊆ packingHoles n F) (isColumn : Bool) (k : Fin 3) :
    weight (stripeDifference isColumn k) (packingHoles n F \ K) =
      excess n k - excess n 2 - weight (stripeDifference isColumn k) K := by
  have split := Finset.sum_sdiff (f := stripeDifference isColumn k) known
  change weight (stripeDifference isColumn k) (packingHoles n F \ K) +
    weight (stripeDifference isColumn k) K =
    weight (stripeDifference isColumn k) (packingHoles n F) at split
  rw [hole_difference pack] at split
  omega

theorem difference_mod_six (isColumn : Bool) (k : Fin 3) (p : ℕ × ℕ) :
    stripeDifference isColumn k (p.1 % 6, p.2 % 6) = stripeDifference isColumn k p := by
  have r3 : p.1 % 6 % 3 = p.1 % 3 := by omega
  have c3 : p.2 % 6 % 3 = p.2 % 3 := by omega
  have r2 : p.1 % 6 % 2 = p.1 % 2 := by omega
  have c2 : p.2 % 6 % 2 = p.2 % 2 := by omega
  cases isColumn with
  | false =>
    change rowWeight k (p.1 % 6, p.2 % 6) - rowWeight 2 (p.1 % 6, p.2 % 6) = rowWeight k p - rowWeight 2 p
    simp only [rowWeight, paritySign, r3, c2]
  | true =>
    change rowWeight k (p.2 % 6, p.1 % 6) - rowWeight 2 (p.2 % 6, p.1 % 6) = rowWeight k p.swap - rowWeight 2 p.swap
    simp only [rowWeight, Prod.swap, paritySign, c3, r2]

/-- All four differences vanish on the 45-square. This is the rejection test
for the two surviving holes signatures in lania980's finite frontier replay. -/
theorem side45_hole_difference {F : Finset (Finset (ℕ × ℕ))}
    (pack : OMA.S_oeis_a214294.IsPacking 45 F) (isColumn : Bool) (k : Fin 3) :
    weight (stripeDifference isColumn k) (packingHoles 45 F) = 0 := by
  rw [hole_difference pack]
  have emptyTail : ¬ k.val < 45 % 3 := by omega
  simp [excess, emptyTail]

#print axioms hole_difference
#print axioms residual_difference
#print axioms difference_mod_six
#print axioms side45_hole_difference
end PentominoSigned
