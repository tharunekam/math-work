import SmallRingGrade

namespace Erdos132.SmallRingCertified

open Erdos132.PolygonResiduePairs Erdos132.SmallRingGrade Erdos132.SmallRingCatalogue
open Erdos132.SmallRingWitnessData

/-- For an allowed order pair, a first equality between two actual normalized
sector polynomials produces two distinct rows in the same list, with certified
weight bounds in that list. The identifiers of the colliding sectors are arbitrary. -/
theorem from_collision (table : strata.toList.all grade = true)
    {n m p fixed i j : ℕ} (permitted : allowed n m) (hp : p ≤ 1)
    (orientation : fixed=n ∨ fixed=m) (internal : i < fixed/2)
    (cross : j < (n+2-p)/2) {z r : ℂ} (root : IsPrimitiveRoot z (2*n))
    (eq : (crossSector n m p j).magnitude z r =
      (fixedSector n fixed (i+1)).magnitude z r)
    (r0 : r ≠ 0) (r1 : r ≠ 1) (rm : r ≠ -1) :
    let rows := sectors n m p fixed
    ∃ a ∈ rows, ∃ b ∈ rows, a.magnitude z r ≠ b.magnitude z r ∧
      actualBudget a rows z r ≤ n+m ∧ actualBudget b rows z r ≤ n+m := by
  obtain ⟨w,hf,hi,hj,good,order,check⟩ :=
    lookup table permitted hp orientation internal cross
  have actual : IsPrimitiveRoot z (fieldFor n).order := by simpa only [order] using root
  have hn := permitted.1
  have positive : 0 < (fieldFor n).order := by rw [order]; omega
  have radius : r^2-(firstCos n p w).value z*r+(firstConstant n w).value z=0 := by
    simp only [Sector.magnitude,crossSector,fixedSector,firstCos,firstConstant,
      PolygonPolynomial.Expr.value,hf,hi,hj,Int.cast_one,Int.cast_zero] at eq ⊢
    linear_combination eq
  have found := certified_rows (fieldFor n) good positive actual n m p w check radius r0 r1 rm
  simp only [hf] at found
  dsimp only at found ⊢
  let rows := sectors n m p fixed
  change w.first < rows.length ∧ w.second < rows.length ∧ _ at found
  obtain ⟨ha,hb,ne,smallA,smallB⟩ := found
  have mem (k : ℕ) (hk : k < rows.length) : (rows[k]?).getD default ∈ rows := by
    rw [getElem?_pos rows k hk]
    exact List.getElem_mem hk
  exact ⟨_,mem w.first ha,_,mem w.second hb,ne,smallA,smallB⟩

end Erdos132.SmallRingCertified
#print axioms Erdos132.SmallRingCertified.from_collision
