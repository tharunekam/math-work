import HermitePolynomial

namespace W91.BoseOmittedCycle

open Polynomial W91.HermitePolynomial

noncomputable section

variable {E : Type*} [Field E]

/-- Replacing the omitted site and the three sites outside the short
second period gives exactly two complete cycles of directions. -/
theorem omitted_times_four (w : E) (r i : ℕ) (hr : 2≤r) (hw : w^(r+2)=1)
    (hi : i<2*r+1) :
    (∏ j ∈ (Finset.range (2*r+1)).erase i, (1+C (w^j)*X : Polynomial E)) *
        plusDen [w^(r-1),w^r,w^(r+1),w^i] =
    (∏ j ∈ Finset.range (r+2), (1+C (w^j)*X : Polynomial E))^2 := by
  classical
  let f (j : ℕ) : Polynomial E := 1+C (w^j)*X
  have hp (j : ℕ) : f (r+2+j)=f j := by
    change 1+C (w^(r+2+j))*X=1+C (w^j)*X
    rw [pow_add,hw,one_mul]
  have he := Finset.prod_erase_mul (Finset.range (2*r+1)) f (Finset.mem_range.mpr hi)
  have h1 : f (2*r+1)=f (r-1) := by
    rw [show 2*r+1=(r+2)+(r-1) by omega]
    exact hp _
  have h2 : f (2*r+1+1)=f r := by
    rw [show 2*r+1+1=(r+2)+r by omega]
    exact hp _
  have h3 : f (2*r+1+1+1)=f (r+1) := by
    rw [show 2*r+1+1+1=(r+2)+(r+1) by omega]
    exact hp _
  have hlong : (∏ j ∈ Finset.range (2*r+1+1+1+1), f j)=
      (∏ j ∈ Finset.range (2*r+1), f j)*f (r-1)*f r*f (r+1) := by
    rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ,h1,h2,h3]
  have hd : (∏ j ∈ Finset.range (2*r+1+1+1+1), f j) =
      (∏ j ∈ Finset.range (r+2), f j)^2 := by
    rw [show 2*r+1+1+1+1=(r+2)+(r+2) by omega,Finset.prod_range_add,pow_two]
    simp only [hp]
  change (∏ j ∈ (Finset.range (2*r+1)).erase i, f j) *
      plusDen [w^(r-1),w^r,w^(r+1),w^i] = _
  have hden : plusDen [w^(r-1),w^r,w^(r+1),w^i]=f (r-1)*f r*f (r+1)*f i := by
    simp [plusDen,f]
    <;> ring
  rw [hden,← hd,hlong,← he]
  ring

/-- The ordinary polynomial coefficient for a specified omitted index
equals the four-node homogeneous coefficient when one period factors. -/
theorem omitted_hermite (w c : E) (r i : ℕ) (hr : 2≤r) (hw : w^(r+2)=1) (hi : i<2*r+1)
    (hcycle : (∏ j ∈ Finset.range (r+2), (1+C (w^j)*X : Polynomial E)) =
      1-C c*X^(r+2)) :
    (∏ j ∈ (Finset.range (2*r+1)).erase i, (1+C (w^j)*X : Polynomial E)).coeff r =
      (-1:E)^r*W91.HermiteNodes.homogeneous [w^(r-1),w^r,w^(r+1),w^i] r := by
  apply coeff_of_cycle_square _ _ r c
  rw [omitted_times_four w r i hr hw hi,hcycle]

end

end W91.BoseOmittedCycle
