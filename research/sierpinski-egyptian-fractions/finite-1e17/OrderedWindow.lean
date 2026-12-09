import RangeSeventeen
import OrderedDivisors

/-! The finite Type I certificate gives an ordered triple and divisors of its
least denominator for every masked integer above 56,121,610. -/

namespace SierpinskiFiniteRange17

open private families fits from RangeSeventeen

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem bounded_families :
    families.all (fun t => decide
      (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
       10*t.1^2*t.2.1 ≤ 56121610 ∧ t.2.2 ≤ 491934)) = true := by decide +kernel

/-- The numeric family bounds remain part of the extracted witness, including
when the masked input is composite. -/
theorem bounded_parameters {p : ℕ} (hn : p ≠ 1) (hg : good p = true) :
    ∃ a d f : ℕ, 0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f ∧
      10*a^2*d ≤ 56121610 ∧ f ≤ 491934 := by
  have h : p = 1 ∨ families.any (fits p) = true := by
    simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg
  obtain ⟨⟨a,d,f⟩,mem,hit⟩ := List.any_eq_true.mp (h.resolve_left hn)
  have hv := List.all_eq_true.mp bounded_families (a,d,f) mem
  change decide (0<a ∧ 0<d ∧ 0<f ∧ f ∣ 5*a^2*d+1 ∧
    10*a^2*d ≤ 56121610 ∧ f ≤ 491934) = true at hv
  change decide (5*a*d ∣ p+f) = true at hit
  obtain ⟨ha,hd,hf,hdiv,hsize,hoff⟩ := of_decide_eq_true hv
  exact ⟨a,d,f,ha,hd,hf,hdiv,of_decide_eq_true hit,hsize,hoff⟩

end SierpinskiFiniteRange17

namespace SierpinskiBitmapRange17

/-- All 25 canonical masks and a single congruence suffice for these bounded,
ordered witnesses throughout the finite interval; no primality test is needed. -/
theorem ordered_window {p : ℕ} (hl : 56121610 < p) (hu : p ≤ bound)
    (base : p%278460 = 1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w := by
  have good := checked_good hu base masks
  obtain ⟨a,d,f,ha,hd,hf,hdiv,hnum,hsize,hoff⟩ :=
    SierpinskiFiniteRange17.bounded_parameters (by omega) good
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨v,hv⟩ := hnum
  obtain ⟨xx,xy,yz,below,above,offset,dv,da,weight,fraction⟩ :=
    SierpinskiTypeI.ordered_certificate ha hd hf hv he.symm (hsize.trans_lt hl) (by omega)
  refine ⟨_,_,_,v,a,xx,xy,yz,fraction,below,above,dv,da,?_⟩
  rw [offset]
  exact ⟨v*e-a,weight⟩

private theorem small_mask_indices :
    (List.range 202).all (fun k =>
      if SierpinskiFiniteRange17.passes (headMasks++tailMasks) (278460*k+1)
      then decide (k=0) else true) = true := by decide +kernel

/-- A separate finite kernel calculation excludes all small nonunit survivors
that could violate the size conditions on an ordered certificate. -/
theorem nonunit_large {p : ℕ} (hunit : p≠1) (base : p%278460=1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    56121610 < p := by
  by_contra! hsmall
  have form : p = 278460*(p/278460)+1 := by
    simpa only [base,Nat.add_comm 1] using (Nat.mod_add_div p 278460).symm
  have hk : p/278460 < 202 := by omega
  have check := List.all_eq_true.mp small_mask_indices (p/278460) (List.mem_range.mpr hk)
  have hpass : SierpinskiFiniteRange17.passes (headMasks++tailMasks)
      (278460*(p/278460)+1) = true := by
    rw [←form]
    exact masks
  have zero : p/278460=0 := by simpa [hpass] using check
  omega

/-- Every nonunit survivor has the complete ordered and weighted certificate. -/
theorem ordered_nonunit_window {p : ℕ} (hunit : p≠1) (hu : p≤bound)
    (base : p%278460=1)
    (masks : SierpinskiFiniteRange17.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w :=
  ordered_window (nonunit_large hunit base masks) hu base masks

end SierpinskiBitmapRange17

#print axioms SierpinskiBitmapRange17.ordered_window
#print axioms SierpinskiBitmapRange17.ordered_nonunit_window
