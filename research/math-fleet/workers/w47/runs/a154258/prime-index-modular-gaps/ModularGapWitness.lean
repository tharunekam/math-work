import ModularGapCyclic

set_option autoImplicit false

namespace A154258.ModularGap.Cyclic

open A154258.ModularGap.Classifier A154258.ModularGap.Reduction A154258.ModularGap.Arithmetic

theorem width_at {k : ℕ} (hk : 3≤k) : hi k-lo k=z (k-3)*z k := by
  have hh := exact_width (k-3)
  unfold upper lower at hh
  rw [show 2*(k-3)+5=2*k-1 by omega,show k-3+2=k-1 by omega,
      show k-3+1=k-2 by omega,show k-3+3=k by omega] at hh
  have h : z (2*k-1)+z (k-1)^2 = z (2*k-1)+z (k-2)^2+z (k-3)*z k := by
    unfold z
    exact_mod_cast hh
  unfold hi lo
  omega

theorem odd_endpoint_bounds {k : ℕ} (hk : 11≤k) :
    4200*z (2*k+1)≤10000*lo k ∧ 10000*hi k≤4900*z (2*k+1) := by
  have a := (linear_band_at (l:=2*k+1) (by omega)).2.1
  obtain ⟨_,b1,b2,_⟩ := odd_bands_at hk
  rw [show 2*k+1-2=2*k-1 by omega] at a
  unfold bounded at a b1 b2
  unfold hi lo
  omega

theorem odd_residual_floor {k s t : ℕ} (hk : 11≤k) (r p : ℤ)
    (hp : 0<p) (hu : r≤hi k)
    (hrep : (r:Residue (2*k+1))=(p:Residue (2*k+1))+shift (2*k+1) s t) :
    r-lo k ≤ p := by
  by_contra h
  obtain ⟨lowB,highB⟩ := odd_endpoint_bounds hk
  have hw : bounded (z (2*k+1)) (r-p) 4200 4900 := by unfold bounded; omega
  have hs : ((r-p:ℤ):Residue (2*k+1))=shift (2*k+1) s t := by
    rw [Int.cast_sub,hrep]
    ring
  have choice := odd_exact_window hk (r-p) hw hs
  omega

theorem odd_endpoint_forces_fibonacci_product {k s t : ℕ} (hk : 11≤k) (p : ℤ) (hp : 0<p)
    (hrep : (hi k:Residue (2*k+1))=(p:Residue (2*k+1))+shift (2*k+1) s t) :
    z (k-3)*z k ≤ p := by
  have h := odd_residual_floor hk (hi k) p hp le_rfl hrep
  rwa [width_at (by omega)] at h

#print axioms odd_endpoint_forces_fibonacci_product

theorem even_endpoint_bounds {k : ℕ} (hk : 11≤k) :
    6800*z (2*k)≤10000*lo k ∧ 10000*hi k≤7920*z (2*k) := by
  have a := (linear_band_at (l:=2*k) (by omega)).1
  obtain ⟨_,b1,b2,_⟩ := even_bands_at hk
  unfold bounded at a b1 b2
  unfold hi lo
  omega

theorem even_residual_floor {k s t : ℕ} (hk : 11≤k) (r p : ℤ)
    (hp : 0<p) (hu : r≤hi k)
    (hrep : (r:Residue (2*k))=(p:Residue (2*k))+shift (2*k) s t) :
    r-lo k ≤ p := by
  by_contra h
  obtain ⟨lowB,highB⟩ := even_endpoint_bounds hk
  have hw : bounded (z (2*k)) (r-p) 6800 7920 := by unfold bounded; omega
  have hs : ((r-p:ℤ):Residue (2*k))=shift (2*k) s t := by
    rw [Int.cast_sub,hrep]
    ring
  have choice := even_exact_window hk (r-p) hw hs
  omega

theorem even_endpoint_forces_fibonacci_product {k s t : ℕ} (hk : 11≤k) (p : ℤ) (hp : 0<p)
    (hrep : (hi k:Residue (2*k))=(p:Residue (2*k))+shift (2*k) s t) :
    z (k-3)*z k ≤ p := by
  have h := even_residual_floor hk (hi k) p hp le_rfl hrep
  rwa [width_at (by omega)] at h

#print axioms even_endpoint_forces_fibonacci_product

end A154258.ModularGap.Cyclic
