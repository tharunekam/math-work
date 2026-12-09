import FiveBoundedThickenedRoots
import FiveSectionAlgebraization

open Polynomial Submodule
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

/-- Finite pole bounds and completeness algebraize the entire compatible
root system in the original polynomial coordinate ring. -/
theorem algebraize_root {R:Type*} [CommRing R] (π:R)
    [IsAdicComplete (Ideal.span ({π}:Set R)) R] (P:R[X]) (g:doubleCover P)
    (s:ℕ→doubleCover P) (p d:ℕ)
    (roots:∀n,(scalar P π)^(n+1)∣(s n)^p-g)
    (coh:∀n,(scalar P π)^(n+1)∣s (n+1)-s n)
    (bound:∀n,(scalar P π)^(n+1)∣s n-truncate (s n) d) : ∃h:doubleCover P,h^p=g := by
  let I:=Ideal.span ({π}:Set R)
  have coords (n:ℕ) (z:doubleCover P) (hd:(scalar P π)^(n+1)∣z) :
      (∀j,z.re.coeff j∈I^n) ∧ ∀j,z.im.coeff j∈I^n:=by
    have hh:scalar P (π^n)∣z:=
      (show scalar P (π^n)∣(scalar P π)^(n+1) from
        ⟨scalar P π,by rw [map_pow,pow_succ]⟩).trans hd
    simpa only [I,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using
      (scalar_dvd_iff_coeff P (π^n) z).mp hh
  have ca (n j:ℕ):(s n).re.coeff j-(s (n+1)).re.coeff j∈I^n:=by
    simpa only [QuadraticAlgebra.re_sub,coeff_sub,neg_sub] using
      (I^n).neg_mem ((coords n _ (coh n)).1 j)
  have cb (n j:ℕ):(s n).im.coeff j-(s (n+1)).im.coeff j∈I^n:=by
    simpa only [QuadraticAlgebra.im_sub,coeff_sub,neg_sub] using
      (I^n).neg_mem ((coords n _ (coh n)).2 j)
  have ba (n j:ℕ) (lt:d<j):(s n).re.coeff j∈I^n:=by
    have v:=(coords n _ (bound n)).1 j
    have hj:¬2*j≤d:=by omega
    simpa [truncate,cutoff_coeff,hj] using v
  have bb (n j:ℕ) (lt:d<j):(s n).im.coeff j∈I^n:=by
    have v:=(coords n _ (bound n)).2 j
    have hj:¬5+2*j≤d:=by omega
    simpa [truncate,cutoff_coeff,hj] using v
  obtain ⟨A,⟨_,hA⟩,_⟩:=bounded_algebraization I d (fun n=>(s n).re) ca ba
  obtain ⟨B,⟨_,hB⟩,_⟩:=bounded_algebraization I d (fun n=>(s n).im) cb bb
  let H:doubleCover P:=⟨A,B⟩
  have alln (n:ℕ) : (∀j,(H^p-g).re.coeff j∈I^n) ∧ ∀j,(H^p-g).im.coeff j∈I^n:=by
    let q:=Ideal.Quotient.mk (I^n)
    let r:=doubleCoverMap q P (P.map q) rfl
    have vanish (z:doubleCover P) (H:(∀j,z.re.coeff j∈I^n) ∧ ∀j,z.im.coeff j∈I^n) : r z=0:=
      (doubleCoverMap_kernel q P _ rfl z).mpr
        ⟨fun j=>Ideal.Quotient.eq_zero_iff_mem.mpr (H.1 j),fun j=>Ideal.Quotient.eq_zero_iff_mem.mpr (H.2 j)⟩
    have ha:r (s n)=r H:=by
      apply sub_eq_zero.mp
      rw [←map_sub]
      exact vanish _ ⟨fun j=>by simpa [H] using hA n j,fun j=>by simpa [H] using hB n j⟩
    have hr:=vanish _ (coords n _ (roots n))
    rw [map_sub,map_pow,ha] at hr
    have hz:r (H^p-g)=0:=by rw [map_sub,map_pow]; exact hr
    obtain ⟨ar,ai⟩:=(doubleCoverMap_kernel q P _ rfl _).mp hz
    exact ⟨fun j=>Ideal.Quotient.eq_zero_iff_mem.mp (ar j),fun j=>Ideal.Quotient.eq_zero_iff_mem.mp (ai j)⟩
  have sep (x:R) (hs:∀n,x∈I^n):x=0:=by
    apply IsHausdorff.haus' (I:=I) x
    intro n
    simpa only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,sub_zero] using hs n
  refine ⟨H,sub_eq_zero.mp (QuadraticAlgebra.ext ?_ ?_)⟩
  · ext j
    exact (sep _ (fun n=>(alln n).1 j)).trans (coeff_zero j).symm
  · ext j
    exact (sep _ (fun n=>(alln n).2 j)).trans (coeff_zero j).symm

/-- A principal prime-to-residue-characteristic power of a horizontal
ideal has an exact integral root if its closed generator is normalized
and its pole bound survives reduction. -/
theorem root_of_torsion_relation {R k:Type*} [CommRing R] [IsDomain R]
    [CommRing k] [IsDomain k] (q:R→+*k) (π:R) (hn:π≠0)
    (K:RingHom.ker q=Ideal.span {π}) [IsAdicComplete (Ideal.span ({π}:Set R)) R]
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hp:P.natDegree=5) (hq:Q.natDegree=5)
    (m:ℕ) (hc:(m+1:doubleCover Q)≠0) (g h u c:doubleCover P)
    (hh:doubleCoverMap q P Q eq h≠0) (num:pole g≤(m+1)*pole (doubleCoverMap q P Q eq h))
    (gen:h^(m+1)=g*u) (unit:scalar P π∣u-1) (ord:(m+1:doubleCover P)*c=1) :
    ∃H:doubleCover P,H^(m+1)=g := by
  obtain ⟨s,init,hs⟩:=compatible_torsion_root (scalar P π) u c h g m gen unit ord
  have bh:=bounded_thickened_roots q π hn K P Q eq hp hq m hc g s
    (by rw [init];exact hh) (by rw [init];exact num) (fun n=>(hs n).1) (fun n=>(hs n).2)
  exact algebraize_root π P g s (m+1) _ (fun n=>(hs n).1) (fun n=>(hs n).2) bh

#print axioms algebraize_root
#print axioms root_of_torsion_relation
end
end BealCM.FiveFibre.OddPole
