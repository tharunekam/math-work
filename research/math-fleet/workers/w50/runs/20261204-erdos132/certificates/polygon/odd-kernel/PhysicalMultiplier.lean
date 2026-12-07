import CompressedCyclotomic
import PhysicalOldSpokes

namespace Erdos132.TraceGalois
open Finset
open scoped ComplexConjugate Classical

/-- Uniform site cap at any reduced cyclotomic multiplier 2≤k<m, on
actual complex observers reduced directly to the field action. -/
theorem old_spokes_at_multiplier {m k : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (coprime : Nat.Coprime k m) (large : 2≤k) (small : k<m)
    (p : ℂ) (away : p≠0) (nonunit : ‖p‖≠1) (S : Finset ℂ)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ dist p x=dist 1 y) : S.card≤2*k := by
  apply descend_actual_sites prim (1-p*conj p) (conj p) p (2*k) (by omega) S
  · intro x hx
    obtain ⟨xr,y,yr,eq⟩ := hits x hx
    exact ⟨xr,y,yr,Erdos132.DiamondPhysical.old_trace
      (Complex.norm_eq_one_of_pow_eq_one xr (NeZero.ne m))
      (Complex.norm_eq_one_of_pow_eq_one yr (NeZero.ne m)) eq⟩
  · intro K _ _ C U V cE _ vE T hit
    obtain ⟨σ,action⟩ := exists_power m k K coprime small
    apply compressed_sites σ action large C U V _ _ T hit
    · intro eq
      exact Erdos132.DiamondPhysical.shifted nonunit (cE.symm.trans
        (congrArg (fun z : K => (z : ℂ)) eq))
    · intro eq
      exact away (vE.symm.trans (congrArg (fun z : K => (z : ℂ)) eq))

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.old_spokes_at_multiplier
