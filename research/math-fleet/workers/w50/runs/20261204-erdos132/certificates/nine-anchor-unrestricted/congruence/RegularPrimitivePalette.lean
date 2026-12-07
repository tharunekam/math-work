import RegularStepDistances
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.RegularPathRigidity

theorem stock_root (n : ℕ) (hn : n≠0) :
    ∃ z : ℂ,‖z‖=1 ∧ z^n=1 ∧ ∀ a<n,∀ b<n,z^a=z^b → a=b := by
  let z := Complex.exp (2*Real.pi*Complex.I/n)
  have h : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  have normPower : ‖z‖^n=1 := by rw [←norm_pow,h.pow_eq_one,norm_one]
  have unit : ‖z‖=1 := by
    rcases lt_trichotomy ‖z‖ 1 with less | equal | more
    · exact False.elim ((pow_lt_one₀ (norm_nonneg z) less hn).ne normPower)
    · exact equal
    · exact False.elim ((one_lt_pow₀ more hn).ne' normPower)
  exact ⟨z,unit,h.pow_eq_one,fun _ ha _ hb e => h.pow_inj ha hb e⟩

theorem half_chords_distinct {z : ℂ} {n : ℕ} (unit : ‖z‖=1)
    (faithful : ∀ a<n,∀ b<n,z^a=z^b → a=b) {a b : ℕ}
    (pa : 0<a) (pb : 0<b) (ha : 2*a≤n) (hb : 2*b≤n)
    (same : ‖z^a-1‖=‖z^b-1‖) : a=b := by
  have hu (i : ℕ) : ‖z^i‖=1 := by rw [norm_pow,unit,one_pow]
  rcases unit_chord (hu a) (hu b) same with eq | inv
  · exact faithful a (by omega) b (by omega) eq
  · by_contra distinct
    have small : a+b<n := by omega
    have h : z^(a+b)=z^0 := by simpa only [pow_add,pow_zero] using inv
    have zero := faithful (a+b) small 0 (by omega) h
    omega

theorem thirteen_spoke {z : ℂ} (unit : ‖z‖=1) (period : z^13=1)
    (faithful : ∀ a<13,∀ b<13,z^a=z^b → a=b) {j : ℕ} (pos : 0<j) (small : j<13) :
    ‖z^j-1‖≠1 := by
  intro chord
  have hu : ‖z^j‖=1 := by rw [norm_pow,unit,one_pow]
  have sixth := unit_chord_one_sixth hu chord
  have thirteenth : (z^j)^13=1 := by
    calc (z^j)^13=(z^13)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = 1 := by rw [period,one_pow]
  have fixed : z^j=1 := by
    calc z^j = z^j*((z^j)^6)^2 := by rw [sixth]; ring
      _ = (z^j)^13 := by ring
      _ = 1 := thirteenth
  have zero := faithful j small 0 (by decide) (by simpa only [pow_zero] using fixed)
  omega

theorem twelve_spoke {z : ℂ} (unit : ‖z‖=1) (period : z^12=1)
    (faithful : ∀ a<12,∀ b<12,z^a=z^b → a=b) : ‖z^2-1‖=1 := by
  have no (j : ℕ) (pos : 0<j) (bound : j<12) : z^j≠1 := by
    intro eq
    have zero := faithful j bound 0 (by decide) (by simpa only [pow_zero] using eq)
    omega
  have sixth : z^6= -1 := by
    have fact : (z^6-1)*(z^6+1)=0 := by linear_combination period
    have h := (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr (no 6 (by decide) (by decide)))
    linear_combination h
  have other : z^2+1≠0 := by
    intro eq
    have neg : z^2= -1 := by linear_combination eq
    apply no 4 (by decide) (by decide)
    calc z^4=(z^2)^2 := by ring
      _ = 1 := by rw [neg]; norm_num
  apply (unit_chord_one_iff (by rw [norm_pow,unit,one_pow] : ‖z^2‖=1)).2
  have prod : (z^2+1)*((z^2)^2-z^2+1)=0 := by linear_combination sixth
  exact (mul_eq_zero.mp prod).resolve_left other

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.stock_root
#print axioms Erdos132.RegularPathRigidity.half_chords_distinct
#print axioms Erdos132.RegularPathRigidity.thirteen_spoke
#print axioms Erdos132.RegularPathRigidity.twelve_spoke
