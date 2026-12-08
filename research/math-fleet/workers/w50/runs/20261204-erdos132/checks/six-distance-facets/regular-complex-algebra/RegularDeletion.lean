import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RegularDeletion

open Finset
open scoped ComplexConjugate

/-- Vertices of a regular n-gon are a translated fibre of the complex n-th power. -/
def powerFibre (n : ℕ) (center value : ℂ) : Set ℂ :=
  {z | (z-center)^n = value}

private theorem same_norm_product {n : ℕ} (hn : n ≠ 0) {a w x y : ℂ}
    (hx : x ∈ powerFibre n a w) (hy : y ∈ powerFibre n a w) :
    (x-a)*(conj x-conj a) = (y-a)*(conj y-conj a) := by
  change (x-a)^n = w at hx
  change (y-a)^n = w at hy
  have h := congrArg Complex.normSq (hx.trans hy.symm)
  simp only [map_pow] at h
  have same := (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hn).mp h
  simpa only [← Complex.mul_conj,map_sub] using congrArg Complex.ofReal same

private theorem common_chord {x y a b X Y A B : ℂ} (xy : x ≠ y)
    (left : (x-a)*(X-A) = (y-a)*(Y-A)) (right : (x-b)*(X-B) = (y-b)*(Y-B)) :
    (b-a)*(X-A) - (B-A)*(y-a) = 0 := by
  have line : (b-a)*(X-Y) + (B-A)*(x-y) = 0 := by linear_combination left - right
  have product : (x-y)*((b-a)*(X-A) - (B-A)*(y-a)) = 0 := by
    linear_combination (b-a)*left - (y-a)*line
  exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr xy)

/-- Three distinct common vertices determine the whole regular polygon,
including its center and the phase of its vertices. -/
theorem regular_sets_equal {n : ℕ} (hn : n ≠ 0) {a b u v x y z : ℂ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xa : x ∈ powerFibre n a u) (ya : y ∈ powerFibre n a u) (za : z ∈ powerFibre n a u)
    (xb : x ∈ powerFibre n b v) (yb : y ∈ powerFibre n b v) (zb : z ∈ powerFibre n b v) :
    powerFibre n a u = powerFibre n b v := by
  have at_y := common_chord xy (same_norm_product hn xa ya) (same_norm_product hn xb yb)
  have at_z := common_chord xz (same_norm_product hn xa za) (same_norm_product hn xb zb)
  have product : (conj b-conj a)*(y-z)=0 := by linear_combination at_z - at_y
  have same_conj := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr yz))
  have centers : b=a := by simpa using congrArg (starRingEnd ℂ) same_conj
  subst b
  change (x-a)^n = u at xa
  change (x-a)^n = v at xb
  rw [xa.symm.trans xb]

/-- Two distinct deletions from at least five sites cannot both be regular
polygons with the same positive exponent. -/
theorem two_deletions_cannot_both_be_regular {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (five : 5 ≤ A.card) {p q a b u v : ℂ} (hp : p ∈ A) (hq : q ∈ A)
    (different : p ≠ q)
    (first : (↑(A.erase p) : Set ℂ) = powerFibre n a u)
    (second : (↑(A.erase q) : Set ℂ) = powerFibre n b v) : False := by
  classical
  let common := (A.erase p).erase q
  have three : 2 < common.card := by
    simp only [common,card_erase_of_mem (mem_erase.mpr ⟨different.symm,hq⟩),card_erase_of_mem hp]
    omega
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp three
  have both (t : ℂ) (ht : t ∈ common) : t ∈ powerFibre n a u ∧ t ∈ powerFibre n b v := by
    obtain ⟨nq,erased⟩ := mem_erase.mp ht
    exact ⟨first ▸ erased, second ▸ mem_erase.mpr ⟨nq,(mem_erase.mp erased).2⟩⟩
  have same := regular_sets_equal hn xy xz yz (both _ hx).1 (both _ hy).1 (both _ hz).1
    (both _ hx).2 (both _ hy).2 (both _ hz).2
  have sameE : (↑(A.erase p) : Set ℂ) = ↑(A.erase q) := first.trans (same.trans second.symm)
  have qmem : q ∈ (↑(A.erase p) : Set ℂ) := mem_erase.mpr ⟨different.symm,hq⟩
  have never : q ∉ A.erase q := notMem_erase _ _
  exact never (sameE ▸ qmem)

end Erdos132.RegularDeletion

#print axioms Erdos132.RegularDeletion.regular_sets_equal
#print axioms Erdos132.RegularDeletion.two_deletions_cannot_both_be_regular
