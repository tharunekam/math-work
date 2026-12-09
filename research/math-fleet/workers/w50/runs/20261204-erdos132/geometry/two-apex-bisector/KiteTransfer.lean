import KiteIncidence
import KiteBudget

namespace Erdos132.KiteTransfer

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (deg edges row column twice_multiplicity)
open Erdos132.KiteIncidence
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

private theorem local_bound (A : Finset Plane) (x : Plane) (d : ℝ) :
    2*deg A x d ≤ wedges A x d+2 := by
  rw [wedge_degree]
  exact wedge_weak _

private theorem total_degree (A : Finset Plane) :
    (∑ x ∈ A, ∑ d ∈ spectrum A, deg A x d) = A.card*(A.card-1) := by
  calc
    _ = ∑ _x ∈ A, (A.card-1) := sum_congr rfl (fun _ hx => row A hx)
    _ = _ := by simp

private theorem sum_weak (A : Finset Plane) (L : Finset ℝ) :
    2*(∑ x ∈ A, ∑ d ∈ L, deg A x d) ≤
    (∑ x ∈ A, ∑ d ∈ L, wedges A x d)+2*A.card*L.card := by
  calc
    _ = ∑ x ∈ A, ∑ d ∈ L, 2*deg A x d := by simp only [Finset.mul_sum]
    _ ≤ ∑ x ∈ A, ∑ d ∈ L, (wedges A x d+2) :=
      sum_le_sum (fun x _ => sum_le_sum (fun d _ => local_bound A x d))
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem sum_strict (A : Finset Plane) (L : Finset ℝ)
    (hi : ∃ x ∈ A, ∃ d ∈ L, 2 < deg A x d) :
    2*(∑ x ∈ A, ∑ d ∈ L, deg A x d) <
    (∑ x ∈ A, ∑ d ∈ L, wedges A x d)+2*A.card*L.card := by
  obtain ⟨x,hx,d,hd,hi⟩ := hi
  have w : 2*deg A x d < wedges A x d+2 := by rw [wedge_degree]; exact wedge_strict hi
  have s : (∑ c ∈ L,2*deg A x c) < ∑ c ∈ L,(wedges A x c+2) :=
    sum_lt_sum (fun c _ => local_bound A x c) ⟨d,hd,w⟩
  calc
    _ = ∑ z ∈ A, ∑ c ∈ L, 2*deg A z c := by simp only [Finset.mul_sum]
    _ < ∑ z ∈ A, ∑ c ∈ L, (wedges A z c+2) :=
      sum_lt_sum (fun z _ => sum_le_sum (fun c _ => local_bound A z c)) ⟨x,hx,s⟩
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem high_degree (A : Finset Plane) (big : 5 ≤ A.card)
    (few : (rareDistances A).card ≤ 1) : ∃ x ∈ A, ∃ d ∈ spectrum A, 2 < deg A x d := by
  by_contra! small
  have allrare : spectrum A ⊆ rareDistances A := by
    intro d hd
    have b : (∑ x ∈ A, deg A x d) ≤ ∑ _x ∈ A,2 := sum_le_sum fun x hx => small x hx d hd
    rw [column,twice_multiplicity] at b
    simp only [Finset.sum_const, smul_eq_mul] at b
    exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,by omega⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have b : (∑ d ∈ spectrum A, deg A x d) ≤ ∑ _d ∈ spectrum A,2 :=
    sum_le_sum fun d hd => small x hx d hd
  rw [row A hx] at b
  simp only [Finset.sum_const, smul_eq_mul] at b
  have := card_le_card allrare
  omega

theorem kite_of_at_most_one_rare (A : Finset Plane) (big : 5 ≤ A.card)
    (few : (rareDistances A).card ≤ 1) : HasKite A := by
  classical
  by_contra no
  let D := spectrum A
  let n := A.card
  have hpos : 1 ≤ n := by dsimp [n]; omega
  have high := high_degree A big few
  obtain ⟨_,_,d0,hd0,_⟩ := high
  have select : ∃ r ∈ D, ∀ d ∈ D.erase r, A.card < pairMultiplicity A d := by
    have heavy {d : ℝ} (hd : d∈D) (outside : d∉rareDistances A) : A.card < pairMultiplicity A d := by
      by_contra! sml
      exact outside (mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,sml⟩)
    by_cases yes : (rareDistances A).Nonempty
    · obtain ⟨r,hr⟩ := yes
      have singleton : rareDistances A = {r} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by simpa using few)).symm
      refine ⟨r,(mem_filter.mp hr).1,?_⟩
      intro d hd
      exact heavy (mem_erase.mp hd).2 (by simpa [singleton] using (mem_erase.mp hd).1)
    · refine ⟨d0,hd0,?_⟩
      intro d hd
      exact heavy (mem_erase.mp hd).2 (fun h => yes ⟨d,h⟩)
  obtain ⟨r,hr,heavy⟩ := select
  let L := D.erase r
  let p := L.card
  let m := pairMultiplicity A r
  let q := ∑ x ∈ A, ∑ d ∈ L, deg A x d
  have card : p+1 = D.card := card_erase_add_one hr
  have mpos : 1 ≤ m := by
    obtain ⟨a,ha,e⟩ := mem_image.mp hr
    have inside : a ∈ edges A r := mem_filter.mpr ⟨ha,e⟩
    have b := card_pos.mpr (show (edges A r).Nonempty from ⟨a,inside⟩)
    rw [twice_multiplicity] at b
    dsimp [m]; omega
  have part : q+2*m = n*(n-1) := by
    calc
      _ = (∑ x ∈ A,∑ d ∈ L,deg A x d)+(∑ x ∈ A,deg A x r) := by rw [column,twice_multiplicity]
      _ = ∑ x ∈ A, ((∑ d ∈ L, deg A x d)+deg A x r) := sum_add_distrib.symm
      _ = ∑ x ∈ A, ∑ d ∈ D,deg A x d := sum_congr rfl fun x _ => sum_erase_add _ _ hr
      _ = _ := total_degree A
  have heavyMass : 2*(n+1)*p ≤ q := by
    calc
      _ = ∑ _d ∈ L,2*(n+1) := by simp [p,Nat.mul_comm]
      _ ≤ ∑ d ∈ L,∑ x ∈ A, deg A x d := by
        apply sum_le_sum
        intro d hd
        rw [column,twice_multiplicity]
        exact Nat.mul_le_mul_left 2 (heavy d hd)
      _ = _ := sum_comm
  have allW := no_kite_budget no
  have strict := sum_strict A (spectrum A) (high_degree A big few)
  rw [total_degree] at strict
  have strictB : n*(n-1) < 2*n*(p+1) := by
    rw [card]
    change A.card*(A.card-1) < 2*A.card*(spectrum A).card
    omega
  have subW : (∑ x ∈ A,∑ d ∈ L,wedges A x d) ≤ ∑ x ∈ A,∑ d ∈ spectrum A,wedges A x d :=
    sum_le_sum fun x _ => sum_le_sum_of_subset (erase_subset r D)
  have other : 2*q ≤ n*(n-1)+2*n*p :=
    (sum_weak A L).trans (Nat.add_le_add_right (subW.trans allW) _)
  have castN : ((n*(n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hpos,Nat.cast_one]
  apply Erdos132.KiteBudget.impossible (n:=(n:ℤ)) (p:=(p:ℤ)) (m:=(m:ℤ)) (q:=(q:ℤ))
  · exact_mod_cast big
  · exact_mod_cast mpos
  · rw [←castN]; exact_mod_cast part
  · exact_mod_cast heavyMass
  · rw [←castN]; exact_mod_cast strictB
  · rw [←castN]; exact_mod_cast other

/-- The exact finite Erdős 132 lower bound under absence of the four-site frame. -/
theorem two_rare_of_no_kite (A : Finset Plane) (big : 5 ≤ A.card) (no : ¬HasKite A) :
    2 ≤ (rareDistances A).card := by
  by_contra! small
  exact no (kite_of_at_most_one_rare A big (by omega))

end Erdos132.KiteTransfer
#print axioms Erdos132.KiteTransfer.kite_of_at_most_one_rare
#print axioms Erdos132.KiteTransfer.two_rare_of_no_kite
