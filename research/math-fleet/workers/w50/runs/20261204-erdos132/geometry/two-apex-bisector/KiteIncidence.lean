import PinnedIncidences
import Mathlib.Tactic

namespace Erdos132.KiteIncidence

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (neighbors deg row column twice_multiplicity)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- An ordered base with two distinct equidistant apices. The apices are
automatically different from both endpoints, by positivity of distance. -/
def HasKite (A : Finset Plane) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ x ∈ A, ∃ y ∈ A,
    x ≠ y ∧ dist x a = dist x b ∧ dist y a = dist y b

noncomputable def bases (A : Finset Plane) (x : Plane) :=
  A.offDiag.filter (fun ab => dist x ab.1 = dist x ab.2)

noncomputable def wedges (A : Finset Plane) (x : Plane) (d : ℝ) : ℕ :=
  (neighbors A x d).offDiag.card

theorem wedge_degree (A : Finset Plane) (x : Plane) (d : ℝ) :
    wedges A x d = deg A x d * (deg A x d - 1) := by
  simp only [wedges, deg, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

theorem bases_row {A : Finset Plane} {x : Plane} (hx : x ∈ A) :
    (bases A x).card = ∑ d ∈ spectrum A, wedges A x d := by
  classical
  have nz {p : Plane × Plane} (hp : p ∈ bases A x) :
      x ≠ p.1 ∧ x ≠ p.2 := by
    obtain ⟨ab,e⟩ := mem_filter.mp hp
    obtain ⟨_,_,ne⟩ := mem_offDiag.mp ab
    constructor
    · intro h
      have z : dist x p.2 = 0 := e.symm.trans (dist_eq_zero.mpr h)
      exact ne (h.symm.trans (dist_eq_zero.mp z))
    · intro h
      have z : dist x p.1 = 0 := e.trans (dist_eq_zero.mpr h)
      exact ne ((dist_eq_zero.mp z).symm.trans h)
  have inside (p) (hp : p ∈ bases A x) : dist x p.1 ∈ spectrum A :=
    mem_image.mpr ⟨(x,p.1),mem_offDiag.mpr ⟨hx,(mem_offDiag.mp (mem_filter.mp hp).1).1,(nz hp).1⟩,rfl⟩
  rw [card_eq_sum_card_fiberwise inside]
  apply sum_congr rfl
  intro d hd
  unfold wedges
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨hb,bc⟩ := mem_filter.mp hp
    obtain ⟨ab,e⟩ := mem_filter.mp hb
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp ab
    exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨(nz hb).1.symm,a⟩,bc⟩,
      mem_filter.mpr ⟨mem_erase.mpr ⟨(nz hb).2.symm,b⟩,e.symm.trans bc⟩,ne⟩
  · intro hp
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hp
    obtain ⟨a,ha⟩ := mem_filter.mp a
    obtain ⟨b,hb⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨(mem_erase.mp a).2,(mem_erase.mp b).2,ne⟩,ha.trans hb.symm⟩,ha⟩

/-- The same ordered base can be counted from at most one apex on a kite-free board. -/
theorem no_kite_budget {A : Finset Plane} (no : ¬HasKite A) :
    (∑ x ∈ A, ∑ d ∈ spectrum A, wedges A x d) ≤ A.card*(A.card-1) := by
  classical
  have separate : (↑A : Set Plane).PairwiseDisjoint (bases A) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro q qp qr
    obtain ⟨qA,eq⟩ := mem_filter.mp qp
    obtain ⟨a,b,ab⟩ := mem_offDiag.mp qA
    exact no ⟨q.1,a,q.2,b,ab,x,hx,y,hy,ne,eq,(mem_filter.mp qr).2⟩
  have small : A.biUnion (bases A) ⊆ A.offDiag := by
    intro q hq
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp hx).1
  calc
    _ = ∑ x ∈ A, (bases A x).card := sum_congr rfl fun _ h => (bases_row h).symm
    _ = (A.biUnion (bases A)).card := (card_biUnion separate).symm
    _ ≤ A.offDiag.card := card_le_card small
    _ = _ := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]

theorem wedge_weak (r : ℕ) : 2*r ≤ r*(r-1)+2 := by
  cases r with
  | zero => decide
  | succ r =>
    cases r with
    | zero => decide
    | succ u => simp only [Nat.succ_sub_one]; nlinarith

theorem wedge_strict {r : ℕ} (big : 2 < r) : 2*r < r*(r-1)+2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
  rw [hk]; have : 3+k-1 = k+2 := by omega
  rw [this]; nlinarith

end Erdos132.KiteIncidence
#print axioms Erdos132.KiteIncidence.bases_row
#print axioms Erdos132.KiteIncidence.no_kite_budget
#print axioms Erdos132.KiteIncidence.wedge_strict
