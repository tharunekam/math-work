import CappedAxisMaskProofs
import CappedAxisWords
import ObserverChordCriterion

namespace Erdos132.CappedAxisWords
open Erdos132.CappedSparseRows (Shape)
open Erdos132.CappedAxisMasks (pair bit parallel)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ObserverChordCriterion (mixed equal_radii_iff)

private def boundaryPair (c : Shape) (a : Nat) : Prop :=
  let u := pair c a
  u.1 < 7 ∧ u.2 < 7 ∧ u.1 ≠ u.2 ∧ (c = .hex → u.1 ≠ 0 ∧ u.2 ≠ 0)

private instance (c : Shape) (a : Nat) : Decidable (boundaryPair c a) := by
  unfold boundaryPair
  infer_instance

private theorem boundary_pair (c : Shape) (a : Nat) (bound : a < length c) : boundaryPair c a := by
  cases c with
  | hex =>
    have all : ∀ j : Fin 15, boundaryPair .hex j.val := by decide +kernel
    exact all ⟨a,bound⟩
  | hept =>
    have all : ∀ j : Fin 21, boundaryPair .hept j.val := by decide +kernel
    exact all ⟨a,bound⟩

private theorem covered_mask (c : Shape) (a b : Nat) (ha : a < length c) (hb : b < length c) :
    parallel c (pair c a).1 (pair c a).2 (pair c b).1 (pair c b).2 ↔ bit c a b = true := by
  cases c with
  | hex => exact Erdos132.CappedAxisMasks.hex_parallel ⟨a,ha⟩ ⟨b,hb⟩
  | hept => exact Erdos132.CappedAxisMasks.hept_parallel ⟨a,ha⟩ ⟨b,hb⟩

/-- Convert the exact circle and measured-pair assumptions to the finite
mirror predicate consumed by the 94,509-word coverage checker. -/
theorem mirrors_of_measured (c : Shape) (w : Nat) (P : Fin 7 → Plane) (o z : Plane)
    (noncentral : z ≠ o) (distinct : Function.Injective P)
    (circle : ∀ i j : Fin 7, (c = .hex → i.val ≠ 0) → (c = .hex → j.val ≠ 0) →
      sqDist o (P i) = sqDist o (P j))
    (colors : ∀ i j : Fin 7, digit c w i.val = digit c w j.val ↔ sqDist z (P i) = sqDist z (P j))
    (measured : ∀ i j k l : Fin 7, parallel c i.val j.val k.val l.val ↔
      (mixed (P i) (P j) (P k) (P l))^2 = 4*sqDist (P i) (P j)*sqDist (P k) (P l)) :
    Mirrors c w := by
  intro a b ha hb firstEqual
  obtain ⟨ia,ja,apart,boundA⟩ := boundary_pair c a ha
  obtain ⟨kb,lb,_,boundB⟩ := boundary_pair c b hb
  let i : Fin 7 := ⟨(pair c a).1,ia⟩
  let j : Fin 7 := ⟨(pair c a).2,ja⟩
  let k : Fin 7 := ⟨(pair c b).1,kb⟩
  let l : Fin 7 := ⟨(pair c b).2,lb⟩
  have first : sqDist z (P i) = sqDist z (P j) :=
    (colors i j).mp (beq_iff_eq.mp firstEqual)
  have different : P j ≠ P i :=
    fun h => apart (congrArg Fin.val (distinct h).symm)
  have onA := circle i j (fun h => (boundA h).1) (fun h => (boundA h).2)
  have onB := circle k l (fun h => (boundB h).1) (fun h => (boundB h).2)
  have geometry := equal_radii_iff o z (P i) (P j) (P k) (P l) noncentral different onA onB first
  have ok : same c w b = true ↔ bit c a b = true := by
    change (digit c w k.val == digit c w l.val) = true ↔ _
    rw [beq_iff_eq]
    exact (colors k l).trans (geometry.trans ((measured i j k l).symm.trans (covered_mask c a b ha hb)))
  cases hs : same c w b <;> cases ht : bit c a b <;> simp [hs,ht] at ok ⊢

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.mirrors_of_measured
