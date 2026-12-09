import CoreFourSupportedObserver
import CoreFourUnorderedPairs
import PhysicalCatalogueTransport

namespace Erdos132.CoreFourSupportedPair

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.CoreFourObserverEntries
open scoped Classical

def joinedTwo (left right : Fin 6 → Fin 7) (rank : Fin 7) (i j : Fin 8) : Fin 7 :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then core ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if j.val = 6 then left ⟨i.val, hi⟩ else right ⟨i.val, hi⟩
  else rank

def first : Fin 7 ↪ Fin 8 where
  toFun := ![0, 1, 2, 3, 4, 5, 6]
  inj' := by decide +kernel

def second : Fin 7 ↪ Fin 8 where
  toFun := ![0, 1, 2, 3, 4, 5, 7]
  inj' := by decide +kernel

private theorem first_order : ∀ i j : Fin 7, i < j → first i < first j := by decide +kernel
private theorem second_order : ∀ i j : Fin 7, i < j → second i < second j := by decide +kernel

private theorem first_matches (left right : Fin 6 → Fin 7) (rank : Fin 7) :
    ∀ i j : Fin 7, i < j →
      joinedTwo left right rank (first i) (first j) = joined left i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;> simp_all [first, joinedTwo, joined]

private theorem second_matches (left right : Fin 6 → Fin 7) (rank : Fin 7) :
    ∀ i j : Fin 7, i < j →
      joinedTwo left right rank (second i) (second j) = joined right i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;> simp_all [second, joinedTwo, joined]

private theorem generic_pair (a b : Fin 6) (rank : Fin 7) :
    joinedTwo (generic a) (generic b) rank =
      Erdos132.CoreFourGenericPairCover.joinedLabel a b rank := rfl

theorem contains_observers {ambient : Finset Plane}
    (left right : Fin 6 → Fin 7) (rank : Fin 7)
    (actual : Erdos132.PhysicalCatalogueTransport.Contains ambient (joinedTwo left right rank)) :
    Erdos132.PhysicalCatalogueTransport.Contains ambient (joined left) ∧
      Erdos132.PhysicalCatalogueTransport.Contains ambient (joined right) := by
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  constructor
  · refine ⟨p ∘ first, x, injective.comp first.injective, distinct,
      (fun i => inside (first i)), ?_⟩
    intro i j ordered
    have edge := measured (first i) (first j) (first_order i j ordered)
    simpa only [first_matches left right rank i j ordered] using edge
  · refine ⟨p ∘ second, x, injective.comp second.injective, distinct,
      (fun i => inside (second i)), ?_⟩
    intro i j ordered
    have edge := measured (second i) (second j) (second_order i j ordered)
    simpa only [second_matches left right rank i j ordered] using edge

/-- Two supported physical observers are impossible when every seven-site
deletion set of the eight sites has seven ordinary distances. -/
theorem excludes (left right : Fin 6 → Fin 7) (rank : Fin 7)
    (p : Fin 8 → Plane) (injective : Function.Injective p)
    (x : Fin 7 → ℝ) (distinct : Function.Injective x)
    (measured : ∀ i j, i < j →
      sqDist (p i) (p j) = x (joinedTwo left right rank i j))
    (leftSupported : ∀ omitted, (Erdos132.CoreFourSupport.table omitted).Valid left)
    (rightSupported : ∀ omitted, (Erdos132.CoreFourSupport.table omitted).Valid right)
    (large : ∀ omitted : Fin 8,
      7 ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card) : False := by
  have leftModel : Realizable (joined left) := by
    refine ⟨p ∘ first, x, injective.comp first.injective, distinct, ?_⟩
    intro i j ordered
    have edge := measured (first i) (first j) (first_order i j ordered)
    simpa only [first_matches left right rank i j ordered] using edge
  have rightModel : Realizable (joined right) := by
    refine ⟨p ∘ second, x, injective.comp second.injective, distinct, ?_⟩
    intro i j ordered
    have edge := measured (second i) (second j) (second_order i j ordered)
    simpa only [second_matches left right rank i j ordered] using edge
  obtain ⟨a, leftEqual⟩ := Erdos132.CoreFourSupportedObserver.profile left leftSupported leftModel
  obtain ⟨b, rightEqual⟩ := Erdos132.CoreFourSupportedObserver.profile right rightSupported rightModel
  apply Erdos132.CoreFourUnorderedPairs.excludes_measured a b rank p injective x distinct ?_ large
  intro i j ordered
  simpa only [leftEqual, rightEqual, generic_pair] using measured i j ordered

end Erdos132.CoreFourSupportedPair

#print axioms Erdos132.CoreFourSupportedPair.contains_observers
#print axioms Erdos132.CoreFourSupportedPair.excludes
