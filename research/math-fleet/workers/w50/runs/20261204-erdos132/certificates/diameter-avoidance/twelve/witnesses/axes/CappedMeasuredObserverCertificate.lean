import ObserverChordScale
import CappedFiniteObserverCertificate

namespace Erdos132.CappedAxisWords
open Lean.Grind
open Erdos132.CappedSparseRows (Shape Certificate verify)
open Erdos132.CappedAxisMasks (pair parallel)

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

/-- An actual noncentral observer in two coordinates yields an integral obstruction
from the exact finite archive whenever its normalized edge table represents the chart. -/
theorem measured_observer_certificate {R : Type u} [Field R] [IsCharP R 0]
    {S : Type v} (coordinate : S → Fin 2 → R) (d : S → S → R)
    (extensional : ∀ p q, (∀ i,coordinate p i=coordinate q i) → p=q)
    (formula : ∀ p q, d p q =
      (coordinate p 0-coordinate q 0)^2+(coordinate p 1-coordinate q 1)^2)
    (c : Shape) (w : Nat) (bound : w < radix c ^ 7) (activeWord : active c w = true)
    (P : Fin 7 → S) (o z : S) (noncentral : z ≠ o)
    (distinct : ∀ {i j}, P i = P j → i = j)
    (circle : ∀ i j : Fin 7, (c = .hex → i.val ≠ 0) → (c = .hex → j.val ≠ 0) →
      d o (P i) = d o (P j))
    (colors : ∀ i j : Fin 7, digit c w i.val = digit c w j.val ↔ d z (P i) = d z (P j))
    (q : Fin 7 → Fin 7 → R) (s : R) (hs : s ≠ 0)
    (normalized : ∀ i j, q i j = d (P i) (P j)/s)
    (measured : ∀ i j k l : Fin 7,
      parallel c i.val j.val k.val l.val ↔
      (q i l+q j k-(q i k+q j l))*(q i l+q j k-(q i k+q j l))=4*(q i j*q k l)) :
    ∃ index group, ∃ cert : Certificate,
      index < (representatives c).size ∧ group < (actions c).size ∧
      (∀ j, j < 7 → digit c w j = digit c (representative c index) (relabel c group j)) ∧
      cert.chart = c ∧ cert.observer = representative c index ∧ verify cert = true := by
  apply certified_parallel_word c w bound activeWord
  intro a b ha hb firstEqual
  obtain ⟨ia,ja,apart,boundA⟩ := boundary_pair c a ha
  obtain ⟨kb,lb,_,boundB⟩ := boundary_pair c b hb
  let i : Fin 7 := ⟨(pair c a).1,ia⟩
  let j : Fin 7 := ⟨(pair c a).2,ja⟩
  let k : Fin 7 := ⟨(pair c b).1,kb⟩
  let l : Fin 7 := ⟨(pair c b).2,lb⟩
  have first : d z (P i) = d z (P j) := (colors i j).mp (beq_iff_eq.mp firstEqual)
  have different : P j ≠ P i := fun h => apart (congrArg Fin.val (distinct h).symm)
  have onA := circle i j (fun h => (boundA h).1) (fun h => (boundA h).2)
  have onB := circle k l (fun h => (boundB h).1) (fun h => (boundB h).2)
  have geometry := ObserverChordPolynomial.measured_iff coordinate d extensional formula
    o z (P i) (P j) (P k) (P l) noncentral different onA onB first
  have chart := measured i j k l
  simp only [normalized] at chart
  change (digit c w k.val == digit c w l.val) = true ↔ _
  rw [beq_iff_eq]
  exact (colors k l).trans (geometry.trans
    ((ObserverChordPolynomial.common_scale _ _ _ _ _ _ _ hs).symm.trans chart.symm))

end Erdos132.CappedAxisWords

#print axioms Erdos132.CappedAxisWords.measured_observer_certificate
