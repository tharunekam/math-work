import CornerSavedBlockerGroup0Review
import CornerSavedBlockerGroup1Review
import CornerSavedBlockerGroup2Review
import CornerSavedBlockerGroup3Review
import CornerSavedBlockerDouble0Review
import CornerSavedBlockerDouble1Review
import CornerSavedBlockerDouble2Review
import CornerSavedBlockerDouble3Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Std.Sat
open Packing35.PatternNormalizationReview
open Packing35.CornerBlockerReview

namespace Packing35.CornerSavedBlockerReview

theorem double_rows_match (i : Fin 4) :
    (savedRows[doubleRow i]!).toFinset = literalSet (.double i) := by
  have alternatives : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    have bound := i.isLt
    omega
  rcases alternatives with h | h | h | h
  · have same : i = 0 := Fin.ext h
    subst i
    exact saved_double0_match
  · have same : i = 1 := Fin.ext h
    subst i
    exact saved_double1_match
  · have same : i = 2 := Fin.ext h
    subst i
    exact saved_double2_match
  · have same : i = 3 := Fin.ext h
    subst i
    exact saved_double3_match

theorem rowCertificate_sound (c : CNF.Clause ℕ) (kind : BlockerKind)
    (certificate : rowCertificate c kind = true) :
    c.toFinset = literalSet kind := by
  cases kind with
  | triple i =>
    change decide (c.toFinset = literalSet (.triple i)) = true at certificate
    exact of_decide_eq_true certificate
  | double i =>
    change decide (c = savedRows[doubleRow i]!) = true at certificate
    have same : c = savedRows[doubleRow i]! := of_decide_eq_true certificate
    rw [same]
    exact double_rows_match i

private theorem join_four_blocks {α : Type} (xs : List α) :
    xs.take 166 ++ ((xs.drop 166).take 166 ++
      ((xs.drop 332).take 166 ++ xs.drop 498)) = xs := by
  have first := List.take_append_drop 166 xs
  have second := List.take_append_drop 166 (xs.drop 166)
  have third := List.take_append_drop 166 (xs.drop 332)
  simp only [List.drop_drop, Nat.reduceAdd] at second third
  rw [third, second, first]

theorem all_rows_certified :
    List.Forall₂ (fun c k => rowCertificate c k = true)
      savedRows.toList savedKinds.toList := by
  have first := certifyRows_sound _ _ saved_group0_certified
  have second := certifyRows_sound _ _ saved_group1_certified
  have third := certifyRows_sound _ _ saved_group2_certified
  have fourth := certifyRows_sound _ _ saved_group3_certified
  have joined := List.rel_append first (List.rel_append second (List.rel_append third fourth))
  simpa only [join_four_blocks] using joined

/-- Every original row has its stated catalog literal set; the certificate is
    a linear list check plus four separately checked large-row equalities. -/
theorem saved_rows_match : ∀ i : Fin 662,
    (savedRows[i.val]!).toFinset = literalSet (savedKinds[i.val]!) := by
  intro i
  have hr : i.val < savedRows.size := by simpa only [savedRows_size] using i.isLt
  have hk : i.val < savedKinds.size := by simpa only [savedKinds_size] using i.isLt
  have relation := all_rows_certified.get (i := i.val)
    (by simpa using hr) (by simpa using hk)
  apply rowCertificate_sound
  simpa only [List.get_eq_getElem, Array.getElem_toList,
    getElem!_pos savedRows i.val hr, getElem!_pos savedKinds i.val hk] using relation

theorem saved_blockers_physical (a : ℕ → Bool) (H : Tile) (inside : H ⊆ region)
    (three : H.card = 3) (missing : ∀ i : PatternIndex, H ≠ pattern i)
    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H)) :
    savedBlockerFormula.eval a = true := by
  change savedRows.all (fun c => c.eval a) = true
  apply Array.all_eq_true.mpr
  intro index bounded
  have small : index < 662 := by simpa only [savedRows_size] using bounded
  have row : (savedRows[index]'bounded).toFinset = literalSet (savedKinds[index]!) := by
    simpa only [getElem!_pos savedRows index bounded] using saved_rows_match ⟨index, small⟩
  exact row_physical a H inside three missing holes (savedKinds[index]!)
    (savedRows[index]'bounded) row

#print axioms double_rows_match
#print axioms rowCertificate_sound
#print axioms all_rows_certified
#print axioms saved_rows_match
#print axioms saved_blockers_physical
end Packing35.CornerSavedBlockerReview
