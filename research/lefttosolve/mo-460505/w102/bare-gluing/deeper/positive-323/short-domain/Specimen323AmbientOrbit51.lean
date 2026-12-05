import SignedThirdExclusion

namespace PlaneTranslateCertificate

/-- The distinct-point capacity used by the explicit ambient hull certificates. -/
def AtMost27 {Plane : Type} (I : Incidence (Fin 2187) Plane) : Prop :=
  ∀ (P : Plane) (xs : List (Fin 2187)), xs.Nodup →
    (∀ x ∈ xs, I.member P x) → xs.length ≤ 27

/-- A signed value and coordinate equality certify an actual collinear triple. -/
theorem certified_signed_join {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (distinct : x ≠ y) (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, encoded⟩ := C.through x y distinct
  rw [axis, value] at encoded
  have same : w = z := Fin.ext (encoded.trans third)
  exact same ▸ col

/-- The entries of the original specimen-323 catalogue used by the 25 joins. -/
def orbit51BareEntries : List (Nat × Nat) :=
  [(3, 1856), (4, 734), (47, 765), (99, 92), (101, 453), (122, 687), (137, 472), (243, 254), (244, 972), (262, 254), (263, 281), (283, 687), (298, 2049), (299, 281), (338, 472), (356, 1102), (1215, 999), (1421, 1936)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- A plane through the three physical seeds would contain 28 distinct points if
    the bare specimen assigned signed sum 667 on axis 51. -/
theorem specimen323_excludes_orbit51 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cap : AtMost27 I)
    (fixed : ∀ d t : Nat, (d,t) ∈ orbit51BareEntries → D d = t)
    (triangle : ∃ P, I.member P 0 ∧ I.member P 101 ∧ I.member P 8) : D 51 ≠ 667 := by
  intro h51
  obtain ⟨P, h0, h101, h8⟩ := triangle
  have col : I.collinear 0 51 706 :=
    certified_signed_join I D C 0 51 706 51 667 (by decide) (by decide) h51 (by decide)
  have h359 : D 359 = 667 := (E.sums 0 51 706 col).2.2
  have step (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (hy : I.member P y)
      (ne : x ≠ y) (ax : pairAxis x.val y.val = d) (v : D d = t)
      (hz : thirdLabel t x.val y.val = z.val) : I.member P z :=
    I.lineClosed P x y z ne hx hy (certified_signed_join I D C x y z d t ne ax v hz)
  have h355 := step 101 0 355 101 453 h101 h0 (by decide) (by decide) (fixed 101 453 (by decide)) (by decide)
  have h735 := step 8 0 735 4 734 h8 h0 (by decide) (by decide) (fixed 4 734 (by decide)) (by decide)
  have h397 := step 355 8 397 359 667 h355 h8 (by decide) (by decide) h359 (by decide)
  have h137 := step 397 101 137 299 281 h397 h101 (by decide) (by decide) (fixed 299 281 (by decide)) (by decide)
  have h813 := step 397 735 813 1421 1936 h397 h735 (by decide) (by decide) (fixed 1421 1936 (by decide)) (by decide)
  have h338 := step 137 0 338 137 472 h137 h0 (by decide) (by decide) (fixed 137 472 (by decide)) (by decide)
  have h1056 := step 338 355 1056 47 765 h338 h355 (by decide) (by decide) (fixed 47 765 (by decide)) (by decide)
  have h824 := step 1056 813 824 243 254 h1056 h813 (by decide) (by decide) (fixed 243 254 (by decide)) (by decide)
  have h122 := step 824 338 122 1215 999 h824 h338 (by decide) (by decide) (fixed 1215 999 (by decide)) (by decide)
  have h568 := step 122 0 568 122 687 h122 h0 (by decide) (by decide) (fixed 122 687 (by decide)) (by decide)
  have h140 := step 122 355 140 263 281 h122 h355 (by decide) (by decide) (fixed 263 281 (by decide)) (by decide)
  have h501 := step 122 137 501 51 667 h122 h137 (by decide) (by decide) h51 (by decide)
  have h587 := step 568 101 587 262 254 h568 h101 (by decide) (by decide) (fixed 262 254 (by decide)) (by decide)
  have h1671 := step 568 137 1671 298 2049 h568 h137 (by decide) (by decide) (fixed 298 2049 (by decide)) (by decide)
  have h519 := step 140 101 519 51 667 h140 h101 (by decide) (by decide) h51 (by decide)
  have h1915 := step 140 137 1915 3 1856 h140 h137 (by decide) (by decide) (fixed 3 1856 (by decide)) (by decide)
  have h638 := step 501 101 638 338 472 h501 h101 (by decide) (by decide) (fixed 338 472 (by decide)) (by decide)
  have h1268 := step 519 137 1268 356 1102 h519 h137 (by decide) (by decide) (fixed 356 1102 (by decide)) (by decide)
  have h215 := step 1915 1671 215 244 972 h1915 h1671 (by decide) (by decide) (fixed 244 972 (by decide)) (by decide)
  have h516 := step 638 355 516 283 687 h638 h355 (by decide) (by decide) (fixed 283 687 (by decide)) (by decide)
  have h107 := step 516 137 107 359 667 h516 h137 (by decide) (by decide) h359 (by decide)
  have h469 := step 516 501 469 51 667 h516 h501 (by decide) (by decide) h51 (by decide)
  have h1559 := step 516 519 1559 3 1856 h516 h519 (by decide) (by decide) (fixed 3 1856 (by decide)) (by decide)
  have h1930 := step 107 101 1930 3 1856 h107 h101 (by decide) (by decide) (fixed 3 1856 (by decide)) (by decide)
  have h25 := step 107 8 25 99 92 h107 h8 (by decide) (by decide) (fixed 99 92 (by decide)) (by decide)
  let xs : List (Fin 2187) := [0, 101, 8, 355, 735, 397, 137, 813, 338, 1056, 824, 122, 568, 140, 501, 587, 1671, 519, 1915, 638, 1268, 215, 516, 107, 469, 1559, 1930, 25]
  have incl : ∀ u ∈ xs, I.member P u := by
    intro u hu
    change u ∈ ([0, 101, 8, 355, 735, 397, 137, 813, 338, 1056, 824, 122, 568, 140, 501, 587, 1671, 519, 1915, 638, 1268, 215, 516, 107, 469, 1559, 1930, 25] : List (Fin 2187)) at hu
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h0
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h101
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h8
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h355
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h735
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h397
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h137
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h813
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h338
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1056
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h824
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h122
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h568
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h140
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h501
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h587
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1671
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h519
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1915
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h638
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1268
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h215
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h516
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h107
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h469
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1559
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h1930
    rcases List.mem_cons.mp hu with eq | hu
    · exact eq.symm ▸ h25
    exact (List.not_mem_nil hu).elim
  have bound := cap P xs (by decide) incl
  exact (show ¬ 28 ≤ 27 by decide) bound

end PlaneTranslateCertificate
