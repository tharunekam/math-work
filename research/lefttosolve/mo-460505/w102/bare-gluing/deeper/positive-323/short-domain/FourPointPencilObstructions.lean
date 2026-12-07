import FourSignedCommonPoints
import SignedThirdExclusion

namespace PlaneTranslateCertificate.FourPointPencil

private theorem ipthrough {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (ax : pairAxis x.val y.val = d) (s : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y ne
  rw [ax, s] at hw
  have same : w = z := Fin.ext (hw.trans third)
  exact same ▸ col

private theorem ipline {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (sign : D d = t)
    (h : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val ∧
      tripleSum x.val y.val z.val = t ∧ z ≠ x ∧ thirdLabel t z.val x.val = y.val) :
    I.member P y ↔ I.member P z := by
  obtain ⟨ne,ax,third,total,ne',third'⟩ := h
  have col := ipthrough I D C x y z d t ne ax sign third
  have rev := ((E.sums x y z col).2.2).trans total
  constructor
  · intro hy
    exact I.lineClosed P x y z ne hx hy col
  · intro hz
    exact I.lineClosed P z x y ne' hz hx (ipthrough I D C z x y _ t ne' rfl rev third')

private theorem iparms {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (y z : Fin 2187) (t a b : Nat)
    (sig : D 41 = t)
    (h : (0 : Fin 2187) ≠ y ∧ pairAxis 0 y.val = 41 ∧ thirdLabel t 0 y.val = z.val ∧
      tripleSum 0 y.val z.val = t ∧ pairAxis y.val z.val = a ∧ pairAxis z.val 0 = b) :
    D a = t ∧ D b = t := by
  obtain ⟨ne,ax,third,total,a',b'⟩ := h
  obtain ⟨_,wa,wb⟩ := E.sums 0 y z (ipthrough I D C 0 y z 41 t ne ax sig third)
  rw [← a', ← b']
  exact ⟨wa.trans total,wb.trans total⟩

/-- Signed total 179 contradicts the indicated incidences of specimen 323. -/
theorem specimen323_excludes_41_179 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h26307 : I.member (P 12) 63 ↔ I.member (P 12) 0)
    (h26326 : I.member (P 12) 82 ↔ I.member (P 12) 0)
    (h26390 : I.member (P 12) 146 ↔ I.member (P 12) 0)
    (h26412 : I.member (P 12) 168 ↔ I.member (P 12) 114)
    (h67813 : I.member (P 31) 16 ↔ I.member (P 31) 0)
    (h67842 : I.member (P 31) 45 ↔ I.member (P 12) 79)
    (h67918 : I.member (P 31) 121 ↔ I.member (P 31) 0)
    (h67924 : I.member (P 31) 127 ↔ I.member (P 31) 0)
    (h68010 : I.member (P 31) 213 ↔ I.member (P 31) 159)
    (h553459 : I.member (P 253) 148 ↔ I.member (P 253) 0)
    (h553483 : I.member (P 253) 172 ↔ I.member (P 31) 63)
    (h553521 : I.member (P 253) 210 ↔ I.member (P 12) 79)
    (m26244 : I.member (P 12) 0)
    (m67797 : I.member (P 31) 0)
    (m553311 : I.member (P 253) 0)
    (n67860 : ¬ I.member (P 31) 63) : D 41 ≠ 179 := by
  intro assumed
  have orbit := iparms I D C E 41 219 179 146 114 assumed (by decide)
  have s146 : D 146 = 179 := orbit.1
  have s114 : D 114 = 179 := orbit.2
  have e0 : I.member (P 12) 114 ↔ I.member (P 12) 0 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 12) 0 114 146 114 179 m26244 s114 (by decide)).trans h26390)
  have e1 : I.member (P 31) 0 ↔ I.member (P 31) 159 :=
    h67918.symm.trans ((ipline I D C E (P 31) 16 121 159 114 179 (h67813.mpr m67797) s114 (by decide)).trans (Iff.rfl))
  have e2 : I.member (P 31) 63 ↔ I.member (P 12) 79 :=
    h553483.symm.trans ((ipline I D C E (P 253) 148 172 210 114 179 (h553459.mpr m553311) s114 (by decide)).trans h553521)
  have move (x y : Fin 2187) (h : addDigits 7 45 x.val = y.val) : I.translatePoint 45 x = y :=
    Fin.ext ((E.pointAction 45 x).trans h)
  have inside : I.member (P 31) 45 :=
    transfer_of_four_translated_signed_points I D E (P 12) (P 31) 45 63 82 114 168 0 127 159 213 0 45
      (h26307.mpr m26244) (h26326.mpr m26244) (e0.mpr m26244) (h26412.mpr (e0.mpr m26244)) m67797 (h67924.mpr m67797) (e1.mp m67797) (h68010.mpr (e1.mp m67797))
      (move 63 0 (by decide)) (move 82 127 (by decide)) (move 114 159 (by decide)) (move 168 213 (by decide)) (move 0 45 (by decide))
      (by decide) m26244
  exact (fun hx => (fun hx => n67860 (e2.mpr hx)) (h67842.mp hx)) inside

/-- Signed total 199 contradicts the indicated incidences of specimen 323. -/
theorem specimen323_excludes_41_199 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2272 : I.member (P 1) 85 ↔ I.member (P 1) 13)
    (h2310 : I.member (P 1) 123 ↔ I.member (P 1) 0)
    (h2388 : I.member (P 1) 201 ↔ I.member (P 1) 0)
    (h2677 : I.member (P 1) 490 ↔ I.member (P 1) 0)
    (h2730 : I.member (P 1) 543 ↔ I.member (P 1) 13)
    (h2813 : I.member (P 1) 626 ↔ I.member (P 1) 13)
    (h290876 : I.member (P 133) 5 ↔ I.member (P 133) 0)
    (h290914 : I.member (P 133) 43 ↔ I.member (P 0) 6)
    (h363098 : I.member (P 166) 56 ↔ I.member (P 166) 0)
    (h363178 : I.member (P 166) 136 ↔ I.member (P 166) 0)
    (h363180 : I.member (P 166) 138 ↔ I.member (P 166) 0)
    (h363293 : I.member (P 166) 251 ↔ I.member (P 133) 163)
    (h363485 : I.member (P 166) 443 ↔ I.member (P 166) 98)
    (m2187 : I.member (P 1) 0)
    (m290871 : I.member (P 133) 0)
    (m363042 : I.member (P 166) 0)
    (n6 : ¬ I.member (P 0) 6) : D 41 ≠ 199 := by
  intro assumed
  have orbit := iparms I D C E 41 170 199 123 85 assumed (by decide)
  have s123 : D 123 = 199 := orbit.1
  have s85 : D 85 = 199 := orbit.2
  have e0 : I.member (P 1) 13 ↔ I.member (P 1) 0 :=
    h2272.symm.trans ((ipline I D C E (P 1) 0 85 123 85 199 m2187 s85 (by decide)).trans h2310)
  have e1 : I.member (P 0) 6 ↔ I.member (P 133) 163 :=
    h290914.symm.trans ((ipline I D C E (P 133) 5 43 163 41 199 (h290876.mpr m290871) assumed (by decide)).trans (Iff.rfl))
  have e2 : I.member (P 166) 98 ↔ I.member (P 166) 0 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 166) 56 98 138 123 199 (h363098.mpr m363042) s123 (by decide)).trans h363180)
  have move (x y : Fin 2187) (h : addDigits 7 251 x.val = y.val) : I.translatePoint 251 x = y :=
    Fin.ext ((E.pointAction 251 x).trans h)
  have inside : I.member (P 166) 251 :=
    transfer_of_four_translated_signed_points I D E (P 1) (P 166) 251 201 490 543 626 443 0 56 136 0 251
      (h2388.mpr m2187) (h2677.mpr m2187) (h2730.mpr (e0.mpr m2187)) (h2813.mpr (e0.mpr m2187)) (h363485.mpr (e2.mpr m363042)) m363042 (h363098.mpr m363042) (h363178.mpr m363042)
      (move 201 443 (by decide)) (move 490 0 (by decide)) (move 543 56 (by decide)) (move 626 136 (by decide)) (move 0 251 (by decide))
      (by decide) m2187
  exact (fun hx => (fun hx => n6 (e1.mpr hx)) (h363293.mp hx)) inside

/-- Signed total 221 contradicts the indicated incidences of specimen 323. -/
theorem specimen323_excludes_41_221 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h85334 : I.member (P 39) 41 ↔ I.member (P 39) 0)
    (h85341 : I.member (P 39) 48 ↔ I.member (P 39) 0)
    (h85413 : I.member (P 39) 120 ↔ I.member (P 39) 0)
    (h85718 : I.member (P 39) 425 ↔ I.member (P 39) 207)
    (h568630 : I.member (P 260) 10 ↔ I.member (P 260) 0)
    (h568699 : I.member (P 260) 79 ↔ I.member (P 39) 104)
    (h568702 : I.member (P 260) 82 ↔ I.member (P 260) 0)
    (h568764 : I.member (P 260) 144 ↔ I.member (P 260) 0)
    (h569449 : I.member (P 260) 829 ↔ I.member (P 260) 104)
    (h569452 : I.member (P 260) 832 ↔ I.member (P 260) 104)
    (h1950826 : I.member (P 892) 22 ↔ I.member (P 759) 79)
    (h1950869 : I.member (P 892) 65 ↔ I.member (P 892) 0)
    (h1950968 : I.member (P 892) 164 ↔ I.member (P 260) 115)
    (o1417 : D 1417 = 1856)
    (m85293 : I.member (P 39) 0)
    (m568620 : I.member (P 260) 0)
    (m1950804 : I.member (P 892) 0)
    (n1660012 : ¬ I.member (P 759) 79) : D 41 ≠ 221 := by
  intro assumed
  have orbit := iparms I D C E 41 207 221 104 144 assumed (by decide)
  have s104 : D 104 = 221 := orbit.1
  have s144 : D 144 = 221 := orbit.2
  have e0 : I.member (P 39) 0 ↔ I.member (P 39) 207 :=
    h85334.symm.trans ((ipline I D C E (P 39) 0 41 207 41 221 m85293 assumed (by decide)).trans (Iff.rfl))
  have e1 : I.member (P 260) 104 ↔ I.member (P 260) 0 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 260) 0 104 144 104 221 m568620 s104 (by decide)).trans h568764)
  have e2 : I.member (P 39) 104 ↔ I.member (P 260) 115 :=
    h568699.symm.trans ((ipline I D C E (P 260) 144 79 115 104 221 (h568764.mpr m568620) s104 (by decide)).trans (Iff.rfl))
  have e3 : I.member (P 759) 79 ↔ I.member (P 260) 115 :=
    h1950826.symm.trans ((ipline I D C E (P 892) 65 22 164 41 221 (h1950869.mpr m1950804) assumed (by decide)).trans h1950968)
  have e4 : I.member (P 260) 474 ↔ I.member (P 260) 104 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 260) 829 474 832 1417 1856 (h569449.mpr (e1.mpr m568620)) o1417 (by decide)).trans h569452)
  have move (x y : Fin 2187) (h : addDigits 7 79 x.val = y.val) : I.translatePoint 79 x = y :=
    Fin.ext ((E.pointAction 79 x).trans h)
  have inside : I.member (P 260) 79 :=
    transfer_of_four_translated_signed_points I D E (P 39) (P 260) 79 41 48 120 425 0 10 82 474 0 79
      (h85334.mpr m85293) (h85341.mpr m85293) (h85413.mpr m85293) (h85718.mpr (e0.mp m85293)) m568620 (h568630.mpr m568620) (h568702.mpr m568620) (e4.mpr (e1.mpr m568620))
      (move 41 0 (by decide)) (move 48 10 (by decide)) (move 120 82 (by decide)) (move 425 474 (by decide)) (move 0 79 (by decide))
      (by decide) m85293
  exact (fun hx => (fun hx => (fun hx => n1660012 (e3.mpr hx)) (e2.mp hx)) (h568699.mp hx)) inside

/-- Signed total 227 contradicts the indicated incidences of specimen 323. -/
theorem specimen323_excludes_41_227 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h24192 : I.member (P 11) 135 ↔ I.member (P 11) 0)
    (h24195 : I.member (P 11) 138 ↔ I.member (P 11) 0)
    (h25642 : I.member (P 11) 1585 ↔ I.member (P 11) 98)
    (h25973 : I.member (P 11) 1916 ↔ I.member (P 11) 0)
    (h32870 : I.member (P 15) 65 ↔ I.member (P 15) 0)
    (h32965 : I.member (P 15) 160 ↔ I.member (P 15) 102)
    (h78815 : I.member (P 36) 83 ↔ I.member (P 15) 102)
    (h78853 : I.member (P 36) 121 ↔ I.member (P 36) 0)
    (h3282950 : I.member (P 1501) 263 ↔ I.member (P 1501) 0)
    (h3283088 : I.member (P 1501) 401 ↔ I.member (P 1501) 0)
    (h3283454 : I.member (P 1501) 767 ↔ I.member (P 1501) 0)
    (h3283457 : I.member (P 1501) 770 ↔ I.member (P 1501) 331)
    (h3283643 : I.member (P 1501) 956 ↔ I.member (P 36) 35)
    (m24057 : I.member (P 11) 0)
    (m32805 : I.member (P 15) 0)
    (m78732 : I.member (P 36) 0)
    (m3282687 : I.member (P 1501) 0)
    (n32927 : ¬ I.member (P 15) 122) : D 41 ≠ 227 := by
  intro assumed
  have orbit := iparms I D C E 41 195 227 98 138 assumed (by decide)
  have s98 : D 98 = 227 := orbit.1
  have s138 : D 138 = 227 := orbit.2
  have e0 : I.member (P 11) 98 ↔ I.member (P 11) 0 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 11) 0 98 138 98 227 m24057 s98 (by decide)).trans h24195)
  have e1 : I.member (P 15) 122 ↔ I.member (P 15) 102 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 15) 65 122 160 138 227 (h32870.mpr m32805) s138 (by decide)).trans h32965)
  have e2 : I.member (P 36) 35 ↔ I.member (P 15) 102 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 36) 121 35 83 98 227 (h78853.mpr m78732) s98 (by decide)).trans h78815)
  have e3 : I.member (P 1501) 331 ↔ I.member (P 1501) 0 :=
    (Iff.rfl).symm.trans ((ipline I D C E (P 1501) 263 331 401 98 227 (h3282950.mpr m3282687) s98 (by decide)).trans h3283088)
  have move (x y : Fin 2187) (h : addDigits 7 956 x.val = y.val) : I.translatePoint 956 x = y :=
    Fin.ext ((E.pointAction 956 x).trans h)
  have inside : I.member (P 1501) 956 :=
    transfer_of_four_translated_signed_points I D E (P 11) (P 1501) 956 135 138 1585 1916 767 770 0 331 0 956
      (h24192.mpr m24057) (h24195.mpr m24057) (h25642.mpr (e0.mpr m24057)) (h25973.mpr m24057) (h3283454.mpr m3282687) (h3283457.mpr (e3.mpr m3282687)) m3282687 (e3.mpr m3282687)
      (move 135 767 (by decide)) (move 138 770 (by decide)) (move 1585 0 (by decide)) (move 1916 331 (by decide)) (move 0 956 (by decide))
      (by decide) m24057
  exact (fun hx => (fun hx => (fun hx => n32927 (e1.mpr hx)) (e2.mp hx)) (h3283643.mp hx)) inside

end PlaneTranslateCertificate.FourPointPencil

#print axioms PlaneTranslateCertificate.FourPointPencil.specimen323_excludes_41_179
#print axioms PlaneTranslateCertificate.FourPointPencil.specimen323_excludes_41_199
#print axioms PlaneTranslateCertificate.FourPointPencil.specimen323_excludes_41_221
#print axioms PlaneTranslateCertificate.FourPointPencil.specimen323_excludes_41_227
