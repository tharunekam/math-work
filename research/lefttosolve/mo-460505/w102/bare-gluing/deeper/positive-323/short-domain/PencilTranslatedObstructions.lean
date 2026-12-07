import SignedThirdExclusion

namespace PlaneTranslateCertificate.PencilTranslate

private theorem signed_line {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (ax : pairAxis x.val y.val = d) (s : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y ne
  rw [ax, s] at hw
  have h : w = z := Fin.ext (hw.trans third)
  exact h ▸ col

private theorem joined {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (hy : I.member P y)
    (s : D d = t) (h : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val) :
    I.member P z := I.lineClosed P x y z h.1 hx hy
      (signed_line I D C x y z d t h.1 h.2.1 s h.2.2)

private theorem sides {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (y z : Fin 2187) (d t e f : Nat) (s : D d = t)
    (h : (0 : Fin 2187) ≠ y ∧ pairAxis 0 y.val = d ∧ thirdLabel t 0 y.val = z.val ∧
         tripleSum 0 y.val z.val = t ∧ pairAxis y.val z.val = e ∧ pairAxis z.val 0 = f) :
    D e = t ∧ D f = t := by
  obtain ⟨ne, ax, third, total, a, b⟩ := h
  obtain ⟨_, left, right⟩ := E.sums 0 y z (signed_line I D C 0 y z d t ne ax s third)
  rw [← a, ← b]
  exact ⟨left.trans total, right.trans total⟩

/-- A signed sum witnesses noncollinearity in the target coordinates. The three
translated incidences therefore identify the two planes and transport a fourth point. -/
theorem transport_fourth {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (A B : Plane)
    (shift u v w p a b c q : Fin 2187) (d t s : Nat)
    (ua : I.member A u) (va : I.member A v) (wa : I.member A w) (pa : I.member A p)
    (ab : I.member B a) (bb : I.member B b) (cb : I.member B c) (sign : D d = t)
    (coordinates : addDigits 7 shift.val u.val = a.val ∧ addDigits 7 shift.val v.val = b.val ∧
      addDigits 7 shift.val w.val = c.val ∧ addDigits 7 shift.val p.val = q.val ∧
      pairAxis a.val b.val = d ∧ tripleSum a.val b.val c.val = s ∧ t ≠ s) : I.member B q := by
  obtain ⟨U,V,W,Q,ax,total,unequal⟩ := coordinates
  have move (x y : Fin 2187) (coord : addDigits 7 shift.val x.val = y.val) :
      I.translatePoint shift x = y := Fin.ext ((E.pointAction shift x).trans coord)
  have noncol : ¬ I.collinear a b c := by
    intro col
    have eq := (E.sums a b c col).1
    rw [ax, sign, total] at eq
    exact unequal eq
  have transported {x y : Fin 2187} (hxy : I.translatePoint shift x = y) (inside : I.member A x) :
      I.member (I.translatePlane shift A) y := hxy ▸ I.moveMember shift A x inside
  have same := I.uniquePlane (I.translatePlane shift A) B a b c
    (transported (move u a U) ua) (transported (move v b V) va)
    (transported (move w c W) wa) ab bb cb noncol
  exact same ▸ transported (move p q Q) pa

/-- In the regular ternary model of the indicated marked incidences, direction 41 cannot have signed sum 103. -/
theorem specimen323_excludes_41_103 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (c26307 : I.member (P 12) 63 ↔ I.member (P 12) 0)
    (c26326 : I.member (P 12) 82 ↔ I.member (P 12) 0)
    (c26390 : I.member (P 12) 146 ↔ I.member (P 12) 0)
    (c67813 : I.member (P 31) 16 ↔ I.member (P 31) 0)
    (c67918 : I.member (P 31) 121 ↔ I.member (P 31) 0)
    (c67924 : I.member (P 31) 127 ↔ I.member (P 31) 0)
    (c85407 : I.member (P 39) 114 ↔ I.member (P 31) 45)
    (s34 : D 34 = 32)
    (m26244 : I.member (P 12) 0)
    (m67797 : I.member (P 31) 0)
    (m85293 : I.member (P 39) 0)
    (exterior : ¬ I.member (P 39) 79) : D 41 ≠ 103 := by
  intro assumed
  have orbit := sides I D C E 41 146 41 103 114 146 assumed (by decide)
  have s114 : D 114 = 103 := orbit.1
  have s146 : D 146 = 103 := orbit.2
  have m26280 : I.member (P 12) 41 :=
    joined I D C (P 12) 0 146 41 146 103 m26244 (c26390.mpr m26244) s146 (by decide)
  have m67851 : I.member (P 31) 59 :=
    joined I D C (P 31) 16 121 59 114 103 (c67813.mpr m67797) (c67918.mpr m67797) s114 (by decide)
  have m26323 : I.member (P 31) 45 :=
    transport_fourth I D E (P 12) (P 31) 45 41 63 82 0 59 0 127 45 34 32 102
      m26280 (c26307.mpr m26244) (c26326.mpr m26244) m26244 m67851 m67797 (c67924.mpr m67797) s34 (by decide)
  have m85372 : I.member (P 39) 79 :=
    joined I D C (P 39) 0 114 79 114 103 m85293 (c85407.mpr m26323) s114 (by decide)
  exact exterior m85372

/-- In the regular ternary model of the indicated marked incidences, direction 41 cannot have signed sum 147. -/
theorem specimen323_excludes_41_147 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (c402436 : I.member (P 184) 28 ↔ I.member (P 184) 0)
    (c402517 : I.member (P 184) 109 ↔ I.member (P 184) 0)
    (c403339 : I.member (P 184) 931 ↔ I.member (P 184) 41)
    (c2351106 : I.member (P 1075) 81 ↔ I.member (P 1075) 0)
    (c2351243 : I.member (P 1075) 218 ↔ I.member (P 1075) 0)
    (c2351928 : I.member (P 1075) 903 ↔ I.member (P 1075) 175)
    (s81 : D 81 = 810)
    (m402408 : I.member (P 184) 0)
    (m2351025 : I.member (P 1075) 0)
    (exterior : ¬ I.member (P 1075) 56) : D 41 ≠ 147 := by
  intro assumed
  have orbit := sides I D C E 41 109 41 147 107 109 assumed (by decide)
  have s109 : D 109 = 147 := orbit.2
  have m402449 : I.member (P 184) 41 :=
    joined I D C (P 184) 0 109 41 109 147 m402408 (c402517.mpr m402408) s109 (by decide)
  have m2351200 : I.member (P 1075) 175 :=
    joined I D C (P 1075) 0 218 175 109 147 m2351025 (c2351243.mpr m2351025) s109 (by decide)
  have m6 : I.member (P 1075) 56 :=
    transport_fourth I D E (P 184) (P 1075) 56 28 109 931 0 0 81 903 56 81 810 741
      (c402436.mpr m402408) (c402517.mpr m402408) (c403339.mpr m402449) m402408 m2351025 (c2351106.mpr m2351025) (c2351928.mpr m2351200) s81 (by decide)
  exact exterior m6

end PlaneTranslateCertificate.PencilTranslate

#print axioms PlaneTranslateCertificate.PencilTranslate.transport_fourth
#print axioms PlaneTranslateCertificate.PencilTranslate.specimen323_excludes_41_103
#print axioms PlaneTranslateCertificate.PencilTranslate.specimen323_excludes_41_147
