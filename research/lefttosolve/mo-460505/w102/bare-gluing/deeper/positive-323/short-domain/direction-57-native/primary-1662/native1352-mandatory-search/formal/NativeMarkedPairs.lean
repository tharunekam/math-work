import SignedThirdExclusion

namespace PlaneTranslateCertificate.NativeMark

open PlaneTranslateCertificate

variable {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)

/-- A signed pair closes every marked plane that contains its endpoints. -/
theorem closedJoin (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hne : x ≠ y)
    (hx : I.member P x) (hy : I.member P y) (hax : pairAxis x.val y.val = d)
    (hD : D d = t) (hz : thirdLabel t x.val y.val = z.val) : I.member P z := by
  obtain ⟨w, line, hw⟩ := C.through x y hne
  rw [hax, hD] at hw
  have e : w = z := Fin.ext (hw.trans hz)
  exact e ▸ I.lineClosed P x y w hne hx hy line

/-- All three pairs of a completed triple give the same signed total. -/
theorem otherAxes (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (x y z : Fin 2187) (a b c t : Nat) (hne : x ≠ y) (hx : pairAxis x.val y.val = a)
    (hy : pairAxis y.val z.val = b) (hz : pairAxis z.val x.val = c)
    (ht : thirdLabel t x.val y.val = z.val) (hs : tripleSum x.val y.val z.val = t)
    (h : D a = t) : D b = t ∧ D c = t := by
  obtain ⟨w, line, hw⟩ := C.through x y hne
  rw [hx, h] at hw
  have e : w = z := Fin.ext (hw.trans ht)
  have col : I.collinear x y z := e ▸ line
  have sums := (E.sums x y z col).2
  simpa only [hy, hz, hs] using sums

/-- Three common translated incidences in separated planes determine a signed line. -/
theorem commonLine (E : SignedEncoding I D) (P Q : Plane) (s : Fin 2187)
    (a b c orig x y z ext : Fin 2187)
    (ha : I.member P a) (hb : I.member P b) (hc : I.member P c)
    (ho : I.member P orig) (hx : I.member Q x) (hy : I.member Q y) (hz : I.member Q z)
    (he : ¬ I.member Q ext)
    (ea : addDigits 7 s.val a.val = x.val) (eb : addDigits 7 s.val b.val = y.val)
    (ec : addDigits 7 s.val c.val = z.val) (eo : addDigits 7 s.val orig.val = ext.val) :
    I.collinear x y z := by
  classical
  have move (u v : Fin 2187) (h : addDigits 7 s.val u.val = v.val) :
      I.translatePoint s u = v := Fin.ext ((E.pointAction s u).trans h)
  apply line_of_separated_planes I P Q s a b c orig x y z
    ha hb hc ho (move _ _ ea) (move _ _ eb) (move _ _ ec) hx hy hz
  rw [move _ _ eo]
  exact he

end PlaneTranslateCertificate.NativeMark
