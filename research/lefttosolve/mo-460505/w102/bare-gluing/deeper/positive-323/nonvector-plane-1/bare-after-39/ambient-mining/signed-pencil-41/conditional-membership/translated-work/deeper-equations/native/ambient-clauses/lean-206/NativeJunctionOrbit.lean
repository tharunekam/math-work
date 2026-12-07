import CrossNativeBinary

namespace PlaneTranslateCertificate.JunctionFamily

theorem orbit_sides {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (x z : Fin 2187) (d t a b : Nat) (sgn : D d = t)
    (h : (0 : Fin 2187) ≠ x ∧ pairAxis 0 x.val = d ∧ thirdLabel t 0 x.val = z.val ∧
      tripleSum 0 x.val z.val = t ∧ pairAxis x.val z.val = a ∧ pairAxis z.val 0 = b) :
    D a = t ∧ D b = t := by
  obtain ⟨ne,ax,third,total,left,right⟩ := h
  obtain ⟨w,line,label⟩ := C.through 0 x ne
  change w.val = thirdLabel (D (pairAxis 0 x.val)) 0 x.val at label
  rw [ax,sgn] at label
  have exactThird : w = z := Fin.ext (label.trans third)
  have normalized : I.collinear 0 x z := exactThird ▸ line
  obtain ⟨_,u,v⟩ := E.sums 0 x z normalized
  rw [← left,← right]
  exact ⟨u.trans total,v.trans total⟩

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.orbit_sides
