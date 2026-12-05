import Init

namespace W163.Parity

def face (p q r s : Bool) : Bool := (p ^^ q) ^^ (r ^^ s)

def toggle (t xy xz yz : Bool) : Bool := t ^^ (xy ^^ (xz ^^ yz))

theorem face_switch_invariant (p q r s ab ac ad bc bd cd : Bool) :
    face (toggle p ab ac bc) (toggle q ab ad bd)
      (toggle r ac ad cd) (toggle s bc bd cd) = face p q r s := by
  unfold face toggle
  calc
    _ = (((p ^^ q) ^^ (r ^^ s)) ^^
      (((ab ^^ ab) ^^ (ac ^^ ac)) ^^ ((ad ^^ ad) ^^ (bc ^^ bc)) ^^
       ((bd ^^ bd) ^^ (cd ^^ cd)))) := by ac_rfl
    _ = _ := by simp

theorem five_face_parity (abc abd abe acd ace ade bcd bce bde cde : Bool) :
    ((face abc abd acd bcd ^^ face abc abe ace bce) ^^
      (face abd abe ade bde ^^ face acd ace ade cde)) ^^ face bcd bce bde cde = false := by
  unfold face
  calc
    _ = (((abc ^^ abc) ^^ (abd ^^ abd)) ^^ ((abe ^^ abe) ^^ (acd ^^ acd)) ^^
      ((ace ^^ ace) ^^ (ade ^^ ade)) ^^ ((bcd ^^ bcd) ^^ (bce ^^ bce)) ^^
      ((bde ^^ bde) ^^ (cde ^^ cde))) := by ac_rfl
    _ = false := by simp

theorem zero_face_iff_anchor (axy axz ayz xyz : Bool) :
    face axy axz ayz xyz = false ↔ xyz = (axy ^^ (axz ^^ ayz)) := by
  decide +revert

theorem odd_face_rules_out_constant (p q r s bit : Bool)
    (h : face p q r s = true) : ¬ (p = bit ∧ q = bit ∧ r = bit ∧ s = bit) := by
  intro hconstant
  obtain ⟨hp, hq, hr, hs⟩ := hconstant
  rw [hp, hq, hr, hs] at h
  cases bit <;> contradiction

end W163.Parity

#print axioms W163.Parity.face_switch_invariant
#print axioms W163.Parity.five_face_parity
#print axioms W163.Parity.zero_face_iff_anchor
#print axioms W163.Parity.odd_face_rules_out_constant
