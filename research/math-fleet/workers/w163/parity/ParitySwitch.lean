prelude
import Init.Data.Bool

namespace W163.Parity

def face (p q r s : Bool) : Bool := (p ^^ q) ^^ (r ^^ s)

def toggle (t xy xz yz : Bool) : Bool := t ^^ (xy ^^ (xz ^^ yz))

theorem face_switch_invariant (p q r s ab ac ad bc bd cd : Bool) :
    face (toggle p ab ac bc) (toggle q ab ad bd)
      (toggle r ac ad cd) (toggle s bc bd cd) = face p q r s := by
  decide +revert

theorem five_face_parity (abc abd abe acd ace ade bcd bce bde cde : Bool) :
    (((face abc abd acd bcd ^^ face abc abe ace bce) ^^
      (face abd abe ade bde ^^ face acd ace ade cde)) ^^ face bcd bce bde cde) = false := by
  decide +revert

theorem zero_face_iff_anchor (axy axz ayz xyz : Bool) :
    face axy axz ayz xyz = false ↔ xyz = (axy ^^ (axz ^^ ayz)) := by
  decide +revert

theorem odd_face_rules_out_constant (p q r s bit : Bool)
    (h : face p q r s = true) : ¬ (p = bit ∧ q = bit ∧ r = bit ∧ s = bit) := by
  intro hconstant
  cases hconstant with
  | intro hp rest =>
    cases rest with
    | intro hq rest =>
      cases rest with
      | intro hr hs =>
        rw [hp, hq, hr, hs] at h
        cases bit <;> contradiction

end W163.Parity

#print axioms W163.Parity.face_switch_invariant
#print axioms W163.Parity.five_face_parity
#print axioms W163.Parity.zero_face_iff_anchor
#print axioms W163.Parity.odd_face_rules_out_constant
