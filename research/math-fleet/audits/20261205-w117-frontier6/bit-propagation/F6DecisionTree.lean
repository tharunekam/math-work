import F6Geometry

namespace Green17FastPropagation.F6
open Green17FastPropagation

def decodeRow (k : Nat) : Row :=
  if k < 38642 then .red (k / 278) (k % 278)
  else if k < 43646 then .blue ((k - 38642) / 278) ((k - 38642) % 278)
  else if k < 43785 then .pair (k - 43646)
  else if k = 43785 then .end277
  else if k = 43786 then .end276
  else .witness

inductive Certificate where
  | leaf (rows : List Nat)
  | split (cell : Nat) (yes no : Certificate)

def Certificate.checked : Certificate → Marks → Bool
  | .leaf keys, s =>
    let rows := keys.map decodeRow
    rows.all Row.legal && check s (rows.map Row.clause)
  | .split v yes no, s =>
    yes.checked (s.remember (v,true)) && no.checked (s.remember (v,false))

theorem Certificate.impossible (t : Certificate) (s : Marks) (f : Nat → Bool)
    (model : Model f) (known : s.correct f) (verified : t.checked s = true) : False := by
  induction t generalizing s with
  | leaf keys =>
    obtain ⟨legal, checked⟩ := Bool.and_eq_true_iff.mp verified
    apply check_contradiction ((keys.map decodeRow).map Row.clause) f s known _ checked
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact model r (List.all_eq_true.mp legal r hr)
  | split v yes no ihy ihn =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp verified
    cases bit : f v with
    | false => exact ihn (s.remember (v,false)) (remember_correct s f (v,false) known bit) hn
    | true => exact ihy (s.remember (v,true)) (remember_correct s f (v,true) known bit) hy

theorem exclude_certificate (guard : List Lit) (t : Certificate)
    (checked : t.checked (seed guard) = true) : Excluded guard := by
  intro f model cube
  exact t.impossible (seed guard) f model (seed_correct guard f cube) checked

#print axioms Certificate.impossible
end Green17FastPropagation.F6
