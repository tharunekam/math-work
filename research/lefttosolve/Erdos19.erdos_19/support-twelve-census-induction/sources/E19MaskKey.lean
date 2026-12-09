import E19Canonical
import Init.Data.Nat.Bitwise.Lemmas

/-! The actual integer incidence keys used when sorting columns of a line-mask table. -/
namespace E19MaskKey

def key (v : Nat) : List Nat → Nat
  | [] => 0
  | m :: rest => (if m.testBit v then 1 else 0) + 2 * key v rest

def entry (ms : List Nat) (i v : Nat) : Bool :=
  (ms[i]?.map (fun m => m.testBit v)).getD false

theorem bit_key (ms : List Nat) (i v : Nat) : (key v ms).testBit i = entry ms i v := by
  induction ms generalizing i with
  | nil => simp [key,entry]
  | cons m rest ih =>
    cases i with
    | zero =>
      simp only [entry,List.getElem?_cons_zero,Option.map_some,Option.getD_some,key,Nat.testBit_zero]
      cases h : m.testBit v <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have divide : key v (m :: rest) / 2 = key v rest := by
        simp only [key]
        cases h : m.testBit v <;> simp <;> omega
      rw [divide,ih]
      simp only [entry,List.getElem?_cons_succ]

/-- A permutation of the actual numeric census keys gives a point bijection
matching each line of the ordered tables and fixing every point outside the
two listed supports. An external canonicalizer need only exhibit the line
ordering and the multiset of keys. -/
theorem equal_key_multiset (left right xs ys : List Nat)
    (dx : xs.Nodup) (dy : ys.Nodup)
    (coverL : ∀ i v, entry left i v = true → v ∈ xs)
    (coverR : ∀ i v, entry right i v = true → v ∈ ys)
    (keys : (xs.map (fun v => key v left)).Perm (ys.map (fun v => key v right))) :
    ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, entry left i x = true ↔ entry right i (f x) = true) ∧
      (∀ x, x ∉ xs → x ∉ ys → f x = x) := by
  let decode (m : Nat) (i : Nat) := m.testBit i = true
  have mapped := keys.map decode
  have signature_eq (ms : List Nat) :
      (decode ∘ (fun v => key v ms)) = E19Incidence.signature (fun i v => entry ms i v = true) := by
    funext v i
    simp only [Function.comp_apply,decode,E19Incidence.signature,bit_key]
  rw [List.map_map,List.map_map,signature_eq,signature_eq] at mapped
  exact E19Canonical.represent _ _ xs ys dx dy coverL coverR mapped

end E19MaskKey
#print axioms E19MaskKey.bit_key
#print axioms E19MaskKey.equal_key_multiset
