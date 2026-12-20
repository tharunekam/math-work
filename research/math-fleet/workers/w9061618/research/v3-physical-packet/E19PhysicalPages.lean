import E19RowOrderHints
import E19FastPacked

namespace E19PhysicalPages
open E19ProceduralCensus E19Unordered E19PaletteTransport

def ordered (p : Family) := p.mergeSort (fun a b => decide (a ≤ b))

def HasTwelve (p : Family) : Prop :=
  ∃ model code, Equivalent 12 p model ∧ E19Packed.good 12 (model,code) = true

/-- Spokes always have the fixed labels 0 to 11, so only ordinary digits
occupy space in the certificate. -/
def checkPage : Pool → Nat → Bool
  | [],_ => true
  | p :: ps,word =>
    let model := ordered p
    let place := 16^((E19Packed.keys model).length-12)
    let code := word % place + 0xba9876543210 * place
    E19Packed.Fast.quick 12 (model,code) && checkPage ps (word/place)

theorem page_sound {xs : Pool} {word : Nat} (checked : checkPage xs word = true) :
    ∀ q ∈ xs, HasTwelve q := by
  induction xs generalizing word with
  | nil => simp
  | cons p ps ih =>
    have both := Bool.and_eq_true_iff.mp checked
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact ⟨ordered p,_,equivalent_of_perm (List.mergeSort_perm p _).symm,
        E19Packed.Fast.quick_sound _ _ both.1⟩
    · exact ih both.2 q old

def check : List Nat → Pool → Bool
  | [],xs => xs.isEmpty
  | word :: more,xs => checkPage (xs.take 16) word && check more (xs.drop 16)

theorem all_sound {words : List Nat} {xs : Pool} (pass : check words xs = true) :
    ∀ q ∈ xs, HasTwelve q := by
  induction words generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons p ps => simp [check] at pass
  | cons w ws ih =>
    have both := Bool.and_eq_true_iff.mp pass
    intro q hq
    have joined : q ∈ xs.take 16 ++ xs.drop 16 := by simpa using hq
    rcases List.mem_append.mp joined with first | later
    · exact page_sound both.1 q first
    · exact ih both.2 q later

end E19PhysicalPages
#print axioms E19PhysicalPages.page_sound
#print axioms E19PhysicalPages.all_sound
