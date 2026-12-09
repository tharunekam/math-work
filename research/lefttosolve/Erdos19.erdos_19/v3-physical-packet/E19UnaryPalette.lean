import E19PhysicalPages

namespace E19UnaryPalette
open E19ProceduralCensus E19PhysicalPages E19PaletteTransport

/-- The thirteen low mask bits for color c occupy the c-th packed field. -/
def usedMask (state color : Nat) : Nat := (state >>> (13*color)) &&& 8191

def initialUsed : Nat :=
  (List.range 12).foldl (fun state c => state ||| ((2^c) <<< (13*c))) 0

def choices (state mask : Nat) : List Nat :=
  (List.range 12).filter (fun c => (usedMask state c &&& mask) == 0)

/-- Ones skip choices. Selecting the final available color needs no
terminating bit, so a forced assignment consumes no tape. -/
def takeChoice : List Nat → Nat → Option (Nat × Nat)
  | [],_ => none
  | [c],bits => some (c,bits)
  | c :: d :: rest,bits =>
    if bits%2 = 0 then some (c,bits/2) else takeChoice (d :: rest) (bits/2)

def decode : List Nat → Nat → Nat → Option (Nat × Nat)
  | [],_,tape => some (0xba9876543210,tape)
  | m :: ms,state,tape => do
    let (c,bits) ← takeChoice (choices state m) tape
    let more := state ||| (m <<< (13*c))
    let (tail,remaining) ← decode ms more bits
    return (c+16*tail,remaining)

def physical (model : Family) (tape : Nat) : Option (Nat × Nat) :=
  let full := E19Packed.keys model
  decode (full.take (full.length-12)) initialUsed tape

def page : Pool → Nat → Bool
  | [],_ => true
  | p :: rest,tape =>
    let model := ordered p
    match physical model tape with
    | none => false
    | some (code,bits) => E19Packed.Fast.quick 12 (model,code) && page rest bits

theorem page_sound {xs : Pool} {tape : Nat} (checked : page xs tape = true) :
    ∀ p ∈ xs, HasTwelve p := by
  induction xs generalizing tape with
  | nil => simp
  | cons head tail ih =>
    cases decoded : physical (ordered head) tape with
    | none => simp [page,decoded] at checked
    | some parts =>
      obtain ⟨code,bits⟩ := parts
      have both : E19Packed.Fast.quick 12 (ordered head,code) = true ∧ page tail bits = true := by
        simpa only [page,decoded,Bool.and_eq_true] using checked
      intro p hp
      rcases List.mem_cons.mp hp with rfl | later
      · exact ⟨ordered head,code,equivalent_of_perm (List.mergeSort_perm head _).symm,
          E19Packed.Fast.quick_sound _ _ both.1⟩
      · exact ih both.2 p later

def check : List Nat → Pool → Bool
  | [],xs => xs.isEmpty
  | h :: hs,xs => page (xs.take 16) h && check hs (xs.drop 16)

theorem sound {tapes : List Nat} {xs : Pool} (pass : check tapes xs = true) :
    ∀ p ∈ xs, HasTwelve p := by
  induction tapes generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons head rest => simp [check] at pass
  | cons h rest ih =>
    have both := Bool.and_eq_true_iff.mp pass
    intro p hp
    have joined : p ∈ xs.take 16 ++ xs.drop 16 := by simpa using hp
    rcases List.mem_append.mp joined with first | later
    · exact page_sound both.1 p first
    · exact ih both.2 p later

end E19UnaryPalette
#print axioms E19UnaryPalette.page_sound
#print axioms E19UnaryPalette.sound
