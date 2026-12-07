prelude
import Init.Prelude

namespace W117Source

def valid (m a d : Nat) : Bool :=
  Bool.and (Nat.ble 1 d) (Nat.ble (Nat.add a (Nat.mul m d)) 277)

structure Model (f : Nat → Bool) : Prop where
  red (a d : Nat) : Eq (valid 2 a d) Bool.true → Eq (f (Nat.add a (Nat.mul 0 d))) Bool.true → Eq (f (Nat.add a (Nat.mul 1 d))) Bool.true → Eq (f (Nat.add a (Nat.mul 2 d))) Bool.true → False
  blue (a d : Nat) : Eq (valid 16 a d) Bool.true → Eq (f (Nat.add a (Nat.mul 0 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 1 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 2 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 3 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 4 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 5 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 6 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 7 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 8 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 9 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 10 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 11 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 12 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 13 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 14 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 15 d))) Bool.false → Eq (f (Nat.add a (Nat.mul 16 d))) Bool.false → False
  pair (d : Nat) : Eq (Bool.and (Nat.ble 1 d) (Nat.ble d 139)) Bool.true → Eq (f (Nat.sub 278 (Nat.mul 2 d))) Bool.true → Eq (f (Nat.sub 278 d)) Bool.true → False
  last : Eq (f 277) Bool.true → False
  previous : Eq (f 276) Bool.true → False
  witness : Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.false → False

end W117Source

namespace W117Case951


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 259) Bool.true → Eq (f 260) Bool.true → Eq (f 261) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 195) Bool.true → Eq (f 197) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 120) Bool.true → Eq (f 123) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 178) Bool.true → Eq (f 181) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 249) Bool.true → Eq (f 254) Bool.true → Eq (f 259) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 111) Bool.true → Eq (f 117) Bool.true → Eq (f 123) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 249) Bool.true → Eq (f 255) Bool.true → Eq (f 261) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 185) Bool.true → Eq (f 195) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 186) Bool.true → Eq (f 197) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 237) Bool.true → Eq (f 248) Bool.true → Eq (f 259) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 163) Bool.true → Eq (f 175) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 97) Bool.true → Eq (f 110) Bool.true → Eq (f 123) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 246) Bool.true → Eq (f 259) Bool.true → Eq (f 272) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 211) Bool.true → Eq (f 225) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 166) Bool.true → Eq (f 181) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 210) Bool.true → Eq (f 225) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 234) Bool.true → Eq (f 249) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 181) Bool.true → Eq (f 197) Bool.true → Eq (f 213) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 134) Bool.true → Eq (f 151) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 181) Bool.true → Eq (f 198) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 191) Bool.true → Eq (f 208) Bool.true → Eq (f 225) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 195) Bool.true → Eq (f 215) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 208) Bool.true → Eq (f 228) Bool.true → Eq (f 248) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 173) Bool.true → Eq (f 195) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 175) Bool.true → Eq (f 197) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 181) Bool.true → Eq (f 203) Bool.true → Eq (f 225) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 174) Bool.true → Eq (f 197) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 202) Bool.true → Eq (f 225) Bool.true → Eq (f 248) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 201) Bool.true → Eq (f 225) Bool.true → Eq (f 249) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 209) Bool.true → Eq (f 234) Bool.true → Eq (f 259) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 208) Bool.true → Eq (f 234) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 223) Bool.true → Eq (f 249) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 143) Bool.true → Eq (f 170) Bool.true → Eq (f 197) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 222) Bool.true → Eq (f 249) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 95) Bool.true → Eq (f 123) Bool.true → Eq (f 151) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 197) Bool.true → Eq (f 225) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 225) Bool.true → Eq (f 253) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 121) Bool.true → Eq (f 151) Bool.true → Eq (f 181) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 195) Bool.true → Eq (f 225) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 195) Bool.true → Eq (f 226) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 227) Bool.true → Eq (f 259) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 142) Bool.true → Eq (f 175) Bool.true → Eq (f 208) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 197) Bool.true → Eq (f 230) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 225) Bool.true → Eq (f 261) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 212) Bool.true → Eq (f 249) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 170) Bool.true → Eq (f 208) Bool.true → Eq (f 246) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 156) Bool.true → Eq (f 195) Bool.true → Eq (f 234) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 208) Bool.true → Eq (f 249) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 184) Bool.true → Eq (f 225) Bool.true → Eq (f 266) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 217) Bool.true → Eq (f 259) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 107) Bool.true → Eq (f 151) Bool.true → Eq (f 195) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 105) Bool.true → Eq (f 151) Bool.true → Eq (f 197) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 200) Bool.true → Eq (f 249) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 97) Bool.true → Eq (f 147) Bool.true → Eq (f 197) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 125) Bool.true → Eq (f 175) Bool.true → Eq (f 225) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 225) Bool.true → Eq (f 275) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 146) Bool.true → Eq (f 197) Bool.true → Eq (f 248) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 208) Bool.true → Eq (f 259) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 145) Bool.true → Eq (f 197) Bool.true → Eq (f 249) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 128) Bool.true → Eq (f 181) Bool.true → Eq (f 234) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 208) Bool.true → Eq (f 261) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 140) Bool.true → Eq (f 194) Bool.true → Eq (f 248) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 195) Bool.true → Eq (f 249) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 205) Bool.true → Eq (f 259) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 126) Bool.true → Eq (f 181) Bool.true → Eq (f 236) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 206) Bool.true → Eq (f 261) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 35) Bool.true → Eq (f 93) Bool.true → Eq (f 151) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 65) Bool.true → Eq (f 123) Bool.true → Eq (f 181) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 175) Bool.true → Eq (f 233) Bool.true → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 197) Bool.true → Eq (f 259) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 181) Bool.true → Eq (f 245) Bool.true → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 197) Bool.true → Eq (f 261) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 183) Bool.true → Eq (f 249) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 129) Bool.true → Eq (f 195) Bool.true → Eq (f 261) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 114) Bool.true → Eq (f 181) Bool.true → Eq (f 248) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 113) Bool.true → Eq (f 181) Bool.true → Eq (f 249) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 192) Bool.true → Eq (f 261) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 102) Bool.true → Eq (f 175) Bool.true → Eq (f 248) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 101) Bool.true → Eq (f 175) Bool.true → Eq (f 249) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 103) Bool.true → Eq (f 181) Bool.true → Eq (f 259) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 80) Bool.true → Eq (f 164) Bool.true → Eq (f 248) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 89) Bool.true → Eq (f 175) Bool.true → Eq (f 261) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 113) Bool.false → Eq (f 117) Bool.false → Eq (f 121) Bool.false → Eq (f 125) Bool.false → Eq (f 129) Bool.false → Eq (f 133) Bool.false → Eq (f 137) Bool.false → Eq (f 141) Bool.false → Eq (f 145) Bool.false → Eq (f 149) Bool.false → Eq (f 153) Bool.false → Eq (f 157) Bool.false → Eq (f 161) Bool.false → Eq (f 165) Bool.false → Eq (f 169) Bool.false → Eq (f 173) Bool.false → Eq (f 177) Bool.false → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 125) Bool.false → Eq (f 129) Bool.false → Eq (f 133) Bool.false → Eq (f 137) Bool.false → Eq (f 141) Bool.false → Eq (f 145) Bool.false → Eq (f 149) Bool.false → Eq (f 153) Bool.false → Eq (f 157) Bool.false → Eq (f 161) Bool.false → Eq (f 165) Bool.false → Eq (f 169) Bool.false → Eq (f 173) Bool.false → Eq (f 177) Bool.false → Eq (f 181) Bool.false → Eq (f 185) Bool.false → Eq (f 189) Bool.false → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 166) Bool.false → Eq (f 170) Bool.false → Eq (f 174) Bool.false → Eq (f 178) Bool.false → Eq (f 182) Bool.false → Eq (f 186) Bool.false → Eq (f 190) Bool.false → Eq (f 194) Bool.false → Eq (f 198) Bool.false → Eq (f 202) Bool.false → Eq (f 206) Bool.false → Eq (f 210) Bool.false → Eq (f 214) Bool.false → Eq (f 218) Bool.false → Eq (f 222) Bool.false → Eq (f 226) Bool.false → Eq (f 230) Bool.false → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 107) Bool.false → Eq (f 114) Bool.false → Eq (f 121) Bool.false → Eq (f 128) Bool.false → Eq (f 135) Bool.false → Eq (f 142) Bool.false → Eq (f 149) Bool.false → Eq (f 156) Bool.false → Eq (f 163) Bool.false → Eq (f 170) Bool.false → Eq (f 177) Bool.false → Eq (f 184) Bool.false → Eq (f 191) Bool.false → Eq (f 198) Bool.false → Eq (f 205) Bool.false → Eq (f 212) Bool.false → Eq (f 219) Bool.false → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 89) Bool.false → Eq (f 97) Bool.false → Eq (f 105) Bool.false → Eq (f 113) Bool.false → Eq (f 121) Bool.false → Eq (f 129) Bool.false → Eq (f 137) Bool.false → Eq (f 145) Bool.false → Eq (f 153) Bool.false → Eq (f 161) Bool.false → Eq (f 169) Bool.false → Eq (f 177) Bool.false → Eq (f 185) Bool.false → Eq (f 193) Bool.false → Eq (f 201) Bool.false → Eq (f 209) Bool.false → Eq (f 217) Bool.false → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 84) Bool.false → Eq (f 93) Bool.false → Eq (f 102) Bool.false → Eq (f 111) Bool.false → Eq (f 120) Bool.false → Eq (f 129) Bool.false → Eq (f 138) Bool.false → Eq (f 147) Bool.false → Eq (f 156) Bool.false → Eq (f 165) Bool.false → Eq (f 174) Bool.false → Eq (f 183) Bool.false → Eq (f 192) Bool.false → Eq (f 201) Bool.false → Eq (f 210) Bool.false → Eq (f 219) Bool.false → Eq (f 228) Bool.false → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 102) Bool.false → Eq (f 111) Bool.false → Eq (f 120) Bool.false → Eq (f 129) Bool.false → Eq (f 138) Bool.false → Eq (f 147) Bool.false → Eq (f 156) Bool.false → Eq (f 165) Bool.false → Eq (f 174) Bool.false → Eq (f 183) Bool.false → Eq (f 192) Bool.false → Eq (f 201) Bool.false → Eq (f 210) Bool.false → Eq (f 219) Bool.false → Eq (f 228) Bool.false → Eq (f 237) Bool.false → Eq (f 246) Bool.false → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 128) Bool.false → Eq (f 137) Bool.false → Eq (f 146) Bool.false → Eq (f 155) Bool.false → Eq (f 164) Bool.false → Eq (f 173) Bool.false → Eq (f 182) Bool.false → Eq (f 191) Bool.false → Eq (f 200) Bool.false → Eq (f 209) Bool.false → Eq (f 218) Bool.false → Eq (f 227) Bool.false → Eq (f 236) Bool.false → Eq (f 245) Bool.false → Eq (f 254) Bool.false → Eq (f 263) Bool.false → Eq (f 272) Bool.false → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 103) Bool.false → Eq (f 113) Bool.false → Eq (f 123) Bool.false → Eq (f 133) Bool.false → Eq (f 143) Bool.false → Eq (f 153) Bool.false → Eq (f 163) Bool.false → Eq (f 173) Bool.false → Eq (f 183) Bool.false → Eq (f 193) Bool.false → Eq (f 203) Bool.false → Eq (f 213) Bool.false → Eq (f 223) Bool.false → Eq (f 233) Bool.false → Eq (f 243) Bool.false → Eq (f 253) Bool.false → Eq (f 263) Bool.false → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 101) Bool.false → Eq (f 112) Bool.false → Eq (f 123) Bool.false → Eq (f 134) Bool.false → Eq (f 145) Bool.false → Eq (f 156) Bool.false → Eq (f 167) Bool.false → Eq (f 178) Bool.false → Eq (f 189) Bool.false → Eq (f 200) Bool.false → Eq (f 211) Bool.false → Eq (f 222) Bool.false → Eq (f 233) Bool.false → Eq (f 244) Bool.false → Eq (f 255) Bool.false → Eq (f 266) Bool.false → Eq (f 277) Bool.false → False
abbrev C93 (f : Nat → Bool) : Prop := Eq (f 35) Bool.false → Eq (f 50) Bool.false → Eq (f 65) Bool.false → Eq (f 80) Bool.false → Eq (f 95) Bool.false → Eq (f 110) Bool.false → Eq (f 125) Bool.false → Eq (f 140) Bool.false → Eq (f 155) Bool.false → Eq (f 170) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 230) Bool.false → Eq (f 245) Bool.false → Eq (f 260) Bool.false → Eq (f 275) Bool.false → False
abbrev C94 (f : Nat → Bool) : Prop := Eq (f 266) Bool.true → Eq (f 272) Bool.true → False
abbrev C95 (f : Nat → Bool) : Prop := Eq (f 248) Bool.true → Eq (f 263) Bool.true → False
abbrev C96 (f : Nat → Bool) : Prop := Eq (f 244) Bool.true → Eq (f 261) Bool.true → False
abbrev C97 (f : Nat → Bool) : Prop := Eq (f 218) Bool.true → Eq (f 248) Bool.true → False
abbrev C98 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 246) Bool.true → False
abbrev C99 (f : Nat → Bool) : Prop := Eq (f 208) Bool.true → Eq (f 243) Bool.true → False
abbrev C100 (f : Nat → Bool) : Prop := Eq (f 190) Bool.true → Eq (f 234) Bool.true → False
abbrev C101 (f : Nat → Bool) : Prop := Eq (f 138) Bool.true → Eq (f 208) Bool.true → False
abbrev C102 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 195) Bool.true → False
abbrev C103 (f : Nat → Bool) : Prop := Eq (f 84) Bool.true → Eq (f 181) Bool.true → False
abbrev C104 (f : Nat → Bool) : Prop := Eq (f 50) Bool.true → Eq (f 164) Bool.true → False
abbrev C105 (f : Nat → Bool) : Prop := Eq (f 277) Bool.true → False
abbrev C106 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 208) Bool.true → Eq (f 233) Bool.false → Eq (f 234) Bool.true → Eq (f 225) Bool.true → Eq (f 165) Bool.false → Eq (f 193) Bool.false → Eq (f 200) Bool.false → Eq (f 249) Bool.true → Eq (f 137) Bool.false → Eq (f 151) Bool.true → Eq (f 175) Bool.true → Eq (f 197) Bool.true → Eq (f 195) Bool.true → Eq (f 149) Bool.false → Eq (f 161) Bool.false → Eq (f 177) Bool.false → Eq (f 181) Bool.true → Eq (f 126) Bool.true → Eq (f 123) Bool.false → False
abbrev C107 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 259) Bool.true → Eq (f 208) Bool.true → Eq (f 234) Bool.true → Eq (f 225) Bool.true → Eq (f 249) Bool.true → Eq (f 137) Bool.false → Eq (f 151) Bool.true → Eq (f 175) Bool.true → Eq (f 197) Bool.true → Eq (f 195) Bool.true → Eq (f 149) Bool.false → Eq (f 161) Bool.false → Eq (f 177) Bool.false → Eq (f 126) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C107 f :=
  let r1 : C1 f := m.red 259 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 193 2 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 117 3 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 175 3 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 249 5 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 111 6 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 249 6 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 175 10 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 175 11 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 237 11 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 151 12 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 97 13 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 246 13 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 197 14 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 151 15 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 195 15 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 219 15 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 181 16 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 117 17 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 164 17 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 191 17 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 175 20 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 208 20 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 151 22 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 153 22 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 181 22 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 151 23 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 202 23 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 201 24 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 209 25 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 182 26 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 197 26 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 143 27 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 195 27 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 95 28 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 169 28 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 197 28 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 121 30 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 165 30 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 164 31 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 195 32 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 142 33 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 164 33 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 189 36 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 175 37 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 170 38 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 156 39 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 167 41 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 184 41 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 175 42 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 107 44 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 105 46 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 151 49 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 97 50 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 125 50 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 175 50 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 146 51 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 157 51 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 145 52 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 128 53 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 155 53 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 140 54 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 141 54 (Eq.refl Bool.true)
  let r64 : C64 f := m.red 151 54 (Eq.refl Bool.true)
  let r65 : C65 f := m.red 126 55 (Eq.refl Bool.true)
  let r66 : C66 f := m.red 151 55 (Eq.refl Bool.true)
  let r67 : C67 f := m.red 35 58 (Eq.refl Bool.true)
  let r68 : C68 f := m.red 65 58 (Eq.refl Bool.true)
  let r69 : C69 f := m.red 117 58 (Eq.refl Bool.true)
  let r70 : C70 f := m.red 135 62 (Eq.refl Bool.true)
  let r71 : C71 f := m.red 117 64 (Eq.refl Bool.true)
  let r72 : C72 f := m.red 133 64 (Eq.refl Bool.true)
  let r73 : C73 f := m.red 117 66 (Eq.refl Bool.true)
  let r74 : C74 f := m.red 129 66 (Eq.refl Bool.true)
  let r75 : C75 f := m.red 114 67 (Eq.refl Bool.true)
  let r76 : C76 f := m.red 113 68 (Eq.refl Bool.true)
  let r77 : C77 f := m.red 123 69 (Eq.refl Bool.true)
  let r78 : C78 f := m.red 102 73 (Eq.refl Bool.true)
  let r79 : C79 f := m.red 101 74 (Eq.refl Bool.true)
  let r80 : C80 f := m.red 103 78 (Eq.refl Bool.true)
  let r81 : C81 f := m.red 80 84 (Eq.refl Bool.true)
  let r82 : C82 f := m.red 89 86 (Eq.refl Bool.true)
  let r83 : C83 f := m.blue 113 4 (Eq.refl Bool.true)
  let r84 : C84 f := m.blue 125 4 (Eq.refl Bool.true)
  let r85 : C85 f := m.blue 166 4 (Eq.refl Bool.true)
  let r86 : C86 f := m.blue 107 7 (Eq.refl Bool.true)
  let r87 : C87 f := m.blue 89 8 (Eq.refl Bool.true)
  let r88 : C88 f := m.blue 84 9 (Eq.refl Bool.true)
  let r89 : C89 f := m.blue 102 9 (Eq.refl Bool.true)
  let r90 : C90 f := m.blue 128 9 (Eq.refl Bool.true)
  let r91 : C91 f := m.blue 103 10 (Eq.refl Bool.true)
  let r92 : C92 f := m.blue 101 11 (Eq.refl Bool.true)
  let r93 : C93 f := m.blue 35 15 (Eq.refl Bool.true)
  let r94 : C94 f := m.pair 6 (Eq.refl Bool.true)
  let r95 : C95 f := m.pair 15 (Eq.refl Bool.true)
  let r96 : C96 f := m.pair 17 (Eq.refl Bool.true)
  let r97 : C97 f := m.pair 30 (Eq.refl Bool.true)
  let r98 : C98 f := m.pair 32 (Eq.refl Bool.true)
  let r99 : C99 f := m.pair 35 (Eq.refl Bool.true)
  let r100 : C100 f := m.pair 44 (Eq.refl Bool.true)
  let r101 : C101 f := m.pair 70 (Eq.refl Bool.true)
  let r102 : C102 f := m.pair 83 (Eq.refl Bool.true)
  let r103 : C103 f := m.pair 97 (Eq.refl Bool.true)
  let r104 : C104 f := m.pair 114 (Eq.refl Bool.true)
  let r105 : C105 f := m.last
  let r106 : C106 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
    let v0 : Eq (f 277) Bool.false := no (fun opposite => r105 opposite)
    let v1 : Eq (f 244) Bool.false := no (fun opposite => r96 opposite a0)
    let v2 : Eq (f 263) Bool.false := no (fun opposite => r95 a1 opposite)
    let v3 : Eq (f 218) Bool.false := no (fun opposite => r97 opposite a1)
    let v4 : Eq (f 157) Bool.false := no (fun opposite => r58 opposite a5 a3)
    let v5 : Eq (f 155) Bool.false := no (fun opposite => r61 opposite a5 a0)
    let v6 : Eq (f 243) Bool.false := no (fun opposite => r99 a5 opposite)
    let v7 : Eq (f 209) Bool.false := no (fun opposite => r30 opposite a7 a3)
    let v8 : Eq (f 182) Bool.false := no (fun opposite => r31 opposite a5 a7)
    let v9 : Eq (f 191) Bool.false := no (fun opposite => r21 opposite a5 a8)
    let v10 : Eq (f 189) Bool.false := no (fun opposite => r44 opposite a8 a0)
    let v11 : Eq (f 254) Bool.false := no (fun opposite => r5 a12 opposite a3)
    let v12 : Eq (f 255) Bool.false := no (fun opposite => r7 a12 opposite a0)
    let v13 : Eq (f 219) Bool.false := no (fun opposite => r17 opposite a7 a12)
    let v14 : Eq (f 167) Bool.false := no (fun opposite => r48 opposite a5 a12)
    let v15 : Eq (f 163) Bool.false := no (fun opposite => r11 a14 opposite a15)
    let v16 : Eq (f 142) Bool.false := no (fun opposite => r42 opposite a15 a5)
    let v17 : Eq (f 212) Bool.false := no (fun opposite => r45 a15 opposite a12)
    let v18 : Eq (f 125) Bool.false := no (fun opposite => r55 opposite a15 a8)
    let v19 : Eq (f 101) Bool.false := no (fun opposite => r79 opposite a15 a12)
    let v20 : Eq (f 211) Bool.false := no (fun opposite => r14 a16 opposite a8)
    let v21 : Eq (f 153) Bool.false := no (fun opposite => r25 opposite a15 a16)
    let v22 : Eq (f 223) Bool.false := no (fun opposite => r32 a16 opposite a12)
    let v23 : Eq (f 169) Bool.false := no (fun opposite => r36 opposite a16 a8)
    let v24 : Eq (f 146) Bool.false := no (fun opposite => r57 opposite a16 a1)
    let v25 : Eq (f 145) Bool.false := no (fun opposite => r59 opposite a16 a12)
    let v26 : Eq (f 135) Bool.false := no (fun opposite => r70 opposite a16 a3)
    let v27 : Eq (f 133) Bool.false := no (fun opposite => r72 opposite a16 a0)
    let v28 : Eq (f 173) Bool.false := no (fun opposite => r24 a14 opposite a17)
    let v29 : Eq (f 222) Bool.false := no (fun opposite => r34 a17 opposite a12)
    let v30 : Eq (f 227) Bool.false := no (fun opposite => r41 a17 opposite a3)
    let v31 : Eq (f 156) Bool.false := no (fun opposite => r47 opposite a17 a7)
    let v32 : Eq (f 107) Bool.false := no (fun opposite => r51 opposite a14 a17)
    let v33 : Eq (f 141) Bool.false := no (fun opposite => r63 opposite a17 a12)
    let v34 : Eq (f 129) Bool.false := no (fun opposite => r74 opposite a17 a0)
    let v35 : Eq (f 112) Bool.false := no (fun opposite => r102 opposite a17)
    let v36 : Eq (f 178) Bool.false := no (fun opposite => r4 a15 opposite a21)
    let v37 : Eq (f 213) Bool.false := no (fun opposite => r18 a21 a16 opposite)
    let v38 : Eq (f 203) Bool.false := no (fun opposite => r26 a21 opposite a8)
    let v39 : Eq (f 121) Bool.false := no (fun opposite => r38 opposite a14 a21)
    let v40 : Eq (f 128) Bool.false := no (fun opposite => r60 opposite a21 a7)
    let v41 : Eq (f 114) Bool.false := no (fun opposite => r75 opposite a21 a1)
    let v42 : Eq (f 113) Bool.false := no (fun opposite => r76 opposite a21 a12)
    let v43 : Eq (f 103) Bool.false := no (fun opposite => r80 opposite a21 a3)
    let v44 : Eq (f 236) Bool.false := no (fun opposite => r65 a22 a21 opposite)
    let v45 : Eq (f 117) Bool.true := yes (fun opposite => r83 v42 opposite v39 v18 v34 v27 a13 v33 v25 a18 v21 v4 a19 a9 v23 v28 a20)
    let v46 : Eq (f 134) Bool.false := no (fun opposite => r19 v45 opposite a14)
    let v47 : Eq (f 245) Bool.false := no (fun opposite => r71 v45 a21 opposite)
    let v48 : Eq (f 183) Bool.false := no (fun opposite => r73 v45 opposite a12)
    let v49 : Eq (f 266) Bool.true := yes (fun opposite => r92 v19 v35 a23 v46 v25 v31 v14 v36 v10 a11 v20 v29 a6 v1 v12 opposite v0)
    let v50 : Eq (f 143) Bool.true := yes (fun opposite => r91 v43 v42 a23 v27 opposite v21 v15 v28 v48 a10 v38 v37 v22 a6 v6 a2 v2)
    let v51 : Eq (f 184) Bool.false := no (fun opposite => r49 opposite a8 v49)
    let v52 : Eq (f 272) Bool.false := no (fun opposite => r94 v49 opposite)
    let v53 : Eq (f 170) Bool.false := no (fun opposite => r33 v50 opposite a16)
    let v54 : Eq (f 164) Bool.true := yes (fun opposite => r90 v40 a13 v24 v5 opposite v28 v8 v9 a11 v7 v3 v30 v44 v47 v11 v2 v52)
    let v55 : Eq (f 198) Bool.true := yes (fun opposite => r86 v32 v41 v39 v40 v26 v16 a18 v31 v15 v53 a20 v51 v9 opposite a4 v17 v13)
    r20 v54 a21 v55
  let r107 : C107 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let v0 : Eq (f 263) Bool.false := no (fun opposite => r95 a1 opposite)
    let v1 : Eq (f 218) Bool.false := no (fun opposite => r97 opposite a1)
    let v2 : Eq (f 260) Bool.false := no (fun opposite => r1 a2 opposite a0)
    let v3 : Eq (f 237) Bool.false := no (fun opposite => r10 opposite a1 a2)
    let v4 : Eq (f 228) Bool.false := no (fun opposite => r23 a3 opposite a1)
    let v5 : Eq (f 157) Bool.false := no (fun opposite => r58 opposite a3 a2)
    let v6 : Eq (f 155) Bool.false := no (fun opposite => r61 opposite a3 a0)
    let v7 : Eq (f 138) Bool.false := no (fun opposite => r101 opposite a3)
    let v8 : Eq (f 209) Bool.false := no (fun opposite => r30 opposite a4 a2)
    let v9 : Eq (f 182) Bool.false := no (fun opposite => r31 opposite a3 a4)
    let v10 : Eq (f 190) Bool.false := no (fun opposite => r100 opposite a4)
    let v11 : Eq (f 191) Bool.false := no (fun opposite => r21 opposite a3 a5)
    let v12 : Eq (f 202) Bool.false := no (fun opposite => r28 opposite a5 a1)
    let v13 : Eq (f 189) Bool.false := no (fun opposite => r44 opposite a5 a0)
    let v14 : Eq (f 254) Bool.false := no (fun opposite => r5 a6 opposite a2)
    let v15 : Eq (f 219) Bool.false := no (fun opposite => r17 opposite a4 a6)
    let v16 : Eq (f 201) Bool.false := no (fun opposite => r29 opposite a5 a6)
    let v17 : Eq (f 200) Bool.false := no (fun opposite => r53 a8 opposite a6)
    let v18 : Eq (f 205) Bool.false := no (fun opposite => r64 a8 opposite a2)
    let v19 : Eq (f 206) Bool.false := no (fun opposite => r66 a8 opposite a0)
    let v20 : Eq (f 217) Bool.false := no (fun opposite => r50 a9 opposite a2)
    let v21 : Eq (f 125) Bool.false := no (fun opposite => r55 opposite a9 a5)
    let v22 : Eq (f 275) Bool.false := no (fun opposite => r56 a9 a5 opposite)
    let v23 : Eq (f 102) Bool.false := no (fun opposite => r78 opposite a9 a1)
    let v24 : Eq (f 89) Bool.false := no (fun opposite => r82 opposite a9 a0)
    let v25 : Eq (f 186) Bool.false := no (fun opposite => r9 a9 opposite a10)
    let v26 : Eq (f 153) Bool.false := no (fun opposite => r25 opposite a9 a10)
    let v27 : Eq (f 174) Bool.false := no (fun opposite => r27 a8 opposite a10)
    let v28 : Eq (f 169) Bool.false := no (fun opposite => r36 opposite a10 a5)
    let v29 : Eq (f 253) Bool.false := no (fun opposite => r37 a10 a5 opposite)
    let v30 : Eq (f 105) Bool.false := no (fun opposite => r52 opposite a8 a10)
    let v31 : Eq (f 146) Bool.false := no (fun opposite => r57 opposite a10 a1)
    let v32 : Eq (f 145) Bool.false := no (fun opposite => r59 opposite a10 a6)
    let v33 : Eq (f 133) Bool.false := no (fun opposite => r72 opposite a10 a0)
    let v34 : Eq (f 193) Bool.false := no (fun opposite => r2 opposite a11 a10)
    let v35 : Eq (f 185) Bool.false := no (fun opposite => r8 a9 opposite a11)
    let v36 : Eq (f 210) Bool.false := no (fun opposite => r16 a11 opposite a5)
    let v37 : Eq (f 215) Bool.false := no (fun opposite => r22 a9 a11 opposite)
    let v38 : Eq (f 173) Bool.false := no (fun opposite => r24 a8 opposite a11)
    let v39 : Eq (f 222) Bool.false := no (fun opposite => r34 a11 opposite a6)
    let v40 : Eq (f 165) Bool.false := no (fun opposite => r39 opposite a11 a5)
    let v41 : Eq (f 227) Bool.false := no (fun opposite => r41 a11 opposite a2)
    let v42 : Eq (f 156) Bool.false := no (fun opposite => r47 opposite a11 a4)
    let v43 : Eq (f 141) Bool.false := no (fun opposite => r63 opposite a11 a6)
    let v44 : Eq (f 129) Bool.false := no (fun opposite => r74 opposite a11 a0)
    let v45 : Eq (f 181) Bool.true := yes (fun opposite => r84 v21 v44 v33 a7 v43 v32 a12 v26 v5 a13 v40 v28 v38 a14 opposite v35 v13)
    let v46 : Eq (f 178) Bool.false := no (fun opposite => r4 a9 opposite v45)
    let v47 : Eq (f 166) Bool.false := no (fun opposite => r15 a8 opposite v45)
    let v48 : Eq (f 121) Bool.false := no (fun opposite => r38 opposite a8 v45)
    let v49 : Eq (f 128) Bool.false := no (fun opposite => r60 opposite v45 a4)
    let v50 : Eq (f 236) Bool.false := no (fun opposite => r65 a15 v45 opposite)
    let v51 : Eq (f 113) Bool.false := no (fun opposite => r76 opposite v45 a6)
    let v52 : Eq (f 84) Bool.false := no (fun opposite => r103 opposite v45)
    let v53 : Eq (f 117) Bool.true := yes (fun opposite => r83 v51 opposite v48 v21 v44 v33 a7 v43 v32 a12 v26 v5 a13 v40 v28 v38 a14)
    let v54 : Eq (f 97) Bool.true := yes (fun opposite => r87 v24 opposite v30 v51 v48 v44 a7 v32 v26 a13 v28 a14 v35 v34 v16 v8 v20)
    let v55 : Eq (f 233) Bool.false := no (fun opposite => r69 v53 a9 opposite)
    let v56 : Eq (f 245) Bool.false := no (fun opposite => r71 v53 v45 opposite)
    let v57 : Eq (f 183) Bool.false := no (fun opposite => r73 v53 opposite a6)
    let v58 : Eq (f 147) Bool.false := no (fun opposite => r54 v54 opposite a10)
    let v59 : Eq (f 123) Bool.true := yes (fun opposite => r106 a0 a1 v29 a2 v18 a3 v55 a4 a5 v40 v34 v17 a6 a7 a8 a9 a10 a11 a12 a13 a14 v45 a15 opposite)
    let v60 : Eq (f 120) Bool.false := no (fun opposite => r3 v53 opposite v59)
    let v61 : Eq (f 111) Bool.false := no (fun opposite => r6 opposite v53 v59)
    let v62 : Eq (f 110) Bool.false := no (fun opposite => r12 v54 opposite v59)
    let v63 : Eq (f 95) Bool.false := no (fun opposite => r35 opposite v59 a8)
    let v64 : Eq (f 65) Bool.false := no (fun opposite => r68 opposite v59 v45)
    let v65 : Eq (f 192) Bool.false := no (fun opposite => r77 v59 opposite a0)
    let v66 : Eq (f 93) Bool.true := yes (fun opposite => r88 v52 opposite v23 v61 v60 v44 v7 v58 v42 v40 v27 v57 v65 v16 v36 v15 v4)
    let v67 : Eq (f 246) Bool.true := yes (fun opposite => r89 v23 v61 v60 v44 v7 v58 v42 v40 v27 v57 v65 v16 v36 v15 v4 v3 opposite)
    let v68 : Eq (f 35) Bool.false := no (fun opposite => r67 opposite v66 a8)
    let v69 : Eq (f 272) Bool.false := no (fun opposite => r13 v67 a2 opposite)
    let v70 : Eq (f 170) Bool.false := no (fun opposite => r46 opposite a3 v67)
    let v71 : Eq (f 214) Bool.false := no (fun opposite => r98 opposite v67)
    let v72 : Eq (f 164) Bool.true := yes (fun opposite => r90 v49 a7 v31 v6 opposite v38 v9 v11 v17 v8 v1 v41 v50 v56 v14 v0 v69)
    let v73 : Eq (f 198) Bool.false := no (fun opposite => r20 v72 v45 opposite)
    let v74 : Eq (f 226) Bool.false := no (fun opposite => r40 v72 a11 opposite)
    let v75 : Eq (f 230) Bool.false := no (fun opposite => r43 v72 a10 opposite)
    let v76 : Eq (f 80) Bool.false := no (fun opposite => r81 opposite v72 a1)
    let v77 : Eq (f 50) Bool.false := no (fun opposite => r104 opposite v72)
    let v78 : Eq (f 194) Bool.true := yes (fun opposite => r85 v47 v70 v27 v46 v9 v25 v10 opposite v73 v12 v19 v36 v71 v1 v39 v74 v75)
    let v79 : Eq (f 140) Bool.true := yes (fun opposite => r93 v68 v77 v64 v76 v63 v62 v21 opposite v6 v70 v35 v17 v37 v75 v56 v2 v22)
    r62 v79 v78 a1
  r107

end W117Case951
#print axioms W117Case951.historical
