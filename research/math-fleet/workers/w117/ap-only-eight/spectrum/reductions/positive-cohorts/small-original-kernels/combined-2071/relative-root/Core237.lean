prelude
import Init.Prelude

namespace W117Projected2071

private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/

abbrev C1 (f : Nat → Bool) : Prop := Eq (f 235) Bool.true → Eq (f 248) Bool.true → Eq (f 261) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 248) Bool.true → Eq (f 261) Bool.true → Eq (f 274) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 229) Bool.true → Eq (f 245) Bool.true → Eq (f 261) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 229) Bool.true → Eq (f 248) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 258) Bool.false → Eq (f 259) Bool.false → Eq (f 260) Bool.false → Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 244) Bool.false → Eq (f 246) Bool.false → Eq (f 248) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 270) Bool.false → Eq (f 272) Bool.false → Eq (f 274) Bool.false → Eq (f 276) Bool.false → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 205) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 223) Bool.false → Eq (f 226) Bool.false → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 235) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 244) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 223) Bool.false → Eq (f 226) Bool.false → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 235) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 244) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 256) Bool.false → Eq (f 259) Bool.false → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 235) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 244) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 256) Bool.false → Eq (f 259) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.false → Eq (f 268) Bool.false → Eq (f 271) Bool.false → Eq (f 274) Bool.false → Eq (f 277) Bool.false → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 205) Bool.false → Eq (f 210) Bool.false → Eq (f 215) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.false → Eq (f 230) Bool.false → Eq (f 235) Bool.false → Eq (f 240) Bool.false → Eq (f 245) Bool.false → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 244) Bool.true → Eq (f 261) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 229) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 277) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 276) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.false → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.true → Eq (f 146) Bool.false → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 135) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 120) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 125) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 150) Bool.false → Eq (f 155) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 150) Bool.false → Eq (f 145) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 150) Bool.false → Eq (f 130) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 150) Bool.false → Eq (f 140) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 150) Bool.false → Eq (f 160) Bool.false → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 151) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 86) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 73) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 138) Bool.false → Eq (f 164) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 138) Bool.false → Eq (f 177) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 138) Bool.false → Eq (f 60) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 125) Bool.false → Eq (f 138) Bool.false → Eq (f 47) Bool.false → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 228) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 234) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 246) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 252) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 258) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 270) Bool.false → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 165) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 175) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 110) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 120) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 130) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 125) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 140) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 115) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 155) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.true → Eq (f 150) Bool.false → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.false → Eq (f 205) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 195) Bool.false → Eq (f 210) Bool.false → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 216) Bool.false → Eq (f 223) Bool.false → Eq (f 225) Bool.false → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 219) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.true → Eq (f 199) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.true → Eq (f 203) Bool.false → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.false → Eq (f 223) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.false → Eq (f 225) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.false → Eq (f 226) Bool.false → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.true → Eq (f 204) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.true → Eq (f 194) Bool.false → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 231) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 240) Bool.false → Eq (f 236) Bool.false → Eq (f 237) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 240) Bool.false → Eq (f 236) Bool.false → Eq (f 239) Bool.false → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → Eq (f 231) Bool.false → Eq (f 233) Bool.false → Eq (f 237) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → Eq (f 231) Bool.false → Eq (f 233) Bool.false → Eq (f 234) Bool.false → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → Eq (f 231) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → Eq (f 231) Bool.false → Eq (f 230) Bool.false → Eq (f 233) Bool.false → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 208) Bool.true → Eq (f 231) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 230) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 233) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 234) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 239) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 242) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 236) Bool.false → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 157) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 169) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 220) Bool.false → Eq (f 175) Bool.true → Eq (f 97) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 220) Bool.false → Eq (f 175) Bool.true → Eq (f 121) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 220) Bool.false → Eq (f 175) Bool.true → Eq (f 133) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 220) Bool.false → Eq (f 175) Bool.true → Eq (f 109) Bool.false → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 175) Bool.false → Eq (f 163) Bool.false → Eq (f 187) Bool.false → Eq (f 181) Bool.true → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 175) Bool.false → Eq (f 163) Bool.false → Eq (f 187) Bool.false → Eq (f 199) Bool.false → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.false → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.true → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 214) Bool.true → Eq (f 233) Bool.true → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 237) Bool.true → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 239) Bool.true → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 243) Bool.true → False
abbrev C93 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 245) Bool.true → False
abbrev C94 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 236) Bool.true → False
abbrev C95 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → Eq (f 242) Bool.false → False
abbrev C96 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.true → False
abbrev C97 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → False
abbrev C98 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 223) Bool.true → False
abbrev C99 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.false → Eq (f 214) Bool.true → False
abbrev C100 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.false → Eq (f 217) Bool.true → False
abbrev C101 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.true → Eq (f 233) Bool.false → False
abbrev C102 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.true → Eq (f 214) Bool.false → False
abbrev C103 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 270) Bool.false → Eq (f 272) Bool.false → False
abbrev C104 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 258) Bool.true → False
abbrev C105 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.true → Eq (f 212) Bool.true → False
abbrev C106 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.true → Eq (f 224) Bool.false → False
abbrev C107 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 198) Bool.true → False
abbrev C108 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 193) Bool.true → False
abbrev C109 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 203) Bool.false → False
abbrev C110 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 237) Bool.false → Eq (f 241) Bool.false → False
abbrev C111 (f : Nat → Bool) : Prop := Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.false → Eq (f 231) Bool.false → Eq (f 237) Bool.true → False
abbrev C112 (f : Nat → Bool) : Prop := Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.false → Eq (f 231) Bool.false → Eq (f 234) Bool.false → Eq (f 249) Bool.false → False
abbrev C113 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.true → Eq (f 196) Bool.false → False
abbrev C114 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 249) Bool.false → Eq (f 252) Bool.false → False
abbrev C115 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.true → Eq (f 237) Bool.false → False
abbrev C116 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.false → Eq (f 210) Bool.false → Eq (f 214) Bool.false → Eq (f 222) Bool.false → False
abbrev C117 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.false → Eq (f 250) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.true → False
abbrev C118 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → False
abbrev C119 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.true → False
abbrev C120 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.true → False
abbrev C121 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.true → Eq (f 146) Bool.true → False
abbrev C122 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.true → False
abbrev C123 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.true → False
abbrev C124 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 135) Bool.false → Eq (f 120) Bool.false → Eq (f 125) Bool.false → Eq (f 150) Bool.true → False
abbrev C125 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → Eq (f 115) Bool.false → Eq (f 135) Bool.false → Eq (f 120) Bool.false → Eq (f 125) Bool.false → Eq (f 150) Bool.false → Eq (f 155) Bool.false → Eq (f 145) Bool.false → Eq (f 130) Bool.false → Eq (f 140) Bool.false → Eq (f 160) Bool.true → False
abbrev C126 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.true → False
abbrev C127 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 205) Bool.true → False
abbrev C128 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 205) Bool.false → Eq (f 220) Bool.true → False
abbrev C129 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 205) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.true → False
abbrev C130 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 205) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.false → Eq (f 230) Bool.true → False
abbrev C131 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → Eq (f 215) Bool.false → Eq (f 205) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.false → Eq (f 230) Bool.false → Eq (f 240) Bool.true → False
abbrev C132 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 151) Bool.false → Eq (f 125) Bool.true → False
abbrev C133 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 151) Bool.false → Eq (f 125) Bool.false → Eq (f 86) Bool.false → Eq (f 73) Bool.false → Eq (f 138) Bool.true → False
abbrev C134 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.true → Eq (f 151) Bool.false → Eq (f 125) Bool.false → Eq (f 86) Bool.false → Eq (f 73) Bool.false → Eq (f 138) Bool.false → Eq (f 164) Bool.false → Eq (f 177) Bool.false → Eq (f 60) Bool.false → Eq (f 47) Bool.true → False
abbrev C135 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.true → False
abbrev C136 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.true → False
abbrev C137 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.true → False
abbrev C138 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.true → False
abbrev C139 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.true → False
abbrev C140 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → Eq (f 198) Bool.false → Eq (f 210) Bool.false → Eq (f 192) Bool.false → Eq (f 204) Bool.false → Eq (f 222) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 246) Bool.false → Eq (f 252) Bool.false → Eq (f 258) Bool.false → Eq (f 270) Bool.true → False
abbrev C141 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.true → False
abbrev C142 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.true → Eq (f 110) Bool.false → Eq (f 145) Bool.false → Eq (f 120) Bool.false → Eq (f 130) Bool.false → Eq (f 125) Bool.false → Eq (f 140) Bool.false → Eq (f 115) Bool.false → Eq (f 155) Bool.false → Eq (f 150) Bool.true → False
abbrev C143 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 205) Bool.false → Eq (f 210) Bool.true → False
abbrev C144 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.true → False
abbrev C145 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.true → False
abbrev C146 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.true → False
abbrev C147 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 216) Bool.true → False
abbrev C148 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 216) Bool.false → Eq (f 223) Bool.true → False
abbrev C149 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → Eq (f 217) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 216) Bool.false → Eq (f 223) Bool.false → Eq (f 225) Bool.true → False
abbrev C150 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.true → False
abbrev C151 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.true → False
abbrev C152 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.true → False
abbrev C153 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.true → Eq (f 199) Bool.false → Eq (f 203) Bool.true → False
abbrev C154 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.false → Eq (f 223) Bool.false → Eq (f 225) Bool.false → Eq (f 226) Bool.true → False
abbrev C155 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.true → False
abbrev C156 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.true → Eq (f 204) Bool.false → Eq (f 194) Bool.true → False
abbrev C157 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.true → False
abbrev C158 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 231) Bool.false → Eq (f 240) Bool.true → False
abbrev C159 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 231) Bool.false → Eq (f 240) Bool.false → Eq (f 236) Bool.true → False
abbrev C160 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 231) Bool.false → Eq (f 240) Bool.false → Eq (f 236) Bool.false → Eq (f 237) Bool.false → Eq (f 239) Bool.true → False
abbrev C161 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → Eq (f 231) Bool.true → False
abbrev C162 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → Eq (f 231) Bool.false → Eq (f 233) Bool.true → False
abbrev C163 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → Eq (f 231) Bool.false → Eq (f 233) Bool.false → Eq (f 237) Bool.false → Eq (f 234) Bool.true → False
abbrev C164 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → Eq (f 231) Bool.true → False
abbrev C165 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → Eq (f 231) Bool.false → Eq (f 230) Bool.true → False
abbrev C166 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → Eq (f 231) Bool.false → Eq (f 230) Bool.false → Eq (f 234) Bool.false → Eq (f 233) Bool.true → False
abbrev C167 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.true → False
abbrev C168 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.true → False
abbrev C169 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → Eq (f 231) Bool.false → Eq (f 230) Bool.false → Eq (f 233) Bool.false → Eq (f 234) Bool.false → Eq (f 239) Bool.false → Eq (f 242) Bool.false → Eq (f 236) Bool.true → False
abbrev C170 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.true → False
abbrev C171 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.true → False
abbrev C172 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.true → False
abbrev C173 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.true → Eq (f 97) Bool.false → Eq (f 121) Bool.false → Eq (f 133) Bool.false → Eq (f 109) Bool.true → False
abbrev C174 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.false → Eq (f 163) Bool.true → False
abbrev C175 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.false → Eq (f 163) Bool.false → Eq (f 187) Bool.true → False
abbrev C176 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.false → Eq (f 163) Bool.false → Eq (f 187) Bool.false → Eq (f 181) Bool.false → Eq (f 199) Bool.true → False
abbrev C177 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.true → False
abbrev C178 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.true → Eq (f 233) Bool.false → Eq (f 237) Bool.false → Eq (f 239) Bool.false → Eq (f 243) Bool.false → Eq (f 245) Bool.false → Eq (f 236) Bool.false → Eq (f 242) Bool.true → False
abbrev C179 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 208) Bool.false → Eq (f 223) Bool.false → Eq (f 220) Bool.true → False
abbrev C180 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 208) Bool.false → Eq (f 223) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → False
abbrev C181 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.true → False
abbrev C182 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 223) Bool.true → False
abbrev C183 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 223) Bool.false → Eq (f 220) Bool.true → False
abbrev C184 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 223) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → False
abbrev C185 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.true → Eq (f 214) Bool.true → Eq (f 233) Bool.true → False
abbrev C186 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.false → Eq (f 268) Bool.true → False
abbrev C187 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.false → Eq (f 268) Bool.false → Eq (f 271) Bool.true → False
abbrev C188 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.true → False
abbrev C189 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.true → False
abbrev C190 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.true → False
abbrev C191 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.true → False
abbrev C192 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.true → False
abbrev C193 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.true → False
abbrev C194 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.true → False
abbrev C195 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.true → False
abbrev C196 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.true → False
abbrev C197 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.true → False
abbrev C198 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.true → False
abbrev C199 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 270) Bool.true → False
abbrev C200 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → Eq (f 246) Bool.false → Eq (f 250) Bool.false → Eq (f 252) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 258) Bool.false → Eq (f 260) Bool.false → Eq (f 262) Bool.false → Eq (f 264) Bool.false → Eq (f 266) Bool.false → Eq (f 268) Bool.false → Eq (f 270) Bool.false → Eq (f 272) Bool.true → False
abbrev C201 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.true → False
abbrev C202 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.true → False
abbrev C203 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.true → False
abbrev C204 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.true → False
abbrev C205 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.true → False
abbrev C206 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.true → False
abbrev C207 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.true → False
abbrev C208 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.true → False
abbrev C209 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.true → False
abbrev C210 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.true → False
abbrev C211 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.true → False
abbrev C212 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.true → False
abbrev C213 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.true → False
abbrev C214 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.true → Eq (f 212) Bool.false → Eq (f 224) Bool.true → False
abbrev C215 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → Eq (f 208) Bool.true → False
abbrev C216 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 198) Bool.false → Eq (f 193) Bool.false → Eq (f 203) Bool.true → False
abbrev C217 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.true → False
abbrev C218 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.true → False
abbrev C219 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 237) Bool.true → False
abbrev C220 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 237) Bool.false → Eq (f 241) Bool.true → False
abbrev C221 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.true → False
abbrev C222 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.false → Eq (f 231) Bool.true → False
abbrev C223 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.false → Eq (f 231) Bool.false → Eq (f 237) Bool.false → Eq (f 234) Bool.true → False
abbrev C224 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → Eq (f 228) Bool.false → Eq (f 231) Bool.false → Eq (f 237) Bool.false → Eq (f 234) Bool.false → Eq (f 249) Bool.true → False
abbrev C225 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.true → False
abbrev C226 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.true → False
abbrev C227 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.true → Eq (f 196) Bool.true → False
abbrev C228 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 249) Bool.true → False
abbrev C229 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 249) Bool.false → Eq (f 252) Bool.true → False
abbrev C230 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.true → Eq (f 237) Bool.true → False
abbrev C231 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.false → Eq (f 210) Bool.true → False
abbrev C232 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.false → Eq (f 210) Bool.false → Eq (f 214) Bool.true → False
abbrev C233 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.false → Eq (f 210) Bool.false → Eq (f 214) Bool.false → Eq (f 222) Bool.true → False
abbrev C234 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.false → Eq (f 250) Bool.true → False
abbrev C235 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.false → Eq (f 250) Bool.false → Eq (f 254) Bool.true → False
abbrev C236 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.false → Eq (f 250) Bool.false → Eq (f 254) Bool.false → Eq (f 256) Bool.false → Eq (f 260) Bool.true → False
abbrev C237 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.false → Eq (f 260) Bool.true → False
abbrev C238 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → False
abbrev C239 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.true → False
abbrev C240 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.true → False
abbrev C241 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → Eq (f 200) Bool.false → False
abbrev C242 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → Eq (f 185) Bool.false → False
abbrev C243 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → Eq (f 190) Bool.false → False
abbrev C244 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → False
abbrev C245 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → Eq (f 175) Bool.false → False
abbrev C246 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.false → False
abbrev C247 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → False
abbrev C248 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → False
abbrev C249 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.true → False
abbrev C250 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → Eq (f 180) Bool.false → False
abbrev C251 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.true → False
abbrev C252 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.true → False
abbrev C253 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 175) Bool.false → Eq (f 195) Bool.false → False
abbrev C254 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 175) Bool.false → False
abbrev C255 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → False
abbrev C256 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → Eq (f 185) Bool.false → False
abbrev C257 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → Eq (f 180) Bool.false → False
abbrev C258 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 170) Bool.false → False
abbrev C259 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → False
abbrev C260 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.false → False
abbrev C261 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.true → False
abbrev C262 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.true → False
abbrev C263 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 224) Bool.false → False
abbrev C264 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → False
abbrev C265 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → False
abbrev C266 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → Eq (f 219) Bool.false → False
abbrev C267 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → Eq (f 222) Bool.false → False
abbrev C268 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.true → False
abbrev C269 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.true → False
abbrev C270 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.false → False
abbrev C271 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → False
abbrev C272 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.true → False
abbrev C273 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.true → False
abbrev C274 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.true → False
abbrev C275 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.true → False
abbrev C276 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.true → False
abbrev C277 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 175) Bool.false → False
abbrev C278 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → Eq (f 169) Bool.false → False
abbrev C279 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → Eq (f 157) Bool.false → False
abbrev C280 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.true → False
abbrev C281 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → False
abbrev C282 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 217) Bool.false → False
abbrev C283 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → False
abbrev C284 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → Eq (f 208) Bool.false → False
abbrev C285 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → Eq (f 214) Bool.false → False
abbrev C286 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 205) Bool.false → False
abbrev C287 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → False
abbrev C288 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.true → False
abbrev C289 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → False
abbrev C290 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.false → False
abbrev C291 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → Eq (f 205) Bool.false → False
abbrev C292 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.true → False
abbrev C293 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.true → False
abbrev C294 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.true → False
abbrev C295 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.false → False
abbrev C296 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → False
abbrev C297 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → False
abbrev C298 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.false → False
abbrev C299 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → Eq (f 253) Bool.false → False
abbrev C300 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → Eq (f 250) Bool.false → False
abbrev C301 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → Eq (f 247) Bool.false → False
abbrev C302 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 241) Bool.false → False
abbrev C303 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → False
abbrev C304 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 232) Bool.false → False
abbrev C305 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → False
abbrev C306 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → False
abbrev C307 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.false → False
abbrev C308 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → False
abbrev C309 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.true → False
abbrev C310 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.true → False
abbrev C311 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → False
abbrev C312 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 213) Bool.false → False
abbrev C313 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.true → False
abbrev C314 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.true → False
abbrev C315 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.true → False
abbrev C316 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → False
abbrev C317 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → Eq (f 228) Bool.false → False
abbrev C318 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → Eq (f 231) Bool.false → False
abbrev C319 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.true → False
abbrev C320 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.true → False
abbrev C321 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → Eq (f 218) Bool.false → False
abbrev C322 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.true → False
abbrev C323 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → Eq (f 252) Bool.false → False
abbrev C324 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → Eq (f 248) Bool.false → False
abbrev C325 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → Eq (f 244) Bool.false → False
abbrev C326 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → Eq (f 246) Bool.false → False
abbrev C327 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.true → False
abbrev C328 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → Eq (f 259) Bool.false → False
abbrev C329 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.false → False
abbrev C330 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → Eq (f 275) Bool.true → False
abbrev C331 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → Eq (f 274) Bool.false → False
abbrev C332 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → Eq (f 273) Bool.false → False
abbrev C333 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 272) Bool.false → False
abbrev C334 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → False
abbrev C335 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → False
abbrev C336 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → Eq (f 269) Bool.false → False
abbrev C337 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → Eq (f 268) Bool.false → False
abbrev C338 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → Eq (f 267) Bool.false → False
abbrev C339 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → Eq (f 266) Bool.false → False
abbrev C340 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → Eq (f 265) Bool.false → False
abbrev C341 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 264) Bool.false → False
abbrev C342 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → Eq (f 263) Bool.false → False
abbrev C343 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 262) Bool.false → False
abbrev C344 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → False
abbrev C345 (_f : Nat → Bool) : Prop := False

theorem refute (f : Nat → Bool)
    (r1 : C1 f)
    (r2 : C2 f)
    (r3 : C3 f)
    (r4 : C4 f)
    (r5 : C5 f)
    (r6 : C6 f)
    (r7 : C7 f)
    (r8 : C8 f)
    (r9 : C9 f)
    (r10 : C10 f)
    (r11 : C11 f)
    (r12 : C12 f)
    (r13 : C13 f)
    (r14 : C14 f)
    (r15 : C15 f)
    (r16 : C16 f)
    (r17 : C17 f)
    (r18 : C18 f)
    (r19 : C19 f)
    (r20 : C20 f)
    (r21 : C21 f)
    (r22 : C22 f)
    (r23 : C23 f)
    (r24 : C24 f)
    (r25 : C25 f)
    (r26 : C26 f)
    (r27 : C27 f)
    (r28 : C28 f)
    (r29 : C29 f)
    (r30 : C30 f)
    (r31 : C31 f)
    (r32 : C32 f)
    (r33 : C33 f)
    (r34 : C34 f)
    (r35 : C35 f)
    (r36 : C36 f)
    (r37 : C37 f)
    (r38 : C38 f)
    (r39 : C39 f)
    (r40 : C40 f)
    (r41 : C41 f)
    (r42 : C42 f)
    (r43 : C43 f)
    (r44 : C44 f)
    (r45 : C45 f)
    (r46 : C46 f)
    (r47 : C47 f)
    (r48 : C48 f)
    (r49 : C49 f)
    (r50 : C50 f)
    (r51 : C51 f)
    (r52 : C52 f)
    (r53 : C53 f)
    (r54 : C54 f)
    (r55 : C55 f)
    (r56 : C56 f)
    (r57 : C57 f)
    (r58 : C58 f)
    (r59 : C59 f)
    (r60 : C60 f)
    (r61 : C61 f)
    (r62 : C62 f)
    (r63 : C63 f)
    (r64 : C64 f)
    (r65 : C65 f)
    (r66 : C66 f)
    (r67 : C67 f)
    (r68 : C68 f)
    (r69 : C69 f)
    (r70 : C70 f)
    (r71 : C71 f)
    (r72 : C72 f)
    (r73 : C73 f)
    (r74 : C74 f)
    (r75 : C75 f)
    (r76 : C76 f)
    (r77 : C77 f)
    (r78 : C78 f)
    (r79 : C79 f)
    (r80 : C80 f)
    (r81 : C81 f)
    (r82 : C82 f)
    (r83 : C83 f)
    (r84 : C84 f)
    (r85 : C85 f)
    (r86 : C86 f)
    (r87 : C87 f)
    (r88 : C88 f)
    (r89 : C89 f)
    (r90 : C90 f)
    (r91 : C91 f)
    (r92 : C92 f)
    (r93 : C93 f)
    (r94 : C94 f)
    (r95 : C95 f)
    (r96 : C96 f)
    (r97 : C97 f)
    (r98 : C98 f)
    (r99 : C99 f)
    (r100 : C100 f)
    (r101 : C101 f)
    (r102 : C102 f)
    (r103 : C103 f)
    (r104 : C104 f)
    (r105 : C105 f)
    (r106 : C106 f)
    (r107 : C107 f)
    (r108 : C108 f)
    (r109 : C109 f)
    (r110 : C110 f)
    (r111 : C111 f)
    (r112 : C112 f)
    (r113 : C113 f)
    (r114 : C114 f)
    (r115 : C115 f)
    (r116 : C116 f)
    (r117 : C117 f)
    (r118 : C118 f)
    (r119 : C119 f)
    (r120 : C120 f)
    (r121 : C121 f)
    (r122 : C122 f)
    (r123 : C123 f)
    (r124 : C124 f)
    (r125 : C125 f)
    (r126 : C126 f)
    (r127 : C127 f)
    (r128 : C128 f)
    (r129 : C129 f)
    (r130 : C130 f)
    (r131 : C131 f)
    (r132 : C132 f)
    (r133 : C133 f)
    (r134 : C134 f)
    (r135 : C135 f)
    (r136 : C136 f)
    (r137 : C137 f)
    (r138 : C138 f)
    (r139 : C139 f)
    (r140 : C140 f)
    (r141 : C141 f)
    (r142 : C142 f)
    (r143 : C143 f)
    (r144 : C144 f)
    (r145 : C145 f)
    (r146 : C146 f)
    (r147 : C147 f)
    (r148 : C148 f)
    (r149 : C149 f)
    (r150 : C150 f)
    (r151 : C151 f)
    (r152 : C152 f)
    (r153 : C153 f)
    (r154 : C154 f)
    (r155 : C155 f)
    (r156 : C156 f)
    (r157 : C157 f)
    (r158 : C158 f)
    (r159 : C159 f)
    (r160 : C160 f)
    (r161 : C161 f)
    (r162 : C162 f)
    (r163 : C163 f)
    (r164 : C164 f)
    (r165 : C165 f)
    (r166 : C166 f)
    (r167 : C167 f)
    (r168 : C168 f)
    (r169 : C169 f)
    (r170 : C170 f)
    (r171 : C171 f)
    (r172 : C172 f)
    (r173 : C173 f)
    (r174 : C174 f)
    (r175 : C175 f)
    (r176 : C176 f)
    (r177 : C177 f)
    (r178 : C178 f)
    (r179 : C179 f)
    (r180 : C180 f)
    (r181 : C181 f)
    (r182 : C182 f)
    (r183 : C183 f)
    (r184 : C184 f)
    (r185 : C185 f)
    (r186 : C186 f)
    (r187 : C187 f)
    (r188 : C188 f)
    (r189 : C189 f)
    (r190 : C190 f)
    (r191 : C191 f)
    (r192 : C192 f)
    (r193 : C193 f)
    (r194 : C194 f)
    (r195 : C195 f)
    (r196 : C196 f)
    (r197 : C197 f)
    (r198 : C198 f)
    (r199 : C199 f)
    (r200 : C200 f)
    (r201 : C201 f)
    (r202 : C202 f)
    (r203 : C203 f)
    (r204 : C204 f)
    (r205 : C205 f)
    (r206 : C206 f)
    (r207 : C207 f)
    (r208 : C208 f)
    (r209 : C209 f)
    (r210 : C210 f)
    (r211 : C211 f)
    (r212 : C212 f)
    (r213 : C213 f)
    (r214 : C214 f)
    (r215 : C215 f)
    (r216 : C216 f)
    (r217 : C217 f)
    (r218 : C218 f)
    (r219 : C219 f)
    (r220 : C220 f)
    (r221 : C221 f)
    (r222 : C222 f)
    (r223 : C223 f)
    (r224 : C224 f)
    (r225 : C225 f)
    (r226 : C226 f)
    (r227 : C227 f)
    (r228 : C228 f)
    (r229 : C229 f)
    (r230 : C230 f)
    (r231 : C231 f)
    (r232 : C232 f)
    (r233 : C233 f)
    (r234 : C234 f)
    (r235 : C235 f)
    (r236 : C236 f)
    (r237 : C237 f)
    : False :=
  let r238 : C238 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 203) Bool.false := no (fun opposite => r17 a0 a1 a2 a4 opposite)
    let v1 : Eq (f 200) Bool.true := yes (fun opposite => r18 a0 a1 a2 a4 opposite)
    r118 a0 a1 a2 a3 a4 v0 v1
  let r239 : C239 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 146) Bool.true := yes (fun opposite => r19 a0 a1 a2 a4 a5 a6 a7 opposite)
    r121 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r240 : C240 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 115) Bool.false := no (fun opposite => r123 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    let v1 : Eq (f 135) Bool.false := no (fun opposite => r20 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 opposite)
    let v2 : Eq (f 120) Bool.false := no (fun opposite => r21 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 opposite)
    let v3 : Eq (f 125) Bool.false := no (fun opposite => r22 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 opposite)
    let v4 : Eq (f 150) Bool.false := no (fun opposite => r124 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0 v1 v2 v3 opposite)
    let v5 : Eq (f 155) Bool.false := no (fun opposite => r23 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 v4 opposite)
    let v6 : Eq (f 145) Bool.false := no (fun opposite => r24 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 v4 opposite)
    let v7 : Eq (f 130) Bool.false := no (fun opposite => r25 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 v4 opposite)
    let v8 : Eq (f 140) Bool.false := no (fun opposite => r26 a0 a1 a2 a5 a6 a7 a8 a9 v0 v4 opposite)
    let v9 : Eq (f 160) Bool.true := yes (fun opposite => r27 a0 a1 a2 a4 a5 a6 a7 a8 a9 v0 v4 opposite)
    r125 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  let r241 : C241 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 235) Bool.false := no (fun opposite => r1 opposite a1 a0)
    let v1 : Eq (f 245) Bool.false := no (fun opposite => r3 a2 opposite a0)
    let v2 : Eq (f 210) Bool.false := no (fun opposite => r4 opposite a2 a1)
    let v3 : Eq (f 180) Bool.false := no (fun opposite => r12 opposite a2)
    let v4 : Eq (f 215) Bool.false := no (fun opposite => r126 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    let v5 : Eq (f 205) Bool.false := no (fun opposite => r127 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v4 opposite)
    let v6 : Eq (f 220) Bool.false := no (fun opposite => r128 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v4 v5 opposite)
    let v7 : Eq (f 225) Bool.false := no (fun opposite => r129 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v4 v5 v6 opposite)
    let v8 : Eq (f 230) Bool.false := no (fun opposite => r130 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v4 v5 v6 v7 opposite)
    let v9 : Eq (f 240) Bool.true := yes (fun opposite => r10 a3 a4 a5 v3 a8 a7 a6 a9 v5 v2 v4 v6 v7 v8 v0 opposite v1)
    r131 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v4 v5 v6 v7 v8 v9
  let r242 : C242 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 200) Bool.false := no (fun opposite => r240 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    r241 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0
  let r243 : C243 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 185) Bool.false := no (fun opposite => r122 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    r242 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r244 : C244 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 190) Bool.false := no (fun opposite => r239 a0 a1 a2 a3 a4 a5 a6 opposite)
    r243 a0 a1 a2 a3 a4 a5 a6 v0
  let r245 : C245 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 195) Bool.false := no (fun opposite => r120 a0 a1 a2 a3 a4 a5 opposite)
    r244 a0 a1 a2 a3 a4 a5 v0
  let r246 : C246 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 175) Bool.false := no (fun opposite => r119 a0 a1 a2 a3 a4 opposite)
    r245 a0 a1 a2 a3 a4 v0
  let r247 : C247 f := fun a0 a1 a2 a3 =>
    let v0 : Eq (f 170) Bool.false := no (fun opposite => r238 a0 a1 a2 a3 opposite)
    r246 a0 a1 a2 a3 v0
  let r248 : C248 f := fun a0 a1 a2 =>
    let v0 : Eq (f 165) Bool.false := no (fun opposite => r16 a0 a1 a2 opposite)
    r247 a0 a1 a2 v0
  let r249 : C249 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 151) Bool.false := no (fun opposite => r28 a0 a1 a3 a4 opposite)
    let v1 : Eq (f 125) Bool.false := no (fun opposite => r132 a0 a1 a2 a3 a4 v0 opposite)
    let v2 : Eq (f 86) Bool.false := no (fun opposite => r29 a0 a1 a3 a4 v1 opposite)
    let v3 : Eq (f 73) Bool.false := no (fun opposite => r30 a0 a1 a3 a4 v1 opposite)
    let v4 : Eq (f 138) Bool.false := no (fun opposite => r133 a0 a1 a2 a3 a4 v0 v1 v2 v3 opposite)
    let v5 : Eq (f 164) Bool.false := no (fun opposite => r31 a0 a1 a3 a4 v1 v4 opposite)
    let v6 : Eq (f 177) Bool.false := no (fun opposite => r32 a0 a1 a3 a4 v1 v4 opposite)
    let v7 : Eq (f 60) Bool.false := no (fun opposite => r33 a0 a1 a3 a4 v1 v4 opposite)
    let v8 : Eq (f 47) Bool.true := yes (fun opposite => r34 a0 a1 a3 a4 v1 v4 opposite)
    r134 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 v5 v6 v7 v8
  let r250 : C250 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 198) Bool.false := no (fun opposite => r135 a0 a1 a2 a3 a4 opposite)
    let v1 : Eq (f 210) Bool.false := no (fun opposite => r136 a0 a1 a2 a3 a4 v0 opposite)
    let v2 : Eq (f 192) Bool.false := no (fun opposite => r137 a0 a1 a2 a3 a4 v0 v1 opposite)
    let v3 : Eq (f 204) Bool.false := no (fun opposite => r138 a0 a1 a2 a3 a4 v0 v1 v2 opposite)
    let v4 : Eq (f 222) Bool.false := no (fun opposite => r139 a0 a1 a2 a3 a4 v0 v1 v2 v3 opposite)
    let v5 : Eq (f 228) Bool.false := no (fun opposite => r35 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    let v6 : Eq (f 234) Bool.false := no (fun opposite => r36 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    let v7 : Eq (f 246) Bool.false := no (fun opposite => r37 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    let v8 : Eq (f 252) Bool.false := no (fun opposite => r38 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    let v9 : Eq (f 258) Bool.false := no (fun opposite => r39 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    let v10 : Eq (f 270) Bool.true := yes (fun opposite => r40 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 opposite)
    r140 a0 a1 a2 a3 a4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  let r251 : C251 f := fun a0 a1 a2 a3 =>
    let v0 : Eq (f 180) Bool.false := no (fun opposite => r249 a0 a1 a2 a3 opposite)
    r250 a0 a1 a2 a3 v0
  let r252 : C252 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 110) Bool.false := no (fun opposite => r45 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v1 : Eq (f 145) Bool.false := no (fun opposite => r46 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v2 : Eq (f 120) Bool.false := no (fun opposite => r47 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v3 : Eq (f 130) Bool.false := no (fun opposite => r48 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v4 : Eq (f 125) Bool.false := no (fun opposite => r49 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v5 : Eq (f 140) Bool.false := no (fun opposite => r50 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v6 : Eq (f 115) Bool.false := no (fun opposite => r51 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v7 : Eq (f 155) Bool.false := no (fun opposite => r52 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v8 : Eq (f 150) Bool.true := yes (fun opposite => r53 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    r142 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0 v1 v2 v3 v4 v5 v6 v7 v8
  let r253 : C253 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 205) Bool.false := no (fun opposite => r54 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    let v1 : Eq (f 210) Bool.true := yes (fun opposite => r55 a0 a1 a2 a3 a4 a5 a7 a11 opposite)
    r143 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0 v1
  let r254 : C254 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 195) Bool.false := no (fun opposite => r252 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 opposite)
    r253 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0
  let r255 : C255 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 175) Bool.false := no (fun opposite => r44 a0 a1 a2 a3 a4 a5 a7 opposite)
    r254 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0
  let r256 : C256 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 165) Bool.false := no (fun opposite => r43 a0 a1 a3 a4 a5 a7 opposite)
    r255 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0
  let r257 : C257 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 185) Bool.false := no (fun opposite => r42 a0 a1 a2 a3 a4 a5 a7 opposite)
    r256 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r258 : C258 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 180) Bool.false := no (fun opposite => r141 a0 a1 a2 a3 a4 a5 a6 opposite)
    r257 a0 a1 a2 a3 a4 a5 a6 v0
  let r259 : C259 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 170) Bool.false := no (fun opposite => r41 a0 a1 a3 a4 a5 opposite)
    r258 a0 a1 a2 a3 a4 a5 v0
  let r260 : C260 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 217) Bool.false := no (fun opposite => r144 a0 a1 a2 a3 a4 a5 opposite)
    let v1 : Eq (f 213) Bool.false := no (fun opposite => r145 a0 a1 a2 a3 a4 a5 v0 opposite)
    let v2 : Eq (f 221) Bool.false := no (fun opposite => r146 a0 a1 a2 a3 a4 a5 v0 v1 opposite)
    let v3 : Eq (f 216) Bool.false := no (fun opposite => r147 a0 a1 a2 a3 a4 a5 v0 v1 v2 opposite)
    let v4 : Eq (f 223) Bool.false := no (fun opposite => r148 a0 a1 a2 a3 a4 a5 v0 v1 v2 v3 opposite)
    let v5 : Eq (f 225) Bool.true := yes (fun opposite => r56 a0 a1 a2 a3 a4 a5 v0 v1 v2 v3 v4 opposite)
    r149 a0 a1 a2 a3 a4 a5 v0 v1 v2 v3 v4 v5
  let r261 : C261 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 219) Bool.false := no (fun opposite => r259 a0 a1 a2 a3 a4 opposite)
    r260 a0 a1 a2 a3 a4 v0
  let r262 : C262 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 199) Bool.false := no (fun opposite => r58 a0 a1 a2 a3 a4 a5 a7 a9 a10 opposite)
    let v1 : Eq (f 203) Bool.true := yes (fun opposite => r59 a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 opposite)
    r153 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0 v1
  let r263 : C263 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 223) Bool.false := no (fun opposite => r60 a0 a1 a2 a4 a5 a7 a8 a9 a10 opposite)
    let v1 : Eq (f 225) Bool.false := no (fun opposite => r61 a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 opposite)
    let v2 : Eq (f 226) Bool.true := yes (fun opposite => r62 a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 opposite)
    r154 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0 v1 v2
  let r264 : C264 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 224) Bool.false := no (fun opposite => r262 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    r263 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0
  let r265 : C265 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 227) Bool.false := no (fun opposite => r152 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    r264 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0
  let r266 : C266 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 220) Bool.false := no (fun opposite => r151 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    r265 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r267 : C267 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 219) Bool.false := no (fun opposite => r150 a0 a1 a2 a3 a4 a5 a6 opposite)
    r266 a0 a1 a2 a3 a4 a5 a6 v0
  let r268 : C268 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 222) Bool.false := no (fun opposite => r57 a0 a1 a2 a3 a4 a5 opposite)
    r267 a0 a1 a2 a3 a4 a5 v0
  let r269 : C269 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 204) Bool.false := no (fun opposite => r63 a0 a1 a2 a3 a4 a6 a7 a8 opposite)
    let v1 : Eq (f 194) Bool.true := yes (fun opposite => r64 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    r156 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1
  let r270 : C270 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 234) Bool.false := no (fun opposite => r157 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    let v1 : Eq (f 231) Bool.false := no (fun opposite => r65 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 opposite)
    let v2 : Eq (f 240) Bool.false := no (fun opposite => r158 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1 opposite)
    let v3 : Eq (f 236) Bool.false := no (fun opposite => r159 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1 v2 opposite)
    let v4 : Eq (f 237) Bool.false := no (fun opposite => r66 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v2 v3 opposite)
    let v5 : Eq (f 239) Bool.true := yes (fun opposite => r67 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v2 v3 opposite)
    r160 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1 v2 v3 v4 v5
  let r271 : C271 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 230) Bool.false := no (fun opposite => r269 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    r270 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r272 : C272 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 228) Bool.false := no (fun opposite => r155 a0 a1 a2 a3 a4 a5 a6 opposite)
    r271 a0 a1 a2 a3 a4 a5 a6 v0
  let r273 : C273 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 231) Bool.false := no (fun opposite => r161 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    let v1 : Eq (f 233) Bool.false := no (fun opposite => r162 a0 a1 a2 a3 a4 a5 a6 a7 v0 opposite)
    let v2 : Eq (f 237) Bool.false := no (fun opposite => r68 a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 opposite)
    let v3 : Eq (f 234) Bool.true := yes (fun opposite => r69 a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 opposite)
    r163 a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3
  let r274 : C274 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 231) Bool.false := no (fun opposite => r164 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    let v1 : Eq (f 230) Bool.false := no (fun opposite => r165 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 opposite)
    let v2 : Eq (f 234) Bool.false := no (fun opposite => r70 a0 a1 a2 a3 a4 a6 a7 a8 v0 v1 opposite)
    let v3 : Eq (f 233) Bool.true := yes (fun opposite => r71 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1 opposite)
    r166 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0 v1 v2 v3
  let r275 : C275 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 231) Bool.false := no (fun opposite => r72 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 opposite)
    let v1 : Eq (f 230) Bool.false := no (fun opposite => r73 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    let v2 : Eq (f 233) Bool.false := no (fun opposite => r74 a0 a1 a2 a3 a4 a5 a7 a8 a9 a11 a12 opposite)
    let v3 : Eq (f 234) Bool.false := no (fun opposite => r75 a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12 opposite)
    let v4 : Eq (f 239) Bool.false := no (fun opposite => r76 a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a12 opposite)
    let v5 : Eq (f 242) Bool.false := no (fun opposite => r77 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    let v6 : Eq (f 236) Bool.true := yes (fun opposite => r78 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    r169 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v0 v1 v2 v3 v4 v5 v6
  let r276 : C276 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 97) Bool.false := no (fun opposite => r81 a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a15 a19 opposite)
    let v1 : Eq (f 121) Bool.false := no (fun opposite => r82 a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a15 a19 opposite)
    let v2 : Eq (f 133) Bool.false := no (fun opposite => r83 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a15 a19 opposite)
    let v3 : Eq (f 109) Bool.true := yes (fun opposite => r84 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a15 a19 opposite)
    r173 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 v1 v2 v3
  let r277 : C277 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 163) Bool.false := no (fun opposite => r174 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    let v1 : Eq (f 187) Bool.false := no (fun opposite => r175 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 opposite)
    let v2 : Eq (f 181) Bool.false := no (fun opposite => r85 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a19 v0 v1 opposite)
    let v3 : Eq (f 199) Bool.true := yes (fun opposite => r86 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a19 v0 v1 opposite)
    r176 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 v1 v2 v3
  let r278 : C278 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    let v0 : Eq (f 175) Bool.false := no (fun opposite => r276 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 opposite)
    r277 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0
  let r279 : C279 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    let v0 : Eq (f 169) Bool.false := no (fun opposite => r80 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 a14 a15 opposite)
    r278 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 v0
  let r280 : C280 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    let v0 : Eq (f 157) Bool.false := no (fun opposite => r79 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 a14 a15 opposite)
    r279 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v0
  let r281 : C281 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let v0 : Eq (f 226) Bool.true := yes (fun opposite => r87 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 opposite)
    r280 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v0
  let r282 : C282 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let v0 : Eq (f 220) Bool.false := no (fun opposite => r172 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 opposite)
    r281 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 v0
  let r283 : C283 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let v0 : Eq (f 217) Bool.false := no (fun opposite => r171 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 opposite)
    r282 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v0
  let r284 : C284 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 211) Bool.false := no (fun opposite => r170 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    r283 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v0
  let r285 : C285 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 208) Bool.false := no (fun opposite => r275 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    r284 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0
  let r286 : C286 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 214) Bool.false := no (fun opposite => r168 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 opposite)
    r285 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0
  let r287 : C287 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 205) Bool.false := no (fun opposite => r167 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    r286 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0
  let r288 : C288 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let v0 : Eq (f 233) Bool.false := no (fun opposite => r89 a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a13 opposite)
    let v1 : Eq (f 237) Bool.false := no (fun opposite => r90 a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 a13 opposite)
    let v2 : Eq (f 239) Bool.false := no (fun opposite => r91 a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a13 opposite)
    let v3 : Eq (f 243) Bool.false := no (fun opposite => r92 a0 a1 a2 a3 a5 a6 a7 a9 a10 a11 a13 opposite)
    let v4 : Eq (f 245) Bool.false := no (fun opposite => r93 a0 a1 a3 a4 a5 a6 a7 a9 a10 a11 a13 opposite)
    let v5 : Eq (f 236) Bool.false := no (fun opposite => r94 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 opposite)
    let v6 : Eq (f 242) Bool.true := yes (fun opposite => r95 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 opposite)
    r178 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v0 v1 v2 v3 v4 v5 v6
  let r289 : C289 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r11 opposite a0)
    let v1 : Eq (f 235) Bool.false := no (fun opposite => r1 opposite a1 a0)
    let v2 : Eq (f 223) Bool.false := no (fun opposite => r98 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    let v3 : Eq (f 217) Bool.false := no (fun opposite => r96 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13 opposite)
    let v4 : Eq (f 208) Bool.false := no (fun opposite => r97 a0 a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a13 opposite)
    let v5 : Eq (f 220) Bool.false := no (fun opposite => r179 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v3 v4 v2 opposite)
    let v6 : Eq (f 226) Bool.true := yes (fun opposite => r7 a11 v4 a12 a13 v3 v5 v2 opposite a2 a3 v1 a4 a5 v0 a6 a7 a8)
    r180 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v3 v4 v2 v5 v6
  let r290 : C290 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 214) Bool.false := no (fun opposite => r288 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    r289 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v0
  let r291 : C291 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 211) Bool.false := no (fun opposite => r88 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    r290 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0
  let r292 : C292 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 205) Bool.false := no (fun opposite => r177 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 opposite)
    r291 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0
  let r293 : C293 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r11 opposite a0)
    let v1 : Eq (f 235) Bool.false := no (fun opposite => r1 opposite a1 a0)
    let v2 : Eq (f 211) Bool.false := no (fun opposite => r181 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    let v3 : Eq (f 214) Bool.false := no (fun opposite => r99 a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 v2 opposite)
    let v4 : Eq (f 217) Bool.false := no (fun opposite => r100 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v2 opposite)
    let v5 : Eq (f 223) Bool.false := no (fun opposite => r182 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v2 v3 v4 opposite)
    let v6 : Eq (f 220) Bool.false := no (fun opposite => r183 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v2 v3 v4 v5 opposite)
    let v7 : Eq (f 226) Bool.true := yes (fun opposite => r8 v2 v3 v4 v6 v5 opposite a2 a3 v1 a4 a5 v0 a6 a7 a8 a10 a9)
    r184 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v2 v3 v4 v5 v6 v7
  let r294 : C294 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 233) Bool.true := yes (fun opposite => r101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    let v1 : Eq (f 214) Bool.true := yes (fun opposite => r102 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    r185 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v1 v0
  let r295 : C295 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 277) Bool.false := no (fun opposite => r13 opposite)
    let v1 : Eq (f 244) Bool.false := no (fun opposite => r11 opposite a0)
    let v2 : Eq (f 235) Bool.false := no (fun opposite => r1 opposite a1 a0)
    let v3 : Eq (f 274) Bool.false := no (fun opposite => r2 a1 a0 opposite)
    let v4 : Eq (f 268) Bool.false := no (fun opposite => r186 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    let v5 : Eq (f 271) Bool.true := yes (fun opposite => r9 a2 a3 v2 a4 a5 v1 a6 a7 a8 a10 a9 a11 a12 v4 opposite v3 v0)
    r187 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v4 v5
  let r296 : C296 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 265) Bool.false := no (fun opposite => r294 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    r295 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0
  let r297 : C297 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 262) Bool.false := no (fun opposite => r293 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 opposite)
    r296 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0
  let r298 : C298 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 256) Bool.false := no (fun opposite => r292 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    r297 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0
  let r299 : C299 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 259) Bool.false := no (fun opposite => r287 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    r298 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0
  let r300 : C300 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 253) Bool.false := no (fun opposite => r274 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    r299 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r301 : C301 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 250) Bool.false := no (fun opposite => r273 a0 a1 a2 a3 a4 a5 a6 opposite)
    r300 a0 a1 a2 a3 a4 a5 a6 v0
  let r302 : C302 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 247) Bool.false := no (fun opposite => r272 a0 a1 a2 a3 a4 a5 opposite)
    r301 a0 a1 a2 a3 a4 a5 v0
  let r303 : C303 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 241) Bool.false := no (fun opposite => r268 a0 a1 a2 a3 a4 opposite)
    r302 a0 a1 a2 a3 a4 v0
  let r304 : C304 f := fun a0 a1 a2 a3 =>
    let v0 : Eq (f 238) Bool.false := no (fun opposite => r261 a0 a1 a2 a3 opposite)
    r303 a0 a1 a2 a3 v0
  let r305 : C305 f := fun a0 a1 a2 =>
    let v0 : Eq (f 232) Bool.false := no (fun opposite => r251 a0 a1 a2 opposite)
    r304 a0 a1 a2 v0
  let r306 : C306 f := fun a0 a1 =>
    let v0 : Eq (f 229) Bool.false := no (fun opposite => r248 a0 a1 opposite)
    r305 a0 a1 v0
  let r307 : C307 f := fun a0 a1 =>
    let v0 : Eq (f 246) Bool.false := no (fun opposite => r188 a0 a1 opposite)
    let v1 : Eq (f 250) Bool.false := no (fun opposite => r189 a0 a1 v0 opposite)
    let v2 : Eq (f 252) Bool.false := no (fun opposite => r190 a0 a1 v0 v1 opposite)
    let v3 : Eq (f 254) Bool.false := no (fun opposite => r191 a0 a1 v0 v1 v2 opposite)
    let v4 : Eq (f 256) Bool.false := no (fun opposite => r192 a0 a1 v0 v1 v2 v3 opposite)
    let v5 : Eq (f 258) Bool.false := no (fun opposite => r193 a0 a1 v0 v1 v2 v3 v4 opposite)
    let v6 : Eq (f 260) Bool.false := no (fun opposite => r194 a0 a1 v0 v1 v2 v3 v4 v5 opposite)
    let v7 : Eq (f 262) Bool.false := no (fun opposite => r195 a0 a1 v0 v1 v2 v3 v4 v5 v6 opposite)
    let v8 : Eq (f 264) Bool.false := no (fun opposite => r196 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 opposite)
    let v9 : Eq (f 266) Bool.false := no (fun opposite => r197 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 v8 opposite)
    let v10 : Eq (f 268) Bool.false := no (fun opposite => r198 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 opposite)
    let v11 : Eq (f 270) Bool.false := no (fun opposite => r199 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 opposite)
    let v12 : Eq (f 272) Bool.true := yes (fun opposite => r103 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 opposite)
    r200 a0 a1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  let r308 : C308 f := fun a0 =>
    let v0 : Eq (f 248) Bool.false := no (fun opposite => r306 a0 opposite)
    r307 a0 v0
  let r309 : C309 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    let v0 : Eq (f 212) Bool.false := no (fun opposite => r105 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 a16 a17 a18 opposite)
    let v1 : Eq (f 224) Bool.true := yes (fun opposite => r106 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 a16 a17 a18 opposite)
    r214 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0 v1
  let r310 : C310 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 208) Bool.false := no (fun opposite => r215 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    let v1 : Eq (f 198) Bool.false := no (fun opposite => r107 a0 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a16 a17 a18 a19 v0 opposite)
    let v2 : Eq (f 193) Bool.false := no (fun opposite => r108 a0 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a16 a17 a18 a19 v0 opposite)
    let v3 : Eq (f 203) Bool.true := yes (fun opposite => r109 a0 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a16 a17 a18 a19 v0 opposite)
    r216 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 v1 v2 v3
  let r311 : C311 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 225) Bool.false := no (fun opposite => r217 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    let v1 : Eq (f 229) Bool.false := no (fun opposite => r218 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 opposite)
    let v2 : Eq (f 237) Bool.false := no (fun opposite => r219 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 v1 opposite)
    let v3 : Eq (f 241) Bool.true := yes (fun opposite => r110 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12 a13 a16 a17 a18 a19 v0 v1 v2 opposite)
    r220 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0 v1 v2 v3
  let r312 : C312 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    let v0 : Eq (f 221) Bool.false := no (fun opposite => r310 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 opposite)
    r311 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0
  let r313 : C313 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    let v0 : Eq (f 213) Bool.false := no (fun opposite => r309 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 opposite)
    r312 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 v0
  let r314 : C314 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    let v0 : Eq (f 228) Bool.false := no (fun opposite => r221 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 opposite)
    let v1 : Eq (f 231) Bool.false := no (fun opposite => r222 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0 opposite)
    let v2 : Eq (f 237) Bool.false := no (fun opposite => r111 a1 a2 a3 a4 a5 a7 a8 a9 a10 a12 a14 a16 a17 a18 v0 v1 opposite)
    let v3 : Eq (f 234) Bool.false := no (fun opposite => r223 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0 v1 v2 opposite)
    let v4 : Eq (f 249) Bool.true := yes (fun opposite => r112 a1 a2 a3 a4 a5 a7 a8 a9 a10 a12 a14 a16 a17 a18 v0 v1 v3 opposite)
    r224 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0 v1 v2 v3 v4
  let r315 : C315 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    let v0 : Eq (f 196) Bool.true := yes (fun opposite => r113 a0 a3 a4 a5 a7 a8 a10 a12 a13 a14 a16 a17 a18 a19 a20 a21 a22 opposite)
    r227 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v0
  let r316 : C316 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    let v0 : Eq (f 249) Bool.false := no (fun opposite => r228 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 opposite)
    let v1 : Eq (f 252) Bool.true := yes (fun opposite => r114 a0 a3 a5 a7 a8 a10 a12 a13 a14 a15 a16 a17 a19 a20 a21 a22 v0 opposite)
    r229 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v0 v1
  let r317 : C317 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    let v0 : Eq (f 234) Bool.false := no (fun opposite => r315 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 opposite)
    r316 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 v0
  let r318 : C318 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    let v0 : Eq (f 228) Bool.false := no (fun opposite => r226 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 opposite)
    r317 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 v0
  let r319 : C319 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 231) Bool.false := no (fun opposite => r225 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    r318 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0
  let r320 : C320 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    let v0 : Eq (f 237) Bool.true := yes (fun opposite => r115 a0 a1 a2 a3 a7 a8 a9 a10 a12 a13 a14 a16 a17 a18 a20 a21 opposite)
    r230 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 v0
  let r321 : C321 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    let v0 : Eq (f 210) Bool.false := no (fun opposite => r231 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 opposite)
    let v1 : Eq (f 214) Bool.false := no (fun opposite => r232 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 v0 opposite)
    let v2 : Eq (f 222) Bool.true := yes (fun opposite => r116 a0 a1 a2 a3 a7 a8 a9 a10 a12 a13 a14 a16 a17 a18 a19 a20 a21 v0 v1 opposite)
    r233 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 v0 v1 v2
  let r322 : C322 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    let v0 : Eq (f 218) Bool.false := no (fun opposite => r320 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 opposite)
    r321 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 v0
  let r323 : C323 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    let v0 : Eq (f 276) Bool.false := no (fun opposite => r14 opposite)
    let v1 : Eq (f 250) Bool.false := no (fun opposite => r234 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 opposite)
    let v2 : Eq (f 254) Bool.false := no (fun opposite => r235 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 v1 opposite)
    let v3 : Eq (f 256) Bool.false := no (fun opposite => r117 a0 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 a13 a16 a17 a18 a19 a20 v1 v2 opposite)
    let v4 : Eq (f 260) Bool.true := yes (fun opposite => r6 a18 a17 a19 v1 a20 v2 v3 a15 opposite a1 a3 a5 a7 a9 a11 a13 v0)
    r236 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 v1 v2 v3 v4
  let r324 : C324 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 252) Bool.false := no (fun opposite => r322 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    r323 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v0
  let r325 : C325 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 =>
    let v0 : Eq (f 248) Bool.false := no (fun opposite => r319 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 opposite)
    r324 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 v0
  let r326 : C326 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r314 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 opposite)
    r325 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 v0
  let r327 : C327 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    let v0 : Eq (f 246) Bool.false := no (fun opposite => r313 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 opposite)
    r326 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v0
  let r328 : C328 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    let v0 : Eq (f 260) Bool.true := yes (fun opposite => r5 a15 a16 opposite a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)
    r237 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 v0
  let r329 : C329 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let v0 : Eq (f 259) Bool.false := no (fun opposite => r327 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 opposite)
    r328 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v0
  let r330 : C330 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let v0 : Eq (f 258) Bool.false := no (fun opposite => r104 a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a12 a13 opposite)
    r329 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 v0
  let r331 : C331 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let v0 : Eq (f 275) Bool.true := yes (fun opposite => r15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 opposite)
    r330 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v0
  let r332 : C332 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 274) Bool.false := no (fun opposite => r213 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 opposite)
    r331 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v0
  let r333 : C333 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let v0 : Eq (f 273) Bool.false := no (fun opposite => r212 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    r332 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v0
  let r334 : C334 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let v0 : Eq (f 272) Bool.false := no (fun opposite => r211 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 opposite)
    r333 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v0
  let r335 : C335 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let v0 : Eq (f 271) Bool.false := no (fun opposite => r210 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 opposite)
    r334 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v0
  let r336 : C336 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let v0 : Eq (f 270) Bool.false := no (fun opposite => r209 a0 a1 a2 a3 a4 a5 a6 a7 a8 opposite)
    r335 a0 a1 a2 a3 a4 a5 a6 a7 a8 v0
  let r337 : C337 f := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let v0 : Eq (f 269) Bool.false := no (fun opposite => r208 a0 a1 a2 a3 a4 a5 a6 a7 opposite)
    r336 a0 a1 a2 a3 a4 a5 a6 a7 v0
  let r338 : C338 f := fun a0 a1 a2 a3 a4 a5 a6 =>
    let v0 : Eq (f 268) Bool.false := no (fun opposite => r207 a0 a1 a2 a3 a4 a5 a6 opposite)
    r337 a0 a1 a2 a3 a4 a5 a6 v0
  let r339 : C339 f := fun a0 a1 a2 a3 a4 a5 =>
    let v0 : Eq (f 267) Bool.false := no (fun opposite => r206 a0 a1 a2 a3 a4 a5 opposite)
    r338 a0 a1 a2 a3 a4 a5 v0
  let r340 : C340 f := fun a0 a1 a2 a3 a4 =>
    let v0 : Eq (f 266) Bool.false := no (fun opposite => r205 a0 a1 a2 a3 a4 opposite)
    r339 a0 a1 a2 a3 a4 v0
  let r341 : C341 f := fun a0 a1 a2 a3 =>
    let v0 : Eq (f 265) Bool.false := no (fun opposite => r204 a0 a1 a2 a3 opposite)
    r340 a0 a1 a2 a3 v0
  let r342 : C342 f := fun a0 a1 a2 =>
    let v0 : Eq (f 264) Bool.false := no (fun opposite => r203 a0 a1 a2 opposite)
    r341 a0 a1 a2 v0
  let r343 : C343 f := fun a0 a1 =>
    let v0 : Eq (f 263) Bool.false := no (fun opposite => r202 a0 a1 opposite)
    r342 a0 a1 v0
  let r344 : C344 f := fun a0 =>
    let v0 : Eq (f 262) Bool.false := no (fun opposite => r201 a0 opposite)
    r343 a0 v0
  let r345 : C345 f :=
    let v0 : Eq (f 261) Bool.false := no (fun opposite => r308 opposite)
    r344 v0
  r345

end W117Projected2071

#print axioms W117Projected2071.refute
