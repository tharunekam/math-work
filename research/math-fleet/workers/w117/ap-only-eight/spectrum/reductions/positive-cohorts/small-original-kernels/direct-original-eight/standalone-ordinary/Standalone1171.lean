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

namespace W117Case1171


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 152) Bool.true → Eq (f 153) Bool.true → Eq (f 154) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 212) Bool.true → Eq (f 214) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 214) Bool.true → Eq (f 216) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 169) Bool.true → Eq (f 173) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 191) Bool.true → Eq (f 195) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 267) Bool.true → Eq (f 273) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 198) Bool.true → Eq (f 205) Bool.true → Eq (f 212) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 173) Bool.true → Eq (f 181) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 156) Bool.true → Eq (f 165) Bool.true → Eq (f 174) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 66) Bool.true → Eq (f 77) Bool.true → Eq (f 88) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 203) Bool.true → Eq (f 214) Bool.true → Eq (f 225) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 225) Bool.true → Eq (f 236) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 153) Bool.true → Eq (f 165) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 165) Bool.true → Eq (f 177) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 249) Bool.true → Eq (f 261) Bool.true → Eq (f 273) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 166) Bool.true → Eq (f 179) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 178) Bool.true → Eq (f 191) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 199) Bool.true → Eq (f 212) Bool.true → Eq (f 225) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 225) Bool.true → Eq (f 238) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 227) Bool.true → Eq (f 240) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 248) Bool.true → Eq (f 261) Bool.true → Eq (f 274) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 187) Bool.true → Eq (f 201) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 211) Bool.true → Eq (f 225) Bool.true → Eq (f 239) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 225) Bool.true → Eq (f 239) Bool.true → Eq (f 253) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 97) Bool.true → Eq (f 112) Bool.true → Eq (f 127) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 198) Bool.true → Eq (f 214) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 231) Bool.true → Eq (f 248) Bool.true → Eq (f 265) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 239) Bool.true → Eq (f 256) Bool.true → Eq (f 273) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 129) Bool.true → Eq (f 147) Bool.true → Eq (f 165) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 173) Bool.true → Eq (f 192) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 206) Bool.true → Eq (f 225) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 153) Bool.true → Eq (f 173) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 173) Bool.true → Eq (f 193) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 225) Bool.true → Eq (f 245) Bool.true → Eq (f 265) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 133) Bool.true → Eq (f 154) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 143) Bool.true → Eq (f 165) Bool.true → Eq (f 187) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 217) Bool.true → Eq (f 239) Bool.true → Eq (f 261) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 112) Bool.true → Eq (f 136) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 179) Bool.true → Eq (f 204) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 162) Bool.true → Eq (f 187) Bool.true → Eq (f 212) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 214) Bool.true → Eq (f 239) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 139) Bool.true → Eq (f 165) Bool.true → Eq (f 191) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 213) Bool.true → Eq (f 239) Bool.true → Eq (f 265) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 34) Bool.true → Eq (f 61) Bool.true → Eq (f 88) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 171) Bool.true → Eq (f 198) Bool.true → Eq (f 225) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 214) Bool.true → Eq (f 241) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 239) Bool.true → Eq (f 266) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 195) Bool.true → Eq (f 225) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 187) Bool.true → Eq (f 220) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 119) Bool.true → Eq (f 153) Bool.true → Eq (f 187) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 187) Bool.true → Eq (f 221) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 191) Bool.true → Eq (f 225) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 212) Bool.true → Eq (f 248) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 224) Bool.true → Eq (f 261) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 115) Bool.true → Eq (f 153) Bool.true → Eq (f 191) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 191) Bool.true → Eq (f 229) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 49) Bool.true → Eq (f 88) Bool.true → Eq (f 127) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 127) Bool.true → Eq (f 166) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 212) Bool.true → Eq (f 251) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 226) Bool.true → Eq (f 265) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 185) Bool.true → Eq (f 225) Bool.true → Eq (f 265) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 153) Bool.true → Eq (f 194) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 173) Bool.true → Eq (f 214) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 198) Bool.true → Eq (f 239) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 114) Bool.true → Eq (f 156) Bool.true → Eq (f 198) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 156) Bool.true → Eq (f 198) Bool.true → Eq (f 240) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 155) Bool.true → Eq (f 198) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 196) Bool.true → Eq (f 239) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 198) Bool.true → Eq (f 242) Bool.true → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 108) Bool.true → Eq (f 153) Bool.true → Eq (f 198) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 212) Bool.true → Eq (f 259) Bool.true → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 214) Bool.true → Eq (f 261) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 143) Bool.true → Eq (f 191) Bool.true → Eq (f 239) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 177) Bool.true → Eq (f 225) Bool.true → Eq (f 273) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 116) Bool.true → Eq (f 165) Bool.true → Eq (f 214) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 163) Bool.true → Eq (f 214) Bool.true → Eq (f 265) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 121) Bool.true → Eq (f 173) Bool.true → Eq (f 225) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 187) Bool.true → Eq (f 239) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 159) Bool.true → Eq (f 212) Bool.true → Eq (f 265) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 207) Bool.true → Eq (f 261) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 147) Bool.true → Eq (f 204) Bool.true → Eq (f 261) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 86) Bool.true → Eq (f 145) Bool.true → Eq (f 204) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 214) Bool.true → Eq (f 273) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 105) Bool.true → Eq (f 165) Bool.true → Eq (f 225) Bool.true → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 173) Bool.true → Eq (f 234) Bool.true → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 126) Bool.true → Eq (f 187) Bool.true → Eq (f 248) Bool.true → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 212) Bool.true → Eq (f 273) Bool.true → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 151) Bool.true → Eq (f 214) Bool.true → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 63) Bool.true → Eq (f 127) Bool.true → Eq (f 191) Bool.true → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 131) Bool.true → Eq (f 198) Bool.true → Eq (f 265) Bool.true → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 18) Bool.true → Eq (f 86) Bool.true → Eq (f 154) Bool.true → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 91) Bool.true → Eq (f 165) Bool.true → Eq (f 239) Bool.true → False
abbrev C93 (f : Nat → Bool) : Prop := Eq (f 98) Bool.true → Eq (f 173) Bool.true → Eq (f 248) Bool.true → False
abbrev C94 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 187) Bool.true → Eq (f 262) Bool.true → False
abbrev C95 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 198) Bool.true → Eq (f 273) Bool.true → False
abbrev C96 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 164) Bool.true → Eq (f 240) Bool.true → False
abbrev C97 (f : Nat → Bool) : Prop := Eq (f 50) Bool.true → Eq (f 127) Bool.true → Eq (f 204) Bool.true → False
abbrev C98 (f : Nat → Bool) : Prop := Eq (f 109) Bool.true → Eq (f 187) Bool.true → Eq (f 265) Bool.true → False
abbrev C99 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 168) Bool.true → Eq (f 248) Bool.true → False
abbrev C100 (f : Nat → Bool) : Prop := Eq (f 82) Bool.true → Eq (f 165) Bool.true → Eq (f 248) Bool.true → False
abbrev C101 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 173) Bool.true → Eq (f 258) Bool.true → False
abbrev C102 (f : Nat → Bool) : Prop := Eq (f 85) Bool.true → Eq (f 173) Bool.true → Eq (f 261) Bool.true → False
abbrev C103 (f : Nat → Bool) : Prop := Eq (f 73) Bool.true → Eq (f 173) Bool.true → Eq (f 273) Bool.true → False
abbrev C104 (f : Nat → Bool) : Prop := Eq (f 35) Bool.true → Eq (f 154) Bool.true → Eq (f 273) Bool.true → False
abbrev C105 (f : Nat → Bool) : Prop := Eq (f 115) Bool.false → Eq (f 119) Bool.false → Eq (f 123) Bool.false → Eq (f 127) Bool.false → Eq (f 131) Bool.false → Eq (f 135) Bool.false → Eq (f 139) Bool.false → Eq (f 143) Bool.false → Eq (f 147) Bool.false → Eq (f 151) Bool.false → Eq (f 155) Bool.false → Eq (f 159) Bool.false → Eq (f 163) Bool.false → Eq (f 167) Bool.false → Eq (f 171) Bool.false → Eq (f 175) Bool.false → Eq (f 179) Bool.false → False
abbrev C106 (f : Nat → Bool) : Prop := Eq (f 171) Bool.false → Eq (f 176) Bool.false → Eq (f 181) Bool.false → Eq (f 186) Bool.false → Eq (f 191) Bool.false → Eq (f 196) Bool.false → Eq (f 201) Bool.false → Eq (f 206) Bool.false → Eq (f 211) Bool.false → Eq (f 216) Bool.false → Eq (f 221) Bool.false → Eq (f 226) Bool.false → Eq (f 231) Bool.false → Eq (f 236) Bool.false → Eq (f 241) Bool.false → Eq (f 246) Bool.false → Eq (f 251) Bool.false → False
abbrev C107 (f : Nat → Bool) : Prop := Eq (f 129) Bool.false → Eq (f 136) Bool.false → Eq (f 143) Bool.false → Eq (f 150) Bool.false → Eq (f 157) Bool.false → Eq (f 164) Bool.false → Eq (f 171) Bool.false → Eq (f 178) Bool.false → Eq (f 185) Bool.false → Eq (f 192) Bool.false → Eq (f 199) Bool.false → Eq (f 206) Bool.false → Eq (f 213) Bool.false → Eq (f 220) Bool.false → Eq (f 227) Bool.false → Eq (f 234) Bool.false → Eq (f 241) Bool.false → False
abbrev C108 (f : Nat → Bool) : Prop := Eq (f 154) Bool.false → Eq (f 161) Bool.false → Eq (f 168) Bool.false → Eq (f 175) Bool.false → Eq (f 182) Bool.false → Eq (f 189) Bool.false → Eq (f 196) Bool.false → Eq (f 203) Bool.false → Eq (f 210) Bool.false → Eq (f 217) Bool.false → Eq (f 224) Bool.false → Eq (f 231) Bool.false → Eq (f 238) Bool.false → Eq (f 245) Bool.false → Eq (f 252) Bool.false → Eq (f 259) Bool.false → Eq (f 266) Bool.false → False
abbrev C109 (f : Nat → Bool) : Prop := Eq (f 161) Bool.false → Eq (f 168) Bool.false → Eq (f 175) Bool.false → Eq (f 182) Bool.false → Eq (f 189) Bool.false → Eq (f 196) Bool.false → Eq (f 203) Bool.false → Eq (f 210) Bool.false → Eq (f 217) Bool.false → Eq (f 224) Bool.false → Eq (f 231) Bool.false → Eq (f 238) Bool.false → Eq (f 245) Bool.false → Eq (f 252) Bool.false → Eq (f 259) Bool.false → Eq (f 266) Bool.false → Eq (f 273) Bool.false → False
abbrev C110 (f : Nat → Bool) : Prop := Eq (f 123) Bool.false → Eq (f 132) Bool.false → Eq (f 141) Bool.false → Eq (f 150) Bool.false → Eq (f 159) Bool.false → Eq (f 168) Bool.false → Eq (f 177) Bool.false → Eq (f 186) Bool.false → Eq (f 195) Bool.false → Eq (f 204) Bool.false → Eq (f 213) Bool.false → Eq (f 222) Bool.false → Eq (f 231) Bool.false → Eq (f 240) Bool.false → Eq (f 249) Bool.false → Eq (f 258) Bool.false → Eq (f 267) Bool.false → False
abbrev C111 (f : Nat → Bool) : Prop := Eq (f 116) Bool.false → Eq (f 126) Bool.false → Eq (f 136) Bool.false → Eq (f 146) Bool.false → Eq (f 156) Bool.false → Eq (f 166) Bool.false → Eq (f 176) Bool.false → Eq (f 186) Bool.false → Eq (f 196) Bool.false → Eq (f 206) Bool.false → Eq (f 216) Bool.false → Eq (f 226) Bool.false → Eq (f 236) Bool.false → Eq (f 246) Bool.false → Eq (f 256) Bool.false → Eq (f 266) Bool.false → Eq (f 276) Bool.false → False
abbrev C112 (f : Nat → Bool) : Prop := Eq (f 86) Bool.false → Eq (f 97) Bool.false → Eq (f 108) Bool.false → Eq (f 119) Bool.false → Eq (f 130) Bool.false → Eq (f 141) Bool.false → Eq (f 152) Bool.false → Eq (f 163) Bool.false → Eq (f 174) Bool.false → Eq (f 185) Bool.false → Eq (f 196) Bool.false → Eq (f 207) Bool.false → Eq (f 218) Bool.false → Eq (f 229) Bool.false → Eq (f 240) Bool.false → Eq (f 251) Bool.false → Eq (f 262) Bool.false → False
abbrev C113 (f : Nat → Bool) : Prop := Eq (f 61) Bool.false → Eq (f 73) Bool.false → Eq (f 85) Bool.false → Eq (f 97) Bool.false → Eq (f 109) Bool.false → Eq (f 121) Bool.false → Eq (f 133) Bool.false → Eq (f 145) Bool.false → Eq (f 157) Bool.false → Eq (f 169) Bool.false → Eq (f 181) Bool.false → Eq (f 193) Bool.false → Eq (f 205) Bool.false → Eq (f 217) Bool.false → Eq (f 229) Bool.false → Eq (f 241) Bool.false → Eq (f 253) Bool.false → False
abbrev C114 (f : Nat → Bool) : Prop := Eq (f 35) Bool.false → Eq (f 49) Bool.false → Eq (f 63) Bool.false → Eq (f 77) Bool.false → Eq (f 91) Bool.false → Eq (f 105) Bool.false → Eq (f 119) Bool.false → Eq (f 133) Bool.false → Eq (f 147) Bool.false → Eq (f 161) Bool.false → Eq (f 175) Bool.false → Eq (f 189) Bool.false → Eq (f 203) Bool.false → Eq (f 217) Bool.false → Eq (f 231) Bool.false → Eq (f 245) Bool.false → Eq (f 259) Bool.false → False
abbrev C115 (f : Nat → Bool) : Prop := Eq (f 18) Bool.false → Eq (f 34) Bool.false → Eq (f 50) Bool.false → Eq (f 66) Bool.false → Eq (f 82) Bool.false → Eq (f 98) Bool.false → Eq (f 114) Bool.false → Eq (f 130) Bool.false → Eq (f 146) Bool.false → Eq (f 162) Bool.false → Eq (f 178) Bool.false → Eq (f 194) Bool.false → Eq (f 210) Bool.false → Eq (f 226) Bool.false → Eq (f 242) Bool.false → Eq (f 258) Bool.false → Eq (f 274) Bool.false → False
abbrev C116 (f : Nat → Bool) : Prop := Eq (f 252) Bool.true → Eq (f 265) Bool.true → False
abbrev C117 (f : Nat → Bool) : Prop := Eq (f 218) Bool.true → Eq (f 248) Bool.true → False
abbrev C118 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 246) Bool.true → False
abbrev C119 (f : Nat → Bool) : Prop := Eq (f 150) Bool.true → Eq (f 214) Bool.true → False
abbrev C120 (f : Nat → Bool) : Prop := Eq (f 146) Bool.true → Eq (f 212) Bool.true → False
abbrev C121 (f : Nat → Bool) : Prop := Eq (f 130) Bool.true → Eq (f 204) Bool.true → False
abbrev C122 (f : Nat → Bool) : Prop := Eq (f 276) Bool.true → False
abbrev C123 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 241) Bool.false → Eq (f 256) Bool.false → Eq (f 265) Bool.true → Eq (f 214) Bool.true → Eq (f 239) Bool.true → Eq (f 225) Bool.true → Eq (f 212) Bool.true → Eq (f 175) Bool.false → Eq (f 187) Bool.true → Eq (f 154) Bool.true → Eq (f 196) Bool.false → Eq (f 273) Bool.true → Eq (f 186) Bool.false → Eq (f 191) Bool.true → Eq (f 198) Bool.true → Eq (f 173) Bool.true → Eq (f 165) Bool.true → Eq (f 112) Bool.true → Eq (f 153) Bool.true → Eq (f 88) Bool.true → Eq (f 240) Bool.true → False
abbrev C124 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 259) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → Eq (f 265) Bool.true → Eq (f 214) Bool.true → Eq (f 239) Bool.true → Eq (f 222) Bool.false → Eq (f 225) Bool.true → Eq (f 207) Bool.false → Eq (f 212) Bool.true → Eq (f 175) Bool.false → Eq (f 187) Bool.true → Eq (f 168) Bool.false → Eq (f 161) Bool.false → Eq (f 154) Bool.true → Eq (f 196) Bool.false → Eq (f 273) Bool.true → Eq (f 186) Bool.false → Eq (f 191) Bool.true → Eq (f 198) Bool.true → Eq (f 173) Bool.true → Eq (f 165) Bool.true → Eq (f 112) Bool.true → Eq (f 153) Bool.true → Eq (f 61) Bool.true → Eq (f 88) Bool.true → Eq (f 240) Bool.false → False
abbrev C125 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 241) Bool.false → Eq (f 256) Bool.false → Eq (f 265) Bool.true → Eq (f 214) Bool.true → Eq (f 239) Bool.true → Eq (f 225) Bool.true → Eq (f 212) Bool.true → Eq (f 175) Bool.false → Eq (f 187) Bool.true → Eq (f 154) Bool.true → Eq (f 196) Bool.false → Eq (f 273) Bool.true → Eq (f 186) Bool.false → Eq (f 191) Bool.true → Eq (f 198) Bool.true → Eq (f 173) Bool.true → Eq (f 165) Bool.true → Eq (f 112) Bool.true → Eq (f 153) Bool.true → Eq (f 88) Bool.true → Eq (f 229) Bool.false → Eq (f 259) Bool.false → Eq (f 262) Bool.false → Eq (f 222) Bool.false → Eq (f 207) Bool.false → Eq (f 168) Bool.false → Eq (f 161) Bool.false → Eq (f 61) Bool.true → False
abbrev C126 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 265) Bool.true → Eq (f 214) Bool.true → Eq (f 239) Bool.true → Eq (f 222) Bool.false → Eq (f 225) Bool.true → Eq (f 212) Bool.true → Eq (f 175) Bool.false → Eq (f 187) Bool.true → Eq (f 161) Bool.false → Eq (f 186) Bool.false → Eq (f 198) Bool.true → Eq (f 173) Bool.true → Eq (f 165) Bool.true → Eq (f 112) Bool.true → Eq (f 153) Bool.true → Eq (f 88) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C126 f :=
  let r1 : C1 f := m.red 152 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 210 2 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 212 2 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 165 4 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 187 4 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 261 6 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 198 7 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 165 8 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 156 9 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 66 11 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 203 11 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 214 11 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 141 12 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 153 12 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 249 12 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 153 13 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 165 13 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 199 13 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 212 13 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 214 13 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 248 13 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 173 14 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 211 14 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 225 14 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 97 15 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 182 16 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 231 17 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 239 17 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 129 18 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 154 19 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 187 19 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 133 20 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 153 20 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 225 20 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 112 21 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 143 22 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 217 22 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 88 24 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 154 25 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 162 25 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 189 25 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 139 26 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 213 26 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 34 27 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 171 27 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 187 27 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 212 27 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 165 30 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 154 33 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 119 34 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 153 34 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 157 34 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 176 36 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 187 37 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 115 38 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 153 38 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 49 39 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 88 39 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 173 39 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 187 39 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 185 40 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 112 41 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 132 41 (Eq.refl Bool.true)
  let r64 : C64 f := m.red 157 41 (Eq.refl Bool.true)
  let r65 : C65 f := m.red 114 42 (Eq.refl Bool.true)
  let r66 : C66 f := m.red 156 42 (Eq.refl Bool.true)
  let r67 : C67 f := m.red 112 43 (Eq.refl Bool.true)
  let r68 : C68 f := m.red 153 43 (Eq.refl Bool.true)
  let r69 : C69 f := m.red 154 44 (Eq.refl Bool.true)
  let r70 : C70 f := m.red 108 45 (Eq.refl Bool.true)
  let r71 : C71 f := m.red 165 47 (Eq.refl Bool.true)
  let r72 : C72 f := m.red 167 47 (Eq.refl Bool.true)
  let r73 : C73 f := m.red 143 48 (Eq.refl Bool.true)
  let r74 : C74 f := m.red 177 48 (Eq.refl Bool.true)
  let r75 : C75 f := m.red 116 49 (Eq.refl Bool.true)
  let r76 : C76 f := m.red 163 51 (Eq.refl Bool.true)
  let r77 : C77 f := m.red 121 52 (Eq.refl Bool.true)
  let r78 : C78 f := m.red 135 52 (Eq.refl Bool.true)
  let r79 : C79 f := m.red 159 53 (Eq.refl Bool.true)
  let r80 : C80 f := m.red 153 54 (Eq.refl Bool.true)
  let r81 : C81 f := m.red 147 57 (Eq.refl Bool.true)
  let r82 : C82 f := m.red 86 59 (Eq.refl Bool.true)
  let r83 : C83 f := m.red 155 59 (Eq.refl Bool.true)
  let r84 : C84 f := m.red 105 60 (Eq.refl Bool.true)
  let r85 : C85 f := m.red 112 61 (Eq.refl Bool.true)
  let r86 : C86 f := m.red 126 61 (Eq.refl Bool.true)
  let r87 : C87 f := m.red 151 61 (Eq.refl Bool.true)
  let r88 : C88 f := m.red 88 63 (Eq.refl Bool.true)
  let r89 : C89 f := m.red 63 64 (Eq.refl Bool.true)
  let r90 : C90 f := m.red 131 67 (Eq.refl Bool.true)
  let r91 : C91 f := m.red 18 68 (Eq.refl Bool.true)
  let r92 : C92 f := m.red 91 74 (Eq.refl Bool.true)
  let r93 : C93 f := m.red 98 75 (Eq.refl Bool.true)
  let r94 : C94 f := m.red 112 75 (Eq.refl Bool.true)
  let r95 : C95 f := m.red 123 75 (Eq.refl Bool.true)
  let r96 : C96 f := m.red 88 76 (Eq.refl Bool.true)
  let r97 : C97 f := m.red 50 77 (Eq.refl Bool.true)
  let r98 : C98 f := m.red 109 78 (Eq.refl Bool.true)
  let r99 : C99 f := m.red 88 80 (Eq.refl Bool.true)
  let r100 : C100 f := m.red 82 83 (Eq.refl Bool.true)
  let r101 : C101 f := m.red 88 85 (Eq.refl Bool.true)
  let r102 : C102 f := m.red 85 88 (Eq.refl Bool.true)
  let r103 : C103 f := m.red 73 100 (Eq.refl Bool.true)
  let r104 : C104 f := m.red 35 119 (Eq.refl Bool.true)
  let r105 : C105 f := m.blue 115 4 (Eq.refl Bool.true)
  let r106 : C106 f := m.blue 171 5 (Eq.refl Bool.true)
  let r107 : C107 f := m.blue 129 7 (Eq.refl Bool.true)
  let r108 : C108 f := m.blue 154 7 (Eq.refl Bool.true)
  let r109 : C109 f := m.blue 161 7 (Eq.refl Bool.true)
  let r110 : C110 f := m.blue 123 9 (Eq.refl Bool.true)
  let r111 : C111 f := m.blue 116 10 (Eq.refl Bool.true)
  let r112 : C112 f := m.blue 86 11 (Eq.refl Bool.true)
  let r113 : C113 f := m.blue 61 12 (Eq.refl Bool.true)
  let r114 : C114 f := m.blue 35 14 (Eq.refl Bool.true)
  let r115 : C115 f := m.blue 18 16 (Eq.refl Bool.true)
  let r116 : C116 f := m.pair 13 (Eq.refl Bool.true)
  let r117 : C117 f := m.pair 30 (Eq.refl Bool.true)
  let r118 : C118 f := m.pair 32 (Eq.refl Bool.true)
  let r119 : C119 f := m.pair 64 (Eq.refl Bool.true)
  let r120 : C120 f := m.pair 66 (Eq.refl Bool.true)
  let r121 : C121 f := m.pair 74 (Eq.refl Bool.true)
  let r122 : C122 f := m.previous
  let r123 : C123 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    let v0 : Eq (f 276) Bool.false := no (fun opposite => r122 opposite)
    let v1 : Eq (f 167) Bool.false := no (fun opposite => r72 opposite a5 a0)
    let v2 : Eq (f 163) Bool.false := no (fun opposite => r76 opposite a5 a4)
    let v3 : Eq (f 246) Bool.false := no (fun opposite => r118 a5 opposite)
    let v4 : Eq (f 150) Bool.false := no (fun opposite => r119 opposite a5)
    let v5 : Eq (f 213) Bool.false := no (fun opposite => r43 opposite a6 a4)
    let v6 : Eq (f 236) Bool.false := no (fun opposite => r12 a5 a7 opposite)
    let v7 : Eq (f 185) Bool.false := no (fun opposite => r61 opposite a7 a4)
    let v8 : Eq (f 216) Bool.false := no (fun opposite => r3 a8 a5 opposite)
    let v9 : Eq (f 199) Bool.false := no (fun opposite => r18 opposite a8 a7)
    let v10 : Eq (f 266) Bool.false := no (fun opposite => r47 a8 a6 opposite)
    let v11 : Eq (f 176) Bool.false := no (fun opposite => r53 opposite a8 a1)
    let v12 : Eq (f 159) Bool.false := no (fun opposite => r79 opposite a8 a4)
    let v13 : Eq (f 146) Bool.false := no (fun opposite => r120 opposite a8)
    let v14 : Eq (f 206) Bool.false := no (fun opposite => r31 a10 opposite a7)
    let v15 : Eq (f 226) Bool.false := no (fun opposite => r60 a10 opposite a4)
    let v16 : Eq (f 135) Bool.false := no (fun opposite => r78 opposite a10 a6)
    let v17 : Eq (f 126) Bool.false := no (fun opposite => r86 opposite a10 a1)
    let v18 : Eq (f 220) Bool.false := no (fun opposite => r49 a11 a10 opposite)
    let v19 : Eq (f 155) Bool.false := no (fun opposite => r83 opposite a5 a13)
    let v20 : Eq (f 151) Bool.false := no (fun opposite => r87 opposite a8 a13)
    let v21 : Eq (f 157) Bool.false := no (fun opposite => r52 opposite a15 a7)
    let v22 : Eq (f 143) Bool.false := no (fun opposite => r73 opposite a15 a6)
    let v23 : Eq (f 171) Bool.false := no (fun opposite => r45 opposite a16 a7)
    let v24 : Eq (f 131) Bool.false := no (fun opposite => r90 opposite a16 a4)
    let v25 : Eq (f 123) Bool.false := no (fun opposite => r95 opposite a16 a13)
    let v26 : Eq (f 192) Bool.false := no (fun opposite => r30 a11 a17 opposite)
    let v27 : Eq (f 178) Bool.false := no (fun opposite => r17 a18 opposite a15)
    let v28 : Eq (f 139) Bool.false := no (fun opposite => r42 opposite a18 a15)
    let v29 : Eq (f 116) Bool.false := no (fun opposite => r75 opposite a18 a5)
    let v30 : Eq (f 234) Bool.false := no (fun opposite => r85 a19 a17 opposite)
    let v31 : Eq (f 119) Bool.false := no (fun opposite => r50 opposite a20 a10)
    let v32 : Eq (f 115) Bool.false := no (fun opposite => r55 opposite a20 a15)
    let v33 : Eq (f 136) Bool.false := no (fun opposite => r38 a21 a19 opposite)
    let v34 : Eq (f 227) Bool.false := no (fun opposite => r20 a5 opposite a22)
    let v35 : Eq (f 156) Bool.false := no (fun opposite => r66 opposite a16 a22)
    let v36 : Eq (f 164) Bool.false := no (fun opposite => r96 a21 opposite a22)
    let v37 : Eq (f 166) Bool.true := yes (fun opposite => r111 v29 v17 v33 v13 v35 opposite v11 a14 a12 v14 v8 v15 v6 v3 a3 v10 v0)
    let v38 : Eq (f 129) Bool.true := yes (fun opposite => r107 opposite v33 v22 v4 v21 v36 v23 v27 v7 v26 v9 v14 v5 v18 v34 v30 a2)
    let v39 : Eq (f 179) Bool.false := no (fun opposite => r16 a20 v37 opposite)
    let v40 : Eq (f 127) Bool.false := no (fun opposite => r58 a21 opposite v37)
    let v41 : Eq (f 147) Bool.false := no (fun opposite => r29 v38 opposite a18)
    r105 v32 v31 v25 v40 v24 v16 v28 v22 v41 v20 v19 v12 v2 v1 v23 a9 v39
  let r124 : C124 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 =>
    let v0 : Eq (f 276) Bool.false := no (fun opposite => r122 opposite)
    let v1 : Eq (f 274) Bool.false := no (fun opposite => r21 a1 a0 opposite)
    let v2 : Eq (f 218) Bool.false := no (fun opposite => r117 opposite a1)
    let v3 : Eq (f 231) Bool.false := no (fun opposite => r27 opposite a1 a6)
    let v4 : Eq (f 167) Bool.false := no (fun opposite => r72 opposite a7 a0)
    let v5 : Eq (f 163) Bool.false := no (fun opposite => r76 opposite a7 a6)
    let v6 : Eq (f 246) Bool.false := no (fun opposite => r118 a7 opposite)
    let v7 : Eq (f 150) Bool.false := no (fun opposite => r119 opposite a7)
    let v8 : Eq (f 217) Bool.false := no (fun opposite => r37 opposite a8 a0)
    let v9 : Eq (f 189) Bool.false := no (fun opposite => r41 opposite a7 a8)
    let v10 : Eq (f 213) Bool.false := no (fun opposite => r43 opposite a8 a6)
    let v11 : Eq (f 203) Bool.false := no (fun opposite => r11 opposite a7 a10)
    let v12 : Eq (f 236) Bool.false := no (fun opposite => r12 a7 a10 opposite)
    let v13 : Eq (f 245) Bool.false := no (fun opposite => r34 a10 opposite a6)
    let v14 : Eq (f 185) Bool.false := no (fun opposite => r61 opposite a10 a6)
    let v15 : Eq (f 210) Bool.false := no (fun opposite => r2 opposite a12 a7)
    let v16 : Eq (f 216) Bool.false := no (fun opposite => r3 a12 a7 opposite)
    let v17 : Eq (f 266) Bool.false := no (fun opposite => r47 a12 a8 opposite)
    let v18 : Eq (f 176) Bool.false := no (fun opposite => r53 opposite a12 a1)
    let v19 : Eq (f 159) Bool.false := no (fun opposite => r79 opposite a12 a6)
    let v20 : Eq (f 146) Bool.false := no (fun opposite => r120 opposite a12)
    let v21 : Eq (f 206) Bool.false := no (fun opposite => r31 a14 opposite a10)
    let v22 : Eq (f 162) Bool.false := no (fun opposite => r40 opposite a14 a12)
    let v23 : Eq (f 226) Bool.false := no (fun opposite => r60 a14 opposite a6)
    let v24 : Eq (f 135) Bool.false := no (fun opposite => r78 opposite a14 a8)
    let v25 : Eq (f 126) Bool.false := no (fun opposite => r86 opposite a14 a1)
    let v26 : Eq (f 267) Bool.false := no (fun opposite => r6 a0 opposite a19)
    let v27 : Eq (f 249) Bool.false := no (fun opposite => r15 opposite a0 a19)
    let v28 : Eq (f 177) Bool.false := no (fun opposite => r74 opposite a10 a19)
    let v29 : Eq (f 155) Bool.false := no (fun opposite => r83 opposite a7 a19)
    let v30 : Eq (f 151) Bool.false := no (fun opposite => r87 opposite a12 a19)
    let v31 : Eq (f 35) Bool.false := no (fun opposite => r104 opposite a17 a19)
    let v32 : Eq (f 195) Bool.false := no (fun opposite => r5 a14 a21 opposite)
    let v33 : Eq (f 143) Bool.false := no (fun opposite => r73 opposite a21 a8)
    let v34 : Eq (f 171) Bool.false := no (fun opposite => r45 opposite a22 a10)
    let v35 : Eq (f 242) Bool.false := no (fun opposite => r69 a17 a22 opposite)
    let v36 : Eq (f 131) Bool.false := no (fun opposite => r90 opposite a22 a6)
    let v37 : Eq (f 123) Bool.false := no (fun opposite => r95 opposite a22 a19)
    let v38 : Eq (f 251) Bool.false := no (fun opposite => r59 a23 a12 opposite)
    let v39 : Eq (f 132) Bool.false := no (fun opposite => r63 opposite a23 a7)
    let v40 : Eq (f 98) Bool.false := no (fun opposite => r93 opposite a23 a1)
    let v41 : Eq (f 178) Bool.false := no (fun opposite => r17 a24 opposite a21)
    let v42 : Eq (f 139) Bool.false := no (fun opposite => r42 opposite a24 a21)
    let v43 : Eq (f 116) Bool.false := no (fun opposite => r75 opposite a24 a7)
    let v44 : Eq (f 105) Bool.false := no (fun opposite => r84 opposite a24 a10)
    let v45 : Eq (f 91) Bool.false := no (fun opposite => r92 opposite a24 a8)
    let v46 : Eq (f 82) Bool.false := no (fun opposite => r100 opposite a24 a1)
    let v47 : Eq (f 133) Bool.false := no (fun opposite => r35 a25 opposite a17)
    let v48 : Eq (f 152) Bool.false := no (fun opposite => r1 opposite a26 a17)
    let v49 : Eq (f 141) Bool.false := no (fun opposite => r13 opposite a26 a24)
    let v50 : Eq (f 119) Bool.false := no (fun opposite => r50 opposite a26 a14)
    let v51 : Eq (f 115) Bool.false := no (fun opposite => r55 opposite a26 a21)
    let v52 : Eq (f 194) Bool.false := no (fun opposite => r62 a25 a26 opposite)
    let v53 : Eq (f 108) Bool.false := no (fun opposite => r70 opposite a26 a22)
    let v54 : Eq (f 136) Bool.false := no (fun opposite => r38 a28 a25 opposite)
    let v55 : Eq (f 34) Bool.false := no (fun opposite => r44 opposite a27 a28)
    let v56 : Eq (f 258) Bool.false := no (fun opposite => r101 a28 a23 opposite)
    let v57 : Eq (f 204) Bool.true := yes (fun opposite => r110 v37 v39 v49 v7 v19 a15 v28 a20 v32 opposite v10 a9 v3 a29 v27 v56 v26)
    let v58 : Eq (f 179) Bool.false := no (fun opposite => r39 a17 opposite v57)
    let v59 : Eq (f 147) Bool.false := no (fun opposite => r81 opposite v57 a0)
    let v60 : Eq (f 130) Bool.false := no (fun opposite => r121 opposite v57)
    let v61 : Eq (f 127) Bool.true := yes (fun opposite => r105 v51 v50 v37 opposite v36 v24 v42 v33 v59 v30 v29 v19 v5 v4 v34 a13 v58)
    let v62 : Eq (f 97) Bool.false := no (fun opposite => r25 opposite a25 v61)
    let v63 : Eq (f 49) Bool.false := no (fun opposite => r57 opposite a28 v61)
    let v64 : Eq (f 166) Bool.false := no (fun opposite => r58 a28 v61 opposite)
    let v65 : Eq (f 63) Bool.false := no (fun opposite => r89 opposite v61 a21)
    let v66 : Eq (f 50) Bool.false := no (fun opposite => r97 opposite v61 v57)
    let v67 : Eq (f 156) Bool.true := yes (fun opposite => r111 v43 v25 v54 v20 opposite v64 v18 a20 a18 v21 v16 v23 v12 v6 a4 v17 v0)
    let v68 : Eq (f 77) Bool.true := yes (fun opposite => r114 v31 v63 v65 opposite v45 v44 v50 v47 v59 a16 a13 v9 v11 v8 v3 v13 a3)
    let v69 : Eq (f 174) Bool.false := no (fun opposite => r9 v67 a24 opposite)
    let v70 : Eq (f 114) Bool.false := no (fun opposite => r65 opposite v67 a22)
    let v71 : Eq (f 66) Bool.false := no (fun opposite => r10 opposite v68 a28)
    let v72 : Eq (f 86) Bool.true := yes (fun opposite => r112 opposite v62 v53 v50 v60 v49 v48 v5 v69 v14 a18 a11 v2 a2 a29 v38 a5)
    let v73 : Eq (f 18) Bool.true := yes (fun opposite => r115 opposite v55 v66 v71 v46 v40 v70 v60 v20 v22 v41 v52 v15 v23 v35 v56 v1)
    r91 v73 v72 a17
  let r125 : C125 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 =>
    let v0 : Eq (f 240) Bool.false := no (fun opposite => r123 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 opposite)
    r124 a0 a1 a22 a23 a3 a24 a4 a5 a6 a25 a7 a26 a8 a9 a10 a27 a28 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a29 a21 v0
  let r126 : C126 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    let v0 : Eq (f 276) Bool.false := no (fun opposite => r122 opposite)
    let v1 : Eq (f 218) Bool.false := no (fun opposite => r117 opposite a1)
    let v2 : Eq (f 231) Bool.false := no (fun opposite => r27 opposite a1 a2)
    let v3 : Eq (f 252) Bool.false := no (fun opposite => r116 opposite a2)
    let v4 : Eq (f 167) Bool.false := no (fun opposite => r72 opposite a3 a0)
    let v5 : Eq (f 163) Bool.false := no (fun opposite => r76 opposite a3 a2)
    let v6 : Eq (f 246) Bool.false := no (fun opposite => r118 a3 opposite)
    let v7 : Eq (f 150) Bool.false := no (fun opposite => r119 opposite a3)
    let v8 : Eq (f 217) Bool.false := no (fun opposite => r37 opposite a4 a0)
    let v9 : Eq (f 189) Bool.false := no (fun opposite => r41 opposite a3 a4)
    let v10 : Eq (f 213) Bool.false := no (fun opposite => r43 opposite a4 a2)
    let v11 : Eq (f 203) Bool.false := no (fun opposite => r11 opposite a3 a6)
    let v12 : Eq (f 236) Bool.false := no (fun opposite => r12 a3 a6 opposite)
    let v13 : Eq (f 211) Bool.false := no (fun opposite => r23 opposite a6 a4)
    let v14 : Eq (f 253) Bool.false := no (fun opposite => r24 a6 a4 opposite)
    let v15 : Eq (f 245) Bool.false := no (fun opposite => r34 a6 opposite a2)
    let v16 : Eq (f 185) Bool.false := no (fun opposite => r61 opposite a6 a2)
    let v17 : Eq (f 210) Bool.false := no (fun opposite => r2 opposite a7 a3)
    let v18 : Eq (f 216) Bool.false := no (fun opposite => r3 a7 a3 opposite)
    let v19 : Eq (f 238) Bool.false := no (fun opposite => r19 a7 a6 opposite)
    let v20 : Eq (f 266) Bool.false := no (fun opposite => r47 a7 a4 opposite)
    let v21 : Eq (f 176) Bool.false := no (fun opposite => r53 opposite a7 a1)
    let v22 : Eq (f 159) Bool.false := no (fun opposite => r79 opposite a7 a2)
    let v23 : Eq (f 146) Bool.false := no (fun opposite => r120 opposite a7)
    let v24 : Eq (f 206) Bool.false := no (fun opposite => r31 a9 opposite a6)
    let v25 : Eq (f 241) Bool.false := no (fun opposite => r46 a9 a3 opposite)
    let v26 : Eq (f 224) Bool.false := no (fun opposite => r54 a9 opposite a0)
    let v27 : Eq (f 226) Bool.false := no (fun opposite => r60 a9 opposite a2)
    let v28 : Eq (f 135) Bool.false := no (fun opposite => r78 opposite a9 a4)
    let v29 : Eq (f 126) Bool.false := no (fun opposite => r86 opposite a9 a1)
    let v30 : Eq (f 109) Bool.false := no (fun opposite => r98 opposite a9 a2)
    let v31 : Eq (f 205) Bool.false := no (fun opposite => r7 a12 opposite a7)
    let v32 : Eq (f 182) Bool.false := no (fun opposite => r26 opposite a12 a3)
    let v33 : Eq (f 171) Bool.false := no (fun opposite => r45 opposite a12 a6)
    let v34 : Eq (f 157) Bool.false := no (fun opposite => r64 opposite a12 a4)
    let v35 : Eq (f 131) Bool.false := no (fun opposite => r90 opposite a12 a2)
    let v36 : Eq (f 201) Bool.false := no (fun opposite => r22 a13 a9 opposite)
    let v37 : Eq (f 251) Bool.false := no (fun opposite => r59 a13 a7 opposite)
    let v38 : Eq (f 132) Bool.false := no (fun opposite => r63 opposite a13 a3)
    let v39 : Eq (f 121) Bool.false := no (fun opposite => r77 opposite a13 a6)
    let v40 : Eq (f 85) Bool.false := no (fun opposite => r102 opposite a13 a0)
    let v41 : Eq (f 169) Bool.false := no (fun opposite => r4 a14 opposite a13)
    let v42 : Eq (f 181) Bool.false := no (fun opposite => r8 a14 a13 opposite)
    let v43 : Eq (f 143) Bool.false := no (fun opposite => r36 opposite a14 a9)
    let v44 : Eq (f 195) Bool.false := no (fun opposite => r48 a14 opposite a6)
    let v45 : Eq (f 259) Bool.false := no (fun opposite => r71 a14 a7 opposite)
    let v46 : Eq (f 116) Bool.false := no (fun opposite => r75 opposite a14 a3)
    let v47 : Eq (f 155) Bool.false := no (fun opposite => r67 a15 opposite a12)
    let v48 : Eq (f 262) Bool.false := no (fun opposite => r94 a15 a9 opposite)
    let v49 : Eq (f 141) Bool.false := no (fun opposite => r13 opposite a16 a14)
    let v50 : Eq (f 177) Bool.false := no (fun opposite => r14 a16 a14 opposite)
    let v51 : Eq (f 133) Bool.false := no (fun opposite => r32 opposite a16 a13)
    let v52 : Eq (f 193) Bool.false := no (fun opposite => r33 a16 a13 opposite)
    let v53 : Eq (f 119) Bool.false := no (fun opposite => r50 opposite a16 a9)
    let v54 : Eq (f 221) Bool.false := no (fun opposite => r51 a16 a9 opposite)
    let v55 : Eq (f 196) Bool.false := no (fun opposite => r68 a16 opposite a4)
    let v56 : Eq (f 108) Bool.false := no (fun opposite => r70 opposite a16 a12)
    let v57 : Eq (f 207) Bool.false := no (fun opposite => r80 a16 opposite a0)
    let v58 : Eq (f 136) Bool.false := no (fun opposite => r38 a17 a15 opposite)
    let v59 : Eq (f 151) Bool.false := no (fun opposite => r88 a17 opposite a3)
    let v60 : Eq (f 168) Bool.false := no (fun opposite => r99 a17 opposite a1)
    let v61 : Eq (f 258) Bool.false := no (fun opposite => r101 a17 a13 opposite)
    let v62 : Eq (f 191) Bool.true := yes (fun opposite => r106 v33 v21 v42 a11 opposite v55 v36 v24 v13 v18 v54 v27 v2 v12 v25 v6 v37)
    let v63 : Eq (f 154) Bool.true := yes (fun opposite => r108 opposite a10 v60 a8 v32 v9 v55 v11 v17 v8 v26 v2 v19 v15 v3 v45 v20)
    let v64 : Eq (f 273) Bool.true := yes (fun opposite => r109 a10 v60 a8 v32 v9 v55 v11 v17 v8 v26 v2 v19 v15 v3 v45 v20 opposite)
    let v65 : Eq (f 139) Bool.false := no (fun opposite => r42 opposite a14 v62)
    let v66 : Eq (f 115) Bool.false := no (fun opposite => r55 opposite a16 v62)
    let v67 : Eq (f 229) Bool.false := no (fun opposite => r56 a16 v62 opposite)
    let v68 : Eq (f 152) Bool.false := no (fun opposite => r1 opposite a16 v63)
    let v69 : Eq (f 267) Bool.false := no (fun opposite => r6 a0 opposite v64)
    let v70 : Eq (f 249) Bool.false := no (fun opposite => r15 opposite a0 v64)
    let v71 : Eq (f 256) Bool.false := no (fun opposite => r28 a4 opposite v64)
    let v72 : Eq (f 123) Bool.false := no (fun opposite => r95 opposite a12 v64)
    let v73 : Eq (f 73) Bool.false := no (fun opposite => r103 opposite a13 v64)
    let v74 : Eq (f 240) Bool.false := no (fun opposite => r123 a0 a1 v25 v71 a2 a3 a4 a6 a7 a8 a9 v63 v55 v64 a11 v62 a12 a13 a14 a15 a16 a17 opposite)
    let v75 : Eq (f 61) Bool.false := no (fun opposite => r125 a0 a1 v25 v71 a2 a3 a4 a6 a7 a8 a9 v63 v55 v64 a11 v62 a12 a13 a14 a15 a16 a17 v67 v45 v48 a5 v57 v60 a10 opposite)
    let v76 : Eq (f 204) Bool.true := yes (fun opposite => r110 v72 v38 v49 v7 v22 v60 v50 a11 v44 opposite v10 a5 v2 v74 v70 v61 v69)
    let v77 : Eq (f 179) Bool.false := no (fun opposite => r39 v63 opposite v76)
    let v78 : Eq (f 147) Bool.false := no (fun opposite => r81 opposite v76 a0)
    let v79 : Eq (f 130) Bool.false := no (fun opposite => r121 opposite v76)
    let v80 : Eq (f 127) Bool.true := yes (fun opposite => r105 v66 v53 v72 opposite v35 v28 v65 v43 v78 v59 v47 v22 v5 v4 v33 a8 v77)
    let v81 : Eq (f 97) Bool.false := no (fun opposite => r25 opposite a15 v80)
    let v82 : Eq (f 166) Bool.false := no (fun opposite => r58 a17 v80 opposite)
    let v83 : Eq (f 145) Bool.true := yes (fun opposite => r113 v75 v73 v40 v81 v30 v39 v51 opposite v34 v41 v42 v52 v31 v8 v67 v25 v14)
    let v84 : Eq (f 156) Bool.true := yes (fun opposite => r111 v46 v29 v58 v23 opposite v82 v21 a11 v55 v24 v18 v27 v12 v6 v71 v20 v0)
    let v85 : Eq (f 86) Bool.false := no (fun opposite => r82 opposite v83 v76)
    let v86 : Eq (f 174) Bool.false := no (fun opposite => r9 v84 a14 opposite)
    r112 v85 v81 v56 v53 v79 v49 v68 v5 v86 v16 v55 v57 v1 v67 v74 v37 v48
  r126

end W117Case1171
#print axioms W117Case1171.historical
