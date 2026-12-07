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

namespace W117Case758


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 188) Bool.true → Eq (f 189) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 209) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 248) Bool.true → Eq (f 249) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 259) Bool.true → Eq (f 260) Bool.true → Eq (f 261) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 134) Bool.true → Eq (f 136) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 191) Bool.true → Eq (f 193) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 257) Bool.true → Eq (f 259) Bool.true → Eq (f 261) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 256) Bool.true → Eq (f 259) Bool.true → Eq (f 262) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 69) Bool.true → Eq (f 73) Bool.true → Eq (f 77) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 136) Bool.true → Eq (f 140) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 184) Bool.true → Eq (f 188) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 185) Bool.true → Eq (f 189) Bool.true → Eq (f 193) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 193) Bool.true → Eq (f 197) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 188) Bool.true → Eq (f 193) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 251) Bool.true → Eq (f 256) Bool.true → Eq (f 261) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 253) Bool.true → Eq (f 259) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 162) Bool.true → Eq (f 170) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 162) Bool.true → Eq (f 170) Bool.true → Eq (f 178) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 188) Bool.true → Eq (f 196) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 170) Bool.true → Eq (f 179) Bool.true → Eq (f 188) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 171) Bool.true → Eq (f 180) Bool.true → Eq (f 189) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 189) Bool.true → Eq (f 198) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 202) Bool.true → Eq (f 211) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 230) Bool.true → Eq (f 239) Bool.true → Eq (f 248) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 160) Bool.true → Eq (f 170) Bool.true → Eq (f 180) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 220) Bool.true → Eq (f 230) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 143) Bool.true → Eq (f 154) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 200) Bool.true → Eq (f 211) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 259) Bool.true → Eq (f 271) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 206) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 233) Bool.true → Eq (f 247) Bool.true → Eq (f 261) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 261) Bool.true → Eq (f 275) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 195) Bool.true → Eq (f 210) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 170) Bool.true → Eq (f 186) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 193) Bool.true → Eq (f 210) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 210) Bool.true → Eq (f 227) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 213) Bool.true → Eq (f 230) Bool.true → Eq (f 247) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 230) Bool.true → Eq (f 247) Bool.true → Eq (f 264) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 118) Bool.true → Eq (f 136) Bool.true → Eq (f 154) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 152) Bool.true → Eq (f 170) Bool.true → Eq (f 188) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 230) Bool.true → Eq (f 248) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 170) Bool.true → Eq (f 189) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 170) Bool.true → Eq (f 189) Bool.true → Eq (f 208) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 192) Bool.true → Eq (f 211) Bool.true → Eq (f 230) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 229) Bool.true → Eq (f 248) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 86) Bool.true → Eq (f 106) Bool.true → Eq (f 126) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 190) Bool.true → Eq (f 210) Bool.true → Eq (f 230) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 230) Bool.true → Eq (f 250) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 168) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 231) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 136) Bool.true → Eq (f 158) Bool.true → Eq (f 180) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 166) Bool.true → Eq (f 188) Bool.true → Eq (f 210) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 189) Bool.true → Eq (f 211) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 188) Bool.true → Eq (f 210) Bool.true → Eq (f 232) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 155) Bool.true → Eq (f 178) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 147) Bool.true → Eq (f 170) Bool.true → Eq (f 193) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 188) Bool.true → Eq (f 211) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 205) Bool.true → Eq (f 230) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 217) Bool.true → Eq (f 245) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 150) Bool.true → Eq (f 180) Bool.true → Eq (f 210) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 180) Bool.true → Eq (f 211) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 211) Bool.true → Eq (f 242) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 199) Bool.true → Eq (f 230) Bool.true → Eq (f 261) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 122) Bool.true → Eq (f 155) Bool.true → Eq (f 188) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 188) Bool.true → Eq (f 221) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 226) Bool.true → Eq (f 259) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 102) Bool.true → Eq (f 136) Bool.true → Eq (f 170) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 154) Bool.true → Eq (f 188) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 121) Bool.true → Eq (f 155) Bool.true → Eq (f 189) Bool.true → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 188) Bool.true → Eq (f 222) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 189) Bool.true → Eq (f 223) Bool.true → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 214) Bool.true → Eq (f 248) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 224) Bool.true → Eq (f 259) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 211) Bool.true → Eq (f 247) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 225) Bool.true → Eq (f 261) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 106) Bool.true → Eq (f 143) Bool.true → Eq (f 180) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 210) Bool.true → Eq (f 247) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 211) Bool.true → Eq (f 248) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 94) Bool.true → Eq (f 132) Bool.true → Eq (f 170) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 172) Bool.true → Eq (f 210) Bool.true → Eq (f 248) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 148) Bool.true → Eq (f 189) Bool.true → Eq (f 230) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 170) Bool.true → Eq (f 211) Bool.true → Eq (f 252) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 188) Bool.true → Eq (f 230) Bool.true → Eq (f 272) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 210) Bool.true → Eq (f 256) Bool.true → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 180) Bool.true → Eq (f 228) Bool.true → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 163) Bool.true → Eq (f 211) Bool.true → Eq (f 259) Bool.true → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 161) Bool.true → Eq (f 210) Bool.true → Eq (f 259) Bool.true → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 159) Bool.true → Eq (f 210) Bool.true → Eq (f 261) Bool.true → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 139) Bool.true → Eq (f 193) Bool.true → Eq (f 247) Bool.true → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 138) Bool.true → Eq (f 193) Bool.true → Eq (f 248) Bool.true → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 131) Bool.true → Eq (f 189) Bool.true → Eq (f 247) Bool.true → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 95) Bool.true → Eq (f 155) Bool.true → Eq (f 215) Bool.true → False
abbrev C93 (f : Nat → Bool) : Prop := Eq (f 110) Bool.true → Eq (f 170) Bool.true → Eq (f 230) Bool.true → False
abbrev C94 (f : Nat → Bool) : Prop := Eq (f 128) Bool.true → Eq (f 188) Bool.true → Eq (f 248) Bool.true → False
abbrev C95 (f : Nat → Bool) : Prop := Eq (f 113) Bool.true → Eq (f 180) Bool.true → Eq (f 247) Bool.true → False
abbrev C96 (f : Nat → Bool) : Prop := Eq (f 122) Bool.true → Eq (f 189) Bool.true → Eq (f 256) Bool.true → False
abbrev C97 (f : Nat → Bool) : Prop := Eq (f 112) Bool.true → Eq (f 180) Bool.true → Eq (f 248) Bool.true → False
abbrev C98 (f : Nat → Bool) : Prop := Eq (f 125) Bool.true → Eq (f 193) Bool.true → Eq (f 261) Bool.true → False
abbrev C99 (f : Nat → Bool) : Prop := Eq (f 106) Bool.true → Eq (f 177) Bool.true → Eq (f 248) Bool.true → False
abbrev C100 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 189) Bool.true → Eq (f 261) Bool.true → False
abbrev C101 (f : Nat → Bool) : Prop := Eq (f 104) Bool.true → Eq (f 180) Bool.true → Eq (f 256) Bool.true → False
abbrev C102 (f : Nat → Bool) : Prop := Eq (f 92) Bool.true → Eq (f 170) Bool.true → Eq (f 248) Bool.true → False
abbrev C103 (f : Nat → Bool) : Prop := Eq (f 99) Bool.true → Eq (f 180) Bool.true → Eq (f 261) Bool.true → False
abbrev C104 (f : Nat → Bool) : Prop := Eq (f 95) Bool.true → Eq (f 178) Bool.true → Eq (f 261) Bool.true → False
abbrev C105 (f : Nat → Bool) : Prop := Eq (f 84) Bool.true → Eq (f 170) Bool.true → Eq (f 256) Bool.true → False
abbrev C106 (f : Nat → Bool) : Prop := Eq (f 60) Bool.true → Eq (f 154) Bool.true → Eq (f 248) Bool.true → False
abbrev C107 (f : Nat → Bool) : Prop := Eq (f 34) Bool.true → Eq (f 132) Bool.true → Eq (f 230) Bool.true → False
abbrev C108 (f : Nat → Bool) : Prop := Eq (f 47) Bool.true → Eq (f 154) Bool.true → Eq (f 261) Bool.true → False
abbrev C109 (f : Nat → Bool) : Prop := Eq (f 212) Bool.false → Eq (f 213) Bool.false → Eq (f 214) Bool.false → Eq (f 215) Bool.false → Eq (f 216) Bool.false → Eq (f 217) Bool.false → Eq (f 218) Bool.false → Eq (f 219) Bool.false → Eq (f 220) Bool.false → Eq (f 221) Bool.false → Eq (f 222) Bool.false → Eq (f 223) Bool.false → Eq (f 224) Bool.false → Eq (f 225) Bool.false → Eq (f 226) Bool.false → Eq (f 227) Bool.false → Eq (f 228) Bool.false → False
abbrev C110 (f : Nat → Bool) : Prop := Eq (f 139) Bool.false → Eq (f 143) Bool.false → Eq (f 147) Bool.false → Eq (f 151) Bool.false → Eq (f 155) Bool.false → Eq (f 159) Bool.false → Eq (f 163) Bool.false → Eq (f 167) Bool.false → Eq (f 171) Bool.false → Eq (f 175) Bool.false → Eq (f 179) Bool.false → Eq (f 183) Bool.false → Eq (f 187) Bool.false → Eq (f 191) Bool.false → Eq (f 195) Bool.false → Eq (f 199) Bool.false → Eq (f 203) Bool.false → False
abbrev C111 (f : Nat → Bool) : Prop := Eq (f 142) Bool.false → Eq (f 148) Bool.false → Eq (f 154) Bool.false → Eq (f 160) Bool.false → Eq (f 166) Bool.false → Eq (f 172) Bool.false → Eq (f 178) Bool.false → Eq (f 184) Bool.false → Eq (f 190) Bool.false → Eq (f 196) Bool.false → Eq (f 202) Bool.false → Eq (f 208) Bool.false → Eq (f 214) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → False
abbrev C112 (f : Nat → Bool) : Prop := Eq (f 160) Bool.false → Eq (f 166) Bool.false → Eq (f 172) Bool.false → Eq (f 178) Bool.false → Eq (f 184) Bool.false → Eq (f 190) Bool.false → Eq (f 196) Bool.false → Eq (f 202) Bool.false → Eq (f 208) Bool.false → Eq (f 214) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 244) Bool.false → Eq (f 250) Bool.false → Eq (f 256) Bool.false → False
abbrev C113 (f : Nat → Bool) : Prop := Eq (f 161) Bool.false → Eq (f 167) Bool.false → Eq (f 173) Bool.false → Eq (f 179) Bool.false → Eq (f 185) Bool.false → Eq (f 191) Bool.false → Eq (f 197) Bool.false → Eq (f 203) Bool.false → Eq (f 209) Bool.false → Eq (f 215) Bool.false → Eq (f 221) Bool.false → Eq (f 227) Bool.false → Eq (f 233) Bool.false → Eq (f 239) Bool.false → Eq (f 245) Bool.false → Eq (f 251) Bool.false → Eq (f 257) Bool.false → False
abbrev C114 (f : Nat → Bool) : Prop := Eq (f 94) Bool.false → Eq (f 102) Bool.false → Eq (f 110) Bool.false → Eq (f 118) Bool.false → Eq (f 126) Bool.false → Eq (f 134) Bool.false → Eq (f 142) Bool.false → Eq (f 150) Bool.false → Eq (f 158) Bool.false → Eq (f 166) Bool.false → Eq (f 174) Bool.false → Eq (f 182) Bool.false → Eq (f 190) Bool.false → Eq (f 198) Bool.false → Eq (f 206) Bool.false → Eq (f 214) Bool.false → Eq (f 222) Bool.false → False
abbrev C115 (f : Nat → Bool) : Prop := Eq (f 112) Bool.false → Eq (f 120) Bool.false → Eq (f 128) Bool.false → Eq (f 136) Bool.false → Eq (f 144) Bool.false → Eq (f 152) Bool.false → Eq (f 160) Bool.false → Eq (f 168) Bool.false → Eq (f 176) Bool.false → Eq (f 184) Bool.false → Eq (f 192) Bool.false → Eq (f 200) Bool.false → Eq (f 208) Bool.false → Eq (f 216) Bool.false → Eq (f 224) Bool.false → Eq (f 232) Bool.false → Eq (f 240) Bool.false → False
abbrev C116 (f : Nat → Bool) : Prop := Eq (f 77) Bool.false → Eq (f 86) Bool.false → Eq (f 95) Bool.false → Eq (f 104) Bool.false → Eq (f 113) Bool.false → Eq (f 122) Bool.false → Eq (f 131) Bool.false → Eq (f 140) Bool.false → Eq (f 149) Bool.false → Eq (f 158) Bool.false → Eq (f 167) Bool.false → Eq (f 176) Bool.false → Eq (f 185) Bool.false → Eq (f 194) Bool.false → Eq (f 203) Bool.false → Eq (f 212) Bool.false → Eq (f 221) Bool.false → False
abbrev C117 (f : Nat → Bool) : Prop := Eq (f 82) Bool.false → Eq (f 92) Bool.false → Eq (f 102) Bool.false → Eq (f 112) Bool.false → Eq (f 122) Bool.false → Eq (f 132) Bool.false → Eq (f 142) Bool.false → Eq (f 152) Bool.false → Eq (f 162) Bool.false → Eq (f 172) Bool.false → Eq (f 182) Bool.false → Eq (f 192) Bool.false → Eq (f 202) Bool.false → Eq (f 212) Bool.false → Eq (f 222) Bool.false → Eq (f 232) Bool.false → Eq (f 242) Bool.false → False
abbrev C118 (f : Nat → Bool) : Prop := Eq (f 112) Bool.false → Eq (f 122) Bool.false → Eq (f 132) Bool.false → Eq (f 142) Bool.false → Eq (f 152) Bool.false → Eq (f 162) Bool.false → Eq (f 172) Bool.false → Eq (f 182) Bool.false → Eq (f 192) Bool.false → Eq (f 202) Bool.false → Eq (f 212) Bool.false → Eq (f 222) Bool.false → Eq (f 232) Bool.false → Eq (f 242) Bool.false → Eq (f 252) Bool.false → Eq (f 262) Bool.false → Eq (f 272) Bool.false → False
abbrev C119 (f : Nat → Bool) : Prop := Eq (f 84) Bool.false → Eq (f 95) Bool.false → Eq (f 106) Bool.false → Eq (f 117) Bool.false → Eq (f 128) Bool.false → Eq (f 139) Bool.false → Eq (f 150) Bool.false → Eq (f 161) Bool.false → Eq (f 172) Bool.false → Eq (f 183) Bool.false → Eq (f 194) Bool.false → Eq (f 205) Bool.false → Eq (f 216) Bool.false → Eq (f 227) Bool.false → Eq (f 238) Bool.false → Eq (f 249) Bool.false → Eq (f 260) Bool.false → False
abbrev C120 (f : Nat → Bool) : Prop := Eq (f 95) Bool.false → Eq (f 106) Bool.false → Eq (f 117) Bool.false → Eq (f 128) Bool.false → Eq (f 139) Bool.false → Eq (f 150) Bool.false → Eq (f 161) Bool.false → Eq (f 172) Bool.false → Eq (f 183) Bool.false → Eq (f 194) Bool.false → Eq (f 205) Bool.false → Eq (f 216) Bool.false → Eq (f 227) Bool.false → Eq (f 238) Bool.false → Eq (f 249) Bool.false → Eq (f 260) Bool.false → Eq (f 271) Bool.false → False
abbrev C121 (f : Nat → Bool) : Prop := Eq (f 99) Bool.false → Eq (f 110) Bool.false → Eq (f 121) Bool.false → Eq (f 132) Bool.false → Eq (f 143) Bool.false → Eq (f 154) Bool.false → Eq (f 165) Bool.false → Eq (f 176) Bool.false → Eq (f 187) Bool.false → Eq (f 198) Bool.false → Eq (f 209) Bool.false → Eq (f 220) Bool.false → Eq (f 231) Bool.false → Eq (f 242) Bool.false → Eq (f 253) Bool.false → Eq (f 264) Bool.false → Eq (f 275) Bool.false → False
abbrev C122 (f : Nat → Bool) : Prop := Eq (f 34) Bool.false → Eq (f 47) Bool.false → Eq (f 60) Bool.false → Eq (f 73) Bool.false → Eq (f 86) Bool.false → Eq (f 99) Bool.false → Eq (f 112) Bool.false → Eq (f 125) Bool.false → Eq (f 138) Bool.false → Eq (f 151) Bool.false → Eq (f 164) Bool.false → Eq (f 177) Bool.false → Eq (f 190) Bool.false → Eq (f 203) Bool.false → Eq (f 216) Bool.false → Eq (f 229) Bool.false → Eq (f 242) Bool.false → False
abbrev C123 (f : Nat → Bool) : Prop := Eq (f 69) Bool.false → Eq (f 82) Bool.false → Eq (f 95) Bool.false → Eq (f 108) Bool.false → Eq (f 121) Bool.false → Eq (f 134) Bool.false → Eq (f 147) Bool.false → Eq (f 160) Bool.false → Eq (f 173) Bool.false → Eq (f 186) Bool.false → Eq (f 199) Bool.false → Eq (f 212) Bool.false → Eq (f 225) Bool.false → Eq (f 238) Bool.false → Eq (f 251) Bool.false → Eq (f 264) Bool.false → Eq (f 277) Bool.false → False
abbrev C124 (f : Nat → Bool) : Prop := Eq (f 244) Bool.true → Eq (f 261) Bool.true → False
abbrev C125 (f : Nat → Bool) : Prop := Eq (f 240) Bool.true → Eq (f 259) Bool.true → False
abbrev C126 (f : Nat → Bool) : Prop := Eq (f 218) Bool.true → Eq (f 248) Bool.true → False
abbrev C127 (f : Nat → Bool) : Prop := Eq (f 216) Bool.true → Eq (f 247) Bool.true → False
abbrev C128 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 230) Bool.true → False
abbrev C129 (f : Nat → Bool) : Prop := Eq (f 144) Bool.true → Eq (f 211) Bool.true → False
abbrev C130 (f : Nat → Bool) : Prop := Eq (f 142) Bool.true → Eq (f 210) Bool.true → False
abbrev C131 (f : Nat → Bool) : Prop := Eq (f 108) Bool.true → Eq (f 193) Bool.true → False
abbrev C132 (f : Nat → Bool) : Prop := Eq (f 82) Bool.true → Eq (f 180) Bool.true → False
abbrev C133 (f : Nat → Bool) : Prop := Eq (f 277) Bool.true → False
abbrev C134 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 194) Bool.false → Eq (f 209) Bool.false → Eq (f 224) Bool.false → Eq (f 259) Bool.true → Eq (f 179) Bool.false → Eq (f 184) Bool.false → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 188) Bool.true → Eq (f 178) Bool.true → False
abbrev C135 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 228) Bool.false → Eq (f 230) Bool.true → Eq (f 209) Bool.false → Eq (f 214) Bool.false → Eq (f 219) Bool.false → Eq (f 224) Bool.false → Eq (f 259) Bool.true → Eq (f 179) Bool.false → Eq (f 184) Bool.false → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 170) Bool.true → Eq (f 215) Bool.false → Eq (f 203) Bool.false → Eq (f 188) Bool.true → Eq (f 178) Bool.false → False
abbrev C136 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 194) Bool.false → Eq (f 219) Bool.false → Eq (f 259) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 188) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C136 f :=
  let r1 : C1 f := m.red 187 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 209 1 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 247 1 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 259 1 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 132 2 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 189 2 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 257 2 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 256 3 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 69 4 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 132 4 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 180 4 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 185 4 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 189 4 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 183 5 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 251 5 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 247 6 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 154 8 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 162 8 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 180 8 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 170 9 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 171 9 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 180 9 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 193 9 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 230 9 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 160 10 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 210 10 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 132 11 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 189 11 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 247 12 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 180 13 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 233 14 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 247 14 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 180 15 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 154 16 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 176 17 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 193 17 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 213 17 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 230 17 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 118 18 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 152 18 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 212 18 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 151 19 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 170 19 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 192 19 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 210 19 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 86 20 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 190 20 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 210 20 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 168 21 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 189 21 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 136 22 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 166 22 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 167 22 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 188 22 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 132 23 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 147 23 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 165 23 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 180 25 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 189 28 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 150 30 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 149 31 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 180 31 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 199 31 (Eq.refl Bool.true)
  let r64 : C64 f := m.red 122 33 (Eq.refl Bool.true)
  let r65 : C65 f := m.red 155 33 (Eq.refl Bool.true)
  let r66 : C66 f := m.red 193 33 (Eq.refl Bool.true)
  let r67 : C67 f := m.red 102 34 (Eq.refl Bool.true)
  let r68 : C68 f := m.red 120 34 (Eq.refl Bool.true)
  let r69 : C69 f := m.red 121 34 (Eq.refl Bool.true)
  let r70 : C70 f := m.red 154 34 (Eq.refl Bool.true)
  let r71 : C71 f := m.red 155 34 (Eq.refl Bool.true)
  let r72 : C72 f := m.red 180 34 (Eq.refl Bool.true)
  let r73 : C73 f := m.red 189 35 (Eq.refl Bool.true)
  let r74 : C74 f := m.red 175 36 (Eq.refl Bool.true)
  let r75 : C75 f := m.red 189 36 (Eq.refl Bool.true)
  let r76 : C76 f := m.red 106 37 (Eq.refl Bool.true)
  let r77 : C77 f := m.red 173 37 (Eq.refl Bool.true)
  let r78 : C78 f := m.red 174 37 (Eq.refl Bool.true)
  let r79 : C79 f := m.red 94 38 (Eq.refl Bool.true)
  let r80 : C80 f := m.red 172 38 (Eq.refl Bool.true)
  let r81 : C81 f := m.red 148 41 (Eq.refl Bool.true)
  let r82 : C82 f := m.red 170 41 (Eq.refl Bool.true)
  let r83 : C83 f := m.red 188 42 (Eq.refl Bool.true)
  let r84 : C84 f := m.red 164 46 (Eq.refl Bool.true)
  let r85 : C85 f := m.red 132 48 (Eq.refl Bool.true)
  let r86 : C86 f := m.red 163 48 (Eq.refl Bool.true)
  let r87 : C87 f := m.red 161 49 (Eq.refl Bool.true)
  let r88 : C88 f := m.red 159 51 (Eq.refl Bool.true)
  let r89 : C89 f := m.red 139 54 (Eq.refl Bool.true)
  let r90 : C90 f := m.red 138 55 (Eq.refl Bool.true)
  let r91 : C91 f := m.red 131 58 (Eq.refl Bool.true)
  let r92 : C92 f := m.red 95 60 (Eq.refl Bool.true)
  let r93 : C93 f := m.red 110 60 (Eq.refl Bool.true)
  let r94 : C94 f := m.red 128 60 (Eq.refl Bool.true)
  let r95 : C95 f := m.red 113 67 (Eq.refl Bool.true)
  let r96 : C96 f := m.red 122 67 (Eq.refl Bool.true)
  let r97 : C97 f := m.red 112 68 (Eq.refl Bool.true)
  let r98 : C98 f := m.red 125 68 (Eq.refl Bool.true)
  let r99 : C99 f := m.red 106 71 (Eq.refl Bool.true)
  let r100 : C100 f := m.red 117 72 (Eq.refl Bool.true)
  let r101 : C101 f := m.red 104 76 (Eq.refl Bool.true)
  let r102 : C102 f := m.red 92 78 (Eq.refl Bool.true)
  let r103 : C103 f := m.red 99 81 (Eq.refl Bool.true)
  let r104 : C104 f := m.red 95 83 (Eq.refl Bool.true)
  let r105 : C105 f := m.red 84 86 (Eq.refl Bool.true)
  let r106 : C106 f := m.red 60 94 (Eq.refl Bool.true)
  let r107 : C107 f := m.red 34 98 (Eq.refl Bool.true)
  let r108 : C108 f := m.red 47 107 (Eq.refl Bool.true)
  let r109 : C109 f := m.blue 212 1 (Eq.refl Bool.true)
  let r110 : C110 f := m.blue 139 4 (Eq.refl Bool.true)
  let r111 : C111 f := m.blue 142 6 (Eq.refl Bool.true)
  let r112 : C112 f := m.blue 160 6 (Eq.refl Bool.true)
  let r113 : C113 f := m.blue 161 6 (Eq.refl Bool.true)
  let r114 : C114 f := m.blue 94 8 (Eq.refl Bool.true)
  let r115 : C115 f := m.blue 112 8 (Eq.refl Bool.true)
  let r116 : C116 f := m.blue 77 9 (Eq.refl Bool.true)
  let r117 : C117 f := m.blue 82 10 (Eq.refl Bool.true)
  let r118 : C118 f := m.blue 112 10 (Eq.refl Bool.true)
  let r119 : C119 f := m.blue 84 11 (Eq.refl Bool.true)
  let r120 : C120 f := m.blue 95 11 (Eq.refl Bool.true)
  let r121 : C121 f := m.blue 99 11 (Eq.refl Bool.true)
  let r122 : C122 f := m.blue 34 13 (Eq.refl Bool.true)
  let r123 : C123 f := m.blue 69 13 (Eq.refl Bool.true)
  let r124 : C124 f := m.pair 17 (Eq.refl Bool.true)
  let r125 : C125 f := m.pair 19 (Eq.refl Bool.true)
  let r126 : C126 f := m.pair 30 (Eq.refl Bool.true)
  let r127 : C127 f := m.pair 31 (Eq.refl Bool.true)
  let r128 : C128 f := m.pair 48 (Eq.refl Bool.true)
  let r129 : C129 f := m.pair 67 (Eq.refl Bool.true)
  let r130 : C130 f := m.pair 68 (Eq.refl Bool.true)
  let r131 : C131 f := m.pair 85 (Eq.refl Bool.true)
  let r132 : C132 f := m.pair 98 (Eq.refl Bool.true)
  let r133 : C133 f := m.last
  let r134 : C134 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    let v0 : Eq (f 249) Bool.false := no (fun opposite => r3 a4 a1 opposite)
    let v1 : Eq (f 275) Bool.false := no (fun opposite => r32 a4 a0 opposite)
    let v2 : Eq (f 216) Bool.false := no (fun opposite => r127 opposite a4)
    let v3 : Eq (f 264) Bool.false := no (fun opposite => r38 a5 a4 opposite)
    let v4 : Eq (f 212) Bool.false := no (fun opposite => r41 opposite a5 a1)
    let v5 : Eq (f 199) Bool.false := no (fun opposite => r63 opposite a5 a0)
    let v6 : Eq (f 182) Bool.false := no (fun opposite => r128 opposite a5)
    let v7 : Eq (f 260) Bool.false := no (fun opposite => r4 a9 opposite a0)
    let v8 : Eq (f 253) Bool.false := no (fun opposite => r16 a4 opposite a9)
    let v9 : Eq (f 271) Bool.false := no (fun opposite => r29 a4 a9 opposite)
    let v10 : Eq (f 240) Bool.false := no (fun opposite => r125 opposite a9)
    let v11 : Eq (f 117) Bool.false := no (fun opposite => r100 opposite a12 a0)
    let v12 : Eq (f 220) Bool.false := no (fun opposite => r26 a13 opposite a5)
    let v13 : Eq (f 168) Bool.false := no (fun opposite => r49 opposite a12 a13)
    let v14 : Eq (f 231) Bool.false := no (fun opposite => r50 a12 a13 opposite)
    let v15 : Eq (f 172) Bool.false := no (fun opposite => r80 opposite a13 a1)
    let v16 : Eq (f 161) Bool.false := no (fun opposite => r87 opposite a13 a9)
    let v17 : Eq (f 159) Bool.false := no (fun opposite => r88 opposite a13 a0)
    let v18 : Eq (f 142) Bool.false := no (fun opposite => r130 opposite a13)
    let v19 : Eq (f 200) Bool.false := no (fun opposite => r28 a12 opposite a14)
    let v20 : Eq (f 192) Bool.false := no (fun opposite => r44 opposite a14 a5)
    let v21 : Eq (f 167) Bool.false := no (fun opposite => r53 opposite a12 a14)
    let v22 : Eq (f 175) Bool.false := no (fun opposite => r74 opposite a14 a4)
    let v23 : Eq (f 163) Bool.false := no (fun opposite => r86 opposite a14 a9)
    let v24 : Eq (f 144) Bool.false := no (fun opposite => r129 opposite a14)
    let v25 : Eq (f 171) Bool.false := no (fun opposite => r21 opposite a15 a12)
    let v26 : Eq (f 198) Bool.false := no (fun opposite => r22 a15 a12 opposite)
    let v27 : Eq (f 195) Bool.false := no (fun opposite => r33 a15 opposite a13)
    let v28 : Eq (f 205) Bool.false := no (fun opposite => r58 a15 opposite a5)
    let v29 : Eq (f 150) Bool.false := no (fun opposite => r60 opposite a15 a13)
    let v30 : Eq (f 242) Bool.false := no (fun opposite => r62 a15 a14 opposite)
    let v31 : Eq (f 112) Bool.false := no (fun opposite => r97 opposite a15 a1)
    let v32 : Eq (f 99) Bool.false := no (fun opposite => r103 opposite a15 a0)
    let v33 : Eq (f 82) Bool.false := no (fun opposite => r132 opposite a15)
    let v34 : Eq (f 191) Bool.false := no (fun opposite => r6 a12 opposite a16)
    let v35 : Eq (f 202) Bool.false := no (fun opposite => r23 a16 opposite a14)
    let v36 : Eq (f 176) Bool.false := no (fun opposite => r35 opposite a16 a13)
    let v37 : Eq (f 227) Bool.false := no (fun opposite => r36 a16 a13 opposite)
    let v38 : Eq (f 139) Bool.false := no (fun opposite => r89 opposite a16 a4)
    let v39 : Eq (f 160) Bool.false := no (fun opposite => r25 opposite a17 a15)
    let v40 : Eq (f 151) Bool.false := no (fun opposite => r42 opposite a17 a12)
    let v41 : Eq (f 208) Bool.false := no (fun opposite => r43 a17 a12 opposite)
    let v42 : Eq (f 147) Bool.false := no (fun opposite => r56 opposite a17 a16)
    let v43 : Eq (f 110) Bool.false := no (fun opposite => r93 opposite a17 a5)
    let v44 : Eq (f 92) Bool.false := no (fun opposite => r102 opposite a17 a1)
    let v45 : Eq (f 187) Bool.false := no (fun opposite => r1 opposite a19 a12)
    let v46 : Eq (f 183) Bool.false := no (fun opposite => r14 opposite a19 a16)
    let v47 : Eq (f 152) Bool.false := no (fun opposite => r40 opposite a17 a19)
    let v48 : Eq (f 165) Bool.false := no (fun opposite => r57 opposite a19 a14)
    let v49 : Eq (f 128) Bool.false := no (fun opposite => r94 opposite a19 a1)
    let v50 : Eq (f 162) Bool.false := no (fun opposite => r18 opposite a17 a20)
    let v51 : Eq (f 95) Bool.false := no (fun opposite => r104 opposite a20 a0)
    let v52 : Eq (f 106) Bool.true := yes (fun opposite => r120 v51 opposite v11 v49 v38 v29 v16 v15 v46 a6 v28 v2 v37 a3 v0 v7 v9)
    let v53 : Eq (f 143) Bool.false := no (fun opposite => r76 v52 opposite a15)
    let v54 : Eq (f 155) Bool.true := yes (fun opposite => r110 v38 v53 v42 v40 opposite v17 v23 v21 v25 v22 a10 v46 v45 v34 v27 v5 a18)
    let v55 : Eq (f 132) Bool.false := no (fun opposite => r55 opposite v54 a20)
    let v56 : Eq (f 122) Bool.false := no (fun opposite => r64 opposite v54 a19)
    let v57 : Eq (f 121) Bool.false := no (fun opposite => r69 opposite v54 a12)
    let v58 : Eq (f 154) Bool.true := yes (fun opposite => r121 v32 v43 v57 v55 v53 opposite v48 v36 v45 v26 a7 v12 v14 v30 v8 v3 v1)
    let v59 : Eq (f 120) Bool.false := no (fun opposite => r68 opposite v58 a19)
    let v60 : Eq (f 222) Bool.false := no (fun opposite => r70 v58 a19 opposite)
    let v61 : Eq (f 136) Bool.true := yes (fun opposite => r115 v31 v59 v49 opposite v24 v47 v39 v13 v36 a11 v20 v19 v41 v2 a8 a2 v10)
    let v62 : Eq (f 102) Bool.true := yes (fun opposite => r117 v33 v44 opposite v31 v56 v55 v18 v47 v50 v15 v6 v20 v35 v4 v60 a2 v30)
    r67 v62 v61 a17
  let r135 : C135 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r124 opposite a0)
    let v1 : Eq (f 218) Bool.false := no (fun opposite => r126 opposite a1)
    let v2 : Eq (f 233) Bool.false := no (fun opposite => r31 opposite a4 a0)
    let v3 : Eq (f 216) Bool.false := no (fun opposite => r127 opposite a4)
    let v4 : Eq (f 239) Bool.false := no (fun opposite => r24 a6 opposite a1)
    let v5 : Eq (f 213) Bool.false := no (fun opposite => r37 opposite a6 a4)
    let v6 : Eq (f 212) Bool.false := no (fun opposite => r41 opposite a6 a1)
    let v7 : Eq (f 199) Bool.false := no (fun opposite => r63 opposite a6 a0)
    let v8 : Eq (f 182) Bool.false := no (fun opposite => r128 opposite a6)
    let v9 : Eq (f 257) Bool.false := no (fun opposite => r7 opposite a11 a0)
    let v10 : Eq (f 225) Bool.false := no (fun opposite => r75 a14 opposite a0)
    let v11 : Eq (f 148) Bool.false := no (fun opposite => r81 opposite a14 a6)
    let v12 : Eq (f 220) Bool.false := no (fun opposite => r26 a15 opposite a6)
    let v13 : Eq (f 190) Bool.false := no (fun opposite => r47 opposite a15 a6)
    let v14 : Eq (f 250) Bool.false := no (fun opposite => r48 a15 a6 opposite)
    let v15 : Eq (f 173) Bool.false := no (fun opposite => r77 opposite a15 a4)
    let v16 : Eq (f 172) Bool.false := no (fun opposite => r80 opposite a15 a1)
    let v17 : Eq (f 161) Bool.false := no (fun opposite => r87 opposite a15 a11)
    let v18 : Eq (f 159) Bool.false := no (fun opposite => r88 opposite a15 a0)
    let v19 : Eq (f 142) Bool.false := no (fun opposite => r130 opposite a15)
    let v20 : Eq (f 192) Bool.false := no (fun opposite => r44 opposite a16 a6)
    let v21 : Eq (f 167) Bool.false := no (fun opposite => r53 opposite a14 a16)
    let v22 : Eq (f 175) Bool.false := no (fun opposite => r74 opposite a16 a4)
    let v23 : Eq (f 163) Bool.false := no (fun opposite => r86 opposite a16 a11)
    let v24 : Eq (f 171) Bool.false := no (fun opposite => r21 opposite a17 a14)
    let v25 : Eq (f 195) Bool.false := no (fun opposite => r33 a17 opposite a15)
    let v26 : Eq (f 242) Bool.false := no (fun opposite => r62 a17 a16 opposite)
    let v27 : Eq (f 112) Bool.false := no (fun opposite => r97 opposite a17 a1)
    let v28 : Eq (f 191) Bool.false := no (fun opposite => r6 a14 opposite a18)
    let v29 : Eq (f 185) Bool.false := no (fun opposite => r12 opposite a14 a18)
    let v30 : Eq (f 197) Bool.false := no (fun opposite => r13 a14 a18 opposite)
    let v31 : Eq (f 202) Bool.false := no (fun opposite => r23 a18 opposite a16)
    let v32 : Eq (f 227) Bool.false := no (fun opposite => r36 a18 a15 opposite)
    let v33 : Eq (f 226) Bool.false := no (fun opposite => r66 a18 opposite a11)
    let v34 : Eq (f 139) Bool.false := no (fun opposite => r89 opposite a18 a4)
    let v35 : Eq (f 160) Bool.false := no (fun opposite => r25 opposite a19 a17)
    let v36 : Eq (f 151) Bool.false := no (fun opposite => r42 opposite a19 a14)
    let v37 : Eq (f 208) Bool.false := no (fun opposite => r43 a19 a14 opposite)
    let v38 : Eq (f 147) Bool.false := no (fun opposite => r56 opposite a19 a18)
    let v39 : Eq (f 252) Bool.false := no (fun opposite => r82 a19 a16 opposite)
    let v40 : Eq (f 187) Bool.false := no (fun opposite => r1 opposite a22 a14)
    let v41 : Eq (f 183) Bool.false := no (fun opposite => r14 opposite a22 a18)
    let v42 : Eq (f 196) Bool.false := no (fun opposite => r19 a17 a22 opposite)
    let v43 : Eq (f 152) Bool.false := no (fun opposite => r40 opposite a19 a22)
    let v44 : Eq (f 166) Bool.false := no (fun opposite => r52 opposite a22 a15)
    let v45 : Eq (f 272) Bool.false := no (fun opposite => r83 a22 a6 opposite)
    let v46 : Eq (f 154) Bool.true := yes (fun opposite => r111 v19 v11 opposite v35 v44 v16 a23 a13 v13 v42 v31 v37 a8 v12 v33 a2 a3)
    let v47 : Eq (f 256) Bool.true := yes (fun opposite => r112 v35 v44 v16 a23 a13 v13 v42 v31 v37 a8 v12 v33 a2 a3 v0 v14 opposite)
    let v48 : Eq (f 162) Bool.false := no (fun opposite => r17 v46 opposite a19)
    let v49 : Eq (f 222) Bool.false := no (fun opposite => r70 v46 a22 opposite)
    let v50 : Eq (f 262) Bool.false := no (fun opposite => r8 v47 a11 opposite)
    let v51 : Eq (f 251) Bool.false := no (fun opposite => r15 opposite v47 a0)
    let v52 : Eq (f 122) Bool.false := no (fun opposite => r96 opposite a14 v47)
    let v53 : Eq (f 132) Bool.true := yes (fun opposite => r118 v27 v52 opposite v19 v43 v48 v16 v8 v20 v31 v6 v49 a2 v26 v39 v50 v45)
    let v54 : Eq (f 143) Bool.false := no (fun opposite => r27 v53 opposite v46)
    let v55 : Eq (f 155) Bool.true := yes (fun opposite => r110 v34 v54 v38 v36 opposite v18 v23 v21 v24 v22 a12 v41 v40 v28 v25 v7 a21)
    let v56 : Eq (f 221) Bool.false := no (fun opposite => r65 v55 a22 opposite)
    let v57 : Eq (f 223) Bool.false := no (fun opposite => r71 v55 a14 opposite)
    let v58 : Eq (f 245) Bool.true := yes (fun opposite => r113 v17 v21 v15 a12 v29 v28 v30 a21 a7 a20 v56 v32 v2 v4 opposite v51 v9)
    let v59 : Eq (f 217) Bool.true := yes (fun opposite => r109 v6 v5 a8 a20 v3 opposite v1 a9 v12 v56 v49 v57 a10 v10 v33 v32 a5)
    r59 a14 v59 v58
  let r136 : C136 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let v0 : Eq (f 277) Bool.false := no (fun opposite => r133 opposite)
    let v1 : Eq (f 244) Bool.false := no (fun opposite => r124 opposite a0)
    let v2 : Eq (f 249) Bool.false := no (fun opposite => r3 a3 a1 opposite)
    let v3 : Eq (f 216) Bool.false := no (fun opposite => r127 opposite a3)
    let v4 : Eq (f 264) Bool.false := no (fun opposite => r38 a4 a3 opposite)
    let v5 : Eq (f 212) Bool.false := no (fun opposite => r41 opposite a4 a1)
    let v6 : Eq (f 199) Bool.false := no (fun opposite => r63 opposite a4 a0)
    let v7 : Eq (f 182) Bool.false := no (fun opposite => r128 opposite a4)
    let v8 : Eq (f 260) Bool.false := no (fun opposite => r4 a7 opposite a0)
    let v9 : Eq (f 240) Bool.false := no (fun opposite => r125 opposite a7)
    let v10 : Eq (f 224) Bool.false := no (fun opposite => r73 a8 opposite a7)
    let v11 : Eq (f 225) Bool.false := no (fun opposite => r75 a8 opposite a0)
    let v12 : Eq (f 148) Bool.false := no (fun opposite => r81 opposite a8 a4)
    let v13 : Eq (f 131) Bool.false := no (fun opposite => r91 opposite a8 a3)
    let v14 : Eq (f 117) Bool.false := no (fun opposite => r100 opposite a8 a0)
    let v15 : Eq (f 220) Bool.false := no (fun opposite => r26 a9 opposite a4)
    let v16 : Eq (f 229) Bool.false := no (fun opposite => r45 a9 opposite a1)
    let v17 : Eq (f 190) Bool.false := no (fun opposite => r47 opposite a9 a4)
    let v18 : Eq (f 250) Bool.false := no (fun opposite => r48 a9 a4 opposite)
    let v19 : Eq (f 168) Bool.false := no (fun opposite => r49 opposite a8 a9)
    let v20 : Eq (f 173) Bool.false := no (fun opposite => r77 opposite a9 a3)
    let v21 : Eq (f 172) Bool.false := no (fun opposite => r80 opposite a9 a1)
    let v22 : Eq (f 161) Bool.false := no (fun opposite => r87 opposite a9 a7)
    let v23 : Eq (f 159) Bool.false := no (fun opposite => r88 opposite a9 a0)
    let v24 : Eq (f 142) Bool.false := no (fun opposite => r130 opposite a9)
    let v25 : Eq (f 209) Bool.false := no (fun opposite => r2 opposite a9 a10)
    let v26 : Eq (f 200) Bool.false := no (fun opposite => r28 a8 opposite a10)
    let v27 : Eq (f 192) Bool.false := no (fun opposite => r44 opposite a10 a4)
    let v28 : Eq (f 167) Bool.false := no (fun opposite => r53 opposite a8 a10)
    let v29 : Eq (f 175) Bool.false := no (fun opposite => r74 opposite a10 a3)
    let v30 : Eq (f 174) Bool.false := no (fun opposite => r78 opposite a10 a1)
    let v31 : Eq (f 163) Bool.false := no (fun opposite => r86 opposite a10 a7)
    let v32 : Eq (f 144) Bool.false := no (fun opposite => r129 opposite a10)
    let v33 : Eq (f 171) Bool.false := no (fun opposite => r21 opposite a11 a8)
    let v34 : Eq (f 198) Bool.false := no (fun opposite => r22 a11 a8 opposite)
    let v35 : Eq (f 195) Bool.false := no (fun opposite => r33 a11 opposite a9)
    let v36 : Eq (f 205) Bool.false := no (fun opposite => r58 a11 opposite a4)
    let v37 : Eq (f 150) Bool.false := no (fun opposite => r60 opposite a11 a9)
    let v38 : Eq (f 149) Bool.false := no (fun opposite => r61 opposite a11 a10)
    let v39 : Eq (f 242) Bool.false := no (fun opposite => r62 a11 a10 opposite)
    let v40 : Eq (f 214) Bool.false := no (fun opposite => r72 a11 opposite a1)
    let v41 : Eq (f 113) Bool.false := no (fun opposite => r95 opposite a11 a3)
    let v42 : Eq (f 112) Bool.false := no (fun opposite => r97 opposite a11 a1)
    let v43 : Eq (f 99) Bool.false := no (fun opposite => r103 opposite a11 a0)
    let v44 : Eq (f 82) Bool.false := no (fun opposite => r132 opposite a11)
    let v45 : Eq (f 191) Bool.false := no (fun opposite => r6 a8 opposite a12)
    let v46 : Eq (f 185) Bool.false := no (fun opposite => r12 opposite a8 a12)
    let v47 : Eq (f 202) Bool.false := no (fun opposite => r23 a12 opposite a10)
    let v48 : Eq (f 206) Bool.false := no (fun opposite => r30 a11 a12 opposite)
    let v49 : Eq (f 176) Bool.false := no (fun opposite => r35 opposite a12 a9)
    let v50 : Eq (f 227) Bool.false := no (fun opposite => r36 a12 a9 opposite)
    let v51 : Eq (f 226) Bool.false := no (fun opposite => r66 a12 opposite a7)
    let v52 : Eq (f 139) Bool.false := no (fun opposite => r89 opposite a12 a3)
    let v53 : Eq (f 138) Bool.false := no (fun opposite => r90 opposite a12 a1)
    let v54 : Eq (f 125) Bool.false := no (fun opposite => r98 opposite a12 a0)
    let v55 : Eq (f 108) Bool.false := no (fun opposite => r131 opposite a12)
    let v56 : Eq (f 160) Bool.false := no (fun opposite => r25 opposite a13 a11)
    let v57 : Eq (f 151) Bool.false := no (fun opposite => r42 opposite a13 a8)
    let v58 : Eq (f 208) Bool.false := no (fun opposite => r43 a13 a8 opposite)
    let v59 : Eq (f 147) Bool.false := no (fun opposite => r56 opposite a13 a12)
    let v60 : Eq (f 252) Bool.false := no (fun opposite => r82 a13 a10 opposite)
    let v61 : Eq (f 110) Bool.false := no (fun opposite => r93 opposite a13 a4)
    let v62 : Eq (f 187) Bool.false := no (fun opposite => r1 opposite a15 a8)
    let v63 : Eq (f 184) Bool.false := no (fun opposite => r11 a11 opposite a15)
    let v64 : Eq (f 183) Bool.false := no (fun opposite => r14 opposite a15 a12)
    let v65 : Eq (f 196) Bool.false := no (fun opposite => r19 a11 a15 opposite)
    let v66 : Eq (f 179) Bool.false := no (fun opposite => r20 a13 opposite a15)
    let v67 : Eq (f 152) Bool.false := no (fun opposite => r40 opposite a13 a15)
    let v68 : Eq (f 166) Bool.false := no (fun opposite => r52 opposite a15 a9)
    let v69 : Eq (f 232) Bool.false := no (fun opposite => r54 a15 a9 opposite)
    let v70 : Eq (f 272) Bool.false := no (fun opposite => r83 a15 a4 opposite)
    let v71 : Eq (f 128) Bool.false := no (fun opposite => r94 opposite a15 a1)
    let v72 : Eq (f 178) Bool.false := no (fun opposite => r134 a0 a1 v69 a2 a3 a4 a5 v25 v10 a7 v66 v63 a8 a9 a10 a11 a12 a13 a14 a15 opposite)
    let v73 : Eq (f 154) Bool.true := yes (fun opposite => r111 v24 v12 opposite v56 v68 v21 v72 v63 v17 v65 v47 v58 v40 v15 v51 v69 a2)
    let v74 : Eq (f 256) Bool.true := yes (fun opposite => r112 v56 v68 v21 v72 v63 v17 v65 v47 v58 v40 v15 v51 v69 a2 v1 v18 opposite)
    let v75 : Eq (f 162) Bool.false := no (fun opposite => r17 v73 opposite a13)
    let v76 : Eq (f 186) Bool.false := no (fun opposite => r34 v73 a13 opposite)
    let v77 : Eq (f 120) Bool.false := no (fun opposite => r68 opposite v73 a15)
    let v78 : Eq (f 222) Bool.false := no (fun opposite => r70 v73 a15 opposite)
    let v79 : Eq (f 60) Bool.false := no (fun opposite => r106 opposite v73 a1)
    let v80 : Eq (f 47) Bool.false := no (fun opposite => r108 opposite v73 a0)
    let v81 : Eq (f 262) Bool.false := no (fun opposite => r8 v74 a7 opposite)
    let v82 : Eq (f 251) Bool.false := no (fun opposite => r15 opposite v74 a0)
    let v83 : Eq (f 164) Bool.false := no (fun opposite => r84 opposite a9 v74)
    let v84 : Eq (f 122) Bool.false := no (fun opposite => r96 opposite a8 v74)
    let v85 : Eq (f 104) Bool.false := no (fun opposite => r101 opposite a11 v74)
    let v86 : Eq (f 84) Bool.false := no (fun opposite => r105 opposite a13 v74)
    let v87 : Eq (f 136) Bool.true := yes (fun opposite => r115 v42 v77 v71 opposite v32 v67 v56 v19 v49 v63 v27 v26 v58 v3 v10 v69 v9)
    let v88 : Eq (f 132) Bool.true := yes (fun opposite => r118 v42 v84 opposite v24 v67 v75 v21 v7 v27 v47 v5 v78 v69 v39 v60 v81 v70)
    let v89 : Eq (f 118) Bool.false := no (fun opposite => r39 opposite v87 v73)
    let v90 : Eq (f 158) Bool.false := no (fun opposite => r51 v87 opposite a11)
    let v91 : Eq (f 102) Bool.false := no (fun opposite => r67 opposite v87 a13)
    let v92 : Eq (f 134) Bool.false := no (fun opposite => r5 v88 opposite v87)
    let v93 : Eq (f 140) Bool.false := no (fun opposite => r10 v88 v87 opposite)
    let v94 : Eq (f 143) Bool.false := no (fun opposite => r27 v88 opposite v73)
    let v95 : Eq (f 94) Bool.false := no (fun opposite => r79 opposite v88 a13)
    let v96 : Eq (f 228) Bool.false := no (fun opposite => r85 v88 a11 opposite)
    let v97 : Eq (f 34) Bool.false := no (fun opposite => r107 opposite v88 a4)
    let v98 : Eq (f 155) Bool.true := yes (fun opposite => r110 v52 v94 v59 v57 opposite v23 v31 v28 v33 v29 v66 v64 v62 v45 v35 v6 a14)
    let v99 : Eq (f 126) Bool.true := yes (fun opposite => r114 v95 v91 v61 v89 opposite v92 v24 v37 v90 v68 v30 v7 v17 v34 v48 v40 v78)
    let v100 : Eq (f 215) Bool.true := yes (fun opposite => r135 a0 a1 v69 a2 a3 v96 a4 v25 v40 a6 v10 a7 v66 v63 a8 a9 a10 a11 a12 a13 opposite a14 a15 v72)
    let v101 : Eq (f 221) Bool.false := no (fun opposite => r65 v98 a15 opposite)
    let v102 : Eq (f 121) Bool.false := no (fun opposite => r69 opposite v98 a8)
    let v103 : Eq (f 95) Bool.false := no (fun opposite => r92 opposite v98 v100)
    let v104 : Eq (f 106) Bool.true := yes (fun opposite => r119 v86 v103 opposite v14 v71 v52 v37 v22 v21 v64 a5 v36 v3 v50 a2 v2 v8)
    let v105 : Eq (f 69) Bool.true := yes (fun opposite => r123 opposite v44 v103 v55 v102 v92 v59 v56 v20 v76 v6 v5 v11 a2 v82 v4 v0)
    let v106 : Eq (f 86) Bool.false := no (fun opposite => r46 opposite v104 v99)
    let v107 : Eq (f 177) Bool.false := no (fun opposite => r99 v104 opposite a1)
    let v108 : Eq (f 77) Bool.true := yes (fun opposite => r116 opposite v106 v103 v85 v41 v84 v13 v93 v38 v90 v28 v49 v46 a5 a14 v5 v101)
    let v109 : Eq (f 73) Bool.true := yes (fun opposite => r122 v97 v80 v79 opposite v106 v43 v42 v54 v53 v57 v83 v107 v17 a14 v3 v16 v39)
    r9 v105 v109 v108
  r136

end W117Case758
#print axioms W117Case758.historical
