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

namespace W117Case552


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 154) Bool.true → Eq (f 155) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 237) Bool.true → Eq (f 238) Bool.true → Eq (f 239) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 156) Bool.true → Eq (f 158) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 158) Bool.true → Eq (f 161) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 222) Bool.true → Eq (f 225) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 242) Bool.true → Eq (f 245) Bool.true → Eq (f 248) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 162) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 238) Bool.true → Eq (f 242) Bool.true → Eq (f 246) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 154) Bool.true → Eq (f 159) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 159) Bool.true → Eq (f 164) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 224) Bool.true → Eq (f 229) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 238) Bool.true → Eq (f 243) Bool.true → Eq (f 248) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 236) Bool.true → Eq (f 242) Bool.true → Eq (f 248) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 242) Bool.true → Eq (f 248) Bool.true → Eq (f 254) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 176) Bool.true → Eq (f 183) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 167) Bool.true → Eq (f 176) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 204) Bool.true → Eq (f 213) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 224) Bool.true → Eq (f 233) Bool.true → Eq (f 242) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 164) Bool.true → Eq (f 174) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 228) Bool.true → Eq (f 238) Bool.true → Eq (f 248) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 238) Bool.true → Eq (f 248) Bool.true → Eq (f 258) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 165) Bool.true → Eq (f 176) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 239) Bool.true → Eq (f 250) Bool.true → Eq (f 261) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 207) Bool.true → Eq (f 219) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 224) Bool.true → Eq (f 238) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 224) Bool.true → Eq (f 238) Bool.true → Eq (f 252) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 192) Bool.true → Eq (f 208) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 137) Bool.true → Eq (f 154) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 205) Bool.true → Eq (f 222) Bool.true → Eq (f 239) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 140) Bool.true → Eq (f 158) Bool.true → Eq (f 176) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 176) Bool.true → Eq (f 194) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 176) Bool.true → Eq (f 195) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 200) Bool.true → Eq (f 219) Bool.true → Eq (f 238) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 238) Bool.true → Eq (f 257) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 202) Bool.true → Eq (f 222) Bool.true → Eq (f 242) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 239) Bool.true → Eq (f 259) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 132) Bool.true → Eq (f 154) Bool.true → Eq (f 176) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 217) Bool.true → Eq (f 239) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 196) Bool.true → Eq (f 219) Bool.true → Eq (f 242) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 215) Bool.true → Eq (f 238) Bool.true → Eq (f 261) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 178) Bool.true → Eq (f 202) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 224) Bool.true → Eq (f 248) Bool.true → Eq (f 272) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 183) Bool.true → Eq (f 208) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 192) Bool.true → Eq (f 217) Bool.true → Eq (f 242) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 168) Bool.true → Eq (f 195) Bool.true → Eq (f 222) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 192) Bool.true → Eq (f 220) Bool.true → Eq (f 248) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 166) Bool.true → Eq (f 195) Bool.true → Eq (f 224) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 190) Bool.true → Eq (f 219) Bool.true → Eq (f 248) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 178) Bool.true → Eq (f 208) Bool.true → Eq (f 238) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 209) Bool.true → Eq (f 242) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 154) Bool.true → Eq (f 188) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 189) Bool.true → Eq (f 224) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 204) Bool.true → Eq (f 239) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 147) Bool.true → Eq (f 183) Bool.true → Eq (f 219) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 212) Bool.true → Eq (f 248) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 118) Bool.true → Eq (f 155) Bool.true → Eq (f 192) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 121) Bool.true → Eq (f 158) Bool.true → Eq (f 195) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 224) Bool.true → Eq (f 261) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 116) Bool.true → Eq (f 154) Bool.true → Eq (f 192) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 192) Bool.true → Eq (f 230) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 222) Bool.true → Eq (f 261) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 113) Bool.true → Eq (f 154) Bool.true → Eq (f 195) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 161) Bool.true → Eq (f 202) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 177) Bool.true → Eq (f 219) Bool.true → Eq (f 261) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 152) Bool.true → Eq (f 195) Bool.true → Eq (f 238) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 76) Bool.true → Eq (f 120) Bool.true → Eq (f 164) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 203) Bool.true → Eq (f 248) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 146) Bool.true → Eq (f 192) Bool.true → Eq (f 238) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 148) Bool.true → Eq (f 195) Bool.true → Eq (f 242) Bool.true → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 201) Bool.true → Eq (f 248) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 128) Bool.true → Eq (f 176) Bool.true → Eq (f 224) Bool.true → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 105) Bool.true → Eq (f 155) Bool.true → Eq (f 205) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 172) Bool.true → Eq (f 224) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 142) Bool.true → Eq (f 195) Bool.true → Eq (f 248) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 103) Bool.true → Eq (f 158) Bool.true → Eq (f 213) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 64) Bool.true → Eq (f 120) Bool.true → Eq (f 176) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 147) Bool.true → Eq (f 204) Bool.true → Eq (f 261) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 179) Bool.true → Eq (f 238) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 143) Bool.true → Eq (f 202) Bool.true → Eq (f 261) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 97) Bool.true → Eq (f 158) Bool.true → Eq (f 219) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 181) Bool.true → Eq (f 242) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 120) Bool.true → Eq (f 184) Bool.true → Eq (f 248) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 89) Bool.true → Eq (f 154) Bool.true → Eq (f 219) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 129) Bool.true → Eq (f 195) Bool.true → Eq (f 261) Bool.true → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 48) Bool.true → Eq (f 120) Bool.true → Eq (f 192) Bool.true → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 104) Bool.true → Eq (f 176) Bool.true → Eq (f 248) Bool.true → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 90) Bool.true → Eq (f 164) Bool.true → Eq (f 238) Bool.true → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 105) Bool.true → Eq (f 183) Bool.true → Eq (f 261) Bool.true → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 77) Bool.true → Eq (f 158) Bool.true → Eq (f 239) Bool.true → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 62) Bool.true → Eq (f 155) Bool.true → Eq (f 248) Bool.true → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 177) Bool.false → Eq (f 178) Bool.false → Eq (f 179) Bool.false → Eq (f 180) Bool.false → Eq (f 181) Bool.false → Eq (f 182) Bool.false → Eq (f 183) Bool.false → Eq (f 184) Bool.false → Eq (f 185) Bool.false → Eq (f 186) Bool.false → Eq (f 187) Bool.false → Eq (f 188) Bool.false → Eq (f 189) Bool.false → Eq (f 190) Bool.false → Eq (f 191) Bool.false → Eq (f 192) Bool.false → Eq (f 193) Bool.false → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 180) Bool.false → Eq (f 182) Bool.false → Eq (f 184) Bool.false → Eq (f 186) Bool.false → Eq (f 188) Bool.false → Eq (f 190) Bool.false → Eq (f 192) Bool.false → Eq (f 194) Bool.false → Eq (f 196) Bool.false → Eq (f 198) Bool.false → Eq (f 200) Bool.false → Eq (f 202) Bool.false → Eq (f 204) Bool.false → Eq (f 206) Bool.false → Eq (f 208) Bool.false → Eq (f 210) Bool.false → Eq (f 212) Bool.false → False
abbrev C93 (f : Nat → Bool) : Prop := Eq (f 179) Bool.false → Eq (f 182) Bool.false → Eq (f 185) Bool.false → Eq (f 188) Bool.false → Eq (f 191) Bool.false → Eq (f 194) Bool.false → Eq (f 197) Bool.false → Eq (f 200) Bool.false → Eq (f 203) Bool.false → Eq (f 206) Bool.false → Eq (f 209) Bool.false → Eq (f 212) Bool.false → Eq (f 215) Bool.false → Eq (f 218) Bool.false → Eq (f 221) Bool.false → Eq (f 224) Bool.false → Eq (f 227) Bool.false → False
abbrev C94 (f : Nat → Bool) : Prop := Eq (f 153) Bool.false → Eq (f 157) Bool.false → Eq (f 161) Bool.false → Eq (f 165) Bool.false → Eq (f 169) Bool.false → Eq (f 173) Bool.false → Eq (f 177) Bool.false → Eq (f 181) Bool.false → Eq (f 185) Bool.false → Eq (f 189) Bool.false → Eq (f 193) Bool.false → Eq (f 197) Bool.false → Eq (f 201) Bool.false → Eq (f 205) Bool.false → Eq (f 209) Bool.false → Eq (f 213) Bool.false → Eq (f 217) Bool.false → False
abbrev C95 (f : Nat → Bool) : Prop := Eq (f 173) Bool.false → Eq (f 177) Bool.false → Eq (f 181) Bool.false → Eq (f 185) Bool.false → Eq (f 189) Bool.false → Eq (f 193) Bool.false → Eq (f 197) Bool.false → Eq (f 201) Bool.false → Eq (f 205) Bool.false → Eq (f 209) Bool.false → Eq (f 213) Bool.false → Eq (f 217) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 233) Bool.false → Eq (f 237) Bool.false → False
abbrev C96 (f : Nat → Bool) : Prop := Eq (f 132) Bool.false → Eq (f 137) Bool.false → Eq (f 142) Bool.false → Eq (f 147) Bool.false → Eq (f 152) Bool.false → Eq (f 157) Bool.false → Eq (f 162) Bool.false → Eq (f 167) Bool.false → Eq (f 172) Bool.false → Eq (f 177) Bool.false → Eq (f 182) Bool.false → Eq (f 187) Bool.false → Eq (f 192) Bool.false → Eq (f 197) Bool.false → Eq (f 202) Bool.false → Eq (f 207) Bool.false → Eq (f 212) Bool.false → False
abbrev C97 (f : Nat → Bool) : Prop := Eq (f 137) Bool.false → Eq (f 143) Bool.false → Eq (f 149) Bool.false → Eq (f 155) Bool.false → Eq (f 161) Bool.false → Eq (f 167) Bool.false → Eq (f 173) Bool.false → Eq (f 179) Bool.false → Eq (f 185) Bool.false → Eq (f 191) Bool.false → Eq (f 197) Bool.false → Eq (f 203) Bool.false → Eq (f 209) Bool.false → Eq (f 215) Bool.false → Eq (f 221) Bool.false → Eq (f 227) Bool.false → Eq (f 233) Bool.false → False
abbrev C98 (f : Nat → Bool) : Prop := Eq (f 167) Bool.false → Eq (f 173) Bool.false → Eq (f 179) Bool.false → Eq (f 185) Bool.false → Eq (f 191) Bool.false → Eq (f 197) Bool.false → Eq (f 203) Bool.false → Eq (f 209) Bool.false → Eq (f 215) Bool.false → Eq (f 221) Bool.false → Eq (f 227) Bool.false → Eq (f 233) Bool.false → Eq (f 239) Bool.false → Eq (f 245) Bool.false → Eq (f 251) Bool.false → Eq (f 257) Bool.false → Eq (f 263) Bool.false → False
abbrev C99 (f : Nat → Bool) : Prop := Eq (f 145) Bool.false → Eq (f 152) Bool.false → Eq (f 159) Bool.false → Eq (f 166) Bool.false → Eq (f 173) Bool.false → Eq (f 180) Bool.false → Eq (f 187) Bool.false → Eq (f 194) Bool.false → Eq (f 201) Bool.false → Eq (f 208) Bool.false → Eq (f 215) Bool.false → Eq (f 222) Bool.false → Eq (f 229) Bool.false → Eq (f 236) Bool.false → Eq (f 243) Bool.false → Eq (f 250) Bool.false → Eq (f 257) Bool.false → False
abbrev C100 (f : Nat → Bool) : Prop := Eq (f 89) Bool.false → Eq (f 97) Bool.false → Eq (f 105) Bool.false → Eq (f 113) Bool.false → Eq (f 121) Bool.false → Eq (f 129) Bool.false → Eq (f 137) Bool.false → Eq (f 145) Bool.false → Eq (f 153) Bool.false → Eq (f 161) Bool.false → Eq (f 169) Bool.false → Eq (f 177) Bool.false → Eq (f 185) Bool.false → Eq (f 193) Bool.false → Eq (f 201) Bool.false → Eq (f 209) Bool.false → Eq (f 217) Bool.false → False
abbrev C101 (f : Nat → Bool) : Prop := Eq (f 132) Bool.false → Eq (f 140) Bool.false → Eq (f 148) Bool.false → Eq (f 156) Bool.false → Eq (f 164) Bool.false → Eq (f 172) Bool.false → Eq (f 180) Bool.false → Eq (f 188) Bool.false → Eq (f 196) Bool.false → Eq (f 204) Bool.false → Eq (f 212) Bool.false → Eq (f 220) Bool.false → Eq (f 228) Bool.false → Eq (f 236) Bool.false → Eq (f 244) Bool.false → Eq (f 252) Bool.false → Eq (f 260) Bool.false → False
abbrev C102 (f : Nat → Bool) : Prop := Eq (f 128) Bool.false → Eq (f 137) Bool.false → Eq (f 146) Bool.false → Eq (f 155) Bool.false → Eq (f 164) Bool.false → Eq (f 173) Bool.false → Eq (f 182) Bool.false → Eq (f 191) Bool.false → Eq (f 200) Bool.false → Eq (f 209) Bool.false → Eq (f 218) Bool.false → Eq (f 227) Bool.false → Eq (f 236) Bool.false → Eq (f 245) Bool.false → Eq (f 254) Bool.false → Eq (f 263) Bool.false → Eq (f 272) Bool.false → False
abbrev C103 (f : Nat → Bool) : Prop := Eq (f 64) Bool.false → Eq (f 77) Bool.false → Eq (f 90) Bool.false → Eq (f 103) Bool.false → Eq (f 116) Bool.false → Eq (f 129) Bool.false → Eq (f 142) Bool.false → Eq (f 155) Bool.false → Eq (f 168) Bool.false → Eq (f 181) Bool.false → Eq (f 194) Bool.false → Eq (f 207) Bool.false → Eq (f 220) Bool.false → Eq (f 233) Bool.false → Eq (f 246) Bool.false → Eq (f 259) Bool.false → Eq (f 272) Bool.false → False
abbrev C104 (f : Nat → Bool) : Prop := Eq (f 48) Bool.false → Eq (f 62) Bool.false → Eq (f 76) Bool.false → Eq (f 90) Bool.false → Eq (f 104) Bool.false → Eq (f 118) Bool.false → Eq (f 132) Bool.false → Eq (f 146) Bool.false → Eq (f 160) Bool.false → Eq (f 174) Bool.false → Eq (f 188) Bool.false → Eq (f 202) Bool.false → Eq (f 216) Bool.false → Eq (f 230) Bool.false → Eq (f 244) Bool.false → Eq (f 258) Bool.false → Eq (f 272) Bool.false → False
abbrev C105 (f : Nat → Bool) : Prop := Eq (f 248) Bool.true → Eq (f 263) Bool.true → False
abbrev C106 (f : Nat → Bool) : Prop := Eq (f 244) Bool.true → Eq (f 261) Bool.true → False
abbrev C107 (f : Nat → Bool) : Prop := Eq (f 242) Bool.true → Eq (f 260) Bool.true → False
abbrev C108 (f : Nat → Bool) : Prop := Eq (f 224) Bool.true → Eq (f 251) Bool.true → False
abbrev C109 (f : Nat → Bool) : Prop := Eq (f 218) Bool.true → Eq (f 248) Bool.true → False
abbrev C110 (f : Nat → Bool) : Prop := Eq (f 206) Bool.true → Eq (f 242) Bool.true → False
abbrev C111 (f : Nat → Bool) : Prop := Eq (f 198) Bool.true → Eq (f 238) Bool.true → False
abbrev C112 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 227) Bool.true → False
abbrev C113 (f : Nat → Bool) : Prop := Eq (f 160) Bool.true → Eq (f 219) Bool.true → False
abbrev C114 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 216) Bool.true → False
abbrev C115 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 224) Bool.true → Eq (f 192) Bool.true → Eq (f 164) Bool.true → False
abbrev C116 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 165) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 172) Bool.false → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 182) Bool.false → Eq (f 224) Bool.true → Eq (f 192) Bool.true → Eq (f 164) Bool.false → False
abbrev C117 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 224) Bool.true → Eq (f 192) Bool.true → Eq (f 165) Bool.false → Eq (f 172) Bool.false → Eq (f 182) Bool.false → False
abbrev C118 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 172) Bool.false → Eq (f 186) Bool.false → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 178) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 182) Bool.false → Eq (f 224) Bool.true → Eq (f 192) Bool.false → False
abbrev C119 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.false → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 224) Bool.true → Eq (f 165) Bool.false → Eq (f 172) Bool.false → Eq (f 182) Bool.false → Eq (f 186) Bool.false → Eq (f 178) Bool.false → False
abbrev C120 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.true → Eq (f 219) Bool.true → Eq (f 180) Bool.false → Eq (f 185) Bool.false → Eq (f 195) Bool.true → Eq (f 145) Bool.false → Eq (f 120) Bool.true → Eq (f 186) Bool.false → Eq (f 193) Bool.false → Eq (f 221) Bool.false → Eq (f 242) Bool.true → Eq (f 173) Bool.false → Eq (f 176) Bool.true → Eq (f 154) Bool.true → Eq (f 158) Bool.true → Eq (f 197) Bool.false → Eq (f 191) Bool.false → Eq (f 182) Bool.false → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C120 f :=
  let r1 : C1 f := m.red 153 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 237 1 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 154 2 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 155 3 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 219 3 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 242 3 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 154 4 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 238 4 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 149 5 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 154 5 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 219 5 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 238 5 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 236 6 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 242 6 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 169 7 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 158 9 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 195 9 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 224 9 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 154 10 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 228 10 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 238 10 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 154 11 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 239 11 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 195 12 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 210 14 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 224 14 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 176 16 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 120 17 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 205 17 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 140 18 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 158 18 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 157 19 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 200 19 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 219 19 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 202 20 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 219 20 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 132 22 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 195 22 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 196 23 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 215 23 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 154 24 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 224 24 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 158 25 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 192 25 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 168 27 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 192 28 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 166 29 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 190 29 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 178 30 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 176 33 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 120 34 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 154 35 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 169 35 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 147 36 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 176 36 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 118 37 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 121 37 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 187 37 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 116 38 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 154 38 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 183 39 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 113 41 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 120 41 (Eq.refl Bool.true)
  let r64 : C64 f := m.red 177 42 (Eq.refl Bool.true)
  let r65 : C65 f := m.red 152 43 (Eq.refl Bool.true)
  let r66 : C66 f := m.red 76 44 (Eq.refl Bool.true)
  let r67 : C67 f := m.red 158 45 (Eq.refl Bool.true)
  let r68 : C68 f := m.red 146 46 (Eq.refl Bool.true)
  let r69 : C69 f := m.red 148 47 (Eq.refl Bool.true)
  let r70 : C70 f := m.red 154 47 (Eq.refl Bool.true)
  let r71 : C71 f := m.red 128 48 (Eq.refl Bool.true)
  let r72 : C72 f := m.red 105 50 (Eq.refl Bool.true)
  let r73 : C73 f := m.red 120 52 (Eq.refl Bool.true)
  let r74 : C74 f := m.red 142 53 (Eq.refl Bool.true)
  let r75 : C75 f := m.red 103 55 (Eq.refl Bool.true)
  let r76 : C76 f := m.red 64 56 (Eq.refl Bool.true)
  let r77 : C77 f := m.red 147 57 (Eq.refl Bool.true)
  let r78 : C78 f := m.red 120 59 (Eq.refl Bool.true)
  let r79 : C79 f := m.red 143 59 (Eq.refl Bool.true)
  let r80 : C80 f := m.red 97 61 (Eq.refl Bool.true)
  let r81 : C81 f := m.red 120 61 (Eq.refl Bool.true)
  let r82 : C82 f := m.red 120 64 (Eq.refl Bool.true)
  let r83 : C83 f := m.red 89 65 (Eq.refl Bool.true)
  let r84 : C84 f := m.red 129 66 (Eq.refl Bool.true)
  let r85 : C85 f := m.red 48 72 (Eq.refl Bool.true)
  let r86 : C86 f := m.red 104 72 (Eq.refl Bool.true)
  let r87 : C87 f := m.red 90 74 (Eq.refl Bool.true)
  let r88 : C88 f := m.red 105 78 (Eq.refl Bool.true)
  let r89 : C89 f := m.red 77 81 (Eq.refl Bool.true)
  let r90 : C90 f := m.red 62 93 (Eq.refl Bool.true)
  let r91 : C91 f := m.blue 177 1 (Eq.refl Bool.true)
  let r92 : C92 f := m.blue 180 2 (Eq.refl Bool.true)
  let r93 : C93 f := m.blue 179 3 (Eq.refl Bool.true)
  let r94 : C94 f := m.blue 153 4 (Eq.refl Bool.true)
  let r95 : C95 f := m.blue 173 4 (Eq.refl Bool.true)
  let r96 : C96 f := m.blue 132 5 (Eq.refl Bool.true)
  let r97 : C97 f := m.blue 137 6 (Eq.refl Bool.true)
  let r98 : C98 f := m.blue 167 6 (Eq.refl Bool.true)
  let r99 : C99 f := m.blue 145 7 (Eq.refl Bool.true)
  let r100 : C100 f := m.blue 89 8 (Eq.refl Bool.true)
  let r101 : C101 f := m.blue 132 8 (Eq.refl Bool.true)
  let r102 : C102 f := m.blue 128 9 (Eq.refl Bool.true)
  let r103 : C103 f := m.blue 64 13 (Eq.refl Bool.true)
  let r104 : C104 f := m.blue 48 14 (Eq.refl Bool.true)
  let r105 : C105 f := m.pair 15 (Eq.refl Bool.true)
  let r106 : C106 f := m.pair 17 (Eq.refl Bool.true)
  let r107 : C107 f := m.pair 18 (Eq.refl Bool.true)
  let r108 : C108 f := m.pair 27 (Eq.refl Bool.true)
  let r109 : C109 f := m.pair 30 (Eq.refl Bool.true)
  let r110 : C110 f := m.pair 36 (Eq.refl Bool.true)
  let r111 : C111 f := m.pair 40 (Eq.refl Bool.true)
  let r112 : C112 f := m.pair 51 (Eq.refl Bool.true)
  let r113 : C113 f := m.pair 59 (Eq.refl Bool.true)
  let r114 : C114 f := m.pair 62 (Eq.refl Bool.true)
  let r115 : C115 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r106 opposite a0)
    let v1 : Eq (f 263) Bool.false := no (fun opposite => r105 a1 opposite)
    let v2 : Eq (f 243) Bool.false := no (fun opposite => r12 a3 opposite a1)
    let v3 : Eq (f 258) Bool.false := no (fun opposite => r21 a3 a1 opposite)
    let v4 : Eq (f 215) Bool.false := no (fun opposite => r40 opposite a3 a0)
    let v5 : Eq (f 257) Bool.false := no (fun opposite => r34 a4 a3 opposite)
    let v6 : Eq (f 177) Bool.false := no (fun opposite => r64 opposite a4 a0)
    let v7 : Eq (f 160) Bool.false := no (fun opposite => r113 opposite a4)
    let v8 : Eq (f 207) Bool.false := no (fun opposite => r24 a7 opposite a4)
    let v9 : Eq (f 152) Bool.false := no (fun opposite => r65 opposite a7 a3)
    let v10 : Eq (f 142) Bool.false := no (fun opposite => r74 opposite a7 a1)
    let v11 : Eq (f 129) Bool.false := no (fun opposite => r84 opposite a7 a0)
    let v12 : Eq (f 179) Bool.false := no (fun opposite => r78 a9 opposite a3)
    let v13 : Eq (f 245) Bool.false := no (fun opposite => r6 a12 opposite a1)
    let v14 : Eq (f 246) Bool.false := no (fun opposite => r8 a3 a12 opposite)
    let v15 : Eq (f 236) Bool.false := no (fun opposite => r13 opposite a12 a1)
    let v16 : Eq (f 181) Bool.false := no (fun opposite => r81 a9 opposite a12)
    let v17 : Eq (f 209) Bool.false := no (fun opposite => r50 a14 opposite a12)
    let v18 : Eq (f 64) Bool.false := no (fun opposite => r76 opposite a9 a14)
    let v19 : Eq (f 104) Bool.false := no (fun opposite => r86 opposite a14 a1)
    let v20 : Eq (f 227) Bool.false := no (fun opposite => r112 a14 opposite)
    let v21 : Eq (f 132) Bool.false := no (fun opposite => r37 opposite a15 a14)
    let v22 : Eq (f 188) Bool.false := no (fun opposite => r51 a9 a15 opposite)
    let v23 : Eq (f 201) Bool.false := no (fun opposite => r70 a15 opposite a1)
    let v24 : Eq (f 216) Bool.false := no (fun opposite => r114 a15 opposite)
    let v25 : Eq (f 167) Bool.false := no (fun opposite => r16 a16 opposite a14)
    let v26 : Eq (f 194) Bool.false := no (fun opposite => r31 a16 a14 opposite)
    let v27 : Eq (f 203) Bool.false := no (fun opposite => r67 a16 opposite a1)
    let v28 : Eq (f 233) Bool.false := no (fun opposite => r18 a19 opposite a12)
    let v29 : Eq (f 272) Bool.false := no (fun opposite => r42 a19 a1 opposite)
    let v30 : Eq (f 166) Bool.false := no (fun opposite => r47 opposite a7 a19)
    let v31 : Eq (f 189) Bool.false := no (fun opposite => r52 a15 opposite a19)
    let v32 : Eq (f 187) Bool.false := no (fun opposite => r58 opposite a19 a0)
    let v33 : Eq (f 251) Bool.false := no (fun opposite => r108 a19 opposite)
    let v34 : Eq (f 208) Bool.false := no (fun opposite => r27 a14 a20 opposite)
    let v35 : Eq (f 217) Bool.false := no (fun opposite => r44 a20 opposite a12)
    let v36 : Eq (f 220) Bool.false := no (fun opposite => r46 a20 opposite a1)
    let v37 : Eq (f 116) Bool.false := no (fun opposite => r59 opposite a15 a20)
    let v38 : Eq (f 230) Bool.false := no (fun opposite => r60 a15 a20 opposite)
    let v39 : Eq (f 146) Bool.false := no (fun opposite => r68 opposite a20 a3)
    let v40 : Eq (f 48) Bool.false := no (fun opposite => r85 opposite a9 a20)
    let v41 : Eq (f 159) Bool.false := no (fun opposite => r10 a15 opposite a21)
    let v42 : Eq (f 174) Bool.false := no (fun opposite => r19 a15 a21 opposite)
    let v43 : Eq (f 76) Bool.false := no (fun opposite => r66 opposite a9 a21)
    let v44 : Eq (f 90) Bool.false := no (fun opposite => r87 opposite a21 a3)
    let v45 : Eq (f 239) Bool.true := yes (fun opposite => r98 v25 a13 v12 a6 a18 a17 v27 v17 v4 a11 v20 v28 opposite v13 v33 v5 v1)
    let v46 : Eq (f 237) Bool.false := no (fun opposite => r2 opposite a3 v45)
    let v47 : Eq (f 250) Bool.false := no (fun opposite => r23 v45 opposite a0)
    let v48 : Eq (f 259) Bool.false := no (fun opposite => r36 a4 v45 opposite)
    let v49 : Eq (f 77) Bool.false := no (fun opposite => r89 opposite a16 v45)
    let v50 : Eq (f 222) Bool.true := yes (fun opposite => r99 a8 v9 v41 v30 a13 a5 v32 v26 v23 v34 v4 opposite a2 v15 v2 v47 v5)
    let v51 : Eq (f 225) Bool.false := no (fun opposite => r5 a4 v50 opposite)
    let v52 : Eq (f 205) Bool.false := no (fun opposite => r29 opposite v50 v45)
    let v53 : Eq (f 202) Bool.false := no (fun opposite => r35 opposite v50 a12)
    let v54 : Eq (f 168) Bool.false := no (fun opposite => r45 opposite a7 v50)
    let v55 : Eq (f 213) Bool.true := yes (fun opposite => r95 a13 v6 v16 a6 v31 a10 a17 v23 v52 v17 opposite v35 a11 v51 a2 v28 v46)
    let v56 : Eq (f 103) Bool.false := no (fun opposite => r75 opposite a16 v55)
    let v57 : Eq (f 155) Bool.true := yes (fun opposite => r103 v18 v49 v44 v56 v37 v11 v10 opposite v54 v16 v26 v8 v36 v28 v14 v48 v29)
    let v58 : Eq (f 118) Bool.false := no (fun opposite => r56 opposite v57 a20)
    let v59 : Eq (f 62) Bool.false := no (fun opposite => r90 opposite v57 a1)
    r104 v40 v59 v43 v44 v19 v58 v21 v39 v7 v42 v22 v53 v24 v38 v0 v3 v29
  let r116 : C116 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r106 opposite a0)
    let v1 : Eq (f 263) Bool.false := no (fun opposite => r105 a1 opposite)
    let v2 : Eq (f 218) Bool.false := no (fun opposite => r109 opposite a1)
    let v3 : Eq (f 228) Bool.false := no (fun opposite => r20 opposite a2 a1)
    let v4 : Eq (f 215) Bool.false := no (fun opposite => r40 opposite a2 a0)
    let v5 : Eq (f 200) Bool.false := no (fun opposite => r33 opposite a3 a2)
    let v6 : Eq (f 257) Bool.false := no (fun opposite => r34 a3 a2 opposite)
    let v7 : Eq (f 177) Bool.false := no (fun opposite => r64 opposite a3 a0)
    let v8 : Eq (f 129) Bool.false := no (fun opposite => r84 opposite a7 a0)
    let v9 : Eq (f 179) Bool.false := no (fun opposite => r78 a9 opposite a2)
    let v10 : Eq (f 245) Bool.false := no (fun opposite => r6 a13 opposite a1)
    let v11 : Eq (f 236) Bool.false := no (fun opposite => r13 opposite a13 a1)
    let v12 : Eq (f 254) Bool.false := no (fun opposite => r14 a13 a1 opposite)
    let v13 : Eq (f 196) Bool.false := no (fun opposite => r39 opposite a3 a13)
    let v14 : Eq (f 148) Bool.false := no (fun opposite => r69 opposite a7 a13)
    let v15 : Eq (f 181) Bool.false := no (fun opposite => r81 a9 opposite a13)
    let v16 : Eq (f 260) Bool.false := no (fun opposite => r107 a13 opposite)
    let v17 : Eq (f 157) Bool.false := no (fun opposite => r32 opposite a15 a7)
    let v18 : Eq (f 209) Bool.false := no (fun opposite => r50 a15 opposite a13)
    let v19 : Eq (f 212) Bool.false := no (fun opposite => r55 a15 opposite a1)
    let v20 : Eq (f 227) Bool.false := no (fun opposite => r112 a15 opposite)
    let v21 : Eq (f 137) Bool.false := no (fun opposite => r28 a9 opposite a16)
    let v22 : Eq (f 132) Bool.false := no (fun opposite => r37 opposite a16 a15)
    let v23 : Eq (f 188) Bool.false := no (fun opposite => r51 a9 a16 opposite)
    let v24 : Eq (f 113) Bool.false := no (fun opposite => r62 opposite a16 a7)
    let v25 : Eq (f 201) Bool.false := no (fun opposite => r70 a16 opposite a1)
    let v26 : Eq (f 89) Bool.false := no (fun opposite => r83 opposite a16 a3)
    let v27 : Eq (f 156) Bool.false := no (fun opposite => r3 a16 opposite a17)
    let v28 : Eq (f 167) Bool.false := no (fun opposite => r16 a17 opposite a15)
    let v29 : Eq (f 140) Bool.false := no (fun opposite => r30 opposite a17 a15)
    let v30 : Eq (f 121) Bool.false := no (fun opposite => r57 opposite a17 a7)
    let v31 : Eq (f 203) Bool.false := no (fun opposite => r67 a17 opposite a1)
    let v32 : Eq (f 97) Bool.false := no (fun opposite => r80 opposite a17 a3)
    let v33 : Eq (f 233) Bool.false := no (fun opposite => r18 a21 opposite a13)
    let v34 : Eq (f 252) Bool.false := no (fun opposite => r26 a21 a2 opposite)
    let v35 : Eq (f 272) Bool.false := no (fun opposite => r42 a21 a1 opposite)
    let v36 : Eq (f 189) Bool.false := no (fun opposite => r52 a16 opposite a21)
    let v37 : Eq (f 128) Bool.false := no (fun opposite => r71 opposite a15 a21)
    let v38 : Eq (f 251) Bool.false := no (fun opposite => r108 a21 opposite)
    let v39 : Eq (f 217) Bool.false := no (fun opposite => r44 a22 opposite a13)
    let v40 : Eq (f 220) Bool.false := no (fun opposite => r46 a22 opposite a1)
    let v41 : Eq (f 146) Bool.false := no (fun opposite => r68 opposite a22 a2)
    let v42 : Eq (f 239) Bool.true := yes (fun opposite => r98 v28 a14 v9 a5 a19 a18 v31 v18 v4 a12 v20 v33 opposite v10 v38 v6 v1)
    let v43 : Eq (f 204) Bool.true := yes (fun opposite => r101 v22 v29 v14 v27 a23 a10 a4 v23 v13 opposite v19 v40 v3 v11 v0 v34 v16)
    let v44 : Eq (f 155) Bool.true := yes (fun opposite => r102 v37 v21 v41 opposite a23 a14 a20 a19 v5 v18 v2 v20 v11 v10 v12 v1 v35)
    let v45 : Eq (f 213) Bool.false := no (fun opposite => r17 a7 v43 opposite)
    let v46 : Eq (f 169) Bool.false := no (fun opposite => r53 opposite v43 v42)
    let v47 : Eq (f 153) Bool.false := no (fun opposite => r1 opposite a16 v44)
    let v48 : Eq (f 161) Bool.false := no (fun opposite => r4 v44 a17 opposite)
    let v49 : Eq (f 205) Bool.true := yes (fun opposite => r94 v47 v17 v48 a6 v46 a14 v7 v15 a5 v36 a11 a18 v25 opposite v18 v45 v39)
    let v50 : Eq (f 105) Bool.true := yes (fun opposite => r100 v26 v32 opposite v24 v30 v8 v21 a8 v47 v48 v46 v7 a5 a11 v25 v18 v39)
    r72 v50 v44 v49
  let r117 : C117 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 =>
    let v0 : Eq (f 164) Bool.false := no (fun opposite => r115 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 opposite)
    r116 a0 a1 a3 a4 a5 a6 a21 a7 a8 a9 a22 a10 a11 a12 a13 a14 a15 a16 a17 a18 a23 a19 a20 v0
  let r118 : C118 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 =>
    let v0 : Eq (f 263) Bool.false := no (fun opposite => r105 a1 opposite)
    let v1 : Eq (f 243) Bool.false := no (fun opposite => r12 a3 opposite a1)
    let v2 : Eq (f 215) Bool.false := no (fun opposite => r40 opposite a3 a0)
    let v3 : Eq (f 257) Bool.false := no (fun opposite => r34 a4 a3 opposite)
    let v4 : Eq (f 190) Bool.false := no (fun opposite => r48 opposite a4 a1)
    let v5 : Eq (f 177) Bool.false := no (fun opposite => r64 opposite a4 a0)
    let v6 : Eq (f 207) Bool.false := no (fun opposite => r24 a7 opposite a4)
    let v7 : Eq (f 152) Bool.false := no (fun opposite => r65 opposite a7 a3)
    let v8 : Eq (f 142) Bool.false := no (fun opposite => r74 opposite a7 a1)
    let v9 : Eq (f 129) Bool.false := no (fun opposite => r84 opposite a7 a0)
    let v10 : Eq (f 179) Bool.false := no (fun opposite => r78 a9 opposite a3)
    let v11 : Eq (f 184) Bool.false := no (fun opposite => r82 a9 opposite a1)
    let v12 : Eq (f 245) Bool.false := no (fun opposite => r6 a14 opposite a1)
    let v13 : Eq (f 236) Bool.false := no (fun opposite => r13 opposite a14 a1)
    let v14 : Eq (f 181) Bool.false := no (fun opposite => r81 a9 opposite a14)
    let v15 : Eq (f 157) Bool.false := no (fun opposite => r32 opposite a17 a7)
    let v16 : Eq (f 209) Bool.false := no (fun opposite => r50 a17 opposite a14)
    let v17 : Eq (f 212) Bool.false := no (fun opposite => r55 a17 opposite a1)
    let v18 : Eq (f 227) Bool.false := no (fun opposite => r112 a17 opposite)
    let v19 : Eq (f 137) Bool.false := no (fun opposite => r28 a9 opposite a18)
    let v20 : Eq (f 132) Bool.false := no (fun opposite => r37 opposite a18 a17)
    let v21 : Eq (f 188) Bool.false := no (fun opposite => r51 a9 a18 opposite)
    let v22 : Eq (f 113) Bool.false := no (fun opposite => r62 opposite a18 a7)
    let v23 : Eq (f 201) Bool.false := no (fun opposite => r70 a18 opposite a1)
    let v24 : Eq (f 89) Bool.false := no (fun opposite => r83 opposite a18 a4)
    let v25 : Eq (f 162) Bool.false := no (fun opposite => r7 a18 a19 opposite)
    let v26 : Eq (f 167) Bool.false := no (fun opposite => r16 a19 opposite a17)
    let v27 : Eq (f 194) Bool.false := no (fun opposite => r31 a19 a17 opposite)
    let v28 : Eq (f 121) Bool.false := no (fun opposite => r57 opposite a19 a7)
    let v29 : Eq (f 203) Bool.false := no (fun opposite => r67 a19 opposite a1)
    let v30 : Eq (f 97) Bool.false := no (fun opposite => r80 opposite a19 a4)
    let v31 : Eq (f 233) Bool.false := no (fun opposite => r18 a23 opposite a14)
    let v32 : Eq (f 166) Bool.false := no (fun opposite => r47 opposite a7 a23)
    let v33 : Eq (f 189) Bool.false := no (fun opposite => r52 a18 opposite a23)
    let v34 : Eq (f 187) Bool.false := no (fun opposite => r58 opposite a23 a0)
    let v35 : Eq (f 251) Bool.false := no (fun opposite => r108 a23 opposite)
    let v36 : Eq (f 183) Bool.true := yes (fun opposite => r91 v5 a16 v10 a5 v14 a22 opposite v11 a6 a11 v34 v21 v33 v4 a21 a24 a12)
    let v37 : Eq (f 239) Bool.true := yes (fun opposite => r98 v26 a15 v10 a6 a21 a20 v29 v16 v2 a13 v18 v31 opposite v12 v35 v3 v0)
    let v38 : Eq (f 169) Bool.false := no (fun opposite => r15 opposite a17 v36)
    let v39 : Eq (f 208) Bool.false := no (fun opposite => r43 a19 v36 opposite)
    let v40 : Eq (f 147) Bool.false := no (fun opposite => r54 opposite v36 a4)
    let v41 : Eq (f 222) Bool.false := no (fun opposite => r61 v36 opposite a0)
    let v42 : Eq (f 105) Bool.false := no (fun opposite => r88 opposite v36 a0)
    let v43 : Eq (f 250) Bool.false := no (fun opposite => r23 v37 opposite a0)
    let v44 : Eq (f 217) Bool.false := no (fun opposite => r38 a7 opposite v37)
    let v45 : Eq (f 202) Bool.true := yes (fun opposite => r96 v20 v19 v8 v40 v7 v15 v25 v26 a10 v5 a22 v34 a24 a20 opposite v6 v17)
    let v46 : Eq (f 159) Bool.true := yes (fun opposite => r99 a8 v7 opposite v32 a15 a5 v34 v27 v23 v39 v2 v41 a2 v13 v1 v43 v3)
    let v47 : Eq (f 161) Bool.false := no (fun opposite => r63 a9 opposite v45)
    let v48 : Eq (f 143) Bool.false := no (fun opposite => r79 opposite v45 a0)
    let v49 : Eq (f 149) Bool.false := no (fun opposite => r9 opposite a18 v46)
    let v50 : Eq (f 153) Bool.true := yes (fun opposite => r100 v24 v30 v42 v22 v28 v9 v19 a8 opposite v47 v38 v5 a6 a12 v23 v16 v44)
    let v51 : Eq (f 155) Bool.true := yes (fun opposite => r97 v19 v48 v49 opposite v47 v26 a15 v10 a6 a21 a20 v29 v16 v2 a13 v18 v31)
    r1 v50 a18 v51
  let r119 : C119 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 =>
    let v0 : Eq (f 192) Bool.false := no (fun opposite => r117 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite a20 a21 a22)
    r118 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a21 a23 a10 a11 a12 a13 a24 a14 a15 a16 a17 a18 a22 a19 v0
  let r120 : C120 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 218) Bool.false := no (fun opposite => r109 opposite a1)
    let v1 : Eq (f 215) Bool.false := no (fun opposite => r40 opposite a2 a0)
    let v2 : Eq (f 198) Bool.false := no (fun opposite => r111 opposite a2)
    let v3 : Eq (f 200) Bool.false := no (fun opposite => r33 opposite a3 a2)
    let v4 : Eq (f 190) Bool.false := no (fun opposite => r48 opposite a3 a1)
    let v5 : Eq (f 177) Bool.false := no (fun opposite => r64 opposite a3 a0)
    let v6 : Eq (f 207) Bool.false := no (fun opposite => r24 a6 opposite a3)
    let v7 : Eq (f 152) Bool.false := no (fun opposite => r65 opposite a6 a2)
    let v8 : Eq (f 142) Bool.false := no (fun opposite => r74 opposite a6 a1)
    let v9 : Eq (f 179) Bool.false := no (fun opposite => r78 a8 opposite a2)
    let v10 : Eq (f 184) Bool.false := no (fun opposite => r82 a8 opposite a1)
    let v11 : Eq (f 196) Bool.false := no (fun opposite => r39 opposite a3 a12)
    let v12 : Eq (f 206) Bool.false := no (fun opposite => r110 opposite a12)
    let v13 : Eq (f 157) Bool.false := no (fun opposite => r32 opposite a14 a6)
    let v14 : Eq (f 209) Bool.false := no (fun opposite => r50 a14 opposite a12)
    let v15 : Eq (f 212) Bool.false := no (fun opposite => r55 a14 opposite a1)
    let v16 : Eq (f 227) Bool.false := no (fun opposite => r112 a14 opposite)
    let v17 : Eq (f 165) Bool.false := no (fun opposite => r22 a15 opposite a14)
    let v18 : Eq (f 137) Bool.false := no (fun opposite => r28 a8 opposite a15)
    let v19 : Eq (f 132) Bool.false := no (fun opposite => r37 opposite a15 a14)
    let v20 : Eq (f 188) Bool.false := no (fun opposite => r51 a8 a15 opposite)
    let v21 : Eq (f 162) Bool.false := no (fun opposite => r7 a15 a16 opposite)
    let v22 : Eq (f 167) Bool.false := no (fun opposite => r16 a16 opposite a14)
    let v23 : Eq (f 194) Bool.false := no (fun opposite => r31 a16 a14 opposite)
    let v24 : Eq (f 203) Bool.false := no (fun opposite => r67 a16 opposite a1)
    let v25 : Eq (f 224) Bool.true := yes (fun opposite => r93 v9 a19 a5 v20 a18 v23 a17 v3 v24 v12 v14 v15 v1 v0 a11 opposite v16)
    let v26 : Eq (f 229) Bool.false := no (fun opposite => r11 a3 v25 opposite)
    let v27 : Eq (f 210) Bool.false := no (fun opposite => r25 opposite v25 a2)
    let v28 : Eq (f 187) Bool.false := no (fun opposite => r58 opposite v25 a0)
    let v29 : Eq (f 172) Bool.false := no (fun opposite => r73 a8 opposite v25)
    let v30 : Eq (f 192) Bool.false := no (fun opposite => r117 a0 a1 v26 a2 a3 a4 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 a16 a17 a18 v25 opposite v17 v29 a19)
    let v31 : Eq (f 178) Bool.true := yes (fun opposite => r119 a0 a1 v26 a2 a3 a4 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 a16 a17 a18 v25 v17 v29 a19 a9 opposite)
    let v32 : Eq (f 202) Bool.false := no (fun opposite => r41 a15 v31 opposite)
    let v33 : Eq (f 208) Bool.false := no (fun opposite => r49 v31 opposite a2)
    let v34 : Eq (f 147) Bool.true := yes (fun opposite => r96 v19 v18 v8 opposite v7 v13 v21 v22 v29 v5 a19 v28 v30 a17 v32 v6 v15)
    let v35 : Eq (f 204) Bool.true := yes (fun opposite => r92 a4 a19 v10 a9 v20 v4 v30 v23 v11 v2 v3 v32 opposite v12 v33 v27 v15)
    r77 v34 v35 a0
  r120

end W117Case552

#print axioms W117Case552.historical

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

namespace W117Case761


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 188) Bool.true → Eq (f 189) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 248) Bool.true → Eq (f 249) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 259) Bool.true → Eq (f 260) Bool.true → Eq (f 261) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 191) Bool.true → Eq (f 193) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 184) Bool.true → Eq (f 188) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 193) Bool.true → Eq (f 197) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 188) Bool.true → Eq (f 193) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 188) Bool.true → Eq (f 196) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 160) Bool.true → Eq (f 169) Bool.true → Eq (f 178) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 171) Bool.true → Eq (f 180) Bool.true → Eq (f 189) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 189) Bool.true → Eq (f 198) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 202) Bool.true → Eq (f 211) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 220) Bool.true → Eq (f 230) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 169) Bool.true → Eq (f 180) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 237) Bool.true → Eq (f 248) Bool.true → Eq (f 259) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 247) Bool.true → Eq (f 259) Bool.true → Eq (f 271) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 233) Bool.true → Eq (f 247) Bool.true → Eq (f 261) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 152) Bool.true → Eq (f 169) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 193) Bool.true → Eq (f 210) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 210) Bool.true → Eq (f 227) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 230) Bool.true → Eq (f 248) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 188) Bool.true → Eq (f 207) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 192) Bool.true → Eq (f 211) Bool.true → Eq (f 230) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 190) Bool.true → Eq (f 210) Bool.true → Eq (f 230) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 230) Bool.true → Eq (f 250) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 168) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 166) Bool.true → Eq (f 188) Bool.true → Eq (f 210) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 189) Bool.true → Eq (f 211) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 188) Bool.true → Eq (f 210) Bool.true → Eq (f 232) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 188) Bool.true → Eq (f 211) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 193) Bool.true → Eq (f 217) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 205) Bool.true → Eq (f 230) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 162) Bool.true → Eq (f 189) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 164) Bool.true → Eq (f 193) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 150) Bool.true → Eq (f 180) Bool.true → Eq (f 210) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 180) Bool.true → Eq (f 211) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 211) Bool.true → Eq (f 242) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 226) Bool.true → Eq (f 259) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 188) Bool.true → Eq (f 222) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 214) Bool.true → Eq (f 248) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 188) Bool.true → Eq (f 222) Bool.true → Eq (f 256) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 211) Bool.true → Eq (f 247) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 156) Bool.true → Eq (f 193) Bool.true → Eq (f 230) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 210) Bool.true → Eq (f 247) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 211) Bool.true → Eq (f 248) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 172) Bool.true → Eq (f 210) Bool.true → Eq (f 248) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 169) Bool.true → Eq (f 208) Bool.true → Eq (f 247) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 148) Bool.true → Eq (f 189) Bool.true → Eq (f 230) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 146) Bool.true → Eq (f 188) Bool.true → Eq (f 230) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 163) Bool.true → Eq (f 211) Bool.true → Eq (f 259) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 161) Bool.true → Eq (f 210) Bool.true → Eq (f 259) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 160) Bool.true → Eq (f 211) Bool.true → Eq (f 262) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 139) Bool.true → Eq (f 193) Bool.true → Eq (f 247) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 128) Bool.true → Eq (f 188) Bool.true → Eq (f 248) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 106) Bool.true → Eq (f 177) Bool.true → Eq (f 248) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 117) Bool.true → Eq (f 189) Bool.true → Eq (f 261) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 95) Bool.true → Eq (f 177) Bool.true → Eq (f 259) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 161) Bool.false → Eq (f 162) Bool.false → Eq (f 163) Bool.false → Eq (f 164) Bool.false → Eq (f 165) Bool.false → Eq (f 166) Bool.false → Eq (f 167) Bool.false → Eq (f 168) Bool.false → Eq (f 169) Bool.false → Eq (f 170) Bool.false → Eq (f 171) Bool.false → Eq (f 172) Bool.false → Eq (f 173) Bool.false → Eq (f 174) Bool.false → Eq (f 175) Bool.false → Eq (f 176) Bool.false → Eq (f 177) Bool.false → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 142) Bool.false → Eq (f 144) Bool.false → Eq (f 146) Bool.false → Eq (f 148) Bool.false → Eq (f 150) Bool.false → Eq (f 152) Bool.false → Eq (f 154) Bool.false → Eq (f 156) Bool.false → Eq (f 158) Bool.false → Eq (f 160) Bool.false → Eq (f 162) Bool.false → Eq (f 164) Bool.false → Eq (f 166) Bool.false → Eq (f 168) Bool.false → Eq (f 170) Bool.false → Eq (f 172) Bool.false → Eq (f 174) Bool.false → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 162) Bool.false → Eq (f 167) Bool.false → Eq (f 172) Bool.false → Eq (f 177) Bool.false → Eq (f 182) Bool.false → Eq (f 187) Bool.false → Eq (f 192) Bool.false → Eq (f 197) Bool.false → Eq (f 202) Bool.false → Eq (f 207) Bool.false → Eq (f 212) Bool.false → Eq (f 217) Bool.false → Eq (f 222) Bool.false → Eq (f 227) Bool.false → Eq (f 232) Bool.false → Eq (f 237) Bool.false → Eq (f 242) Bool.false → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 166) Bool.false → Eq (f 172) Bool.false → Eq (f 178) Bool.false → Eq (f 184) Bool.false → Eq (f 190) Bool.false → Eq (f 196) Bool.false → Eq (f 202) Bool.false → Eq (f 208) Bool.false → Eq (f 214) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 244) Bool.false → Eq (f 250) Bool.false → Eq (f 256) Bool.false → Eq (f 262) Bool.false → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 128) Bool.false → Eq (f 135) Bool.false → Eq (f 142) Bool.false → Eq (f 149) Bool.false → Eq (f 156) Bool.false → Eq (f 163) Bool.false → Eq (f 170) Bool.false → Eq (f 177) Bool.false → Eq (f 184) Bool.false → Eq (f 191) Bool.false → Eq (f 198) Bool.false → Eq (f 205) Bool.false → Eq (f 212) Bool.false → Eq (f 219) Bool.false → Eq (f 226) Bool.false → Eq (f 233) Bool.false → Eq (f 240) Bool.false → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 95) Bool.false → Eq (f 106) Bool.false → Eq (f 117) Bool.false → Eq (f 128) Bool.false → Eq (f 139) Bool.false → Eq (f 150) Bool.false → Eq (f 161) Bool.false → Eq (f 172) Bool.false → Eq (f 183) Bool.false → Eq (f 194) Bool.false → Eq (f 205) Bool.false → Eq (f 216) Bool.false → Eq (f 227) Bool.false → Eq (f 238) Bool.false → Eq (f 249) Bool.false → Eq (f 260) Bool.false → Eq (f 271) Bool.false → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 244) Bool.true → Eq (f 261) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 240) Bool.true → Eq (f 259) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 216) Bool.true → Eq (f 247) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 230) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 144) Bool.true → Eq (f 211) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 142) Bool.true → Eq (f 210) Bool.true → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 194) Bool.false → Eq (f 259) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 188) Bool.true → Eq (f 177) Bool.true → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 214) Bool.false → Eq (f 219) Bool.false → Eq (f 259) Bool.true → Eq (f 174) Bool.false → Eq (f 184) Bool.false → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 164) Bool.false → Eq (f 170) Bool.false → Eq (f 188) Bool.true → Eq (f 177) Bool.false → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 194) Bool.false → Eq (f 259) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 188) Bool.true → Eq (f 232) Bool.false → Eq (f 214) Bool.false → Eq (f 219) Bool.false → Eq (f 174) Bool.false → Eq (f 184) Bool.false → Eq (f 211) Bool.true → Eq (f 164) Bool.false → Eq (f 170) Bool.false → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 238) Bool.false → Eq (f 247) Bool.true → Eq (f 230) Bool.true → Eq (f 194) Bool.false → Eq (f 219) Bool.false → Eq (f 259) Bool.true → Eq (f 189) Bool.true → Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 180) Bool.true → Eq (f 193) Bool.true → Eq (f 170) Bool.false → Eq (f 188) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C73 f :=
  let r1 : C1 f := m.red 187 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 247 1 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 259 1 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 189 2 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 180 4 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 189 4 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 183 5 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 180 8 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 160 9 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 171 9 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 180 9 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 193 9 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 210 10 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 158 11 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 237 11 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 247 12 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 233 14 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 135 17 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 176 17 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 193 17 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 212 18 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 169 19 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 192 19 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 190 20 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 210 20 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 168 21 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 166 22 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 167 22 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 188 22 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 165 23 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 169 24 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 180 25 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 135 27 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 135 29 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 150 30 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 149 31 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 180 31 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 193 33 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 154 34 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 180 34 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 188 34 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 175 36 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 156 37 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 173 37 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 174 37 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 172 38 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 169 39 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 148 41 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 146 42 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 163 48 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 161 49 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 160 51 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 139 54 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 128 60 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 106 71 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 117 72 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 95 82 (Eq.refl Bool.true)
  let r58 : C58 f := m.blue 161 1 (Eq.refl Bool.true)
  let r59 : C59 f := m.blue 142 2 (Eq.refl Bool.true)
  let r60 : C60 f := m.blue 162 5 (Eq.refl Bool.true)
  let r61 : C61 f := m.blue 166 6 (Eq.refl Bool.true)
  let r62 : C62 f := m.blue 128 7 (Eq.refl Bool.true)
  let r63 : C63 f := m.blue 95 11 (Eq.refl Bool.true)
  let r64 : C64 f := m.pair 17 (Eq.refl Bool.true)
  let r65 : C65 f := m.pair 19 (Eq.refl Bool.true)
  let r66 : C66 f := m.pair 31 (Eq.refl Bool.true)
  let r67 : C67 f := m.pair 48 (Eq.refl Bool.true)
  let r68 : C68 f := m.pair 67 (Eq.refl Bool.true)
  let r69 : C69 f := m.pair 68 (Eq.refl Bool.true)
  let r70 : C70 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let v0 : Eq (f 249) Bool.false := no (fun opposite => r2 a3 a1 opposite)
    let v1 : Eq (f 216) Bool.false := no (fun opposite => r66 opposite a3)
    let v2 : Eq (f 260) Bool.false := no (fun opposite => r3 a6 opposite a0)
    let v3 : Eq (f 271) Bool.false := no (fun opposite => r16 a3 a6 opposite)
    let v4 : Eq (f 117) Bool.false := no (fun opposite => r56 opposite a7 a0)
    let v5 : Eq (f 172) Bool.false := no (fun opposite => r46 opposite a8 a1)
    let v6 : Eq (f 161) Bool.false := no (fun opposite => r51 opposite a8 a6)
    let v7 : Eq (f 205) Bool.false := no (fun opposite => r32 a9 opposite a4)
    let v8 : Eq (f 150) Bool.false := no (fun opposite => r35 opposite a9 a8)
    let v9 : Eq (f 227) Bool.false := no (fun opposite => r20 a10 a8 opposite)
    let v10 : Eq (f 139) Bool.false := no (fun opposite => r53 opposite a10 a3)
    let v11 : Eq (f 183) Bool.false := no (fun opposite => r7 opposite a11 a10)
    let v12 : Eq (f 128) Bool.false := no (fun opposite => r54 opposite a11 a1)
    let v13 : Eq (f 106) Bool.false := no (fun opposite => r55 opposite a12 a1)
    let v14 : Eq (f 95) Bool.false := no (fun opposite => r57 opposite a12 a6)
    r63 v14 v13 v4 v12 v10 v8 v6 v5 v11 a5 v7 v1 v9 a2 v0 v2 v3
  let r71 : C71 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 244) Bool.false := no (fun opposite => r64 opposite a0)
    let v1 : Eq (f 233) Bool.false := no (fun opposite => r17 opposite a4 a0)
    let v2 : Eq (f 212) Bool.false := no (fun opposite => r21 opposite a5 a1)
    let v3 : Eq (f 182) Bool.false := no (fun opposite => r67 opposite a5)
    let v4 : Eq (f 237) Bool.false := no (fun opposite => r15 opposite a1 a8)
    let v5 : Eq (f 240) Bool.false := no (fun opposite => r65 opposite a8)
    let v6 : Eq (f 148) Bool.false := no (fun opposite => r48 opposite a11 a5)
    let v7 : Eq (f 220) Bool.false := no (fun opposite => r13 a12 opposite a5)
    let v8 : Eq (f 190) Bool.false := no (fun opposite => r24 opposite a12 a5)
    let v9 : Eq (f 250) Bool.false := no (fun opposite => r25 a12 a5 opposite)
    let v10 : Eq (f 168) Bool.false := no (fun opposite => r26 opposite a11 a12)
    let v11 : Eq (f 173) Bool.false := no (fun opposite => r44 opposite a12 a4)
    let v12 : Eq (f 172) Bool.false := no (fun opposite => r46 opposite a12 a1)
    let v13 : Eq (f 161) Bool.false := no (fun opposite => r51 opposite a12 a8)
    let v14 : Eq (f 142) Bool.false := no (fun opposite => r69 opposite a12)
    let v15 : Eq (f 192) Bool.false := no (fun opposite => r23 opposite a13 a5)
    let v16 : Eq (f 167) Bool.false := no (fun opposite => r28 opposite a11 a13)
    let v17 : Eq (f 175) Bool.false := no (fun opposite => r42 opposite a13 a4)
    let v18 : Eq (f 163) Bool.false := no (fun opposite => r50 opposite a13 a8)
    let v19 : Eq (f 144) Bool.false := no (fun opposite => r68 opposite a13)
    let v20 : Eq (f 171) Bool.false := no (fun opposite => r10 opposite a14 a11)
    let v21 : Eq (f 198) Bool.false := no (fun opposite => r11 a14 a11 opposite)
    let v22 : Eq (f 205) Bool.false := no (fun opposite => r32 a14 opposite a5)
    let v23 : Eq (f 150) Bool.false := no (fun opposite => r35 opposite a14 a12)
    let v24 : Eq (f 149) Bool.false := no (fun opposite => r36 opposite a14 a13)
    let v25 : Eq (f 242) Bool.false := no (fun opposite => r37 a14 a13 opposite)
    let v26 : Eq (f 191) Bool.false := no (fun opposite => r4 a11 opposite a15)
    let v27 : Eq (f 197) Bool.false := no (fun opposite => r6 a11 a15 opposite)
    let v28 : Eq (f 202) Bool.false := no (fun opposite => r12 a15 opposite a13)
    let v29 : Eq (f 176) Bool.false := no (fun opposite => r19 opposite a15 a12)
    let v30 : Eq (f 227) Bool.false := no (fun opposite => r20 a15 a12 opposite)
    let v31 : Eq (f 226) Bool.false := no (fun opposite => r38 a15 opposite a8)
    let v32 : Eq (f 156) Bool.false := no (fun opposite => r43 opposite a15 a5)
    let v33 : Eq (f 187) Bool.false := no (fun opposite => r1 opposite a18 a11)
    let v34 : Eq (f 196) Bool.false := no (fun opposite => r8 a14 a18 opposite)
    let v35 : Eq (f 166) Bool.false := no (fun opposite => r27 opposite a18 a12)
    let v36 : Eq (f 165) Bool.false := no (fun opposite => r30 opposite a18 a13)
    let v37 : Eq (f 146) Bool.false := no (fun opposite => r49 opposite a18 a5)
    let v38 : Eq (f 128) Bool.false := no (fun opposite => r54 opposite a18 a1)
    let v39 : Eq (f 135) Bool.true := yes (fun opposite => r62 v38 opposite v14 v24 v32 v18 a17 a19 a10 v26 v21 v22 v2 a7 v31 v1 v5)
    let v40 : Eq (f 162) Bool.false := no (fun opposite => r33 v39 opposite a11)
    let v41 : Eq (f 169) Bool.true := yes (fun opposite => r58 v13 v40 v18 a16 v36 v35 v16 v10 opposite a17 v20 v12 v11 a9 v17 v29 a19)
    let v42 : Eq (f 158) Bool.false := no (fun opposite => r14 opposite v41 a14)
    let v43 : Eq (f 152) Bool.false := no (fun opposite => r18 v39 opposite v41)
    let v44 : Eq (f 207) Bool.false := no (fun opposite => r22 v41 a18 opposite)
    let v45 : Eq (f 217) Bool.false := no (fun opposite => r31 v41 a15 opposite)
    let v46 : Eq (f 208) Bool.false := no (fun opposite => r47 v41 opposite a4)
    let v47 : Eq (f 222) Bool.true := yes (fun opposite => r60 v40 v16 v12 a19 v3 v33 v15 v27 v28 v44 v2 v45 opposite v30 a2 v4 v25)
    let v48 : Eq (f 154) Bool.false := no (fun opposite => r39 opposite a18 v47)
    let v49 : Eq (f 256) Bool.false := no (fun opposite => r41 a18 v47 opposite)
    let v50 : Eq (f 160) Bool.true := yes (fun opposite => r59 v14 v19 v37 v6 v23 v43 v48 v32 v42 opposite v40 a16 v35 v10 a17 v12 a9)
    let v51 : Eq (f 178) Bool.false := no (fun opposite => r9 v50 v41 opposite)
    let v52 : Eq (f 262) Bool.false := no (fun opposite => r52 v50 a13 opposite)
    r61 v35 v12 v51 a10 v8 v34 v28 v46 a6 v7 v31 a2 a3 v0 v9 v49 v52
  let r72 : C72 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 =>
    let v0 : Eq (f 177) Bool.false := no (fun opposite => r70 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 opposite)
    r71 a0 a1 a12 a2 a3 a4 a13 a14 a6 a15 a16 a7 a8 a17 a9 a10 a18 a19 a11 v0
  let r73 : C73 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let v0 : Eq (f 233) Bool.false := no (fun opposite => r17 opposite a3 a0)
    let v1 : Eq (f 212) Bool.false := no (fun opposite => r21 opposite a4 a1)
    let v2 : Eq (f 240) Bool.false := no (fun opposite => r65 opposite a7)
    let v3 : Eq (f 142) Bool.false := no (fun opposite => r69 opposite a9)
    let v4 : Eq (f 174) Bool.false := no (fun opposite => r45 opposite a10 a1)
    let v5 : Eq (f 163) Bool.false := no (fun opposite => r50 opposite a10 a7)
    let v6 : Eq (f 198) Bool.false := no (fun opposite => r11 a11 a8 opposite)
    let v7 : Eq (f 205) Bool.false := no (fun opposite => r32 a11 opposite a4)
    let v8 : Eq (f 149) Bool.false := no (fun opposite => r36 opposite a11 a10)
    let v9 : Eq (f 214) Bool.false := no (fun opposite => r40 a11 opposite a1)
    let v10 : Eq (f 191) Bool.false := no (fun opposite => r4 a8 opposite a12)
    let v11 : Eq (f 226) Bool.false := no (fun opposite => r38 a12 opposite a7)
    let v12 : Eq (f 156) Bool.false := no (fun opposite => r43 opposite a12 a4)
    let v13 : Eq (f 184) Bool.false := no (fun opposite => r5 a11 opposite a14)
    let v14 : Eq (f 232) Bool.false := no (fun opposite => r29 a14 a9 opposite)
    let v15 : Eq (f 128) Bool.false := no (fun opposite => r54 opposite a14 a1)
    let v16 : Eq (f 177) Bool.false := no (fun opposite => r70 a0 a1 a2 a3 a4 a5 a7 a8 a9 a11 a12 a14 opposite)
    let v17 : Eq (f 164) Bool.true := yes (fun opposite => r72 a0 a1 a2 a3 a4 a5 a7 a8 a9 a11 a12 a14 v14 v9 a6 v4 v13 a10 opposite a13)
    let v18 : Eq (f 135) Bool.true := yes (fun opposite => r62 v15 opposite v3 v8 v12 v5 a13 v16 v13 v10 v6 v7 v1 a6 v11 v0 v2)
    r34 v18 v17 a12
  r73

end W117Case761

#print axioms W117Case761.historical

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

namespace W117Case1535


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 150) Bool.true → Eq (f 151) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 146) Bool.true → Eq (f 151) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 219) Bool.true → Eq (f 227) Bool.true → Eq (f 235) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 132) Bool.true → Eq (f 141) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 249) Bool.true → Eq (f 258) Bool.true → Eq (f 267) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 206) Bool.true → Eq (f 216) Bool.true → Eq (f 226) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 178) Bool.true → Eq (f 191) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 201) Bool.true → Eq (f 214) Bool.true → Eq (f 227) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 203) Bool.true → Eq (f 216) Bool.true → Eq (f 229) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 137) Bool.true → Eq (f 151) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 201) Bool.true → Eq (f 215) Bool.true → Eq (f 229) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 221) Bool.true → Eq (f 235) Bool.true → Eq (f 249) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 165) Bool.true → Eq (f 181) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 199) Bool.true → Eq (f 216) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 201) Bool.true → Eq (f 218) Bool.true → Eq (f 235) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 241) Bool.true → Eq (f 258) Bool.true → Eq (f 275) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 141) Bool.true → Eq (f 159) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 163) Bool.true → Eq (f 182) Bool.true → Eq (f 201) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 216) Bool.true → Eq (f 235) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 216) Bool.true → Eq (f 235) Bool.true → Eq (f 254) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 209) Bool.true → Eq (f 229) Bool.true → Eq (f 249) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 204) Bool.true → Eq (f 226) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 164) Bool.true → Eq (f 187) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 178) Bool.true → Eq (f 201) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 178) Bool.true → Eq (f 201) Bool.true → Eq (f 224) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 235) Bool.true → Eq (f 258) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 165) Bool.true → Eq (f 189) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 178) Bool.true → Eq (f 202) Bool.true → Eq (f 226) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 211) Bool.true → Eq (f 235) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 176) Bool.true → Eq (f 201) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 97) Bool.true → Eq (f 123) Bool.true → Eq (f 149) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 175) Bool.true → Eq (f 201) Bool.true → Eq (f 227) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 151) Bool.true → Eq (f 179) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 201) Bool.true → Eq (f 229) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 200) Bool.true → Eq (f 229) Bool.true → Eq (f 258) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 171) Bool.true → Eq (f 201) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 181) Bool.true → Eq (f 211) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 194) Bool.true → Eq (f 226) Bool.true → Eq (f 258) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 85) Bool.true → Eq (f 118) Bool.true → Eq (f 151) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 201) Bool.true → Eq (f 235) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 104) Bool.true → Eq (f 141) Bool.true → Eq (f 178) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 111) Bool.true → Eq (f 149) Bool.true → Eq (f 187) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 189) Bool.true → Eq (f 227) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 195) Bool.true → Eq (f 235) Bool.true → Eq (f 275) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 165) Bool.true → Eq (f 207) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 193) Bool.true → Eq (f 235) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 216) Bool.true → Eq (f 258) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 184) Bool.true → Eq (f 227) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 185) Bool.true → Eq (f 229) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 229) Bool.true → Eq (f 275) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 141) Bool.true → Eq (f 188) Bool.true → Eq (f 235) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 139) Bool.true → Eq (f 187) Bool.true → Eq (f 235) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 153) Bool.true → Eq (f 201) Bool.true → Eq (f 249) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 179) Bool.true → Eq (f 227) Bool.true → Eq (f 275) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 177) Bool.true → Eq (f 226) Bool.true → Eq (f 275) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 178) Bool.true → Eq (f 233) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 144) Bool.true → Eq (f 201) Bool.true → Eq (f 258) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 125) Bool.true → Eq (f 187) Bool.true → Eq (f 249) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 59) Bool.true → Eq (f 123) Bool.true → Eq (f 187) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 85) Bool.true → Eq (f 160) Bool.true → Eq (f 235) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 199) Bool.true → Eq (f 275) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 98) Bool.true → Eq (f 178) Bool.true → Eq (f 258) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 72) Bool.true → Eq (f 165) Bool.true → Eq (f 258) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 167) Bool.false → Eq (f 169) Bool.false → Eq (f 171) Bool.false → Eq (f 173) Bool.false → Eq (f 175) Bool.false → Eq (f 177) Bool.false → Eq (f 179) Bool.false → Eq (f 181) Bool.false → Eq (f 183) Bool.false → Eq (f 185) Bool.false → Eq (f 187) Bool.false → Eq (f 189) Bool.false → Eq (f 191) Bool.false → Eq (f 193) Bool.false → Eq (f 195) Bool.false → Eq (f 197) Bool.false → Eq (f 199) Bool.false → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 173) Bool.false → Eq (f 176) Bool.false → Eq (f 179) Bool.false → Eq (f 182) Bool.false → Eq (f 185) Bool.false → Eq (f 188) Bool.false → Eq (f 191) Bool.false → Eq (f 194) Bool.false → Eq (f 197) Bool.false → Eq (f 200) Bool.false → Eq (f 203) Bool.false → Eq (f 206) Bool.false → Eq (f 209) Bool.false → Eq (f 212) Bool.false → Eq (f 215) Bool.false → Eq (f 218) Bool.false → Eq (f 221) Bool.false → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 185) Bool.false → Eq (f 188) Bool.false → Eq (f 191) Bool.false → Eq (f 194) Bool.false → Eq (f 197) Bool.false → Eq (f 200) Bool.false → Eq (f 203) Bool.false → Eq (f 206) Bool.false → Eq (f 209) Bool.false → Eq (f 212) Bool.false → Eq (f 215) Bool.false → Eq (f 218) Bool.false → Eq (f 221) Bool.false → Eq (f 224) Bool.false → Eq (f 227) Bool.false → Eq (f 230) Bool.false → Eq (f 233) Bool.false → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 155) Bool.false → Eq (f 159) Bool.false → Eq (f 163) Bool.false → Eq (f 167) Bool.false → Eq (f 171) Bool.false → Eq (f 175) Bool.false → Eq (f 179) Bool.false → Eq (f 183) Bool.false → Eq (f 187) Bool.false → Eq (f 191) Bool.false → Eq (f 195) Bool.false → Eq (f 199) Bool.false → Eq (f 203) Bool.false → Eq (f 207) Bool.false → Eq (f 211) Bool.false → Eq (f 215) Bool.false → Eq (f 219) Bool.false → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 144) Bool.false → Eq (f 149) Bool.false → Eq (f 154) Bool.false → Eq (f 159) Bool.false → Eq (f 164) Bool.false → Eq (f 169) Bool.false → Eq (f 174) Bool.false → Eq (f 179) Bool.false → Eq (f 184) Bool.false → Eq (f 189) Bool.false → Eq (f 194) Bool.false → Eq (f 199) Bool.false → Eq (f 204) Bool.false → Eq (f 209) Bool.false → Eq (f 214) Bool.false → Eq (f 219) Bool.false → Eq (f 224) Bool.false → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 97) Bool.false → Eq (f 104) Bool.false → Eq (f 111) Bool.false → Eq (f 118) Bool.false → Eq (f 125) Bool.false → Eq (f 132) Bool.false → Eq (f 139) Bool.false → Eq (f 146) Bool.false → Eq (f 153) Bool.false → Eq (f 160) Bool.false → Eq (f 167) Bool.false → Eq (f 174) Bool.false → Eq (f 181) Bool.false → Eq (f 188) Bool.false → Eq (f 195) Bool.false → Eq (f 202) Bool.false → Eq (f 209) Bool.false → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 59) Bool.false → Eq (f 72) Bool.false → Eq (f 85) Bool.false → Eq (f 98) Bool.false → Eq (f 111) Bool.false → Eq (f 124) Bool.false → Eq (f 137) Bool.false → Eq (f 150) Bool.false → Eq (f 163) Bool.false → Eq (f 176) Bool.false → Eq (f 189) Bool.false → Eq (f 202) Bool.false → Eq (f 215) Bool.false → Eq (f 228) Bool.false → Eq (f 241) Bool.false → Eq (f 254) Bool.false → Eq (f 267) Bool.false → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 230) Bool.true → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 178) Bool.true → Eq (f 228) Bool.true → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 216) Bool.true → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 124) Bool.true → Eq (f 201) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 275) Bool.true → Eq (f 229) Bool.true → Eq (f 235) Bool.true → Eq (f 216) Bool.true → Eq (f 227) Bool.true → Eq (f 182) Bool.true → Eq (f 193) Bool.false → Eq (f 201) Bool.true → Eq (f 151) Bool.true → Eq (f 178) Bool.true → Eq (f 226) Bool.true → Eq (f 169) Bool.false → Eq (f 141) Bool.true → Eq (f 165) Bool.true → Eq (f 211) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 275) Bool.true → Eq (f 258) Bool.true → Eq (f 249) Bool.true → Eq (f 229) Bool.true → Eq (f 235) Bool.true → Eq (f 216) Bool.true → Eq (f 201) Bool.true → Eq (f 151) Bool.true → Eq (f 123) Bool.true → Eq (f 178) Bool.true → Eq (f 226) Bool.true → Eq (f 169) Bool.false → Eq (f 141) Bool.true → Eq (f 165) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C76 f :=
  let r1 : C1 f := m.red 149 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 141 5 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 219 8 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 123 9 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 249 9 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 206 10 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 165 13 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 201 13 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 203 13 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 123 14 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 201 14 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 221 14 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 149 16 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 182 17 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 201 17 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 241 17 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 123 18 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 163 19 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 197 19 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 216 19 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 209 20 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 182 22 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 141 23 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 155 23 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 178 23 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 212 23 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 141 24 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 178 24 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 187 24 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 151 25 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 97 26 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 175 26 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 123 28 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 173 28 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 200 29 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 141 30 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 151 30 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 194 32 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 85 33 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 167 34 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 104 37 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 111 38 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 151 38 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 195 40 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 123 42 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 151 42 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 174 42 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 141 43 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 141 44 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 183 46 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 141 47 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 139 48 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 153 48 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 179 48 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 177 49 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 123 55 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 144 57 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 125 62 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 59 64 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 85 75 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 123 76 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 98 80 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 72 93 (Eq.refl Bool.true)
  let r64 : C64 f := m.blue 167 2 (Eq.refl Bool.true)
  let r65 : C65 f := m.blue 173 3 (Eq.refl Bool.true)
  let r66 : C66 f := m.blue 185 3 (Eq.refl Bool.true)
  let r67 : C67 f := m.blue 155 4 (Eq.refl Bool.true)
  let r68 : C68 f := m.blue 144 5 (Eq.refl Bool.true)
  let r69 : C69 f := m.blue 97 7 (Eq.refl Bool.true)
  let r70 : C70 f := m.blue 59 13 (Eq.refl Bool.true)
  let r71 : C71 f := m.pair 48 (Eq.refl Bool.true)
  let r72 : C72 f := m.pair 50 (Eq.refl Bool.true)
  let r73 : C73 f := m.pair 62 (Eq.refl Bool.true)
  let r74 : C74 f := m.pair 77 (Eq.refl Bool.true)
  let r75 : C75 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 =>
    let v0 : Eq (f 183) Bool.false := no (fun opposite => r50 opposite a1 a0)
    let v1 : Eq (f 195) Bool.false := no (fun opposite => r44 opposite a2 a0)
    let v2 : Eq (f 197) Bool.false := no (fun opposite => r19 opposite a3 a2)
    let v3 : Eq (f 179) Bool.false := no (fun opposite => r54 opposite a4 a0)
    let v4 : Eq (f 199) Bool.false := no (fun opposite => r14 a5 opposite a3)
    let v5 : Eq (f 175) Bool.false := no (fun opposite => r32 opposite a7 a4)
    let v6 : Eq (f 173) Bool.false := no (fun opposite => r34 opposite a7 a1)
    let v7 : Eq (f 167) Bool.false := no (fun opposite => r40 opposite a7 a2)
    let v8 : Eq (f 189) Bool.false := no (fun opposite => r43 a8 opposite a4)
    let v9 : Eq (f 177) Bool.false := no (fun opposite => r55 opposite a10 a0)
    let v10 : Eq (f 171) Bool.false := no (fun opposite => r36 a12 opposite a7)
    let v11 : Eq (f 185) Bool.false := no (fun opposite => r49 a12 opposite a1)
    let v12 : Eq (f 191) Bool.false := no (fun opposite => r7 a13 a9 opposite)
    let v13 : Eq (f 187) Bool.false := no (fun opposite => r29 opposite a14 a2)
    let v14 : Eq (f 181) Bool.false := no (fun opposite => r37 a8 opposite a14)
    r64 v7 a11 v10 v6 v5 v9 v3 v14 v0 v11 v13 v8 v12 a6 v1 v2 v4
  let r76 : C76 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
    let v0 : Eq (f 241) Bool.false := no (fun opposite => r16 opposite a1 a0)
    let v1 : Eq (f 267) Bool.false := no (fun opposite => r5 a2 a1 opposite)
    let v2 : Eq (f 209) Bool.false := no (fun opposite => r21 opposite a3 a2)
    let v3 : Eq (f 200) Bool.false := no (fun opposite => r35 opposite a3 a1)
    let v4 : Eq (f 183) Bool.false := no (fun opposite => r50 opposite a3 a0)
    let v5 : Eq (f 221) Bool.false := no (fun opposite => r12 opposite a4 a2)
    let v6 : Eq (f 212) Bool.false := no (fun opposite => r26 opposite a4 a1)
    let v7 : Eq (f 195) Bool.false := no (fun opposite => r44 opposite a4 a0)
    let v8 : Eq (f 203) Bool.false := no (fun opposite => r9 opposite a5 a3)
    let v9 : Eq (f 197) Bool.false := no (fun opposite => r19 opposite a5 a4)
    let v10 : Eq (f 254) Bool.false := no (fun opposite => r20 a5 a4 opposite)
    let v11 : Eq (f 174) Bool.false := no (fun opposite => r47 opposite a5 a1)
    let v12 : Eq (f 154) Bool.false := no (fun opposite => r73 opposite a5)
    let v13 : Eq (f 215) Bool.false := no (fun opposite => r11 a6 opposite a3)
    let v14 : Eq (f 218) Bool.false := no (fun opposite => r15 a6 opposite a4)
    let v15 : Eq (f 173) Bool.false := no (fun opposite => r34 opposite a6 a3)
    let v16 : Eq (f 167) Bool.false := no (fun opposite => r40 opposite a6 a4)
    let v17 : Eq (f 153) Bool.false := no (fun opposite => r53 opposite a6 a2)
    let v18 : Eq (f 144) Bool.false := no (fun opposite => r57 opposite a6 a1)
    let v19 : Eq (f 124) Bool.false := no (fun opposite => r74 opposite a6)
    let v20 : Eq (f 176) Bool.false := no (fun opposite => r30 a7 opposite a6)
    let v21 : Eq (f 193) Bool.false := no (fun opposite => r46 a7 opposite a4)
    let v22 : Eq (f 137) Bool.false := no (fun opposite => r10 a8 opposite a7)
    let v23 : Eq (f 179) Bool.false := no (fun opposite => r33 a8 a7 opposite)
    let v24 : Eq (f 199) Bool.false := no (fun opposite => r61 a8 opposite a0)
    let v25 : Eq (f 155) Bool.false := no (fun opposite => r24 opposite a9 a6)
    let v26 : Eq (f 224) Bool.false := no (fun opposite => r25 a9 a6 opposite)
    let v27 : Eq (f 233) Bool.false := no (fun opposite => r56 a8 a9 opposite)
    let v28 : Eq (f 98) Bool.false := no (fun opposite => r62 opposite a9 a1)
    let v29 : Eq (f 228) Bool.false := no (fun opposite => r72 a9 opposite)
    let v30 : Eq (f 206) Bool.false := no (fun opposite => r6 opposite a5 a10)
    let v31 : Eq (f 202) Bool.false := no (fun opposite => r28 a9 opposite a10)
    let v32 : Eq (f 194) Bool.false := no (fun opposite => r38 opposite a10 a1)
    let v33 : Eq (f 146) Bool.false := no (fun opposite => r2 a12 opposite a7)
    let v34 : Eq (f 132) Bool.false := no (fun opposite => r4 a8 opposite a12)
    let v35 : Eq (f 159) Bool.false := no (fun opposite => r17 a8 a12 opposite)
    let v36 : Eq (f 171) Bool.false := no (fun opposite => r36 a12 opposite a6)
    let v37 : Eq (f 104) Bool.false := no (fun opposite => r41 opposite a12 a9)
    let v38 : Eq (f 185) Bool.false := no (fun opposite => r49 a12 opposite a3)
    let v39 : Eq (f 188) Bool.false := no (fun opposite => r51 a12 opposite a4)
    let v40 : Eq (f 191) Bool.false := no (fun opposite => r7 a13 a9 opposite)
    let v41 : Eq (f 189) Bool.false := no (fun opposite => r27 a12 a13 opposite)
    let v42 : Eq (f 207) Bool.false := no (fun opposite => r45 a8 a13 opposite)
    let v43 : Eq (f 72) Bool.false := no (fun opposite => r63 opposite a13 a1)
    let v44 : Eq (f 182) Bool.true := yes (fun opposite => r65 v15 v20 v23 opposite v38 v39 v40 v32 v9 v3 v8 v30 v2 v6 v13 v14 v5)
    let v45 : Eq (f 163) Bool.false := no (fun opposite => r18 opposite v44 a6)
    let v46 : Eq (f 204) Bool.false := no (fun opposite => r22 v44 opposite a10)
    let v47 : Eq (f 230) Bool.false := no (fun opposite => r71 v44 opposite)
    let v48 : Eq (f 227) Bool.true := yes (fun opposite => r66 v38 v39 v40 v32 v9 v3 v8 v30 v2 v6 v13 v14 v5 v26 opposite v47 v27)
    let v49 : Eq (f 219) Bool.false := no (fun opposite => r3 opposite v48 a4)
    let v50 : Eq (f 214) Bool.false := no (fun opposite => r8 a6 opposite v48)
    let v51 : Eq (f 175) Bool.false := no (fun opposite => r32 opposite a6 v48)
    let v52 : Eq (f 184) Bool.false := no (fun opposite => r48 a12 opposite v48)
    let v53 : Eq (f 211) Bool.false := no (fun opposite => r75 a0 a3 a4 a5 v48 v44 v21 a6 a7 a9 a10 a11 a12 a13 opposite)
    let v54 : Eq (f 187) Bool.true := yes (fun opposite => r67 v25 v35 v45 v16 v36 v51 v23 v4 opposite v40 v7 v24 v8 v42 v53 v13 v49)
    let v55 : Eq (f 164) Bool.false := no (fun opposite => r23 a12 opposite v54)
    let v56 : Eq (f 139) Bool.false := no (fun opposite => r52 opposite v54 a4)
    let v57 : Eq (f 125) Bool.false := no (fun opposite => r58 opposite v54 a2)
    let v58 : Eq (f 59) Bool.false := no (fun opposite => r59 opposite a8 v54)
    let v59 : Eq (f 149) Bool.true := yes (fun opposite => r68 v18 opposite v12 v35 v55 a11 v11 v23 v52 v41 v32 v24 v46 v2 v50 v49 v26)
    let v60 : Eq (f 150) Bool.false := no (fun opposite => r1 v59 opposite a7)
    let v61 : Eq (f 181) Bool.false := no (fun opposite => r13 v59 a13 opposite)
    let v62 : Eq (f 97) Bool.false := no (fun opposite => r31 opposite a8 v59)
    let v63 : Eq (f 111) Bool.false := no (fun opposite => r42 opposite v59 v54)
    let v64 : Eq (f 85) Bool.true := yes (fun opposite => r70 v58 v43 opposite v28 v63 v19 v22 v60 v45 v20 v41 v31 v13 v29 v0 v10 v1)
    let v65 : Eq (f 118) Bool.false := no (fun opposite => r39 v64 opposite a7)
    let v66 : Eq (f 160) Bool.false := no (fun opposite => r60 v64 opposite a4)
    r69 v62 v37 v63 v65 v57 v34 v56 v33 v17 v66 v16 v11 v61 v39 v7 v31 v2
  r76

end W117Case1535

#print axioms W117Case1535.historical

namespace W117Case1846


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 211) Bool.true → Eq (f 212) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 211) Bool.true → Eq (f 212) Bool.true → Eq (f 213) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 231) Bool.true → Eq (f 232) Bool.true → Eq (f 233) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 258) Bool.true → Eq (f 259) Bool.true → Eq (f 260) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 181) Bool.true → Eq (f 183) Bool.true → Eq (f 185) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 215) Bool.true → Eq (f 218) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 178) Bool.true → Eq (f 183) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 242) Bool.true → Eq (f 250) Bool.true → Eq (f 258) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 220) Bool.true → Eq (f 231) Bool.true → Eq (f 242) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 231) Bool.true → Eq (f 242) Bool.true → Eq (f 253) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 185) Bool.true → Eq (f 198) Bool.true → Eq (f 211) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 197) Bool.true → Eq (f 211) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 231) Bool.true → Eq (f 245) Bool.true → Eq (f 259) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 227) Bool.true → Eq (f 242) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 199) Bool.true → Eq (f 215) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 226) Bool.true → Eq (f 242) Bool.true → Eq (f 258) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 243) Bool.true → Eq (f 259) Bool.true → Eq (f 275) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 225) Bool.true → Eq (f 242) Bool.true → Eq (f 259) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 215) Bool.true → Eq (f 233) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 193) Bool.true → Eq (f 212) Bool.true → Eq (f 231) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 194) Bool.true → Eq (f 215) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 233) Bool.true → Eq (f 254) Bool.true → Eq (f 275) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 189) Bool.true → Eq (f 211) Bool.true → Eq (f 233) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 211) Bool.true → Eq (f 233) Bool.true → Eq (f 255) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 236) Bool.true → Eq (f 258) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 215) Bool.true → Eq (f 237) Bool.true → Eq (f 259) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 211) Bool.true → Eq (f 235) Bool.true → Eq (f 259) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 208) Bool.true → Eq (f 233) Bool.true → Eq (f 258) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 185) Bool.true → Eq (f 211) Bool.true → Eq (f 237) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 207) Bool.true → Eq (f 233) Bool.true → Eq (f 259) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 158) Bool.true → Eq (f 185) Bool.true → Eq (f 212) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 204) Bool.true → Eq (f 231) Bool.true → Eq (f 258) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 215) Bool.true → Eq (f 242) Bool.true → Eq (f 269) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 183) Bool.true → Eq (f 211) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 186) Bool.true → Eq (f 214) Bool.true → Eq (f 242) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 203) Bool.true → Eq (f 231) Bool.true → Eq (f 259) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 183) Bool.true → Eq (f 212) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 186) Bool.true → Eq (f 215) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 202) Bool.true → Eq (f 231) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 153) Bool.true → Eq (f 183) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 182) Bool.true → Eq (f 212) Bool.true → Eq (f 242) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 180) Bool.true → Eq (f 211) Bool.true → Eq (f 242) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 183) Bool.true → Eq (f 215) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 209) Bool.true → Eq (f 242) Bool.true → Eq (f 275) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 157) Bool.true → Eq (f 194) Bool.true → Eq (f 231) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 221) Bool.true → Eq (f 259) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 162) Bool.true → Eq (f 202) Bool.true → Eq (f 242) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 160) Bool.true → Eq (f 201) Bool.true → Eq (f 242) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 191) Bool.true → Eq (f 233) Bool.true → Eq (f 275) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 172) Bool.true → Eq (f 215) Bool.true → Eq (f 258) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 171) Bool.true → Eq (f 215) Bool.true → Eq (f 259) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 231) Bool.true → Eq (f 275) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 185) Bool.true → Eq (f 230) Bool.true → Eq (f 275) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 166) Bool.true → Eq (f 212) Bool.true → Eq (f 258) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 229) Bool.true → Eq (f 275) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 211) Bool.true → Eq (f 258) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 212) Bool.true → Eq (f 259) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 135) Bool.true → Eq (f 183) Bool.true → Eq (f 231) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 137) Bool.true → Eq (f 185) Bool.true → Eq (f 233) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 183) Bool.true → Eq (f 233) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 130) Bool.true → Eq (f 183) Bool.true → Eq (f 236) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 123) Bool.true → Eq (f 178) Bool.true → Eq (f 233) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 122) Bool.true → Eq (f 179) Bool.true → Eq (f 236) Bool.true → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 128) Bool.true → Eq (f 185) Bool.true → Eq (f 242) Bool.true → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 155) Bool.true → Eq (f 215) Bool.true → Eq (f 275) Bool.true → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 149) Bool.true → Eq (f 212) Bool.true → Eq (f 275) Bool.true → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 111) Bool.true → Eq (f 185) Bool.true → Eq (f 259) Bool.true → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 100) Bool.true → Eq (f 179) Bool.true → Eq (f 258) Bool.true → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 187) Bool.false → Eq (f 188) Bool.false → Eq (f 189) Bool.false → Eq (f 190) Bool.false → Eq (f 191) Bool.false → Eq (f 192) Bool.false → Eq (f 193) Bool.false → Eq (f 194) Bool.false → Eq (f 195) Bool.false → Eq (f 196) Bool.false → Eq (f 197) Bool.false → Eq (f 198) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → Eq (f 201) Bool.false → Eq (f 202) Bool.false → Eq (f 203) Bool.false → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 178) Bool.false → Eq (f 180) Bool.false → Eq (f 182) Bool.false → Eq (f 184) Bool.false → Eq (f 186) Bool.false → Eq (f 188) Bool.false → Eq (f 190) Bool.false → Eq (f 192) Bool.false → Eq (f 194) Bool.false → Eq (f 196) Bool.false → Eq (f 198) Bool.false → Eq (f 200) Bool.false → Eq (f 202) Bool.false → Eq (f 204) Bool.false → Eq (f 206) Bool.false → Eq (f 208) Bool.false → Eq (f 210) Bool.false → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 205) Bool.false → Eq (f 210) Bool.false → Eq (f 215) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.false → Eq (f 230) Bool.false → Eq (f 235) Bool.false → Eq (f 240) Bool.false → Eq (f 245) Bool.false → Eq (f 250) Bool.false → Eq (f 255) Bool.false → Eq (f 260) Bool.false → Eq (f 265) Bool.false → Eq (f 270) Bool.false → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 154) Bool.false → Eq (f 160) Bool.false → Eq (f 166) Bool.false → Eq (f 172) Bool.false → Eq (f 178) Bool.false → Eq (f 184) Bool.false → Eq (f 190) Bool.false → Eq (f 196) Bool.false → Eq (f 202) Bool.false → Eq (f 208) Bool.false → Eq (f 214) Bool.false → Eq (f 220) Bool.false → Eq (f 226) Bool.false → Eq (f 232) Bool.false → Eq (f 238) Bool.false → Eq (f 244) Bool.false → Eq (f 250) Bool.false → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 123) Bool.false → Eq (f 130) Bool.false → Eq (f 137) Bool.false → Eq (f 144) Bool.false → Eq (f 151) Bool.false → Eq (f 158) Bool.false → Eq (f 165) Bool.false → Eq (f 172) Bool.false → Eq (f 179) Bool.false → Eq (f 186) Bool.false → Eq (f 193) Bool.false → Eq (f 200) Bool.false → Eq (f 207) Bool.false → Eq (f 214) Bool.false → Eq (f 221) Bool.false → Eq (f 228) Bool.false → Eq (f 235) Bool.false → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 149) Bool.false → Eq (f 157) Bool.false → Eq (f 165) Bool.false → Eq (f 173) Bool.false → Eq (f 181) Bool.false → Eq (f 189) Bool.false → Eq (f 197) Bool.false → Eq (f 205) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 229) Bool.false → Eq (f 237) Bool.false → Eq (f 245) Bool.false → Eq (f 253) Bool.false → Eq (f 261) Bool.false → Eq (f 269) Bool.false → Eq (f 277) Bool.false → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 126) Bool.false → Eq (f 135) Bool.false → Eq (f 144) Bool.false → Eq (f 153) Bool.false → Eq (f 162) Bool.false → Eq (f 171) Bool.false → Eq (f 180) Bool.false → Eq (f 189) Bool.false → Eq (f 198) Bool.false → Eq (f 207) Bool.false → Eq (f 216) Bool.false → Eq (f 225) Bool.false → Eq (f 234) Bool.false → Eq (f 243) Bool.false → Eq (f 252) Bool.false → Eq (f 261) Bool.false → Eq (f 270) Bool.false → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 128) Bool.false → Eq (f 137) Bool.false → Eq (f 146) Bool.false → Eq (f 155) Bool.false → Eq (f 164) Bool.false → Eq (f 173) Bool.false → Eq (f 182) Bool.false → Eq (f 191) Bool.false → Eq (f 200) Bool.false → Eq (f 209) Bool.false → Eq (f 218) Bool.false → Eq (f 227) Bool.false → Eq (f 236) Bool.false → Eq (f 245) Bool.false → Eq (f 254) Bool.false → Eq (f 263) Bool.false → Eq (f 272) Bool.false → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 100) Bool.false → Eq (f 111) Bool.false → Eq (f 122) Bool.false → Eq (f 133) Bool.false → Eq (f 144) Bool.false → Eq (f 155) Bool.false → Eq (f 166) Bool.false → Eq (f 177) Bool.false → Eq (f 188) Bool.false → Eq (f 199) Bool.false → Eq (f 210) Bool.false → Eq (f 221) Bool.false → Eq (f 232) Bool.false → Eq (f 243) Bool.false → Eq (f 254) Bool.false → Eq (f 265) Bool.false → Eq (f 276) Bool.false → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 272) Bool.true → Eq (f 275) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 240) Bool.true → Eq (f 259) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 238) Bool.true → Eq (f 258) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 206) Bool.true → Eq (f 242) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 188) Bool.true → Eq (f 233) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 184) Bool.true → Eq (f 231) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 146) Bool.true → Eq (f 212) Bool.true → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 144) Bool.true → Eq (f 211) Bool.true → False
abbrev C86 (f : Nat → Bool) : Prop := Eq (f 126) Bool.true → Eq (f 202) Bool.true → False
abbrev C87 (f : Nat → Bool) : Prop := Eq (f 277) Bool.true → False
abbrev C88 (f : Nat → Bool) : Prop := Eq (f 276) Bool.true → False
abbrev C89 (f : Nat → Bool) : Prop := Eq (f 275) Bool.true → Eq (f 258) Bool.true → Eq (f 259) Bool.true → Eq (f 233) Bool.true → Eq (f 244) Bool.false → Eq (f 242) Bool.true → Eq (f 211) Bool.true → Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 210) Bool.false → Eq (f 220) Bool.false → Eq (f 215) Bool.true → Eq (f 183) Bool.true → Eq (f 231) Bool.true → Eq (f 196) Bool.false → Eq (f 192) Bool.false → Eq (f 212) Bool.true → Eq (f 178) Bool.false → Eq (f 185) Bool.true → Eq (f 173) Bool.true → False
abbrev C90 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 265) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 272) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.true → Eq (f 245) Bool.false → Eq (f 243) Bool.false → Eq (f 253) Bool.false → Eq (f 259) Bool.true → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 233) Bool.true → Eq (f 242) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.true → Eq (f 190) Bool.false → Eq (f 200) Bool.false → Eq (f 210) Bool.false → Eq (f 215) Bool.true → Eq (f 177) Bool.false → Eq (f 183) Bool.true → Eq (f 216) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 252) Bool.false → Eq (f 231) Bool.true → Eq (f 196) Bool.false → Eq (f 192) Bool.false → Eq (f 212) Bool.true → Eq (f 178) Bool.false → Eq (f 185) Bool.true → Eq (f 173) Bool.false → False
abbrev C91 (f : Nat → Bool) : Prop := Eq (f 275) Bool.true → Eq (f 258) Bool.true → Eq (f 259) Bool.true → Eq (f 233) Bool.true → Eq (f 244) Bool.false → Eq (f 242) Bool.true → Eq (f 211) Bool.true → Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 210) Bool.false → Eq (f 220) Bool.false → Eq (f 215) Bool.true → Eq (f 183) Bool.true → Eq (f 231) Bool.true → Eq (f 196) Bool.false → Eq (f 192) Bool.false → Eq (f 212) Bool.true → Eq (f 178) Bool.false → Eq (f 185) Bool.true → Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 265) Bool.false → Eq (f 269) Bool.false → Eq (f 270) Bool.false → Eq (f 272) Bool.false → Eq (f 245) Bool.false → Eq (f 243) Bool.false → Eq (f 253) Bool.false → Eq (f 213) Bool.false → Eq (f 221) Bool.false → Eq (f 225) Bool.false → Eq (f 229) Bool.false → Eq (f 205) Bool.false → Eq (f 177) Bool.false → Eq (f 216) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 252) Bool.false → False
abbrev C92 (f : Nat → Bool) : Prop := Eq (f 261) Bool.false → Eq (f 263) Bool.false → Eq (f 265) Bool.false → Eq (f 270) Bool.false → Eq (f 275) Bool.true → Eq (f 258) Bool.true → Eq (f 259) Bool.true → Eq (f 233) Bool.true → Eq (f 244) Bool.false → Eq (f 242) Bool.true → Eq (f 205) Bool.false → Eq (f 211) Bool.true → Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 177) Bool.false → Eq (f 183) Bool.true → Eq (f 216) Bool.false → Eq (f 228) Bool.false → Eq (f 234) Bool.false → Eq (f 252) Bool.false → Eq (f 231) Bool.true → Eq (f 196) Bool.false → Eq (f 192) Bool.false → Eq (f 212) Bool.true → Eq (f 185) Bool.true → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C92 f :=
  let r1 : C1 f := m.red 210 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 211 1 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 231 1 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 258 1 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 181 2 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 212 3 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 173 5 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 242 8 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 220 11 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 231 11 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 185 13 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 183 14 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 231 14 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 212 15 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 183 16 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 226 16 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 243 16 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 225 17 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 197 18 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 193 19 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 173 21 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 233 21 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 189 22 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 211 22 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 214 22 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 215 22 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 211 24 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 208 25 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 185 26 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 207 26 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 158 27 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 204 27 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 215 27 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 155 28 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 186 28 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 203 28 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 154 29 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 157 29 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 173 29 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 123 30 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 182 30 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 180 31 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 151 32 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 209 33 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 157 37 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 183 38 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 162 40 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 160 41 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 191 42 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 172 43 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 171 44 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 187 44 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 185 45 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 166 46 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 183 46 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 164 47 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 165 47 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 135 48 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 137 48 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 133 50 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 130 53 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 123 55 (Eq.refl Bool.true)
  let r63 : C63 f := m.red 122 57 (Eq.refl Bool.true)
  let r64 : C64 f := m.red 128 57 (Eq.refl Bool.true)
  let r65 : C65 f := m.red 155 60 (Eq.refl Bool.true)
  let r66 : C66 f := m.red 149 63 (Eq.refl Bool.true)
  let r67 : C67 f := m.red 111 74 (Eq.refl Bool.true)
  let r68 : C68 f := m.red 100 79 (Eq.refl Bool.true)
  let r69 : C69 f := m.blue 187 1 (Eq.refl Bool.true)
  let r70 : C70 f := m.blue 178 2 (Eq.refl Bool.true)
  let r71 : C71 f := m.blue 190 5 (Eq.refl Bool.true)
  let r72 : C72 f := m.blue 154 6 (Eq.refl Bool.true)
  let r73 : C73 f := m.blue 123 7 (Eq.refl Bool.true)
  let r74 : C74 f := m.blue 149 8 (Eq.refl Bool.true)
  let r75 : C75 f := m.blue 126 9 (Eq.refl Bool.true)
  let r76 : C76 f := m.blue 128 9 (Eq.refl Bool.true)
  let r77 : C77 f := m.blue 100 11 (Eq.refl Bool.true)
  let r78 : C78 f := m.pair 3 (Eq.refl Bool.true)
  let r79 : C79 f := m.pair 19 (Eq.refl Bool.true)
  let r80 : C80 f := m.pair 20 (Eq.refl Bool.true)
  let r81 : C81 f := m.pair 36 (Eq.refl Bool.true)
  let r82 : C82 f := m.pair 45 (Eq.refl Bool.true)
  let r83 : C83 f := m.pair 47 (Eq.refl Bool.true)
  let r84 : C84 f := m.pair 66 (Eq.refl Bool.true)
  let r85 : C85 f := m.pair 67 (Eq.refl Bool.true)
  let r86 : C86 f := m.pair 76 (Eq.refl Bool.true)
  let r87 : C87 f := m.last
  let r88 : C88 f := m.previous
  let r89 : C89 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    let v0 : Eq (f 238) Bool.false := no (fun opposite => r80 opposite a1)
    let v1 : Eq (f 208) Bool.false := no (fun opposite => r28 opposite a3 a1)
    let v2 : Eq (f 191) Bool.false := no (fun opposite => r49 opposite a3 a0)
    let v3 : Eq (f 188) Bool.false := no (fun opposite => r82 opposite a3)
    let v4 : Eq (f 250) Bool.false := no (fun opposite => r8 a5 opposite a1)
    let v5 : Eq (f 226) Bool.false := no (fun opposite => r16 opposite a5 a1)
    let v6 : Eq (f 206) Bool.false := no (fun opposite => r81 opposite a5)
    let v7 : Eq (f 189) Bool.false := no (fun opposite => r23 opposite a6 a3)
    let v8 : Eq (f 180) Bool.false := no (fun opposite => r42 opposite a6 a5)
    let v9 : Eq (f 197) Bool.false := no (fun opposite => r19 opposite a12 a3)
    let v10 : Eq (f 172) Bool.false := no (fun opposite => r50 opposite a12 a1)
    let v11 : Eq (f 199) Bool.false := no (fun opposite => r15 a13 opposite a12)
    let v12 : Eq (f 232) Bool.false := no (fun opposite => r3 a14 opposite a3)
    let v13 : Eq (f 204) Bool.false := no (fun opposite => r32 opposite a14 a1)
    let v14 : Eq (f 203) Bool.false := no (fun opposite => r36 opposite a14 a2)
    let v15 : Eq (f 187) Bool.false := no (fun opposite => r52 opposite a14 a0)
    let v16 : Eq (f 184) Bool.false := no (fun opposite => r83 opposite a14)
    let v17 : Eq (f 193) Bool.false := no (fun opposite => r20 opposite a17 a14)
    let v18 : Eq (f 154) Bool.false := no (fun opposite => r37 opposite a13 a17)
    let v19 : Eq (f 182) Bool.false := no (fun opposite => r41 opposite a17 a5)
    let v20 : Eq (f 166) Bool.false := no (fun opposite => r54 opposite a17 a1)
    let v21 : Eq (f 198) Bool.false := no (fun opposite => r11 a19 opposite a6)
    let v22 : Eq (f 194) Bool.false := no (fun opposite => r21 a20 opposite a12)
    let v23 : Eq (f 202) Bool.false := no (fun opposite => r39 a20 opposite a14)
    let v24 : Eq (f 201) Bool.true := yes (fun opposite => r69 v15 v3 v7 a7 v2 a16 v17 v22 a8 a15 v9 v21 v11 a9 opposite v23 v14)
    let v25 : Eq (f 186) Bool.true := yes (fun opposite => r70 a18 v8 v19 v16 opposite v3 a7 a16 v22 a15 v21 a9 v23 v13 v6 v1 a10)
    let v26 : Eq (f 160) Bool.false := no (fun opposite => r48 opposite v24 a5)
    let v27 : Eq (f 214) Bool.false := no (fun opposite => r35 v25 opposite a5)
    r72 v18 v26 v20 v10 a18 v16 a7 a15 v23 v1 v27 a11 v5 v12 v0 a4 v4
  let r90 : C90 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 =>
    let v0 : Eq (f 277) Bool.false := no (fun opposite => r87 opposite)
    let v1 : Eq (f 276) Bool.false := no (fun opposite => r88 opposite)
    let v2 : Eq (f 254) Bool.false := no (fun opposite => r22 a16 opposite a6)
    let v3 : Eq (f 208) Bool.false := no (fun opposite => r28 opposite a16 a7)
    let v4 : Eq (f 207) Bool.false := no (fun opposite => r30 opposite a16 a11)
    let v5 : Eq (f 191) Bool.false := no (fun opposite => r49 opposite a16 a6)
    let v6 : Eq (f 188) Bool.false := no (fun opposite => r82 opposite a16)
    let v7 : Eq (f 209) Bool.false := no (fun opposite => r44 opposite a17 a6)
    let v8 : Eq (f 206) Bool.false := no (fun opposite => r81 opposite a17)
    let v9 : Eq (f 189) Bool.false := no (fun opposite => r23 opposite a19 a16)
    let v10 : Eq (f 235) Bool.false := no (fun opposite => r27 a19 opposite a11)
    let v11 : Eq (f 180) Bool.false := no (fun opposite => r42 opposite a19 a17)
    let v12 : Eq (f 164) Bool.false := no (fun opposite => r56 opposite a19 a7)
    let v13 : Eq (f 144) Bool.false := no (fun opposite => r85 opposite a19)
    let v14 : Eq (f 197) Bool.false := no (fun opposite => r19 opposite a23 a16)
    let v15 : Eq (f 237) Bool.false := no (fun opposite => r26 a23 opposite a11)
    let v16 : Eq (f 172) Bool.false := no (fun opposite => r50 opposite a23 a7)
    let v17 : Eq (f 171) Bool.false := no (fun opposite => r51 opposite a23 a11)
    let v18 : Eq (f 155) Bool.false := no (fun opposite => r65 opposite a23 a6)
    let v19 : Eq (f 199) Bool.false := no (fun opposite => r15 a25 opposite a23)
    let v20 : Eq (f 151) Bool.false := no (fun opposite => r43 opposite a25 a23)
    let v21 : Eq (f 133) Bool.false := no (fun opposite => r60 opposite a25 a16)
    let v22 : Eq (f 232) Bool.false := no (fun opposite => r3 a30 opposite a16)
    let v23 : Eq (f 204) Bool.false := no (fun opposite => r32 opposite a30 a7)
    let v24 : Eq (f 135) Bool.false := no (fun opposite => r58 opposite a25 a30)
    let v25 : Eq (f 184) Bool.false := no (fun opposite => r83 opposite a30)
    let v26 : Eq (f 218) Bool.false := no (fun opposite => r6 a33 a23 opposite)
    let v27 : Eq (f 227) Bool.false := no (fun opposite => r14 a33 opposite a17)
    let v28 : Eq (f 193) Bool.false := no (fun opposite => r20 opposite a33 a30)
    let v29 : Eq (f 182) Bool.false := no (fun opposite => r41 opposite a33 a17)
    let v30 : Eq (f 166) Bool.false := no (fun opposite => r54 opposite a33 a7)
    let v31 : Eq (f 165) Bool.false := no (fun opposite => r57 opposite a33 a11)
    let v32 : Eq (f 149) Bool.false := no (fun opposite => r66 opposite a33 a6)
    let v33 : Eq (f 146) Bool.false := no (fun opposite => r84 opposite a33)
    let v34 : Eq (f 181) Bool.false := no (fun opposite => r5 opposite a25 a35)
    let v35 : Eq (f 198) Bool.false := no (fun opposite => r11 a35 opposite a19)
    let v36 : Eq (f 158) Bool.false := no (fun opposite => r31 opposite a35 a33)
    let v37 : Eq (f 137) Bool.false := no (fun opposite => r59 opposite a35 a16)
    let v38 : Eq (f 128) Bool.false := no (fun opposite => r64 opposite a35 a17)
    let v39 : Eq (f 111) Bool.false := no (fun opposite => r67 opposite a35 a11)
    let v40 : Eq (f 157) Bool.true := yes (fun opposite => r74 v32 opposite v31 a36 v34 v9 v14 a18 a12 a13 a15 v15 a8 a10 a0 a3 v0)
    let v41 : Eq (f 236) Bool.true := yes (fun opposite => r76 v38 v37 v33 v18 v12 a36 v29 v5 a21 v7 v26 v27 opposite a8 v2 a1 a5)
    let v42 : Eq (f 186) Bool.false := no (fun opposite => r38 v40 opposite a23)
    let v43 : Eq (f 194) Bool.false := no (fun opposite => r45 v40 opposite a30)
    let v44 : Eq (f 214) Bool.false := no (fun opposite => r25 opposite v41 a7)
    let v45 : Eq (f 130) Bool.false := no (fun opposite => r61 opposite a25 v41)
    let v46 : Eq (f 202) Bool.true := yes (fun opposite => r70 a34 v11 v29 v25 v42 v6 a20 a32 v43 a31 v35 a21 opposite v23 v8 v3 a22)
    let v47 : Eq (f 162) Bool.false := no (fun opposite => r47 opposite v46 a17)
    let v48 : Eq (f 126) Bool.false := no (fun opposite => r86 opposite v46)
    let v49 : Eq (f 153) Bool.true := yes (fun opposite => r75 v48 v24 v13 opposite v47 v17 v11 v9 v35 v4 a26 a14 a28 a9 a29 a0 a4)
    let v50 : Eq (f 123) Bool.false := no (fun opposite => r40 opposite v49 a25)
    let v51 : Eq (f 179) Bool.true := yes (fun opposite => r73 v50 v45 v37 v13 v20 v36 v31 v16 opposite v42 v28 a21 v4 v44 a13 a27 v10)
    let v52 : Eq (f 122) Bool.false := no (fun opposite => r63 opposite v51 v41)
    let v53 : Eq (f 100) Bool.false := no (fun opposite => r68 opposite v51 a7)
    r77 v53 v39 v52 v21 v13 v18 v30 a24 v6 v19 a22 a13 v22 a9 v2 a2 v1
  let r91 : C91 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 =>
    let v0 : Eq (f 173) Bool.false := no (fun opposite => r89 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 opposite)
    r90 a20 a21 a22 a23 a24 a25 a0 a1 a26 a27 a28 a2 a29 a30 a31 a32 a3 a5 a33 a6 a7 a9 a10 a12 a34 a13 a35 a36 a37 a38 a14 a15 a16 a17 a18 a19 v0
  let r92 : C92 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 =>
    let v0 : Eq (f 277) Bool.false := no (fun opposite => r87 opposite)
    let v1 : Eq (f 276) Bool.false := no (fun opposite => r88 opposite)
    let v2 : Eq (f 272) Bool.false := no (fun opposite => r78 opposite a4)
    let v3 : Eq (f 260) Bool.false := no (fun opposite => r4 a5 a6 opposite)
    let v4 : Eq (f 243) Bool.false := no (fun opposite => r17 opposite a6 a4)
    let v5 : Eq (f 240) Bool.false := no (fun opposite => r79 opposite a6)
    let v6 : Eq (f 254) Bool.false := no (fun opposite => r22 a7 opposite a4)
    let v7 : Eq (f 207) Bool.false := no (fun opposite => r30 opposite a7 a6)
    let v8 : Eq (f 191) Bool.false := no (fun opposite => r49 opposite a7 a4)
    let v9 : Eq (f 188) Bool.false := no (fun opposite => r82 opposite a7)
    let v10 : Eq (f 250) Bool.false := no (fun opposite => r8 a9 opposite a5)
    let v11 : Eq (f 225) Bool.false := no (fun opposite => r18 opposite a9 a6)
    let v12 : Eq (f 209) Bool.false := no (fun opposite => r44 opposite a9 a4)
    let v13 : Eq (f 189) Bool.false := no (fun opposite => r23 opposite a11 a7)
    let v14 : Eq (f 255) Bool.false := no (fun opposite => r24 a11 a7 opposite)
    let v15 : Eq (f 235) Bool.false := no (fun opposite => r27 a11 opposite a6)
    let v16 : Eq (f 164) Bool.false := no (fun opposite => r56 opposite a11 a5)
    let v17 : Eq (f 144) Bool.false := no (fun opposite => r85 opposite a11)
    let v18 : Eq (f 197) Bool.false := no (fun opposite => r12 a16 opposite a11)
    let v19 : Eq (f 155) Bool.false := no (fun opposite => r34 opposite a16 a11)
    let v20 : Eq (f 221) Bool.false := no (fun opposite => r46 a16 opposite a6)
    let v21 : Eq (f 229) Bool.false := no (fun opposite => r55 a16 opposite a4)
    let v22 : Eq (f 133) Bool.false := no (fun opposite => r60 opposite a16 a7)
    let v23 : Eq (f 232) Bool.false := no (fun opposite => r3 a21 opposite a7)
    let v24 : Eq (f 220) Bool.false := no (fun opposite => r9 opposite a21 a9)
    let v25 : Eq (f 253) Bool.false := no (fun opposite => r10 a21 a9 opposite)
    let v26 : Eq (f 245) Bool.false := no (fun opposite => r13 a21 opposite a6)
    let v27 : Eq (f 210) Bool.false := no (fun opposite => r1 opposite a11 a24)
    let v28 : Eq (f 213) Bool.false := no (fun opposite => r2 a11 a24 opposite)
    let v29 : Eq (f 227) Bool.false := no (fun opposite => r14 a24 opposite a9)
    let v30 : Eq (f 193) Bool.false := no (fun opposite => r20 opposite a24 a21)
    let v31 : Eq (f 182) Bool.false := no (fun opposite => r41 opposite a24 a9)
    let v32 : Eq (f 166) Bool.false := no (fun opposite => r54 opposite a24 a5)
    let v33 : Eq (f 165) Bool.false := no (fun opposite => r57 opposite a24 a6)
    let v34 : Eq (f 149) Bool.false := no (fun opposite => r66 opposite a24 a4)
    let v35 : Eq (f 146) Bool.false := no (fun opposite => r84 opposite a24)
    let v36 : Eq (f 181) Bool.false := no (fun opposite => r5 opposite a16 a25)
    let v37 : Eq (f 237) Bool.false := no (fun opposite => r29 a25 a11 opposite)
    let v38 : Eq (f 158) Bool.false := no (fun opposite => r31 opposite a25 a24)
    let v39 : Eq (f 230) Bool.false := no (fun opposite => r53 a25 opposite a4)
    let v40 : Eq (f 137) Bool.false := no (fun opposite => r59 opposite a25 a7)
    let v41 : Eq (f 128) Bool.false := no (fun opposite => r64 opposite a25 a9)
    let v42 : Eq (f 111) Bool.false := no (fun opposite => r67 opposite a25 a6)
    let v43 : Eq (f 215) Bool.true := yes (fun opposite => r71 a12 a13 a14 a10 v27 opposite v24 v11 v39 v15 v5 v26 v10 v14 v3 a2 a3)
    let v44 : Eq (f 218) Bool.false := no (fun opposite => r6 a24 v43 opposite)
    let v45 : Eq (f 199) Bool.false := no (fun opposite => r15 a16 opposite v43)
    let v46 : Eq (f 269) Bool.false := no (fun opposite => r33 v43 a9 opposite)
    let v47 : Eq (f 151) Bool.false := no (fun opposite => r43 opposite a16 v43)
    let v48 : Eq (f 172) Bool.false := no (fun opposite => r50 opposite v43 a5)
    let v49 : Eq (f 178) Bool.true := yes (fun opposite => r91 a4 a5 a6 a7 a8 a9 a11 a12 a13 a14 v27 v24 v43 a16 a21 a22 a23 a24 opposite a25 a0 a1 a2 v46 a3 v2 v26 v4 v25 v28 v20 v11 v21 a10 a15 a17 a18 a19 a20)
    let v50 : Eq (f 173) Bool.false := no (fun opposite => r7 opposite v49 a16)
    let v51 : Eq (f 123) Bool.false := no (fun opposite => r62 opposite v49 a7)
    let v52 : Eq (f 157) Bool.true := yes (fun opposite => r74 v34 opposite v33 v50 v36 v13 v18 a10 v28 v20 v21 v37 v26 v25 a0 v46 v0)
    let v53 : Eq (f 236) Bool.true := yes (fun opposite => r76 v41 v40 v35 v19 v16 v50 v31 v8 a14 v12 v44 v29 opposite v26 v6 a1 v2)
    let v54 : Eq (f 186) Bool.false := no (fun opposite => r38 v52 opposite v43)
    let v55 : Eq (f 214) Bool.false := no (fun opposite => r25 opposite v53 a5)
    let v56 : Eq (f 130) Bool.false := no (fun opposite => r61 opposite a16 v53)
    let v57 : Eq (f 179) Bool.true := yes (fun opposite => r73 v51 v56 v40 v17 v47 v38 v33 v48 opposite v54 v30 a14 v7 v55 v20 a18 v15)
    let v58 : Eq (f 122) Bool.false := no (fun opposite => r63 opposite v57 v53)
    let v59 : Eq (f 100) Bool.false := no (fun opposite => r68 opposite v57 a5)
    r77 v59 v42 v58 v22 v17 v19 v32 a15 v9 v45 v27 v20 v23 v4 v6 a2 v1
  r92

end W117Case1846

#print axioms W117Case1846.historical

namespace W117Case1964


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

set_option maxRecDepth 8192

/-! Each numbered predicate excludes the negation of one signed clause. Indices are zero-based. -/
abbrev C1 (f : Nat → Bool) : Prop := Eq (f 172) Bool.true → Eq (f 173) Bool.true → Eq (f 174) Bool.true → False
abbrev C2 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 174) Bool.true → Eq (f 175) Bool.true → False
abbrev C3 (f : Nat → Bool) : Prop := Eq (f 145) Bool.true → Eq (f 148) Bool.true → Eq (f 151) Bool.true → False
abbrev C4 (f : Nat → Bool) : Prop := Eq (f 145) Bool.true → Eq (f 151) Bool.true → Eq (f 157) Bool.true → False
abbrev C5 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 180) Bool.true → Eq (f 187) Bool.true → False
abbrev C6 (f : Nat → Bool) : Prop := Eq (f 221) Bool.true → Eq (f 228) Bool.true → Eq (f 235) Bool.true → False
abbrev C7 (f : Nat → Bool) : Prop := Eq (f 225) Bool.true → Eq (f 232) Bool.true → Eq (f 239) Bool.true → False
abbrev C8 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 220) Bool.true → Eq (f 228) Bool.true → False
abbrev C9 (f : Nat → Bool) : Prop := Eq (f 203) Bool.true → Eq (f 212) Bool.true → Eq (f 221) Bool.true → False
abbrev C10 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 221) Bool.true → Eq (f 230) Bool.true → False
abbrev C11 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 184) Bool.true → Eq (f 194) Bool.true → False
abbrev C12 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 144) Bool.true → Eq (f 155) Bool.true → False
abbrev C13 (f : Nat → Bool) : Prop := Eq (f 161) Bool.true → Eq (f 174) Bool.true → Eq (f 187) Bool.true → False
abbrev C14 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 225) Bool.true → Eq (f 238) Bool.true → False
abbrev C15 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 228) Bool.true → Eq (f 244) Bool.true → False
abbrev C16 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 229) Bool.true → Eq (f 246) Bool.true → False
abbrev C17 (f : Nat → Bool) : Prop := Eq (f 173) Bool.true → Eq (f 191) Bool.true → Eq (f 209) Bool.true → False
abbrev C18 (f : Nat → Bool) : Prop := Eq (f 176) Bool.true → Eq (f 194) Bool.true → Eq (f 212) Bool.true → False
abbrev C19 (f : Nat → Bool) : Prop := Eq (f 210) Bool.true → Eq (f 228) Bool.true → Eq (f 246) Bool.true → False
abbrev C20 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 193) Bool.true → Eq (f 212) Bool.true → False
abbrev C21 (f : Nat → Bool) : Prop := Eq (f 190) Bool.true → Eq (f 209) Bool.true → Eq (f 228) Bool.true → False
abbrev C22 (f : Nat → Bool) : Prop := Eq (f 209) Bool.true → Eq (f 228) Bool.true → Eq (f 247) Bool.true → False
abbrev C23 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 153) Bool.true → Eq (f 173) Bool.true → False
abbrev C24 (f : Nat → Bool) : Prop := Eq (f 154) Bool.true → Eq (f 174) Bool.true → Eq (f 194) Bool.true → False
abbrev C25 (f : Nat → Bool) : Prop := Eq (f 192) Bool.true → Eq (f 212) Bool.true → Eq (f 232) Bool.true → False
abbrev C26 (f : Nat → Bool) : Prop := Eq (f 145) Bool.true → Eq (f 166) Bool.true → Eq (f 187) Bool.true → False
abbrev C27 (f : Nat → Bool) : Prop := Eq (f 152) Bool.true → Eq (f 173) Bool.true → Eq (f 194) Bool.true → False
abbrev C28 (f : Nat → Bool) : Prop := Eq (f 129) Bool.true → Eq (f 151) Bool.true → Eq (f 173) Bool.true → False
abbrev C29 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 209) Bool.true → Eq (f 231) Bool.true → False
abbrev C30 (f : Nat → Bool) : Prop := Eq (f 122) Bool.true → Eq (f 145) Bool.true → Eq (f 168) Bool.true → False
abbrev C31 (f : Nat → Bool) : Prop := Eq (f 162) Bool.true → Eq (f 187) Bool.true → Eq (f 212) Bool.true → False
abbrev C32 (f : Nat → Bool) : Prop := Eq (f 196) Bool.true → Eq (f 221) Bool.true → Eq (f 246) Bool.true → False
abbrev C33 (f : Nat → Bool) : Prop := Eq (f 221) Bool.true → Eq (f 246) Bool.true → Eq (f 271) Bool.true → False
abbrev C34 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 160) Bool.true → Eq (f 187) Bool.true → False
abbrev C35 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 201) Bool.true → Eq (f 228) Bool.true → False
abbrev C36 (f : Nat → Bool) : Prop := Eq (f 217) Bool.true → Eq (f 246) Bool.true → Eq (f 275) Bool.true → False
abbrev C37 (f : Nat → Bool) : Prop := Eq (f 163) Bool.true → Eq (f 194) Bool.true → Eq (f 225) Bool.true → False
abbrev C38 (f : Nat → Bool) : Prop := Eq (f 197) Bool.true → Eq (f 228) Bool.true → Eq (f 259) Bool.true → False
abbrev C39 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 221) Bool.true → Eq (f 255) Bool.true → False
abbrev C40 (f : Nat → Bool) : Prop := Eq (f 151) Bool.true → Eq (f 188) Bool.true → Eq (f 225) Bool.true → False
abbrev C41 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 171) Bool.true → Eq (f 209) Bool.true → False
abbrev C42 (f : Nat → Bool) : Prop := Eq (f 136) Bool.true → Eq (f 174) Bool.true → Eq (f 212) Bool.true → False
abbrev C43 (f : Nat → Bool) : Prop := Eq (f 156) Bool.true → Eq (f 194) Bool.true → Eq (f 232) Bool.true → False
abbrev C44 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 212) Bool.true → Eq (f 250) Bool.true → False
abbrev C45 (f : Nat → Bool) : Prop := Eq (f 183) Bool.true → Eq (f 221) Bool.true → Eq (f 259) Bool.true → False
abbrev C46 (f : Nat → Bool) : Prop := Eq (f 187) Bool.true → Eq (f 225) Bool.true → Eq (f 263) Bool.true → False
abbrev C47 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 173) Bool.true → Eq (f 213) Bool.true → False
abbrev C48 (f : Nat → Bool) : Prop := Eq (f 145) Bool.true → Eq (f 185) Bool.true → Eq (f 225) Bool.true → False
abbrev C49 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 174) Bool.true → Eq (f 215) Bool.true → False
abbrev C50 (f : Nat → Bool) : Prop := Eq (f 108) Bool.true → Eq (f 151) Bool.true → Eq (f 194) Bool.true → False
abbrev C51 (f : Nat → Bool) : Prop := Eq (f 127) Bool.true → Eq (f 174) Bool.true → Eq (f 221) Bool.true → False
abbrev C52 (f : Nat → Bool) : Prop := Eq (f 165) Bool.true → Eq (f 212) Bool.true → Eq (f 259) Bool.true → False
abbrev C53 (f : Nat → Bool) : Prop := Eq (f 181) Bool.true → Eq (f 228) Bool.true → Eq (f 275) Bool.true → False
abbrev C54 (f : Nat → Bool) : Prop := Eq (f 159) Bool.true → Eq (f 209) Bool.true → Eq (f 259) Bool.true → False
abbrev C55 (f : Nat → Bool) : Prop := Eq (f 167) Bool.true → Eq (f 221) Bool.true → Eq (f 275) Bool.true → False
abbrev C56 (f : Nat → Bool) : Prop := Eq (f 118) Bool.true → Eq (f 173) Bool.true → Eq (f 228) Bool.true → False
abbrev C57 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 150) Bool.true → Eq (f 212) Bool.true → False
abbrev C58 (f : Nat → Bool) : Prop := Eq (f 143) Bool.true → Eq (f 209) Bool.true → Eq (f 275) Bool.true → False
abbrev C59 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 158) Bool.true → Eq (f 228) Bool.true → False
abbrev C60 (f : Nat → Bool) : Prop := Eq (f 133) Bool.true → Eq (f 204) Bool.true → Eq (f 275) Bool.true → False
abbrev C61 (f : Nat → Bool) : Prop := Eq (f 115) Bool.true → Eq (f 187) Bool.true → Eq (f 259) Bool.true → False
abbrev C62 (f : Nat → Bool) : Prop := Eq (f 88) Bool.true → Eq (f 174) Bool.true → Eq (f 260) Bool.true → False
abbrev C63 (f : Nat → Bool) : Prop := Eq (f 152) Bool.false → Eq (f 153) Bool.false → Eq (f 154) Bool.false → Eq (f 155) Bool.false → Eq (f 156) Bool.false → Eq (f 157) Bool.false → Eq (f 158) Bool.false → Eq (f 159) Bool.false → Eq (f 160) Bool.false → Eq (f 161) Bool.false → Eq (f 162) Bool.false → Eq (f 163) Bool.false → Eq (f 164) Bool.false → Eq (f 165) Bool.false → Eq (f 166) Bool.false → Eq (f 167) Bool.false → Eq (f 168) Bool.false → False
abbrev C64 (f : Nat → Bool) : Prop := Eq (f 190) Bool.false → Eq (f 191) Bool.false → Eq (f 192) Bool.false → Eq (f 193) Bool.false → Eq (f 194) Bool.false → Eq (f 195) Bool.false → Eq (f 196) Bool.false → Eq (f 197) Bool.false → Eq (f 198) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → Eq (f 201) Bool.false → Eq (f 202) Bool.false → Eq (f 203) Bool.false → Eq (f 204) Bool.false → Eq (f 205) Bool.false → Eq (f 206) Bool.false → False
abbrev C65 (f : Nat → Bool) : Prop := Eq (f 195) Bool.false → Eq (f 196) Bool.false → Eq (f 197) Bool.false → Eq (f 198) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → Eq (f 201) Bool.false → Eq (f 202) Bool.false → Eq (f 203) Bool.false → Eq (f 204) Bool.false → Eq (f 205) Bool.false → Eq (f 206) Bool.false → Eq (f 207) Bool.false → Eq (f 208) Bool.false → Eq (f 209) Bool.false → Eq (f 210) Bool.false → Eq (f 211) Bool.false → False
abbrev C66 (f : Nat → Bool) : Prop := Eq (f 172) Bool.false → Eq (f 175) Bool.false → Eq (f 178) Bool.false → Eq (f 181) Bool.false → Eq (f 184) Bool.false → Eq (f 187) Bool.false → Eq (f 190) Bool.false → Eq (f 193) Bool.false → Eq (f 196) Bool.false → Eq (f 199) Bool.false → Eq (f 202) Bool.false → Eq (f 205) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → False
abbrev C67 (f : Nat → Bool) : Prop := Eq (f 187) Bool.false → Eq (f 190) Bool.false → Eq (f 193) Bool.false → Eq (f 196) Bool.false → Eq (f 199) Bool.false → Eq (f 202) Bool.false → Eq (f 205) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 223) Bool.false → Eq (f 226) Bool.false → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 235) Bool.false → False
abbrev C68 (f : Nat → Bool) : Prop := Eq (f 190) Bool.false → Eq (f 193) Bool.false → Eq (f 196) Bool.false → Eq (f 199) Bool.false → Eq (f 202) Bool.false → Eq (f 205) Bool.false → Eq (f 208) Bool.false → Eq (f 211) Bool.false → Eq (f 214) Bool.false → Eq (f 217) Bool.false → Eq (f 220) Bool.false → Eq (f 223) Bool.false → Eq (f 226) Bool.false → Eq (f 229) Bool.false → Eq (f 232) Bool.false → Eq (f 235) Bool.false → Eq (f 238) Bool.false → False
abbrev C69 (f : Nat → Bool) : Prop := Eq (f 136) Bool.false → Eq (f 140) Bool.false → Eq (f 144) Bool.false → Eq (f 148) Bool.false → Eq (f 152) Bool.false → Eq (f 156) Bool.false → Eq (f 160) Bool.false → Eq (f 164) Bool.false → Eq (f 168) Bool.false → Eq (f 172) Bool.false → Eq (f 176) Bool.false → Eq (f 180) Bool.false → Eq (f 184) Bool.false → Eq (f 188) Bool.false → Eq (f 192) Bool.false → Eq (f 196) Bool.false → Eq (f 200) Bool.false → False
abbrev C70 (f : Nat → Bool) : Prop := Eq (f 190) Bool.false → Eq (f 195) Bool.false → Eq (f 200) Bool.false → Eq (f 205) Bool.false → Eq (f 210) Bool.false → Eq (f 215) Bool.false → Eq (f 220) Bool.false → Eq (f 225) Bool.false → Eq (f 230) Bool.false → Eq (f 235) Bool.false → Eq (f 240) Bool.false → Eq (f 245) Bool.false → Eq (f 250) Bool.false → Eq (f 255) Bool.false → Eq (f 260) Bool.false → Eq (f 265) Bool.false → Eq (f 270) Bool.false → False
abbrev C71 (f : Nat → Bool) : Prop := Eq (f 108) Bool.false → Eq (f 115) Bool.false → Eq (f 122) Bool.false → Eq (f 129) Bool.false → Eq (f 136) Bool.false → Eq (f 143) Bool.false → Eq (f 150) Bool.false → Eq (f 157) Bool.false → Eq (f 164) Bool.false → Eq (f 171) Bool.false → Eq (f 178) Bool.false → Eq (f 185) Bool.false → Eq (f 192) Bool.false → Eq (f 199) Bool.false → Eq (f 206) Bool.false → Eq (f 213) Bool.false → Eq (f 220) Bool.false → False
abbrev C72 (f : Nat → Bool) : Prop := Eq (f 143) Bool.false → Eq (f 151) Bool.false → Eq (f 159) Bool.false → Eq (f 167) Bool.false → Eq (f 175) Bool.false → Eq (f 183) Bool.false → Eq (f 191) Bool.false → Eq (f 199) Bool.false → Eq (f 207) Bool.false → Eq (f 215) Bool.false → Eq (f 223) Bool.false → Eq (f 231) Bool.false → Eq (f 239) Bool.false → Eq (f 247) Bool.false → Eq (f 255) Bool.false → Eq (f 263) Bool.false → Eq (f 271) Bool.false → False
abbrev C73 (f : Nat → Bool) : Prop := Eq (f 118) Bool.false → Eq (f 127) Bool.false → Eq (f 136) Bool.false → Eq (f 145) Bool.false → Eq (f 154) Bool.false → Eq (f 163) Bool.false → Eq (f 172) Bool.false → Eq (f 181) Bool.false → Eq (f 190) Bool.false → Eq (f 199) Bool.false → Eq (f 208) Bool.false → Eq (f 217) Bool.false → Eq (f 226) Bool.false → Eq (f 235) Bool.false → Eq (f 244) Bool.false → Eq (f 253) Bool.false → Eq (f 262) Bool.false → False
abbrev C74 (f : Nat → Bool) : Prop := Eq (f 246) Bool.true → Eq (f 262) Bool.true → False
abbrev C75 (f : Nat → Bool) : Prop := Eq (f 240) Bool.true → Eq (f 259) Bool.true → False
abbrev C76 (f : Nat → Bool) : Prop := Eq (f 228) Bool.true → Eq (f 253) Bool.true → False
abbrev C77 (f : Nat → Bool) : Prop := Eq (f 214) Bool.true → Eq (f 246) Bool.true → False
abbrev C78 (f : Nat → Bool) : Prop := Eq (f 212) Bool.true → Eq (f 245) Bool.true → False
abbrev C79 (f : Nat → Bool) : Prop := Eq (f 178) Bool.true → Eq (f 228) Bool.true → False
abbrev C80 (f : Nat → Bool) : Prop := Eq (f 174) Bool.true → Eq (f 226) Bool.true → False
abbrev C81 (f : Nat → Bool) : Prop := Eq (f 164) Bool.true → Eq (f 221) Bool.true → False
abbrev C82 (f : Nat → Bool) : Prop := Eq (f 140) Bool.true → Eq (f 209) Bool.true → False
abbrev C83 (f : Nat → Bool) : Prop := Eq (f 262) Bool.false → Eq (f 263) Bool.false → Eq (f 265) Bool.false → Eq (f 270) Bool.false → Eq (f 271) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 198) Bool.false → Eq (f 193) Bool.false → Eq (f 203) Bool.false → Eq (f 223) Bool.false → Eq (f 228) Bool.true → Eq (f 153) Bool.false → Eq (f 143) Bool.false → Eq (f 133) Bool.true → Eq (f 158) Bool.false → Eq (f 148) Bool.false → Eq (f 168) Bool.false → Eq (f 163) Bool.false → Eq (f 188) Bool.false → Eq (f 173) Bool.true → Eq (f 88) Bool.true → Eq (f 202) Bool.false → Eq (f 207) Bool.false → Eq (f 206) Bool.false → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 212) Bool.true → Eq (f 174) Bool.true → Eq (f 195) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → Eq (f 209) Bool.true → Eq (f 187) Bool.true → False
abbrev C84 (f : Nat → Bool) : Prop := Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 198) Bool.false → Eq (f 193) Bool.false → Eq (f 203) Bool.false → Eq (f 223) Bool.false → Eq (f 228) Bool.true → Eq (f 133) Bool.true → Eq (f 173) Bool.true → Eq (f 202) Bool.false → Eq (f 206) Bool.false → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 212) Bool.true → Eq (f 174) Bool.true → Eq (f 195) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → Eq (f 209) Bool.true → Eq (f 187) Bool.false → False
abbrev C85 (f : Nat → Bool) : Prop := Eq (f 265) Bool.false → Eq (f 270) Bool.false → Eq (f 275) Bool.true → Eq (f 259) Bool.true → Eq (f 246) Bool.true → Eq (f 221) Bool.true → Eq (f 208) Bool.false → Eq (f 198) Bool.false → Eq (f 223) Bool.false → Eq (f 228) Bool.true → Eq (f 133) Bool.true → Eq (f 173) Bool.true → Eq (f 88) Bool.true → Eq (f 202) Bool.false → Eq (f 207) Bool.false → Eq (f 206) Bool.false → Eq (f 205) Bool.false → Eq (f 211) Bool.false → Eq (f 212) Bool.true → Eq (f 174) Bool.true → Eq (f 195) Bool.false → Eq (f 199) Bool.false → Eq (f 200) Bool.false → False

theorem historical (f : Nat → Bool) (m : W117Source.Model f) : C85 f :=
  let r1 : C1 f := m.red 172 1 (Eq.refl Bool.true)
  let r2 : C2 f := m.red 173 1 (Eq.refl Bool.true)
  let r3 : C3 f := m.red 145 3 (Eq.refl Bool.true)
  let r4 : C4 f := m.red 145 6 (Eq.refl Bool.true)
  let r5 : C5 f := m.red 173 7 (Eq.refl Bool.true)
  let r6 : C6 f := m.red 221 7 (Eq.refl Bool.true)
  let r7 : C7 f := m.red 225 7 (Eq.refl Bool.true)
  let r8 : C8 f := m.red 212 8 (Eq.refl Bool.true)
  let r9 : C9 f := m.red 203 9 (Eq.refl Bool.true)
  let r10 : C10 f := m.red 212 9 (Eq.refl Bool.true)
  let r11 : C11 f := m.red 174 10 (Eq.refl Bool.true)
  let r12 : C12 f := m.red 133 11 (Eq.refl Bool.true)
  let r13 : C13 f := m.red 161 13 (Eq.refl Bool.true)
  let r14 : C14 f := m.red 212 13 (Eq.refl Bool.true)
  let r15 : C15 f := m.red 212 16 (Eq.refl Bool.true)
  let r16 : C16 f := m.red 212 17 (Eq.refl Bool.true)
  let r17 : C17 f := m.red 173 18 (Eq.refl Bool.true)
  let r18 : C18 f := m.red 176 18 (Eq.refl Bool.true)
  let r19 : C19 f := m.red 210 18 (Eq.refl Bool.true)
  let r20 : C20 f := m.red 174 19 (Eq.refl Bool.true)
  let r21 : C21 f := m.red 190 19 (Eq.refl Bool.true)
  let r22 : C22 f := m.red 209 19 (Eq.refl Bool.true)
  let r23 : C23 f := m.red 133 20 (Eq.refl Bool.true)
  let r24 : C24 f := m.red 154 20 (Eq.refl Bool.true)
  let r25 : C25 f := m.red 192 20 (Eq.refl Bool.true)
  let r26 : C26 f := m.red 145 21 (Eq.refl Bool.true)
  let r27 : C27 f := m.red 152 21 (Eq.refl Bool.true)
  let r28 : C28 f := m.red 129 22 (Eq.refl Bool.true)
  let r29 : C29 f := m.red 187 22 (Eq.refl Bool.true)
  let r30 : C30 f := m.red 122 23 (Eq.refl Bool.true)
  let r31 : C31 f := m.red 162 25 (Eq.refl Bool.true)
  let r32 : C32 f := m.red 196 25 (Eq.refl Bool.true)
  let r33 : C33 f := m.red 221 25 (Eq.refl Bool.true)
  let r34 : C34 f := m.red 133 27 (Eq.refl Bool.true)
  let r35 : C35 f := m.red 174 27 (Eq.refl Bool.true)
  let r36 : C36 f := m.red 217 29 (Eq.refl Bool.true)
  let r37 : C37 f := m.red 163 31 (Eq.refl Bool.true)
  let r38 : C38 f := m.red 197 31 (Eq.refl Bool.true)
  let r39 : C39 f := m.red 187 34 (Eq.refl Bool.true)
  let r40 : C40 f := m.red 151 37 (Eq.refl Bool.true)
  let r41 : C41 f := m.red 133 38 (Eq.refl Bool.true)
  let r42 : C42 f := m.red 136 38 (Eq.refl Bool.true)
  let r43 : C43 f := m.red 156 38 (Eq.refl Bool.true)
  let r44 : C44 f := m.red 174 38 (Eq.refl Bool.true)
  let r45 : C45 f := m.red 183 38 (Eq.refl Bool.true)
  let r46 : C46 f := m.red 187 38 (Eq.refl Bool.true)
  let r47 : C47 f := m.red 133 40 (Eq.refl Bool.true)
  let r48 : C48 f := m.red 145 40 (Eq.refl Bool.true)
  let r49 : C49 f := m.red 133 41 (Eq.refl Bool.true)
  let r50 : C50 f := m.red 108 43 (Eq.refl Bool.true)
  let r51 : C51 f := m.red 127 47 (Eq.refl Bool.true)
  let r52 : C52 f := m.red 165 47 (Eq.refl Bool.true)
  let r53 : C53 f := m.red 181 47 (Eq.refl Bool.true)
  let r54 : C54 f := m.red 159 50 (Eq.refl Bool.true)
  let r55 : C55 f := m.red 167 54 (Eq.refl Bool.true)
  let r56 : C56 f := m.red 118 55 (Eq.refl Bool.true)
  let r57 : C57 f := m.red 88 62 (Eq.refl Bool.true)
  let r58 : C58 f := m.red 143 66 (Eq.refl Bool.true)
  let r59 : C59 f := m.red 88 70 (Eq.refl Bool.true)
  let r60 : C60 f := m.red 133 71 (Eq.refl Bool.true)
  let r61 : C61 f := m.red 115 72 (Eq.refl Bool.true)
  let r62 : C62 f := m.red 88 86 (Eq.refl Bool.true)
  let r63 : C63 f := m.blue 152 1 (Eq.refl Bool.true)
  let r64 : C64 f := m.blue 190 1 (Eq.refl Bool.true)
  let r65 : C65 f := m.blue 195 1 (Eq.refl Bool.true)
  let r66 : C66 f := m.blue 172 3 (Eq.refl Bool.true)
  let r67 : C67 f := m.blue 187 3 (Eq.refl Bool.true)
  let r68 : C68 f := m.blue 190 3 (Eq.refl Bool.true)
  let r69 : C69 f := m.blue 136 4 (Eq.refl Bool.true)
  let r70 : C70 f := m.blue 190 5 (Eq.refl Bool.true)
  let r71 : C71 f := m.blue 108 7 (Eq.refl Bool.true)
  let r72 : C72 f := m.blue 143 8 (Eq.refl Bool.true)
  let r73 : C73 f := m.blue 118 9 (Eq.refl Bool.true)
  let r74 : C74 f := m.pair 16 (Eq.refl Bool.true)
  let r75 : C75 f := m.pair 19 (Eq.refl Bool.true)
  let r76 : C76 f := m.pair 25 (Eq.refl Bool.true)
  let r77 : C77 f := m.pair 32 (Eq.refl Bool.true)
  let r78 : C78 f := m.pair 33 (Eq.refl Bool.true)
  let r79 : C79 f := m.pair 50 (Eq.refl Bool.true)
  let r80 : C80 f := m.pair 52 (Eq.refl Bool.true)
  let r81 : C81 f := m.pair 57 (Eq.refl Bool.true)
  let r82 : C82 f := m.pair 69 (Eq.refl Bool.true)
  let r83 : C83 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 =>
    let v0 : Eq (f 240) Bool.false := no (fun opposite => r75 opposite a6)
    let v1 : Eq (f 217) Bool.false := no (fun opposite => r36 opposite a7 a5)
    let v2 : Eq (f 214) Bool.false := no (fun opposite => r77 opposite a7)
    let v3 : Eq (f 196) Bool.false := no (fun opposite => r32 opposite a8 a7)
    let v4 : Eq (f 183) Bool.false := no (fun opposite => r45 opposite a8 a6)
    let v5 : Eq (f 167) Bool.false := no (fun opposite => r55 opposite a8 a5)
    let v6 : Eq (f 164) Bool.false := no (fun opposite => r81 opposite a8)
    let v7 : Eq (f 235) Bool.false := no (fun opposite => r6 a8 a14 opposite)
    let v8 : Eq (f 210) Bool.false := no (fun opposite => r19 opposite a14 a7)
    let v9 : Eq (f 197) Bool.false := no (fun opposite => r38 opposite a14 a6)
    let v10 : Eq (f 181) Bool.false := no (fun opposite => r53 opposite a14 a5)
    let v11 : Eq (f 253) Bool.false := no (fun opposite => r76 a14 opposite)
    let v12 : Eq (f 204) Bool.false := no (fun opposite => r60 a17 opposite a5)
    let v13 : Eq (f 118) Bool.false := no (fun opposite => r56 opposite a23 a14)
    let v14 : Eq (f 220) Bool.false := no (fun opposite => r8 a30 opposite a14)
    let v15 : Eq (f 230) Bool.false := no (fun opposite => r10 a30 a8 opposite)
    let v16 : Eq (f 244) Bool.false := no (fun opposite => r15 a30 a14 opposite)
    let v17 : Eq (f 229) Bool.false := no (fun opposite => r16 a30 opposite a7)
    let v18 : Eq (f 165) Bool.false := no (fun opposite => r52 opposite a30 a6)
    let v19 : Eq (f 245) Bool.false := no (fun opposite => r78 a30 opposite)
    let v20 : Eq (f 172) Bool.false := no (fun opposite => r1 opposite a23 a31)
    let v21 : Eq (f 175) Bool.false := no (fun opposite => r2 a23 a31 opposite)
    let v22 : Eq (f 201) Bool.false := no (fun opposite => r35 a31 opposite a14)
    let v23 : Eq (f 136) Bool.false := no (fun opposite => r42 opposite a31 a30)
    let v24 : Eq (f 250) Bool.false := no (fun opposite => r44 a31 a30 opposite)
    let v25 : Eq (f 215) Bool.false := no (fun opposite => r49 a17 a31 opposite)
    let v26 : Eq (f 127) Bool.false := no (fun opposite => r51 opposite a31 a8)
    let v27 : Eq (f 260) Bool.false := no (fun opposite => r62 a24 a31 opposite)
    let v28 : Eq (f 226) Bool.false := no (fun opposite => r80 a31 opposite)
    let v29 : Eq (f 191) Bool.false := no (fun opposite => r17 a23 opposite a35)
    let v30 : Eq (f 190) Bool.false := no (fun opposite => r21 opposite a35 a14)
    let v31 : Eq (f 247) Bool.false := no (fun opposite => r22 a35 a14 opposite)
    let v32 : Eq (f 159) Bool.false := no (fun opposite => r54 opposite a35 a6)
    let v33 : Eq (f 140) Bool.false := no (fun opposite => r82 opposite a35)
    let v34 : Eq (f 180) Bool.false := no (fun opposite => r5 a23 opposite a36)
    let v35 : Eq (f 161) Bool.false := no (fun opposite => r13 opposite a31 a36)
    let v36 : Eq (f 231) Bool.false := no (fun opposite => r29 a36 a35 opposite)
    let v37 : Eq (f 162) Bool.false := no (fun opposite => r31 opposite a36 a30)
    let v38 : Eq (f 160) Bool.false := no (fun opposite => r34 a17 opposite a36)
    let v39 : Eq (f 255) Bool.false := no (fun opposite => r39 a36 a8 opposite)
    let v40 : Eq (f 225) Bool.true := yes (fun opposite => r70 v30 a32 a34 a28 v8 v25 v14 opposite v15 v7 v0 v19 v24 v39 v27 a2 a3)
    let v41 : Eq (f 238) Bool.false := no (fun opposite => r14 a30 v40 opposite)
    let v42 : Eq (f 232) Bool.true := yes (fun opposite => r68 v30 a11 v3 a33 a25 a28 a9 a29 v2 v1 v14 a13 v28 v17 opposite v7 v41)
    let v43 : Eq (f 239) Bool.false := no (fun opposite => r7 v40 v42 opposite)
    let v44 : Eq (f 192) Bool.false := no (fun opposite => r25 opposite a30 v42)
    let v45 : Eq (f 151) Bool.true := yes (fun opposite => r72 a16 opposite v32 v5 v21 v4 v29 a33 a26 v25 a13 v36 v43 v31 v39 a1 a4)
    let v46 : Eq (f 194) Bool.true := yes (fun opposite => r64 v30 v29 v44 a11 opposite a32 v3 v9 a10 a33 a34 v22 a25 a12 v12 a28 a27)
    let v47 : Eq (f 184) Bool.false := no (fun opposite => r11 a31 opposite v46)
    let v48 : Eq (f 176) Bool.false := no (fun opposite => r18 opposite v46 a30)
    let v49 : Eq (f 154) Bool.false := no (fun opposite => r24 opposite a31 v46)
    let v50 : Eq (f 152) Bool.false := no (fun opposite => r27 opposite a23 v46)
    let v51 : Eq (f 156) Bool.false := no (fun opposite => r43 opposite v46 v42)
    let v52 : Eq (f 145) Bool.true := yes (fun opposite => r73 v13 v26 v23 opposite v49 a21 v20 v10 v30 a33 a9 v1 v28 v7 v16 v11 a0)
    let v53 : Eq (f 144) Bool.true := yes (fun opposite => r69 v23 v33 opposite a19 v50 v51 v38 v6 a20 v20 v48 v34 v47 a22 v44 v3 a34)
    let v54 : Eq (f 157) Bool.false := no (fun opposite => r4 v52 v45 opposite)
    let v55 : Eq (f 166) Bool.false := no (fun opposite => r26 v52 opposite a36)
    let v56 : Eq (f 155) Bool.false := no (fun opposite => r12 a17 v53 opposite)
    r63 v50 a15 v49 v56 v51 v54 a18 v32 v38 v35 v37 a21 v6 v18 v55 v5 a20
  let r84 : C84 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    let v0 : Eq (f 217) Bool.false := no (fun opposite => r36 opposite a2 a0)
    let v1 : Eq (f 214) Bool.false := no (fun opposite => r77 opposite a2)
    let v2 : Eq (f 196) Bool.false := no (fun opposite => r32 opposite a3 a2)
    let v3 : Eq (f 235) Bool.false := no (fun opposite => r6 a3 a9 opposite)
    let v4 : Eq (f 197) Bool.false := no (fun opposite => r38 opposite a9 a1)
    let v5 : Eq (f 181) Bool.false := no (fun opposite => r53 opposite a9 a0)
    let v6 : Eq (f 178) Bool.false := no (fun opposite => r79 opposite a9)
    let v7 : Eq (f 204) Bool.false := no (fun opposite => r60 a10 opposite a0)
    let v8 : Eq (f 220) Bool.false := no (fun opposite => r8 a16 opposite a9)
    let v9 : Eq (f 229) Bool.false := no (fun opposite => r16 a16 opposite a2)
    let v10 : Eq (f 172) Bool.false := no (fun opposite => r1 opposite a11 a17)
    let v11 : Eq (f 175) Bool.false := no (fun opposite => r2 a11 a17 opposite)
    let v12 : Eq (f 201) Bool.false := no (fun opposite => r35 a17 opposite a9)
    let v13 : Eq (f 226) Bool.false := no (fun opposite => r80 a17 opposite)
    let v14 : Eq (f 191) Bool.false := no (fun opposite => r17 a11 opposite a21)
    let v15 : Eq (f 190) Bool.false := no (fun opposite => r21 opposite a21 a9)
    let v16 : Eq (f 184) Bool.true := yes (fun opposite => r66 v10 v11 v6 v5 opposite a22 v15 a6 v2 a19 a12 a14 a4 a15 v1 v0 v8)
    let v17 : Eq (f 232) Bool.true := yes (fun opposite => r67 a22 v15 a6 v2 a19 a12 a14 a4 a15 v1 v0 v8 a8 v13 v9 opposite v3)
    let v18 : Eq (f 194) Bool.false := no (fun opposite => r11 a17 v16 opposite)
    let v19 : Eq (f 192) Bool.false := no (fun opposite => r25 opposite a16 v17)
    r64 v15 v14 v19 a6 v18 a18 v2 v4 a5 a19 a20 v12 a12 a7 v7 a14 a13
  let r85 : C85 f := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    let v0 : Eq (f 240) Bool.false := no (fun opposite => r75 opposite a3)
    let v1 : Eq (f 217) Bool.false := no (fun opposite => r36 opposite a4 a2)
    let v2 : Eq (f 262) Bool.false := no (fun opposite => r74 a4 opposite)
    let v3 : Eq (f 214) Bool.false := no (fun opposite => r77 opposite a4)
    let v4 : Eq (f 196) Bool.false := no (fun opposite => r32 opposite a5 a4)
    let v5 : Eq (f 271) Bool.false := no (fun opposite => r33 a5 a4 opposite)
    let v6 : Eq (f 183) Bool.false := no (fun opposite => r45 opposite a5 a3)
    let v7 : Eq (f 167) Bool.false := no (fun opposite => r55 opposite a5 a2)
    let v8 : Eq (f 164) Bool.false := no (fun opposite => r81 opposite a5)
    let v9 : Eq (f 235) Bool.false := no (fun opposite => r6 a5 a9 opposite)
    let v10 : Eq (f 210) Bool.false := no (fun opposite => r19 opposite a9 a4)
    let v11 : Eq (f 197) Bool.false := no (fun opposite => r38 opposite a9 a3)
    let v12 : Eq (f 181) Bool.false := no (fun opposite => r53 opposite a9 a2)
    let v13 : Eq (f 253) Bool.false := no (fun opposite => r76 a9 opposite)
    let v14 : Eq (f 178) Bool.false := no (fun opposite => r79 opposite a9)
    let v15 : Eq (f 204) Bool.false := no (fun opposite => r60 a10 opposite a2)
    let v16 : Eq (f 153) Bool.false := no (fun opposite => r23 a10 opposite a11)
    let v17 : Eq (f 213) Bool.false := no (fun opposite => r47 a10 a11 opposite)
    let v18 : Eq (f 118) Bool.false := no (fun opposite => r56 opposite a11 a9)
    let v19 : Eq (f 158) Bool.false := no (fun opposite => r59 a12 opposite a9)
    let v20 : Eq (f 220) Bool.false := no (fun opposite => r8 a18 opposite a9)
    let v21 : Eq (f 203) Bool.false := no (fun opposite => r9 opposite a18 a5)
    let v22 : Eq (f 230) Bool.false := no (fun opposite => r10 a18 a5 opposite)
    let v23 : Eq (f 244) Bool.false := no (fun opposite => r15 a18 a9 opposite)
    let v24 : Eq (f 229) Bool.false := no (fun opposite => r16 a18 opposite a4)
    let v25 : Eq (f 150) Bool.false := no (fun opposite => r57 a12 opposite a18)
    let v26 : Eq (f 245) Bool.false := no (fun opposite => r78 a18 opposite)
    let v27 : Eq (f 172) Bool.false := no (fun opposite => r1 opposite a11 a19)
    let v28 : Eq (f 175) Bool.false := no (fun opposite => r2 a11 a19 opposite)
    let v29 : Eq (f 193) Bool.false := no (fun opposite => r20 a19 opposite a18)
    let v30 : Eq (f 201) Bool.false := no (fun opposite => r35 a19 opposite a9)
    let v31 : Eq (f 136) Bool.false := no (fun opposite => r42 opposite a19 a18)
    let v32 : Eq (f 250) Bool.false := no (fun opposite => r44 a19 a18 opposite)
    let v33 : Eq (f 215) Bool.false := no (fun opposite => r49 a10 a19 opposite)
    let v34 : Eq (f 127) Bool.false := no (fun opposite => r51 opposite a19 a5)
    let v35 : Eq (f 260) Bool.false := no (fun opposite => r62 a12 a19 opposite)
    let v36 : Eq (f 226) Bool.false := no (fun opposite => r80 a19 opposite)
    let v37 : Eq (f 209) Bool.true := yes (fun opposite => r65 a20 v4 v11 a7 a21 a22 v30 a13 v21 v15 a16 a15 a14 a6 opposite v10 a17)
    let v38 : Eq (f 191) Bool.false := no (fun opposite => r17 a11 opposite v37)
    let v39 : Eq (f 190) Bool.false := no (fun opposite => r21 opposite v37 a9)
    let v40 : Eq (f 247) Bool.false := no (fun opposite => r22 v37 a9 opposite)
    let v41 : Eq (f 171) Bool.false := no (fun opposite => r41 a10 opposite v37)
    let v42 : Eq (f 159) Bool.false := no (fun opposite => r54 opposite v37 a3)
    let v43 : Eq (f 143) Bool.false := no (fun opposite => r58 opposite v37 a2)
    let v44 : Eq (f 187) Bool.true := yes (fun opposite => r84 a2 a3 a4 a5 a6 a7 v29 v21 a8 a9 a10 a11 a13 a15 a16 a17 a18 a19 a20 a21 a22 v37 opposite)
    let v45 : Eq (f 231) Bool.false := no (fun opposite => r29 v44 v37 opposite)
    let v46 : Eq (f 255) Bool.false := no (fun opposite => r39 v44 a5 opposite)
    let v47 : Eq (f 115) Bool.false := no (fun opposite => r61 opposite v44 a3)
    let v48 : Eq (f 225) Bool.true := yes (fun opposite => r70 v39 a20 a22 a16 v10 v33 v20 opposite v22 v9 v0 v26 v32 v46 v35 a0 a1)
    let v49 : Eq (f 238) Bool.false := no (fun opposite => r14 a18 v48 opposite)
    let v50 : Eq (f 263) Bool.false := no (fun opposite => r46 v44 v48 opposite)
    let v51 : Eq (f 232) Bool.true := yes (fun opposite => r68 v39 v29 v4 a21 a13 a16 a6 a17 v3 v1 v20 a8 v36 v24 opposite v9 v49)
    let v52 : Eq (f 239) Bool.false := no (fun opposite => r7 v48 v51 opposite)
    let v53 : Eq (f 192) Bool.false := no (fun opposite => r25 opposite a18 v51)
    let v54 : Eq (f 151) Bool.true := yes (fun opposite => r72 v43 opposite v42 v7 v28 v6 v38 a21 a14 v33 a8 v45 v52 v40 v46 v50 v5)
    let v55 : Eq (f 194) Bool.true := yes (fun opposite => r64 v39 v38 v53 v29 opposite a20 v4 v11 a7 a21 a22 v30 a13 v21 v15 a16 a15)
    let v56 : Eq (f 129) Bool.false := no (fun opposite => r28 opposite v54 a11)
    let v57 : Eq (f 188) Bool.false := no (fun opposite => r40 v54 opposite v48)
    let v58 : Eq (f 154) Bool.false := no (fun opposite => r24 opposite a19 v55)
    let v59 : Eq (f 163) Bool.false := no (fun opposite => r37 opposite v55 v48)
    let v60 : Eq (f 108) Bool.false := no (fun opposite => r50 opposite v54 v55)
    let v61 : Eq (f 145) Bool.true := yes (fun opposite => r73 v18 v34 v31 opposite v58 v59 v27 v12 v39 a21 a6 v1 v36 v9 v23 v13 v2)
    let v62 : Eq (f 148) Bool.false := no (fun opposite => r3 v61 opposite v54)
    let v63 : Eq (f 157) Bool.false := no (fun opposite => r4 v61 v54 opposite)
    let v64 : Eq (f 185) Bool.false := no (fun opposite => r48 v61 opposite v48)
    let v65 : Eq (f 168) Bool.true := yes (fun opposite => r83 v2 v50 a0 a1 v5 a2 a3 a4 a5 a6 a7 v29 v21 a8 a9 v16 v43 a10 v19 v62 opposite v59 v57 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v37 v44)
    let v66 : Eq (f 122) Bool.true := yes (fun opposite => r71 v60 v47 opposite v56 v31 v43 v25 v63 v8 v41 v14 v64 v53 a21 a15 v17 v20)
    r30 v66 v61 v65
  r85

end W117Case1964

#print axioms W117Case1964.historical

