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
