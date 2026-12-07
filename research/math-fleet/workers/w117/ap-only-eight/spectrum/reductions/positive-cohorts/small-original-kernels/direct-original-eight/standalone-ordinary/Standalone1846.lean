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
