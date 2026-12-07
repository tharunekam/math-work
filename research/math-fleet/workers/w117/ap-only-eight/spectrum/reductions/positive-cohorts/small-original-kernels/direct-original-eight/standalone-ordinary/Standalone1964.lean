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
