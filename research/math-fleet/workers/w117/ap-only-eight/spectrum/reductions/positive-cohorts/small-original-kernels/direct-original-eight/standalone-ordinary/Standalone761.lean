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
