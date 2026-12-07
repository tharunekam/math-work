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
