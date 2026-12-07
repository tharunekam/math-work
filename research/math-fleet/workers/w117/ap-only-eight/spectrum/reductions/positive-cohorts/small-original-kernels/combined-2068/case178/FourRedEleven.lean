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

namespace W117FourRed178


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

theorem four_implies_eleven (f : Nat → Bool) (M : W117Source.Model f)
    (fourRed : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False)
    (olderFive : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False)
    (force201 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False)
    (child222 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.true → False)
    (child174 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.false → Eq (f 155) Bool.false → Eq (f 173) Bool.true → False)
    (given262 : Eq (f 261) Bool.true)
    (given249 : Eq (f 248) Bool.true)
    (given230 : Eq (f 229) Bool.true)
    (given171 : Eq (f 170) Bool.true)
    (given150 : Eq (f 149) Bool.false)
    (given168 : Eq (f 167) Bool.false)
    (given228 : Eq (f 227) Bool.false)
    (given144 : Eq (f 143) Bool.false)
    (given132 : Eq (f 131) Bool.false)
    (given192 : Eq (f 191) Bool.false)
    (given138 : Eq (f 137) Bool.false)
    (given162 : Eq (f 161) Bool.false)
    (given216 : Eq (f 215) Bool.false)
    (given156 : Eq (f 155) Bool.false)
    (given180 : Eq (f 179) Bool.false)
    : False :=
  let derived198 : Eq (f 197) Bool.false := no (fun contra => M.red 197 32 (Eq.refl _) contra given230 given262)
  let derived210 : Eq (f 209) Bool.false := no (fun contra => M.red 170 39 (Eq.refl _) given171 contra given249)
  let derived166 : Eq (f 165) Bool.false := no (fun contra => fourRed given262 given249 given230 contra)
  let derived204 : Eq (f 203) Bool.false := no (fun contra => olderFive given262 given249 given230 given171 contra)
  let derived201 : Eq (f 200) Bool.true := yes (fun contra => force201 given262 given249 given230 given171 contra)
  let derived222 : Eq (f 221) Bool.false := no (fun contra => child222 given262 given249 given230 derived166 given171 derived204 derived201 given150 contra)
  let derived174 : Eq (f 173) Bool.false := no (fun contra => child174 given262 given249 given230 derived166 given171 derived204 derived201 given150 derived222 given168 given228 given144 given132 given192 given138 given162 given216 given156 contra)
  let derived186 : Eq (f 185) Bool.false := no (fun contra => M.red 170 15 (Eq.refl _) given171 contra derived201)
  M.blue 131 6 (Eq.refl _) given132 given138 given144 given150 given156 given162 given168 derived174 given180 derived186 given192 derived198 derived204 derived210 given216 derived222 given228

theorem strong_red174 (f : Nat → Bool) (M : W117Source.Model f)
    (fourRed : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False)
    (olderFive : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False)
    (force201 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False)
    (child222 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.true → False)
    (child174 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.false → Eq (f 155) Bool.false → Eq (f 173) Bool.true → False)
    (given262 : Eq (f 261) Bool.true)
    (given249 : Eq (f 248) Bool.true)
    (given230 : Eq (f 229) Bool.true)
    (given171 : Eq (f 170) Bool.true)
    (given150 : Eq (f 149) Bool.false)
    (given144 : Eq (f 143) Bool.false)
    (given132 : Eq (f 131) Bool.false)
    (given192 : Eq (f 191) Bool.false)
    (given138 : Eq (f 137) Bool.false)
    (given162 : Eq (f 161) Bool.false)
    (given216 : Eq (f 215) Bool.false)
    (given156 : Eq (f 155) Bool.false)
    (given174 : Eq (f 173) Bool.true)
    : False :=
  let derived168 : Eq (f 167) Bool.false := no (fun contra => M.red 167 3 (Eq.refl _) contra given171 given174)
  let derived166 : Eq (f 165) Bool.false := no (fun contra => fourRed given262 given249 given230 contra)
  let derived204 : Eq (f 203) Bool.false := no (fun contra => olderFive given262 given249 given230 given171 contra)
  let derived201 : Eq (f 200) Bool.true := yes (fun contra => force201 given262 given249 given230 given171 contra)
  let derived222 : Eq (f 221) Bool.false := no (fun contra => child222 given262 given249 given230 derived166 given171 derived204 derived201 given150 contra)
  let derived228 : Eq (f 227) Bool.true := yes (fun contra => child174 given262 given249 given230 derived166 given171 derived204 derived201 given150 derived222 derived168 contra given144 given132 given192 given138 given162 given216 given156 given174)
  M.red 173 27 (Eq.refl _) given174 derived201 derived228

end W117FourRed178

#print axioms W117FourRed178.four_implies_eleven
#print axioms W117FourRed178.strong_red174
