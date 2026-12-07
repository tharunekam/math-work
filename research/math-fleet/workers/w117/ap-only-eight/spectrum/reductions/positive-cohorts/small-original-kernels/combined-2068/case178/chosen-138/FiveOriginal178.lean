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

namespace W117FourRedFive


private theorem yes {b : Bool} : (Eq b Bool.false → False) → Eq b Bool.true :=
  Bool.rec (motive := fun x => (Eq x Bool.false → False) → Eq x Bool.true)
    (fun h => False.elim (h (Eq.refl _))) (fun _ => (Eq.refl _)) b

private theorem no {b : Bool} : (Eq b Bool.true → False) → Eq b Bool.false :=
  Bool.rec (motive := fun x => (Eq x Bool.true → False) → Eq x Bool.false)
    (fun _ => (Eq.refl _)) (fun h => False.elim (h (Eq.refl _))) b

theorem four_requires_remaining (f : Nat → Bool) (M : W117Source.Model f)
    (proof21603 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False)
    (proof21604 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False)
    (proof21605 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False)
    (proof21610 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.true → False)
    (proof21606 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.true → False)
    (proof21613 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.true → False)
    (proof21611 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.true → False)
    (proof21612 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.true → False)
    (proof21609 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.false → Eq (f 155) Bool.true → False)
    (proof21607 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.false → Eq (f 155) Bool.false → Eq (f 173) Bool.true → False)
    (proof21608 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.false → Eq (f 167) Bool.false → Eq (f 227) Bool.false → Eq (f 143) Bool.false → Eq (f 131) Bool.false → Eq (f 191) Bool.false → Eq (f 137) Bool.false → Eq (f 161) Bool.false → Eq (f 215) Bool.false → Eq (f 155) Bool.false → Eq (f 173) Bool.false → Eq (f 179) Bool.true → False)
    (given262 : Eq (f 261) Bool.true)
    (given249 : Eq (f 248) Bool.true)
    (given230 : Eq (f 229) Bool.true)
    (given171 : Eq (f 170) Bool.true)
    (given168 : Eq (f 167) Bool.false)
    (given228 : Eq (f 227) Bool.false)
    (given144 : Eq (f 143) Bool.false)
    (given132 : Eq (f 131) Bool.false)
    (given192 : Eq (f 191) Bool.false)
    : False :=
  let derived166 : Eq (f 165) Bool.false := no (fun contra => proof21603 given262 given249 given230 contra)
  let derived204 : Eq (f 203) Bool.false := no (fun contra => proof21604 given262 given249 given230 given171 contra)
  let derived201 : Eq (f 200) Bool.true := yes (fun contra => proof21605 given262 given249 given230 given171 contra)
  let derived150 : Eq (f 149) Bool.false := no (fun contra => proof21610 given262 given249 given230 derived166 given171 derived204 derived201 contra)
  let derived222 : Eq (f 221) Bool.false := no (fun contra => proof21606 given262 given249 given230 derived166 given171 derived204 derived201 derived150 contra)
  let derived138 : Eq (f 137) Bool.false := no (fun contra => proof21613 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 contra)
  let derived162 : Eq (f 161) Bool.false := no (fun contra => proof21611 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 derived138 contra)
  let derived216 : Eq (f 215) Bool.false := no (fun contra => proof21612 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 derived138 derived162 contra)
  let derived156 : Eq (f 155) Bool.false := no (fun contra => proof21609 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 derived138 derived162 derived216 contra)
  let derived174 : Eq (f 173) Bool.false := no (fun contra => proof21607 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 derived138 derived162 derived216 derived156 contra)
  let derived180 : Eq (f 179) Bool.false := no (fun contra => proof21608 given262 given249 given230 derived166 given171 derived204 derived201 derived150 derived222 given168 given228 given144 given132 given192 derived138 derived162 derived216 derived156 derived174 contra)
  let derived198 : Eq (f 197) Bool.false := no (fun contra => M.red 197 32 (Eq.refl _) contra given230 given262)
  let derived210 : Eq (f 209) Bool.false := no (fun contra => M.red 170 39 (Eq.refl _) given171 contra given249)
  let derived186 : Eq (f 185) Bool.false := no (fun contra => M.red 170 15 (Eq.refl _) given171 contra derived201)
  M.blue 131 6 (Eq.refl _) given132 derived138 given144 derived150 derived156 derived162 given168 derived174 derived180 derived186 given192 derived198 derived204 derived210 derived216 derived222 given228

theorem global_red150 (f : Nat → Bool)
    (proof21603 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False)
    (proof21604 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False)
    (proof21605 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False)
    (proof21610 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.true → False)
    (given262 : Eq (f 261) Bool.true)
    (given249 : Eq (f 248) Bool.true)
    (given230 : Eq (f 229) Bool.true)
    (given171 : Eq (f 170) Bool.true)
    (given150 : Eq (f 149) Bool.true)
    : False :=
  let derived166 : Eq (f 165) Bool.false := no (fun contra => proof21603 given262 given249 given230 contra)
  let derived204 : Eq (f 203) Bool.false := no (fun contra => proof21604 given262 given249 given230 given171 contra)
  let derived201 : Eq (f 200) Bool.true := yes (fun contra => proof21605 given262 given249 given230 given171 contra)
  proof21610 given262 given249 given230 derived166 given171 derived204 derived201 given150

theorem global_red222 (f : Nat → Bool)
    (proof21603 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.true → False)
    (proof21604 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 203) Bool.true → False)
    (proof21605 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 170) Bool.true → Eq (f 200) Bool.false → False)
    (proof21610 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.true → False)
    (proof21606 : Eq (f 261) Bool.true → Eq (f 248) Bool.true → Eq (f 229) Bool.true → Eq (f 165) Bool.false → Eq (f 170) Bool.true → Eq (f 203) Bool.false → Eq (f 200) Bool.true → Eq (f 149) Bool.false → Eq (f 221) Bool.true → False)
    (given262 : Eq (f 261) Bool.true)
    (given249 : Eq (f 248) Bool.true)
    (given230 : Eq (f 229) Bool.true)
    (given171 : Eq (f 170) Bool.true)
    (given222 : Eq (f 221) Bool.true)
    : False :=
  let derived166 : Eq (f 165) Bool.false := no (fun contra => proof21603 given262 given249 given230 contra)
  let derived204 : Eq (f 203) Bool.false := no (fun contra => proof21604 given262 given249 given230 given171 contra)
  let derived201 : Eq (f 200) Bool.true := yes (fun contra => proof21605 given262 given249 given230 given171 contra)
  let derived150 : Eq (f 149) Bool.false := no (fun contra => proof21610 given262 given249 given230 derived166 given171 derived204 derived201 contra)
  proof21606 given262 given249 given230 derived166 given171 derived204 derived201 derived150 given222

end W117FourRedFive

#print axioms W117FourRedFive.four_requires_remaining
#print axioms W117FourRedFive.global_red150
#print axioms W117FourRedFive.global_red222
