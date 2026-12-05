import HalfLineControl

namespace FourUpper
open ControlledRule30

def white (a : Bool) : Nat := if a then 0 else 1
def mass (a b c d : Bool) : Nat := white a + white b + white c + white d

def potential (a b c d e f g h i j : Bool) : Nat :=
  match g,h,i,j with
  | false, false, false, false => (if f then (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 14 else 5) else (if a then 8 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 27) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 4 else 26) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 33) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 8 else 26) else (if a then 8 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 22))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 37)))) else (if d then (if c then (if b then (if a then 3 else 1) else (if a then 23 else 18)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 6 else 9) else (if a then 23 else 19)) else (if b then (if a then 24 else 23) else (if a then 40 else 69))))))
  | true, false, false, false => (if f then (if e then (if d then (if c then (if b then (if a then 15 else 8) else 10) else (if b then (if a then 4 else 6) else (if a then 6 else 35))) else (if c then (if b then (if a then 16 else 21) else (if a then 35 else 32)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 26) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 31) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 31 else 10) else (if a then 3 else 9)) else (if b then (if a then 11 else 5) else (if a then 5 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 37)))) else (if d then (if c then (if b then (if a then 4 else 3) else (if a then 23 else 19)) else (if b then (if a then 0 else 9) else (if a then 19 else 26))) else (if c then (if b then (if a then 4 else 11) else (if a then 10 else 25)) else (if b then (if a then 13 else 17) else (if a then 47 else 54))))))
  | false, true, false, false => (if f then (if e then (if d then (if c then (if b then (if a then 15 else 8) else 10) else (if b then (if a then 4 else 6) else (if a then 6 else 35))) else (if c then (if b then (if a then 14 else 19) else (if a then 36 else 32)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 24) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 33) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 6)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 16 else 15) else (if a then 35 else 30)) else (if b then (if a then 16 else 33) else (if a then 23 else 36)))) else (if d then (if c then (if b then (if a then 3 else 1) else (if a then 23 else 18)) else (if b then (if a then 1 else 10) else (if a then 11 else 20))) else (if c then (if b then (if a then 6 else 5) else (if a then 26 else 17)) else (if b then (if a then 15 else 19) else (if a then 34 else 79))))))
  | true, true, false, false => (if f then (if e then (if d then (if c then (if b then (if a then 13 else 15) else (if a then 11 else 9)) else (if b then (if a then 4 else 11) else (if a then 7 else 37))) else (if c then (if b then (if a then 14 else 20) else (if a then 38 else 28)) else (if b then (if a then 10 else 21) else (if a then 19 else 38)))) else (if d then (if c then (if b then (if a then 8 else 23) else (if a then 9 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 0 else 10) else (if a then 8 else 27)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 11 else 5) else (if a then 5 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 0 else 3) else (if a then 21 else 19)) else (if b then (if a then 0 else 9) else (if a then 18 else 26))) else (if c then (if b then (if a then 4 else 11) else (if a then 10 else 25)) else (if b then (if a then 13 else 17) else (if a then 47 else 54))))))
  | false, false, true, false => (if f then (if e then (if d then (if c then (if b then (if a then 31 else 10) else (if a then 3 else 7)) else (if b then (if a then 6 else 5) else (if a then 5 else 38))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 37)))) else (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 6)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 0 else 11) else (if a then 16 else 33)) else (if b then (if a then 35 else 30) else (if a then 27 else 52))))) else (if e then (if d then (if c then (if b then (if a then 4 else 24) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 14 else 11) else (if a then 37 else 33)) else (if b then (if a then 15 else 25) else (if a then 21 else 35)))) else (if d then (if c then (if b then (if a then 2 else 7) else (if a then 24 else 20)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 4 else 6) else (if a then 23 else 18)) else (if b then 22 else (if a then 32 else 63))))))
  | true, false, true, false => (if f then (if e then (if d then (if c then (if b then (if a then 13 else 15) else (if a then 11 else 9)) else (if b then (if a then 4 else 11) else (if a then 7 else 37))) else (if c then (if b then (if a then 14 else 20) else (if a then 38 else 28)) else (if b then (if a then 10 else 21) else (if a then 19 else 38)))) else (if d then (if c then (if b then (if a then 8 else 23) else (if a then 9 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 0 else 10) else (if a then 8 else 27)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 11 else 5) else (if a then 5 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 0 else 3) else (if a then 21 else 19)) else (if b then (if a then 0 else 9) else (if a then 18 else 26))) else (if c then (if b then (if a then 4 else 11) else (if a then 10 else 25)) else (if b then (if a then 13 else 17) else (if a then 47 else 54))))))
  | false, true, true, false => (if f then (if e then (if d then (if c then (if b then (if a then 15 else 8) else 10) else (if b then (if a then 4 else 6) else (if a then 6 else 35))) else (if c then (if b then (if a then 16 else 21) else (if a then 35 else 32)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 26) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 31) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 5)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 16 else 15) else (if a then 35 else 31)) else (if b then (if a then 14 else 31) else (if a then 21 else 36)))) else (if d then (if c then (if b then (if a then 3 else 1) else (if a then 23 else 18)) else (if b then (if a then 1 else 10) else (if a then 11 else 20))) else (if c then (if b then (if a then 11 else 5) else (if a then 24 else 17)) else (if b then (if a then 15 else 21) else (if a then 34 else 79))))))
  | true, true, true, false => (if f then (if e then (if d then (if c then (if b then (if a then 21 else 16) else (if a then 12 else 11)) else (if b then (if a then 6 else 9) else (if a then 7 else 35))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 10 else 25) else (if a then 23 else 40)))) else (if d then (if c then (if b then (if a then 8 else 26) else (if a then 8 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 22))) else (if c then (if b then (if a then 1 else 10) else (if a then 8 else 23)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 14 else 5) else (if a then 8 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 27) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 2 else 0) else (if a then 25 else 21)) else (if b then (if a then 0 else 9) else (if a then 13 else 27))) else (if c then (if b then (if a then 2 else 7) else (if a then 10 else 21)) else (if b then (if a then 20 else 17) else (if a then 50 else 52))))))
  | false, false, false, true => (if f then (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 11 else 5) else (if a then 5 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 5)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 14 else 30)) else (if b then (if a then 33 else 31) else (if a then 27 else 48))))) else (if e then (if d then (if c then (if b then (if a then 8 else 23) else (if a then 9 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 27) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 2 else 8) else (if a then 26 else 16)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 4 else 11) else (if a then 25 else 19)) else (if b then (if a then 23 else 21) else (if a then 39 else 61))))))
  | true, false, false, true => (if f then (if e then (if d then (if c then (if b then (if a then 11 else 8) else 10) else (if b then (if a then 4 else 5) else (if a then 6 else 35))) else (if c then (if b then (if a then 14 else 19) else (if a then 36 else 29)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 24) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 33) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 29 else 10) else (if a then 3 else 7)) else (if b then (if a then 6 else 5) else (if a then 5 else 38))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 37)))) else (if d then (if c then (if b then (if a then 4 else 3) else (if a then 23 else 18)) else (if b then (if a then 0 else 11) else (if a then 21 else 28))) else (if c then (if b then (if a then 2 else 7) else (if a then 10 else 21)) else (if b then (if a then 13 else 18) else (if a then 47 else 54))))))
  | false, true, false, true => (if f then (if e then (if d then (if c then (if b then (if a then 15 else 8) else 10) else (if b then (if a then 4 else 6) else (if a then 6 else 35))) else (if c then (if b then (if a then 12 else 19) else (if a then 35 else 32)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 22) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 29) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 5)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 16 else 15) else (if a then 35 else 30)) else (if b then (if a then 14 else 31) else (if a then 19 else 36)))) else (if d then (if c then (if b then (if a then 3 else 1) else (if a then 23 else 18)) else (if b then (if a then 1 else 10) else (if a then 11 else 20))) else (if c then (if b then (if a then 6 else 5) else (if a then 24 else 17)) else (if b then (if a then 15 else 19) else (if a then 34 else 79))))))
  | true, true, false, true => (if f then (if e then (if d then (if c then (if b then (if a then 20 else 14) else (if a then 12 else 9)) else (if b then (if a then 2 else 7) else (if a then 7 else 33))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 10 else 25) else (if a then 23 else 40)))) else (if d then (if c then (if b then (if a then 8 else 24) else (if a then 7 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 0 else 10) else (if a then 8 else 23)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 7)) else (if b then (if a then 14 else 5) else (if a then 8 else 35))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 27) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 2 else 0) else (if a then 22 else 19)) else (if b then (if a then 0 else 9) else (if a then 13 else 27))) else (if c then (if b then (if a then 2 else 7) else (if a then 10 else 21)) else (if b then (if a then 20 else 17) else (if a then 50 else 52))))))
  | false, false, true, true => (if f then (if e then (if d then (if c then (if b then (if a then 31 else 10) else (if a then 3 else 7)) else (if b then (if a then 6 else 5) else (if a then 5 else 38))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 37)))) else (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 6)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 0 else 11) else (if a then 16 else 33)) else (if b then (if a then 35 else 30) else (if a then 27 else 52))))) else (if e then (if d then (if c then (if b then (if a then 4 else 24) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 14 else 11) else (if a then 37 else 33)) else (if b then (if a then 15 else 25) else (if a then 21 else 35)))) else (if d then (if c then (if b then (if a then 2 else 7) else (if a then 24 else 20)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 4 else 6) else (if a then 23 else 18)) else (if b then 22 else (if a then 32 else 63))))))
  | true, false, true, true => (if f then (if e then (if d then (if c then (if b then (if a then 13 else 15) else (if a then 11 else 9)) else (if b then (if a then 4 else 11) else (if a then 7 else 37))) else (if c then (if b then (if a then 14 else 20) else (if a then 38 else 28)) else (if b then (if a then 10 else 21) else (if a then 19 else 38)))) else (if d then (if c then (if b then (if a then 8 else 23) else (if a then 9 else 5)) else (if b then (if a then 6 else 9) else (if a then 11 else 18))) else (if c then (if b then (if a then 0 else 10) else (if a then 8 else 27)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 11 else 5) else (if a then 5 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 23) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 0 else 3) else (if a then 21 else 19)) else (if b then (if a then 0 else 9) else (if a then 18 else 26))) else (if c then (if b then (if a then 4 else 11) else (if a then 10 else 25)) else (if b then (if a then 13 else 17) else (if a then 47 else 54))))))
  | false, true, true, true => (if f then (if e then (if d then (if c then (if b then (if a then 15 else 8) else 10) else (if b then (if a then 4 else 6) else (if a then 6 else 35))) else (if c then (if b then (if a then 16 else 21) else (if a then 35 else 32)) else (if b then (if a then 6 else 23) else (if a then 21 else 42)))) else (if d then (if c then (if b then (if a then 4 else 26) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 0 else 9) else (if a then 15 else 25)) else (if b then (if a then 37 else 31) else (if a then 23 else 50))))) else (if e then (if d then (if c then (if b then (if a then 6 else 23) else (if a then 1 else 5)) else (if b then (if a then 4 else 11) else (if a then 13 else 22))) else (if c then (if b then (if a then 12 else 15) else (if a then 33 else 31)) else (if b then (if a then 14 else 30) else (if a then 21 else 36)))) else (if d then (if c then (if b then (if a then 3 else 1) else (if a then 23 else 18)) else (if b then (if a then 0 else 10) else (if a then 11 else 20))) else (if c then (if b then (if a then 11 else 5) else (if a then 24 else 17)) else (if b then (if a then 15 else 21) else (if a then 30 else 76))))))
  | true, true, true, true => (if f then (if e then (if d then (if c then (if b then (if a then 21 else 16) else (if a then 12 else 11)) else (if b then (if a then 6 else 9) else (if a then 6 else 35))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 10 else 25) else (if a then 23 else 40)))) else (if d then (if c then (if b then (if a then 4 else 26) else (if a then 8 else 5)) else (if b then (if a then 2 else 7) else (if a then 9 else 22))) else (if c then (if b then (if a then 1 else 10) else (if a then 8 else 23)) else (if b then (if a then 35 else 30) else (if a then 25 else 51))))) else (if e then (if d then (if c then (if b then (if a then 28 else 6) else (if a then 3 else 9)) else (if b then (if a then 12 else 5) else (if a then 8 else 36))) else (if c then (if b then (if a then 15 else 13) else (if a then 35 else 30)) else (if b then (if a then 8 else 27) else (if a then 22 else 34)))) else (if d then (if c then (if b then (if a then 2 else 0) else (if a then 25 else 21)) else (if b then (if a then 0 else 9) else (if a then 13 else 27))) else (if c then (if b then (if a then 2 else 7) else (if a then 10 else 21)) else (if b then (if a then 20 else 17) else (if a then 48 else 52))))))

def nextPotential (l a b c d e f g h i j k : Bool) : Nat :=
  potential (rule l a b)
    (rule a b c)
    (rule b c d)
    (rule c d e)
    (rule d e f)
    (rule e f g)
    (rule f g h)
    (rule g h i)
    (rule h i j)
    (rule i j k)

def choose (a b c d e f g h i j k : Bool) : Bool :=
  decide (nextPotential true a b c d e f g h i j k < nextPotential false a b c d e f g h i j k)

abbrev Local (a b c d e f g h i j k : Bool) :=
  nextPotential (choose a b c d e f g h i j k) a b c d e f g h i j k + 12 * mass a b c d ≤
    potential a b c d e f g h i j + 19

private theorem row00 : ∀ f g h i j k : Bool,
    Local false false false false false f g h i j k := by decide

private theorem row01 : ∀ f g h i j k : Bool,
    Local true false false false false f g h i j k := by decide

private theorem row02 : ∀ f g h i j k : Bool,
    Local false true false false false f g h i j k := by decide

private theorem row03 : ∀ f g h i j k : Bool,
    Local true true false false false f g h i j k := by decide

private theorem row04 : ∀ f g h i j k : Bool,
    Local false false true false false f g h i j k := by decide

private theorem row05 : ∀ f g h i j k : Bool,
    Local true false true false false f g h i j k := by decide

private theorem row06 : ∀ f g h i j k : Bool,
    Local false true true false false f g h i j k := by decide

private theorem row07 : ∀ f g h i j k : Bool,
    Local true true true false false f g h i j k := by decide

private theorem row08 : ∀ f g h i j k : Bool,
    Local false false false true false f g h i j k := by decide

private theorem row09 : ∀ f g h i j k : Bool,
    Local true false false true false f g h i j k := by decide

private theorem row10 : ∀ f g h i j k : Bool,
    Local false true false true false f g h i j k := by decide

private theorem row11 : ∀ f g h i j k : Bool,
    Local true true false true false f g h i j k := by decide

private theorem row12 : ∀ f g h i j k : Bool,
    Local false false true true false f g h i j k := by decide

private theorem row13 : ∀ f g h i j k : Bool,
    Local true false true true false f g h i j k := by decide

private theorem row14 : ∀ f g h i j k : Bool,
    Local false true true true false f g h i j k := by decide

private theorem row15 : ∀ f g h i j k : Bool,
    Local true true true true false f g h i j k := by decide

private theorem row16 : ∀ f g h i j k : Bool,
    Local false false false false true f g h i j k := by decide

private theorem row17 : ∀ f g h i j k : Bool,
    Local true false false false true f g h i j k := by decide

private theorem row18 : ∀ f g h i j k : Bool,
    Local false true false false true f g h i j k := by decide

private theorem row19 : ∀ f g h i j k : Bool,
    Local true true false false true f g h i j k := by decide

private theorem row20 : ∀ f g h i j k : Bool,
    Local false false true false true f g h i j k := by decide

private theorem row21 : ∀ f g h i j k : Bool,
    Local true false true false true f g h i j k := by decide

private theorem row22 : ∀ f g h i j k : Bool,
    Local false true true false true f g h i j k := by decide

private theorem row23 : ∀ f g h i j k : Bool,
    Local true true true false true f g h i j k := by decide

private theorem row24 : ∀ f g h i j k : Bool,
    Local false false false true true f g h i j k := by decide

private theorem row25 : ∀ f g h i j k : Bool,
    Local true false false true true f g h i j k := by decide

private theorem row26 : ∀ f g h i j k : Bool,
    Local false true false true true f g h i j k := by decide

private theorem row27 : ∀ f g h i j k : Bool,
    Local true true false true true f g h i j k := by decide

private theorem row28 : ∀ f g h i j k : Bool,
    Local false false true true true f g h i j k := by decide

private theorem row29 : ∀ f g h i j k : Bool,
    Local true false true true true f g h i j k := by decide

private theorem row30 : ∀ f g h i j k : Bool,
    Local false true true true true f g h i j k := by decide

private theorem row31 : ∀ f g h i j k : Bool,
    Local true true true true true f g h i j k := by decide

theorem certificate : ∀ a b c d e f g h i j k : Bool, Local a b c d e f g h i j k := by
  intro a b c d e
  match a,b,c,d,e with
  | false, false, false, false, false => exact row00
  | true, false, false, false, false => exact row01
  | false, true, false, false, false => exact row02
  | true, true, false, false, false => exact row03
  | false, false, true, false, false => exact row04
  | true, false, true, false, false => exact row05
  | false, true, true, false, false => exact row06
  | true, true, true, false, false => exact row07
  | false, false, false, true, false => exact row08
  | true, false, false, true, false => exact row09
  | false, true, false, true, false => exact row10
  | true, true, false, true, false => exact row11
  | false, false, true, true, false => exact row12
  | true, false, true, true, false => exact row13
  | false, true, true, true, false => exact row14
  | true, true, true, true, false => exact row15
  | false, false, false, false, true => exact row16
  | true, false, false, false, true => exact row17
  | false, true, false, false, true => exact row18
  | true, true, false, false, true => exact row19
  | false, false, true, false, true => exact row20
  | true, false, true, false, true => exact row21
  | false, true, true, false, true => exact row22
  | true, true, true, false, true => exact row23
  | false, false, false, true, true => exact row24
  | true, false, false, true, true => exact row25
  | false, true, false, true, true => exact row26
  | true, true, false, true, true => exact row27
  | false, false, true, true, true => exact row28
  | true, false, true, true, true => exact row29
  | false, true, true, true, true => exact row30
  | true, true, true, true, true => exact row31

theorem bounded : ∀ a b c d e f g h i j : Bool, potential a b c d e f g h i j ≤ 79 := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def control (r : Nat → Bool) := choose (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10)
def value (r : Nat → Bool) := potential (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9)
def cost (r : Nat → Bool) := mass (r 0) (r 1) (r 2) (r 3)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total f t + f t

theorem step (seed : Nat → Bool) (t : Nat) :
    value (controlled control seed (t+1)) + 12 * cost (controlled control seed t) ≤
      value (controlled control seed t) + 19 :=
  certificate (controlled control seed t 0) (controlled control seed t 1) (controlled control seed t 2) (controlled control seed t 3) (controlled control seed t 4) (controlled control seed t 5) (controlled control seed t 6) (controlled control seed t 7) (controlled control seed t 8) (controlled control seed t 9) (controlled control seed t 10)

theorem cumulative (seed : Nat → Bool) (n : Nat) :
    value (controlled control seed n) + 12 * total (fun t => cost (controlled control seed t)) n ≤
      value seed + 19*n := by
  induction n with
  | zero => simp [total, controlled]
  | succ n ih =>
    have h := step seed n
    simp only [total]
    omega

/-- For every prescribed initial nonnegative half-line, there exists a genuine
two-sided Rule 30 orbit with at most (19 N + 79)/12 white cells in its first
four columns across the first N rows, for every N simultaneously. -/
theorem exists_four_column_upper (seed : Nat → Bool) :
    ∃ x : Nat → Int → Bool,
      (∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1))) ∧
      (∀ j : Nat, x 0 (j:Int) = seed j) ∧
      ∀ n, 12 * total (fun t => mass (x t 0) (x t 1) (x t 2) (x t 3)) n ≤ 19*n + 79 := by
  refine ⟨whole (controlled control seed), controlled_whole_update control seed, ?_, ?_⟩
  · intro j
    rfl
  · intro n
    change 12 * total (fun t => cost (controlled control seed t)) n ≤ 19*n + 79
    have h := cumulative seed n
    have cap : value seed ≤ 79 := bounded _ _ _ _ _ _ _ _ _ _
    omega

end FourUpper

#print axioms FourUpper.certificate
#print axioms FourUpper.step
#print axioms FourUpper.cumulative
#print axioms FourUpper.exists_four_column_upper
