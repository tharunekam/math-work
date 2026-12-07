import Init

namespace A154258.MixedElevenSharp

def unit : Nat := 2 ^ 80

def total : Nat := 16 * (11 * 39366) ^ 2

def base (oddInput : Bool) : Nat :=
  if oddInput then 3752681 * (39366 / 54) ^ 2 - 121 * 3912033684
  else 3530127 * (39366 / 54) ^ 2 - 121 * 3974163924

def rowsEven : List Nat := [
  152687750390837465824887,
  127337609294919580169351,
  121668554175630064748921,
  64201441392132929154153,
  26122872571923337188100,
  10727307329105012821469,
  4446294581221940980775,
  1893273812534530690997,
  1120457744471596782048,
  457777552790253505184,
  188870510102790699659,
  78685253378557486473]

def rowsOdd : List Nat := [
  152366819273347838162087,
  127290589549565779392840,
  121668554175630064748921,
  64201441392132929154153,
  26122872571923337188100,
  10727307329105012821469,
  4446294581221940980775,
  1893273812534530690997,
  1120457744471596782048,
  457777552790253505184,
  188870510102790699659,
  78685253378557486473]

def cost (oddInput : Bool) : Nat :=
  30774088320338620953867 + 486433710387092987903 +
    (if oddInput then rowsOdd else rowsEven).sum

def residual (oddInput : Bool) : Nat :=
  if oddInput then 257709920060900378309811641456055490989312026175209698492416
  else 72530032259906384522166133132154653725511742690293853454336

theorem budget_identity (oddInput : Bool) :
    base oddInput * unit ^ 2 =
      residual oddInput + total * unit * cost oddInput := by
  cases oddInput <;> decide

theorem denominator : total * unit ^ 2 = 4384774218245998506830196999592441181071184493033204970684416 := by decide

theorem even_lower_margin :
    165 * (total * unit ^ 2) < 10000 * residual false := by decide

theorem odd_lower_margin :
    587 * (total * unit ^ 2) < 10000 * residual true := by decide

end A154258.MixedElevenSharp

#print axioms A154258.MixedElevenSharp.budget_identity
#print axioms A154258.MixedElevenSharp.denominator
#print axioms A154258.MixedElevenSharp.even_lower_margin
#print axioms A154258.MixedElevenSharp.odd_lower_margin
