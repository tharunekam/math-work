import Init

namespace A154258.MixedEleven

def unit : Nat := 2 ^ 80

def total : Nat := 16 * (11 * 39366) ^ 2

def base (oddInput : Bool) : Nat :=
  if oddInput then 3752681 * (39366 / 54) ^ 2 - 121 * 3912033684
  else 3530127 * (39366 / 54) ^ 2 - 121 * 3974163924

def rowsEven : List Nat := [
  156451552873709593806200,
  142523266809611116320562,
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
  156144326999671480491990,
  142502623994577740369898,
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
  if oddInput then 188834846356452627312954171962116478838228275774463871549440
  else 3800336608698061664241502125234445139519747438717070999552

theorem budget_identity (oddInput : Bool) :
    base oddInput * unit ^ 2 =
      residual oddInput + total * unit * cost oddInput := by
  cases oddInput <;> decide

theorem denominator : total * unit ^ 2 = 4384774218245998506830196999592441181071184493033204970684416 := by decide

theorem even_lower_margin :
    866 * (total * unit ^ 2) < 1000000 * residual false := by decide

theorem odd_lower_margin :
    4306 * (total * unit ^ 2) < 100000 * residual true := by decide

end A154258.MixedEleven

#print axioms A154258.MixedEleven.budget_identity
#print axioms A154258.MixedEleven.denominator
#print axioms A154258.MixedEleven.even_lower_margin
#print axioms A154258.MixedEleven.odd_lower_margin
