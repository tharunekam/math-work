import Init

namespace A154258.SevenCubic

def unit : Nat := 2 ^ 80
def total : Nat := 16 * (7 * 39366) ^ 2

def base (oddInput : Bool) : Nat :=
  if oddInput then 1252421 * (39366 / 54) ^ 2 - 49 * 3912033684
  else 1194621 * (39366 / 54) ^ 2 - 49 * 3974163924

def cost (oddInput : Bool) : Nat :=
  30774088320338620953867 +
    if oddInput then 120110029113963854230219 + 143711566300211719415396 + 98035167997015450100335
    else 121898567269092670461008 + 144447404731199228367715 + 98049011648293429871371

def residual (oddInput : Bool) : Nat :=
  if oddInput then 95880681887802384678597116267554752
  else 51981513089410179888808225099079616

theorem budget_identity (oddInput : Bool) :
    base oddInput * unit = residual oddInput + total * cost oddInput := by
  cases oddInput <;> decide

theorem denominator : total * unit = 1468785214578652537247892718384840704 := by decide

theorem even_lower_margin :
    3539 * (total * unit) < 100000 * residual false := by decide

theorem odd_lower_margin :
    6527 * (total * unit) < 100000 * residual true := by decide

end A154258.SevenCubic

#print axioms A154258.SevenCubic.budget_identity
#print axioms A154258.SevenCubic.denominator
#print axioms A154258.SevenCubic.even_lower_margin
#print axioms A154258.SevenCubic.odd_lower_margin
