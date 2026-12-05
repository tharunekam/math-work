import F6Strength15Base
import F6Strength16Base
namespace Green17FastPropagation.F6.UseStrengthened
open Green17FastPropagation Green17FastPropagation.F6

def historic : List Lit := [(261,false), (262,false), (263,false), (264,false), (265,false), (266,false), (267,false), (268,false), (269,false), (270,false), (271,false), (272,false), (273,false), (274,false), (275,true), (258,false), (259,true), (246,false), (244,false), (248,false), (252,true), (218,false), (210,true)]
def four : List Lit := [(201,true), (239,true), (216,true), (233,true)]
def five : List Lit := [(184,true), (211,true), (214,true), (221,true), (237,true)]

def covered (xs base extra : List Lit) : Bool :=
  xs.all fun x => base.contains x || extra.contains x

theorem restrict_from (xs base extra : List Lit) (fits : covered xs base extra = true)
    (f : Nat → Bool) (hb : Cube f base) (he : Cube f extra) : Cube f xs := by
  intro l hl
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp fits l hl) with left | right
  · exact hb l (List.contains_iff_mem.mp left)
  · exact he l (List.contains_iff_mem.mp right)

theorem four_reconstructs (f : Nat → Bool) (base : Cube f historic) (extra : Cube f four) :
    Cube f Hinted.F6Strength15.guard :=
  restrict_from Hinted.F6Strength15.guard historic four (by decide +kernel) f base extra

theorem five_reconstructs (f : Nat → Bool) (base : Cube f historic) (extra : Cube f five) :
    Cube f Hinted.F6Strength16.guard :=
  restrict_from Hinted.F6Strength16.guard historic five (by decide +kernel) f base extra

theorem reject_four (closed : Excluded Hinted.F6Strength15.guard)
    (f : Nat → Bool) (model : Model f) (base : Cube f historic) : ¬ Cube f four :=
  fun extra => closed f model (four_reconstructs f base extra)

theorem reject_five (closed : Excluded Hinted.F6Strength16.guard)
    (f : Nat → Bool) (model : Model f) (base : Cube f historic) : ¬ Cube f five :=
  fun extra => closed f model (five_reconstructs f base extra)

#print axioms four_reconstructs
#print axioms five_reconstructs
end Green17FastPropagation.F6.UseStrengthened
