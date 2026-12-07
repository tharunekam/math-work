import FieldTablesReal

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldQuota (Root)

private theorem five_entries (xs : List Int) (size : xs.length=5) :
    xs.take 4++[xs.getD 4 0]=xs := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at size
  | [_,_,_,_,_] => rfl
  | _::_::_::_::_::_::_ => simp only [List.length_cons] at size; omega

theorem measured_palette {m : Model} {q : Root} {g : RadiusGroup} {t D : ℝ}
    (data : RationalData m q g) (radius : eval g.numerator t=D*eval g.denominator t) :
    m.palette.map (fun v => eval v t)++[D]=q.palette.map (fun x : Int => (x:ℝ)) := by
  have nine := measured_ninth_unit data radius
  obtain ⟨sz,fifth,palette,_,_,_,_⟩ := data
  have eq := five_entries q.palette sz
  rw [fifth] at eq
  calc
    _ = ((q.palette.take 4)++[9]).map (fun x : Int => (x:ℝ)) := by
      simp [palette,nine,eval,constant,List.map_map,Function.comp_def]
    _ = _ := congrArg (List.map (fun x : Int => (x:ℝ))) eq

private theorem cast_getD (xs : List Int) (i : Nat) :
    (xs.map (fun x : Int => (x:ℝ))).getD i 0=(xs.getD i 0:ℝ) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Decoding any octal digit gives the same real squared length before and
after conversion from a normalized field chart to its charged rational quota row. -/
theorem decode_spoke {m : Model} {q : Root} {g : RadiusGroup} {t D : ℝ}
    (data : RationalData m q g) (radius : eval g.numerator t=D*eval g.denominator t)
    (word i : Nat) :
    (m.palette.map (fun v => eval v t)++[D]).getD (FieldQuota.digit word i) 0 =
      (FieldQuota.spoke q word i:ℝ) := by
  rw [measured_palette data radius]
  exact cast_getD q.palette _

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.measured_palette
#print axioms Erdos132.FieldTables.decode_spoke
