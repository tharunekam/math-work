module
prelude
public import Init.Prelude
public section
/- Independent truth-table replay of the W50 SixTerminalColours obstruction. -/
namespace Erdos132.SixTerminalBoolean

def each (f : Bool → Bool) : Bool := Bool.and (f Bool.false) (f Bool.true)
def eqB (a b : Bool) : Bool := match a with
  | Bool.false => Bool.not b
  | Bool.true => b

def and3 (a b c : Bool) := Bool.and a (Bool.and b c)
def hit (r a b c : Bool) := Bool.or (eqB r a) (Bool.or (eqB r b) (eqB r c))

def witness (ab ac bc ax ay az bx byy bz cx cy cz : Bool) : Bool :=
  let dominates := and3 (hit ab ax bx cx) (hit ab ay byy cy) (hit ab az bz cz)
  let occupied := and3 (hit ab ax ay az) (hit ab bx byy bz) (hit ab cx cy cz)
  and3 (eqB ab ac) (eqB ab bc) (Bool.or (Bool.not dominates) occupied)

def obstruction (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  (Bool.or (witness e01 e02 e12 e03 e04 e05 e13 e14 e15 e23 e24 e25) (Bool.or (witness e01 e03 e13 e02 e04 e05 e12 e14 e15 e23 e34 e35) (Bool.or (witness e01 e04 e14 e02 e03 e05 e12 e13 e15 e24 e34 e45) (Bool.or (witness e01 e05 e15 e02 e03 e04 e12 e13 e14 e25 e35 e45) (Bool.or (witness e02 e03 e23 e01 e04 e05 e12 e24 e25 e13 e34 e35) (Bool.or (witness e02 e04 e24 e01 e03 e05 e12 e23 e25 e14 e34 e45) (Bool.or (witness e02 e05 e25 e01 e03 e04 e12 e23 e24 e15 e35 e45) (Bool.or (witness e03 e04 e34 e01 e02 e05 e13 e23 e35 e14 e24 e45) (Bool.or (witness e03 e05 e35 e01 e02 e04 e13 e23 e34 e15 e25 e45) (Bool.or (witness e04 e05 e45 e01 e02 e03 e14 e24 e34 e15 e25 e35) (Bool.or (witness e12 e13 e23 e01 e14 e15 e02 e24 e25 e03 e34 e35) (Bool.or (witness e12 e14 e24 e01 e13 e15 e02 e23 e25 e04 e34 e45) (Bool.or (witness e12 e15 e25 e01 e13 e14 e02 e23 e24 e05 e35 e45) (Bool.or (witness e13 e14 e34 e01 e12 e15 e03 e23 e35 e04 e24 e45) (Bool.or (witness e13 e15 e35 e01 e12 e14 e03 e23 e34 e05 e25 e45) (Bool.or (witness e14 e15 e45 e01 e12 e13 e04 e24 e34 e05 e25 e35) (Bool.or (witness e23 e24 e34 e02 e12 e25 e03 e13 e35 e04 e14 e45) (Bool.or (witness e23 e25 e35 e02 e12 e24 e03 e13 e34 e05 e15 e45) (Bool.or (witness e24 e25 e45 e02 e12 e23 e04 e14 e34 e05 e15 e35) (witness e34 e35 e45 e03 e13 e23 e04 e14 e24 e05 e15 e25))))))))))))))))))))

def completeStar (a b c d e : Bool) : Bool :=
  (each (fun e12 => (each (fun e13 => (each (fun e14 => (each (fun e15 => (each (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction a b c d e e12 e13 e14 e15 e23 e24 e25 e34 e35 e45)))))))))))))))))))))

theorem star00 : Eq (completeStar Bool.false Bool.false Bool.false Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star01 : Eq (completeStar Bool.true Bool.false Bool.false Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star02 : Eq (completeStar Bool.false Bool.true Bool.false Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star03 : Eq (completeStar Bool.true Bool.true Bool.false Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star04 : Eq (completeStar Bool.false Bool.false Bool.true Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star05 : Eq (completeStar Bool.true Bool.false Bool.true Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star06 : Eq (completeStar Bool.false Bool.true Bool.true Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star07 : Eq (completeStar Bool.true Bool.true Bool.true Bool.false Bool.false) Bool.true := Eq.refl Bool.true
theorem star08 : Eq (completeStar Bool.false Bool.false Bool.false Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star09 : Eq (completeStar Bool.true Bool.false Bool.false Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star10 : Eq (completeStar Bool.false Bool.true Bool.false Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star11 : Eq (completeStar Bool.true Bool.true Bool.false Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star12 : Eq (completeStar Bool.false Bool.false Bool.true Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star13 : Eq (completeStar Bool.true Bool.false Bool.true Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star14 : Eq (completeStar Bool.false Bool.true Bool.true Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star15 : Eq (completeStar Bool.true Bool.true Bool.true Bool.true Bool.false) Bool.true := Eq.refl Bool.true
theorem star16 : Eq (completeStar Bool.false Bool.false Bool.false Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star17 : Eq (completeStar Bool.true Bool.false Bool.false Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star18 : Eq (completeStar Bool.false Bool.true Bool.false Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star19 : Eq (completeStar Bool.true Bool.true Bool.false Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star20 : Eq (completeStar Bool.false Bool.false Bool.true Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star21 : Eq (completeStar Bool.true Bool.false Bool.true Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star22 : Eq (completeStar Bool.false Bool.true Bool.true Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star23 : Eq (completeStar Bool.true Bool.true Bool.true Bool.false Bool.true) Bool.true := Eq.refl Bool.true
theorem star24 : Eq (completeStar Bool.false Bool.false Bool.false Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star25 : Eq (completeStar Bool.true Bool.false Bool.false Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star26 : Eq (completeStar Bool.false Bool.true Bool.false Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star27 : Eq (completeStar Bool.true Bool.true Bool.false Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star28 : Eq (completeStar Bool.false Bool.false Bool.true Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star29 : Eq (completeStar Bool.true Bool.false Bool.true Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star30 : Eq (completeStar Bool.false Bool.true Bool.true Bool.true Bool.true) Bool.true := Eq.refl Bool.true
theorem star31 : Eq (completeStar Bool.true Bool.true Bool.true Bool.true Bool.true) Bool.true := Eq.refl Bool.true

private theorem and_true (x y : Bool) (h : Eq (Bool.and x y) Bool.true) :
    And (Eq x Bool.true) (Eq y Bool.true) :=
  match x,y,h with
  | Bool.true,Bool.true,_ => And.intro (Eq.refl Bool.true) (Eq.refl Bool.true)

private theorem at_row (f : Bool → Bool) (h : Eq (each f) Bool.true) (x : Bool) : Eq (f x) Bool.true :=
  match x with
  | Bool.false => (and_true (f Bool.false) (f Bool.true) h).left
  | Bool.true => (and_true (f Bool.false) (f Bool.true) h).right

theorem all_stars (e01 e02 e03 e04 e05 : Bool) : Eq (completeStar e01 e02 e03 e04 e05) Bool.true :=
  match e01,e02,e03,e04,e05 with
  | Bool.false,Bool.false,Bool.false,Bool.false,Bool.false => star00
  | Bool.true,Bool.false,Bool.false,Bool.false,Bool.false => star01
  | Bool.false,Bool.true,Bool.false,Bool.false,Bool.false => star02
  | Bool.true,Bool.true,Bool.false,Bool.false,Bool.false => star03
  | Bool.false,Bool.false,Bool.true,Bool.false,Bool.false => star04
  | Bool.true,Bool.false,Bool.true,Bool.false,Bool.false => star05
  | Bool.false,Bool.true,Bool.true,Bool.false,Bool.false => star06
  | Bool.true,Bool.true,Bool.true,Bool.false,Bool.false => star07
  | Bool.false,Bool.false,Bool.false,Bool.true,Bool.false => star08
  | Bool.true,Bool.false,Bool.false,Bool.true,Bool.false => star09
  | Bool.false,Bool.true,Bool.false,Bool.true,Bool.false => star10
  | Bool.true,Bool.true,Bool.false,Bool.true,Bool.false => star11
  | Bool.false,Bool.false,Bool.true,Bool.true,Bool.false => star12
  | Bool.true,Bool.false,Bool.true,Bool.true,Bool.false => star13
  | Bool.false,Bool.true,Bool.true,Bool.true,Bool.false => star14
  | Bool.true,Bool.true,Bool.true,Bool.true,Bool.false => star15
  | Bool.false,Bool.false,Bool.false,Bool.false,Bool.true => star16
  | Bool.true,Bool.false,Bool.false,Bool.false,Bool.true => star17
  | Bool.false,Bool.true,Bool.false,Bool.false,Bool.true => star18
  | Bool.true,Bool.true,Bool.false,Bool.false,Bool.true => star19
  | Bool.false,Bool.false,Bool.true,Bool.false,Bool.true => star20
  | Bool.true,Bool.false,Bool.true,Bool.false,Bool.true => star21
  | Bool.false,Bool.true,Bool.true,Bool.false,Bool.true => star22
  | Bool.true,Bool.true,Bool.true,Bool.false,Bool.true => star23
  | Bool.false,Bool.false,Bool.false,Bool.true,Bool.true => star24
  | Bool.true,Bool.false,Bool.false,Bool.true,Bool.true => star25
  | Bool.false,Bool.true,Bool.false,Bool.true,Bool.true => star26
  | Bool.true,Bool.true,Bool.false,Bool.true,Bool.true => star27
  | Bool.false,Bool.false,Bool.true,Bool.true,Bool.true => star28
  | Bool.true,Bool.false,Bool.true,Bool.true,Bool.true => star29
  | Bool.false,Bool.true,Bool.true,Bool.true,Bool.true => star30
  | Bool.true,Bool.true,Bool.true,Bool.true,Bool.true => star31

/-- Every colouring of the fifteen unordered pairs of six labelled sites has a
monochromatic triangle which violates domination or has no unused vertex. -/
theorem obstruction_all (e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) :
    Eq (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45) Bool.true :=
  (at_row (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))
      (at_row (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))
      (at_row (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))
      (at_row (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))
      (at_row (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))
      (at_row (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))))
      (at_row (fun e15 => (each (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))))))
      (at_row (fun e14 => (each (fun e15 => (each (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))))))))
      (at_row (fun e13 => (each (fun e14 => (each (fun e15 => (each (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))))))))))
      (at_row (fun e12 => (each (fun e13 => (each (fun e14 => (each (fun e15 => (each (fun e23 => (each (fun e24 => (each (fun e25 => (each (fun e34 => (each (fun e35 => (each (fun e45 => (obstruction e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45))))))))))))))))))))
      (all_stars e01 e02 e03 e04 e05) e12) e13) e14) e15) e23) e24) e25) e34) e35) e45)

end Erdos132.SixTerminalBoolean
#print axioms Erdos132.SixTerminalBoolean.star00
#print axioms Erdos132.SixTerminalBoolean.star01
#print axioms Erdos132.SixTerminalBoolean.star02
#print axioms Erdos132.SixTerminalBoolean.star03
#print axioms Erdos132.SixTerminalBoolean.star04
#print axioms Erdos132.SixTerminalBoolean.star05
#print axioms Erdos132.SixTerminalBoolean.star06
#print axioms Erdos132.SixTerminalBoolean.star07
#print axioms Erdos132.SixTerminalBoolean.star08
#print axioms Erdos132.SixTerminalBoolean.star09
#print axioms Erdos132.SixTerminalBoolean.star10
#print axioms Erdos132.SixTerminalBoolean.star11
#print axioms Erdos132.SixTerminalBoolean.star12
#print axioms Erdos132.SixTerminalBoolean.star13
#print axioms Erdos132.SixTerminalBoolean.star14
#print axioms Erdos132.SixTerminalBoolean.star15
#print axioms Erdos132.SixTerminalBoolean.star16
#print axioms Erdos132.SixTerminalBoolean.star17
#print axioms Erdos132.SixTerminalBoolean.star18
#print axioms Erdos132.SixTerminalBoolean.star19
#print axioms Erdos132.SixTerminalBoolean.star20
#print axioms Erdos132.SixTerminalBoolean.star21
#print axioms Erdos132.SixTerminalBoolean.star22
#print axioms Erdos132.SixTerminalBoolean.star23
#print axioms Erdos132.SixTerminalBoolean.star24
#print axioms Erdos132.SixTerminalBoolean.star25
#print axioms Erdos132.SixTerminalBoolean.star26
#print axioms Erdos132.SixTerminalBoolean.star27
#print axioms Erdos132.SixTerminalBoolean.star28
#print axioms Erdos132.SixTerminalBoolean.star29
#print axioms Erdos132.SixTerminalBoolean.star30
#print axioms Erdos132.SixTerminalBoolean.star31
#print axioms Erdos132.SixTerminalBoolean.all_stars
#print axioms Erdos132.SixTerminalBoolean.obstruction_all
