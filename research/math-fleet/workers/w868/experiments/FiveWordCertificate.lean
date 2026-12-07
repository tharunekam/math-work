module
prelude
public import W868Draft.FiveWordFrontier
public import W868Draft.FiveWordSymmetries
@[expose] public section
namespace W868.FiveWord
namespace Certificate
def row0 : List Trit := []
def row1 : List Trit := [.plus]
def row2 : List Trit := [.plus,.plus]
def row3 : List Trit := [.plus,.plus,.minus,.plus,.plus]
def row4 : List Trit := [.plus,.minus,.plus,.plus]
def row5 : List Trit := [.plus,.minus,.minus]
def row6 : List Trit := [.minus]
def row7 : List Trit := [.minus,.plus,.plus]
def row8 : List Trit := [.minus,.plus,.minus,.minus]
def row9 : List Trit := [.minus,.minus]
def row10 : List Trit := [.minus,.minus,.plus,.minus,.minus]
def state0 : State := ⟨row0,row0,row9,row0,row6,row6⟩
theorem reject0 : Unreachable state0 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state1 : State := ⟨row0,row6,row0,row9,row0,row6⟩
theorem reject1 : Unreachable state1 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state2 : State := ⟨row0,row0,row0,row0,row0,row10⟩
theorem reject2 : Unreachable state2 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state3 : State := ⟨row0,row0,row0,row10,row0,row0⟩
theorem reject3 : Unreachable state3 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state4 : State := ⟨row0,row0,row10,row0,row0,row0⟩
theorem reject4 : Unreachable state4 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state5 : State := ⟨row0,row10,row0,row0,row0,row0⟩
theorem reject5 : Unreachable state5 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state6 : State := ⟨row0,row0,row8,row0,row6,row6⟩
theorem reject6 : Unreachable state6 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state7 : State := ⟨row0,row6,row0,row8,row0,row6⟩
theorem reject7 : Unreachable state7 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state8 : State := ⟨row0,row0,row5,row0,row9,row9⟩
theorem reject8 : Unreachable state8 :=
  unreachable_of_frontier [state0] (by rfl) (cons_unreachable reject0 empty_unreachable)
def state9 : State := ⟨row0,row9,row0,row5,row0,row9⟩
theorem reject9 : Unreachable state9 :=
  unreachable_of_frontier [state1] (by rfl) (cons_unreachable reject1 empty_unreachable)
def state10 : State := ⟨row6,row0,row0,row6,row6,row10⟩
theorem reject10 : Unreachable state10 :=
  unreachable_of_frontier [state2] (by rfl) (cons_unreachable reject2 empty_unreachable)
def state11 : State := ⟨row6,row0,row10,row6,row6,row0⟩
theorem reject11 : Unreachable state11 :=
  unreachable_of_frontier [state4] (by rfl) (cons_unreachable reject4 empty_unreachable)
def state12 : State := ⟨row6,row6,row6,row0,row0,row10⟩
theorem reject12 : Unreachable state12 :=
  unreachable_of_frontier [state2] (by rfl) (cons_unreachable reject2 empty_unreachable)
def state13 : State := ⟨row6,row6,row6,row10,row0,row0⟩
theorem reject13 : Unreachable state13 :=
  unreachable_of_frontier [state3] (by rfl) (cons_unreachable reject3 empty_unreachable)
def state14 : State := ⟨row0,row0,row9,row10,row6,row6⟩
theorem reject14 : Unreachable state14 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state15 : State := ⟨row0,row6,row10,row9,row0,row6⟩
theorem reject15 : Unreachable state15 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state16 : State := ⟨row6,row6,row0,row10,row6,row6⟩
theorem reject16 : Unreachable state16 :=
  unreachable_of_frontier [state3,state7] (by rfl) (cons_unreachable reject3 (cons_unreachable reject7 empty_unreachable))
def state17 : State := ⟨row6,row6,row10,row0,row6,row6⟩
theorem reject17 : Unreachable state17 :=
  unreachable_of_frontier [state6,state4] (by rfl) (cons_unreachable reject6 (cons_unreachable reject4 empty_unreachable))
def state18 : State := ⟨row0,row0,row6,row10,row9,row9⟩
theorem reject18 : Unreachable state18 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state19 : State := ⟨row0,row0,row10,row10,row0,row0⟩
theorem reject19 : Unreachable state19 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state20 : State := ⟨row0,row6,row8,row9,row6,row9⟩
theorem reject20 : Unreachable state20 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state21 : State := ⟨row0,row6,row9,row8,row6,row9⟩
theorem reject21 : Unreachable state21 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state22 : State := ⟨row0,row6,row9,row9,row6,row8⟩
theorem reject22 : Unreachable state22 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state23 : State := ⟨row0,row9,row10,row6,row0,row9⟩
theorem reject23 : Unreachable state23 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state24 : State := ⟨row6,row0,row10,row5,row6,row0⟩
theorem reject24 : Unreachable state24 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state25 : State := ⟨row6,row6,row5,row10,row0,row0⟩
theorem reject25 : Unreachable state25 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state26 : State := ⟨row6,row6,row8,row0,row9,row9⟩
theorem reject26 : Unreachable state26 :=
  unreachable_of_frontier [state8,state6] (by rfl) (cons_unreachable reject8 (cons_unreachable reject6 empty_unreachable))
def state27 : State := ⟨row6,row9,row0,row8,row6,row9⟩
theorem reject27 : Unreachable state27 :=
  unreachable_of_frontier [state7,state9] (by rfl) (cons_unreachable reject7 (cons_unreachable reject9 empty_unreachable))
def state28 : State := ⟨row6,row10,row1,row6,row1,row6⟩
theorem reject28 : Unreachable state28 :=
  unreachable_of_frontier [state5] (by rfl) (cons_unreachable reject5 empty_unreachable)
def state29 : State := ⟨row0,row0,row8,row10,row6,row6⟩
theorem reject29 : Unreachable state29 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state30 : State := ⟨row0,row6,row6,row9,row9,row10⟩
theorem reject30 : Unreachable state30 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state31 : State := ⟨row0,row6,row10,row8,row0,row6⟩
theorem reject31 : Unreachable state31 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state32 : State := ⟨row0,row9,row9,row6,row6,row10⟩
theorem reject32 : Unreachable state32 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state33 : State := ⟨row6,row0,row8,row5,row9,row6⟩
theorem reject33 : Unreachable state33 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state34 : State := ⟨row6,row9,row5,row8,row0,row6⟩
theorem reject34 : Unreachable state34 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state35 : State := ⟨row9,row0,row0,row9,row9,row10⟩
theorem reject35 : Unreachable state35 :=
  unreachable_of_frontier [state10] (by rfl) (cons_unreachable reject10 empty_unreachable)
def state36 : State := ⟨row9,row0,row10,row9,row9,row0⟩
theorem reject36 : Unreachable state36 :=
  unreachable_of_frontier [state11] (by rfl) (cons_unreachable reject11 empty_unreachable)
def state37 : State := ⟨row9,row9,row9,row0,row0,row10⟩
theorem reject37 : Unreachable state37 :=
  unreachable_of_frontier [state12] (by rfl) (cons_unreachable reject12 empty_unreachable)
def state38 : State := ⟨row9,row9,row9,row10,row0,row0⟩
theorem reject38 : Unreachable state38 :=
  unreachable_of_frontier [state13] (by rfl) (cons_unreachable reject13 empty_unreachable)
def state39 : State := ⟨row0,row0,row5,row10,row9,row9⟩
theorem reject39 : Unreachable state39 :=
  unreachable_of_frontier [state14] (by rfl) (cons_unreachable reject14 empty_unreachable)
def state40 : State := ⟨row0,row5,row9,row9,row6,row8⟩
theorem reject40 : Unreachable state40 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state41 : State := ⟨row0,row6,row8,row8,row6,row9⟩
theorem reject41 : Unreachable state41 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state42 : State := ⟨row0,row6,row9,row9,row5,row8⟩
theorem reject42 : Unreachable state42 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state43 : State := ⟨row0,row9,row10,row5,row0,row9⟩
theorem reject43 : Unreachable state43 :=
  unreachable_of_frontier [state15] (by rfl) (cons_unreachable reject15 empty_unreachable)
def state44 : State := ⟨row6,row0,row0,row5,row5,row10⟩
theorem reject44 : Unreachable state44 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state45 : State := ⟨row6,row5,row5,row0,row0,row10⟩
theorem reject45 : Unreachable state45 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state46 : State := ⟨row6,row5,row8,row0,row9,row9⟩
theorem reject46 : Unreachable state46 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state47 : State := ⟨row6,row9,row0,row8,row5,row9⟩
theorem reject47 : Unreachable state47 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state48 : State := ⟨row9,row0,row6,row9,row5,row8⟩
theorem reject48 : Unreachable state48 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state49 : State := ⟨row9,row5,row9,row6,row0,row8⟩
theorem reject49 : Unreachable state49 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state50 : State := ⟨row0,row0,row9,row10,row5,row5⟩
theorem reject50 : Unreachable state50 :=
  unreachable_of_frontier [state18] (by rfl) (cons_unreachable reject18 empty_unreachable)
def state51 : State := ⟨row0,row5,row10,row9,row0,row5⟩
theorem reject51 : Unreachable state51 :=
  unreachable_of_frontier [state23] (by rfl) (cons_unreachable reject23 empty_unreachable)
def state52 : State := ⟨row6,row5,row10,row0,row6,row5⟩
theorem reject52 : Unreachable state52 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state53 : State := ⟨row6,row6,row0,row10,row5,row5⟩
theorem reject53 : Unreachable state53 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state54 : State := ⟨row6,row6,row9,row10,row9,row9⟩
theorem reject54 : Unreachable state54 :=
  unreachable_of_frontier [state18,state14,state21] (by rfl) (cons_unreachable reject18 (cons_unreachable reject14 (cons_unreachable reject21 empty_unreachable)))
def state55 : State := ⟨row6,row9,row10,row9,row6,row9⟩
theorem reject55 : Unreachable state55 :=
  unreachable_of_frontier [state20,state15,state23] (by rfl) (cons_unreachable reject20 (cons_unreachable reject15 (cons_unreachable reject23 empty_unreachable)))
def state56 : State := ⟨row9,row9,row0,row10,row9,row9⟩
theorem reject56 : Unreachable state56 :=
  unreachable_of_frontier [state16,state27] (by rfl) (cons_unreachable reject16 (cons_unreachable reject27 empty_unreachable))
def state57 : State := ⟨row9,row9,row10,row0,row9,row9⟩
theorem reject57 : Unreachable state57 :=
  unreachable_of_frontier [state26,state17] (by rfl) (cons_unreachable reject26 (cons_unreachable reject17 empty_unreachable))
def state58 : State := ⟨row0,row0,row6,row10,row8,row8⟩
theorem reject58 : Unreachable state58 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state59 : State := ⟨row0,row5,row8,row9,row6,row8⟩
theorem reject59 : Unreachable state59 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state60 : State := ⟨row0,row6,row9,row8,row5,row8⟩
theorem reject60 : Unreachable state60 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state61 : State := ⟨row0,row8,row10,row6,row0,row8⟩
theorem reject61 : Unreachable state61 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state62 : State := ⟨row6,row6,row10,row10,row6,row6⟩
theorem reject62 : Unreachable state62 :=
  unreachable_of_frontier [state29,state19,state31] (by rfl) (cons_unreachable reject29 (cons_unreachable reject19 (cons_unreachable reject31 empty_unreachable)))
def state63 : State := ⟨row6,row9,row9,row9,row9,row10⟩
theorem reject63 : Unreachable state63 :=
  unreachable_of_frontier [state30,state22,state32] (by rfl) (cons_unreachable reject30 (cons_unreachable reject22 (cons_unreachable reject32 empty_unreachable)))
def state64 : State := ⟨row9,row6,row10,row5,row9,row6⟩
theorem reject64 : Unreachable state64 :=
  unreachable_of_frontier [state33,state24,state36] (by rfl) (cons_unreachable reject33 (cons_unreachable reject24 (cons_unreachable reject36 empty_unreachable)))
def state65 : State := ⟨row9,row9,row5,row10,row6,row6⟩
theorem reject65 : Unreachable state65 :=
  unreachable_of_frontier [state25,state34,state38] (by rfl) (cons_unreachable reject25 (cons_unreachable reject34 (cons_unreachable reject38 empty_unreachable)))
def state66 : State := ⟨row0,row0,row0,row10,row3,row10⟩
theorem reject66 : Unreachable state66 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state67 : State := ⟨row0,row0,row0,row10,row10,row10⟩
theorem reject67 : Unreachable state67 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state68 : State := ⟨row0,row5,row5,row9,row9,row10⟩
theorem reject68 : Unreachable state68 :=
  unreachable_of_frontier [state40,state32] (by rfl) (cons_unreachable reject40 (cons_unreachable reject32 empty_unreachable))
def state69 : State := ⟨row0,row6,row6,row8,row8,row10⟩
theorem reject69 : Unreachable state69 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state70 : State := ⟨row0,row8,row8,row6,row6,row10⟩
theorem reject70 : Unreachable state70 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state71 : State := ⟨row0,row9,row9,row5,row5,row10⟩
theorem reject71 : Unreachable state71 :=
  unreachable_of_frontier [state30,state42] (by rfl) (cons_unreachable reject30 (cons_unreachable reject42 empty_unreachable))
def state72 : State := ⟨row0,row10,row10,row0,row0,row10⟩
theorem reject72 : Unreachable state72 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state73 : State := ⟨row6,row6,row8,row10,row9,row9⟩
theorem reject73 : Unreachable state73 :=
  unreachable_of_frontier [state39,state29,state41] (by rfl) (cons_unreachable reject39 (cons_unreachable reject29 (cons_unreachable reject41 empty_unreachable)))
def state74 : State := ⟨row6,row9,row10,row8,row6,row9⟩
theorem reject74 : Unreachable state74 :=
  unreachable_of_frontier [state41,state31,state43] (by rfl) (cons_unreachable reject41 (cons_unreachable reject31 (cons_unreachable reject43 empty_unreachable)))
def state75 : State := ⟨row9,row5,row5,row6,row6,row10⟩
theorem reject75 : Unreachable state75 :=
  unreachable_of_frontier [state45,state49,state37] (by rfl) (cons_unreachable reject45 (cons_unreachable reject49 (cons_unreachable reject37 empty_unreachable)))
def state76 : State := ⟨row9,row6,row6,row5,row5,row10⟩
theorem reject76 : Unreachable state76 :=
  unreachable_of_frontier [state44,state35,state48] (by rfl) (cons_unreachable reject44 (cons_unreachable reject35 (cons_unreachable reject48 empty_unreachable)))
def state77 : State := ⟨row9,row10,row2,row9,row2,row9⟩
theorem reject77 : Unreachable state77 :=
  unreachable_of_frontier [state28] (by rfl) (cons_unreachable reject28 empty_unreachable)
def state78 : State := ⟨row9,row5,row10,row6,row9,row5⟩
theorem reject78 : Unreachable state78 :=
  unreachable_of_frontier [state46,state52,state57] (by rfl) (cons_unreachable reject46 (cons_unreachable reject52 (cons_unreachable reject57 empty_unreachable)))
def state79 : State := ⟨row9,row9,row6,row10,row5,row5⟩
theorem reject79 : Unreachable state79 :=
  unreachable_of_frontier [state53,state47,state56] (by rfl) (cons_unreachable reject53 (cons_unreachable reject47 (cons_unreachable reject56 empty_unreachable)))
def state80 : State := ⟨row6,row6,row9,row10,row8,row8⟩
theorem reject80 : Unreachable state80 :=
  unreachable_of_frontier [state58,state50,state60] (by rfl) (cons_unreachable reject58 (cons_unreachable reject50 (cons_unreachable reject60 empty_unreachable)))
def state81 : State := ⟨row6,row8,row10,row9,row6,row8⟩
theorem reject81 : Unreachable state81 :=
  unreachable_of_frontier [state59,state51,state61] (by rfl) (cons_unreachable reject59 (cons_unreachable reject51 (cons_unreachable reject61 empty_unreachable)))
def state82 : State := ⟨row6,row6,row6,row10,row3,row10⟩
theorem reject82 : Unreachable state82 :=
  unreachable_of_frontier [state66] (by rfl) (cons_unreachable reject66 empty_unreachable)
def state83 : State := ⟨row6,row6,row6,row10,row10,row10⟩
theorem reject83 : Unreachable state83 :=
  unreachable_of_frontier [state67,state58,state69] (by rfl) (cons_unreachable reject67 (cons_unreachable reject58 (cons_unreachable reject69 empty_unreachable)))
def state84 : State := ⟨row6,row8,row8,row9,row9,row10⟩
theorem reject84 : Unreachable state84 :=
  unreachable_of_frontier [state68,state59,state70] (by rfl) (cons_unreachable reject68 (cons_unreachable reject59 (cons_unreachable reject70 empty_unreachable)))
def state85 : State := ⟨row6,row9,row9,row8,row8,row10⟩
theorem reject85 : Unreachable state85 :=
  unreachable_of_frontier [state69,state60,state71] (by rfl) (cons_unreachable reject69 (cons_unreachable reject60 (cons_unreachable reject71 empty_unreachable)))
def state86 : State := ⟨row6,row10,row10,row6,row6,row10⟩
theorem reject86 : Unreachable state86 :=
  unreachable_of_frontier [state70,state61,state72] (by rfl) (cons_unreachable reject70 (cons_unreachable reject61 (cons_unreachable reject72 empty_unreachable)))
def state87 : State := ⟨row9,row5,row10,row5,row9,row5⟩
theorem reject87 : Unreachable state87 :=
  unreachable_of_frontier [state55] (by rfl) (cons_unreachable reject55 empty_unreachable)
def state88 : State := ⟨row9,row9,row5,row10,row5,row5⟩
theorem reject88 : Unreachable state88 :=
  unreachable_of_frontier [state54] (by rfl) (cons_unreachable reject54 empty_unreachable)
def state89 : State := ⟨row9,row9,row10,row10,row9,row9⟩
theorem reject89 : Unreachable state89 :=
  unreachable_of_frontier [state73,state62,state74] (by rfl) (cons_unreachable reject73 (cons_unreachable reject62 (cons_unreachable reject74 empty_unreachable)))
def state90 : State := ⟨row5,row5,row8,row10,row9,row9⟩
theorem reject90 : Unreachable state90 :=
  unreachable_of_frontier [state65] (by rfl) (cons_unreachable reject65 empty_unreachable)
def state91 : State := ⟨row5,row9,row10,row8,row5,row9⟩
theorem reject91 : Unreachable state91 :=
  unreachable_of_frontier [state64] (by rfl) (cons_unreachable reject64 empty_unreachable)
def state92 : State := ⟨row9,row5,row5,row5,row5,row10⟩
theorem reject92 : Unreachable state92 :=
  unreachable_of_frontier [state63] (by rfl) (cons_unreachable reject63 empty_unreachable)
def state93 : State := ⟨row5,row8,row8,row9,row9,row10⟩
theorem reject93 : Unreachable state93 :=
  unreachable_of_frontier [state75] (by rfl) (cons_unreachable reject75 empty_unreachable)
def state94 : State := ⟨row5,row9,row9,row8,row8,row10⟩
theorem reject94 : Unreachable state94 :=
  unreachable_of_frontier [state76] (by rfl) (cons_unreachable reject76 empty_unreachable)
def state95 : State := ⟨row5,row10,row7,row5,row7,row5⟩
theorem reject95 : Unreachable state95 :=
  unreachable_of_frontier [state77] (by rfl) (cons_unreachable reject77 empty_unreachable)
def state96 : State := ⟨row5,row5,row9,row10,row8,row8⟩
theorem reject96 : Unreachable state96 :=
  unreachable_of_frontier [state79] (by rfl) (cons_unreachable reject79 empty_unreachable)
def state97 : State := ⟨row5,row8,row10,row9,row5,row8⟩
theorem reject97 : Unreachable state97 :=
  unreachable_of_frontier [state78] (by rfl) (cons_unreachable reject78 empty_unreachable)
def state98 : State := ⟨row9,row9,row9,row10,row3,row10⟩
theorem reject98 : Unreachable state98 :=
  unreachable_of_frontier [state82] (by rfl) (cons_unreachable reject82 empty_unreachable)
def state99 : State := ⟨row9,row9,row9,row10,row10,row10⟩
theorem reject99 : Unreachable state99 :=
  unreachable_of_frontier [state83,state80,state85] (by rfl) (cons_unreachable reject83 (cons_unreachable reject80 (cons_unreachable reject85 empty_unreachable)))
def state100 : State := ⟨row9,row10,row10,row9,row9,row10⟩
theorem reject100 : Unreachable state100 :=
  unreachable_of_frontier [state84,state81,state86] (by rfl) (cons_unreachable reject84 (cons_unreachable reject81 (cons_unreachable reject86 empty_unreachable)))
def state101 : State := ⟨row5,row5,row10,row10,row5,row5⟩
theorem reject101 : Unreachable state101 :=
  unreachable_of_frontier [state90,state91,state89] (by rfl) (cons_unreachable reject90 (cons_unreachable reject91 (cons_unreachable reject89 empty_unreachable)))
def state102 : State := ⟨row5,row5,row8,row10,row8,row8⟩
theorem reject102 : Unreachable state102 :=
  unreachable_of_frontier [state88] (by rfl) (cons_unreachable reject88 empty_unreachable)
def state103 : State := ⟨row5,row8,row10,row8,row5,row8⟩
theorem reject103 : Unreachable state103 :=
  unreachable_of_frontier [state87] (by rfl) (cons_unreachable reject87 empty_unreachable)
def state104 : State := ⟨row5,row5,row5,row10,row3,row10⟩
theorem reject104 : Unreachable state104 :=
  unreachable_of_frontier [state98] (by rfl) (cons_unreachable reject98 empty_unreachable)
def state105 : State := ⟨row5,row5,row5,row10,row10,row10⟩
theorem reject105 : Unreachable state105 :=
  unreachable_of_frontier [state96,state94,state99] (by rfl) (cons_unreachable reject96 (cons_unreachable reject94 (cons_unreachable reject99 empty_unreachable)))
def state106 : State := ⟨row5,row8,row8,row8,row8,row10⟩
theorem reject106 : Unreachable state106 :=
  unreachable_of_frontier [state92] (by rfl) (cons_unreachable reject92 empty_unreachable)
def state107 : State := ⟨row5,row10,row10,row5,row5,row10⟩
theorem reject107 : Unreachable state107 :=
  unreachable_of_frontier [state93,state97,state100] (by rfl) (cons_unreachable reject93 (cons_unreachable reject97 (cons_unreachable reject100 empty_unreachable)))
def state108 : State := ⟨row8,row10,row4,row8,row4,row8⟩
theorem reject108 : Unreachable state108 :=
  unreachable_of_frontier [state95] (by rfl) (cons_unreachable reject95 empty_unreachable)
def state109 : State := ⟨row8,row8,row10,row10,row8,row8⟩
theorem reject109 : Unreachable state109 :=
  unreachable_of_frontier [state102,state101,state103] (by rfl) (cons_unreachable reject102 (cons_unreachable reject101 (cons_unreachable reject103 empty_unreachable)))
def state110 : State := ⟨row8,row8,row8,row10,row3,row10⟩
theorem reject110 : Unreachable state110 :=
  unreachable_of_frontier [state104] (by rfl) (cons_unreachable reject104 empty_unreachable)
def state111 : State := ⟨row8,row8,row8,row10,row10,row10⟩
theorem reject111 : Unreachable state111 :=
  unreachable_of_frontier [state105,state102,state106] (by rfl) (cons_unreachable reject105 (cons_unreachable reject102 (cons_unreachable reject106 empty_unreachable)))
def state112 : State := ⟨row8,row10,row10,row8,row8,row10⟩
theorem reject112 : Unreachable state112 :=
  unreachable_of_frontier [state106,state103,state107] (by rfl) (cons_unreachable reject106 (cons_unreachable reject103 (cons_unreachable reject107 empty_unreachable)))
def state113 : State := ⟨row10,row10,row3,row10,row3,row10⟩
theorem reject113 : Unreachable state113 :=
  unreachable_of_frontier [state108] (by rfl) (cons_unreachable reject108 empty_unreachable)
def state114 : State := ⟨row10,row10,row10,row10,row3,row10⟩
theorem reject114 : Unreachable state114 :=
  unreachable_of_frontier [state110] (by rfl) (cons_unreachable reject110 empty_unreachable)
def state115 : State := ⟨row10,row10,row10,row10,row10,row10⟩
theorem reject115 : Unreachable state115 :=
  unreachable_of_frontier [state111,state109,state112] (by rfl) (cons_unreachable reject111 (cons_unreachable reject109 (cons_unreachable reject112 empty_unreachable)))
end Certificate
open Certificate

private theorem seed000000 : Excluded ⟨false,false,false,false,false,false⟩ := reject115
private theorem seed000010 : Excluded ⟨false,false,false,false,true,false⟩ := reject114
private theorem seed001010 : Excluded ⟨false,false,true,false,true,false⟩ := reject113
theorem all_signs (a b c ab ac bc : Bool) : Excluded ⟨a,b,c,ab,ac,bc⟩ :=
  match a,b,c,ab,ac,bc with
  | false,false,false,false,false,false => seed000000
  | false,false,false,false,false,true => (excluded_of_move .swapBC _ seed000000)
  | false,false,false,false,true,false => seed000010
  | false,false,false,false,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed000000))
  | false,false,false,true,false,false => (excluded_of_move .swapAB _ seed000000)
  | false,false,false,true,false,true => (excluded_of_move .swapAB _ seed000010)
  | false,false,false,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000))
  | false,false,false,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed000000)))
  | false,false,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000))))
  | false,false,true,false,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))
  | false,false,true,false,true,false => seed001010
  | false,false,true,false,true,true => (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010))
  | false,false,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))))
  | false,false,true,true,false,true => (excluded_of_move .swapAB _ seed001010)
  | false,false,true,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))
  | false,false,true,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010)))
  | false,true,false,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))
  | false,true,false,false,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))
  | false,true,false,false,true,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed001010))
  | false,true,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000)))))
  | false,true,false,true,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010)))
  | false,true,false,true,false,true => (excluded_of_move .swapBC _ seed001010)
  | false,true,false,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010)))
  | false,true,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))))
  | false,true,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))))
  | false,true,true,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))
  | false,true,true,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed001010)))
  | false,true,true,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed000010)))
  | false,true,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010))))
  | false,true,true,true,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .negate _ seed001010)))
  | false,true,true,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010))))
  | false,true,true,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed001010)))
  | true,false,false,false,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010))))
  | true,false,false,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010))))
  | true,false,false,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010))
  | true,false,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))))
  | true,false,false,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))))
  | true,false,false,true,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed001010)))
  | true,false,false,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000)))
  | true,false,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000))))
  | true,false,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010)))
  | true,false,true,false,false,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010)))
  | true,false,true,false,true,false => (excluded_of_move .swapBC _ (excluded_of_move .negate _ seed001010))
  | true,false,true,false,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed001010))
  | true,false,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))))
  | true,false,true,true,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed001010))
  | true,false,true,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))
  | true,false,true,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed000010))
  | true,true,false,false,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010))
  | true,true,false,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010))
  | true,true,false,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed001010))
  | true,true,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))))
  | true,true,false,true,false,false => (excluded_of_move .swapOriginA _ seed001010)
  | true,true,false,true,false,true => (excluded_of_move .negate _ seed001010)
  | true,true,false,true,true,false => (excluded_of_move .swapOriginA _ seed000010)
  | true,true,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))
  | true,true,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000000)))
  | true,true,true,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000000))
  | true,true,true,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000010))
  | true,true,true,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000))
  | true,true,true,true,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))
  | true,true,true,true,false,true => (excluded_of_move .negate _ seed000010)
  | true,true,true,true,true,false => (excluded_of_move .swapOriginA _ seed000000)
  | true,true,true,true,true,true => (excluded_of_move .negate _ seed000000)

/-- The six directions of a tetrahedron cannot all have five-symbol word (++-++) up to sign. -/
theorem no_tetrahedron (qs : List Column) (a b c ab ac bc : Bool) :
    words qs ≠ signed a b c ab ac bc := all_signs a b c ab ac bc qs
end W868.FiveWord

#print axioms W868.FiveWord.no_tetrahedron
