import PatternRestriction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace Erdos132.ElevenCappedCatalogue

open Erdos132.PatternSoundness Erdos132.PatternRestriction

set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- Upper-triangular distance colours in lexicographic pair order, low digit first. -/
def colour (word : Nat) (i j : Fin 11) : Fin 5 :=
  let k := i.val*(22-i.val-1)/2+(j.val-i.val-1)
  ⟨word/5^k%5,Nat.mod_lt _ (by decide)⟩

def multiplicity (word : Nat) (r : Fin 5) : Nat :=
  Fintype.card {p : Fin 11 × Fin 11 // p.1≠p.2 ∧ label (colour word) p.1 p.2=r}/2

def degree (word : Nat) (i : Fin 11) (r : Fin 5) : Nat :=
  Fintype.card {j : Fin 11 // i≠j ∧ label (colour word) i j=r}

def words : List Nat := [
  58727103144623174460395020060637007650,
  80046932244944221469922699503996382650,
  68951813000825539064487213667814586525,
  179970568441280469128569363173429820900,
  263233902052378490187149099573036886505,
  162425662785098164887647676690954855255,
  1698817513178289406205931787915930055,
  1698794768535253136064322596017492555,
  164748546934459231905605522853586170805,
  122115988471376466672088818294265858305,
  258571001692607572216772355611894275930,
  258130470875321577216171540792558338430,
  214162092072647336782001779134839588430,
  213721538525269289417051599081128650930,
  258134249161722881967804820135732156680,
  181740258296978472051999960974349344180,
  193376118554636333331951674084643187930,
  139204340382105168152341414074879516055,
  255860969463336588673855176230611075430,
  206824499651988691961987585582048466680,
  51840940859905866283400625743181279180,
  120792184474182418530571961136814638555,
  164757021933680037949371849747654482305,
  266446383844225660726292799816478091680,
  166085769451086169862611948833817935430,
  262789825151751095138283036649731795430,
  218380892801699156580658215940505232930,
  70284132391539245302404110226388946680,
  179970625877691043002332386288400665430,
  188726818197878070062991864621010524805,
  220704788340057238823768376767010524805]
def regularWord : Nat := 255860969463336588673855176230611075430

private theorem heavy0 : 13 < multiplicity 58727103144623174460395020060637007650 1 := by decide +kernel
private theorem heavy1 : 13 < multiplicity 80046932244944221469922699503996382650 1 := by decide +kernel
private theorem heavy2 : 13 < multiplicity 68951813000825539064487213667814586525 1 := by decide +kernel
private theorem heavy3 : 13 < multiplicity 179970568441280469128569363173429820900 1 := by decide +kernel
private theorem heavy4 : 13 < multiplicity 263233902052378490187149099573036886505 3 := by decide +kernel
private theorem heavy5 : 13 < multiplicity 162425662785098164887647676690954855255 3 := by decide +kernel
private theorem heavy6 : 13 < multiplicity 1698817513178289406205931787915930055 0 := by decide +kernel
private theorem heavy7 : 13 < multiplicity 1698794768535253136064322596017492555 0 := by decide +kernel
private theorem heavy8 : 13 < multiplicity 164748546934459231905605522853586170805 4 := by decide +kernel
private theorem heavy9 : 13 < multiplicity 122115988471376466672088818294265858305 4 := by decide +kernel
private theorem heavy10 : 13 < multiplicity 258571001692607572216772355611894275930 1 := by decide +kernel
private theorem heavy11 : 13 < multiplicity 258130470875321577216171540792558338430 1 := by decide +kernel
private theorem heavy12 : 13 < multiplicity 214162092072647336782001779134839588430 1 := by decide +kernel
private theorem heavy13 : 13 < multiplicity 213721538525269289417051599081128650930 1 := by decide +kernel
private theorem heavy14 : 13 < multiplicity 258134249161722881967804820135732156680 1 := by decide +kernel
private theorem heavy15 : 13 < multiplicity 181740258296978472051999960974349344180 1 := by decide +kernel
private theorem heavy16 : 13 < multiplicity 193376118554636333331951674084643187930 2 := by decide +kernel
private theorem heavy17 : 13 < multiplicity 139204340382105168152341414074879516055 2 := by decide +kernel
private theorem heavy19 : 13 < multiplicity 206824499651988691961987585582048466680 3 := by decide +kernel
private theorem heavy20 : 13 < multiplicity 51840940859905866283400625743181279180 3 := by decide +kernel
private theorem heavy21 : 13 < multiplicity 120792184474182418530571961136814638555 4 := by decide +kernel
private theorem heavy22 : 13 < multiplicity 164757021933680037949371849747654482305 4 := by decide +kernel
private theorem heavy23 : 13 < multiplicity 266446383844225660726292799816478091680 4 := by decide +kernel
private theorem heavy24 : 13 < multiplicity 166085769451086169862611948833817935430 4 := by decide +kernel
private theorem heavy25 : 13 < multiplicity 262789825151751095138283036649731795430 3 := by decide +kernel
private theorem heavy26 : 13 < multiplicity 218380892801699156580658215940505232930 3 := by decide +kernel
private theorem heavy27 : 13 < multiplicity 70284132391539245302404110226388946680 1 := by decide +kernel
private theorem heavy28 : 13 < multiplicity 179970625877691043002332386288400665430 1 := by decide +kernel
private theorem heavy29 : 13 < multiplicity 188726818197878070062991864621010524805 4 := by decide +kernel
private theorem heavy30 : 13 < multiplicity 220704788340057238823768376767010524805 4 := by decide +kernel

theorem unique_capped (w : Nat) (hw : w ∈ words) (cap : ∀ r, multiplicity w r ≤ 13) :
    w=regularWord := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy0)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy1)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy2)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy3)
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy4)
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy5)
  · exact False.elim ((Nat.not_lt_of_ge (cap 0)) heavy6)
  · exact False.elim ((Nat.not_lt_of_ge (cap 0)) heavy7)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy8)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy9)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy10)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy11)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy12)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy13)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy14)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy15)
  · exact False.elim ((Nat.not_lt_of_ge (cap 2)) heavy16)
  · exact False.elim ((Nat.not_lt_of_ge (cap 2)) heavy17)
  · rfl
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy19)
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy20)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy21)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy22)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy23)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy24)
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy25)
  · exact False.elim ((Nat.not_lt_of_ge (cap 3)) heavy26)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy27)
  · exact False.elim ((Nat.not_lt_of_ge (cap 1)) heavy28)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy29)
  · exact False.elim ((Nat.not_lt_of_ge (cap 4)) heavy30)

theorem regular_degrees : ∀ i r, degree regularWord i r=2 := by decide +kernel

end Erdos132.ElevenCappedCatalogue

#print axioms Erdos132.ElevenCappedCatalogue.unique_capped
#print axioms Erdos132.ElevenCappedCatalogue.regular_degrees
