import ExceptionalSignatureData

namespace Erdos132.FieldTables.Exceptional.Signature
open Data

/-- The leading component of the established graph score uses only the vertex marks. -/
def headScore {n : Nat} (g : Graph n) : Nat :=
  let V := (List.ofFn (mark g)).toArray
  total (fun i : Fin n => (V[i.val]?.getD 0)^3)%modulus

private theorem quotient (a b : Nat) : (a*modulus+b%modulus)/modulus=a := by
  have pos : 0<modulus := by decide
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.zero_add]

theorem score_div {n : Nat} (g : Graph n) : score g / modulus = headScore g :=
  quotient _ _

def indexedHead (table : Array (List Nat)) (h : Nat) : Bool :=
  (table[h%64]?.getD []).contains h

def withinScreen {n : Nat} (table : Array (List Nat)) (scores : List Nat)
    (word : Nat) (m : Fin n) (accepted : List Nat) (start length : Nat) : Bool :=
  (List.range length).all fun k =>
    let t := start+k
    let g := replaced word m t
    !(indexedHead table (headScore g) && scores.contains (score g)) || accepted.contains t

theorem from_screen {n : Nat} (table : Array (List Nat)) (scores : List Nat)
    (cover : ∀ s ∈ scores, indexedHead table (s/modulus)=true)
    (word : Nat) (m : Fin n) (accepted : List Nat) (start length : Nat)
    (checked : withinScreen table scores word m accepted start length = true) :
    within scores word m accepted start length = true := by
  unfold within
  apply List.all_eq_true.mpr
  intro k hk
  let g := replaced word m (start+k)
  change (!scores.contains (score g) || accepted.contains (start+k))=true
  have hit := List.all_eq_true.mp checked k hk
  change (!(indexedHead table (headScore g) && scores.contains (score g)) ||
    accepted.contains (start+k))=true at hit
  by_cases hy : score g ∈ scores
  · have sel := cover _ hy
    rw [score_div] at sel
    simpa only [sel,Bool.true_and] using hit
  · simp [hy]

def heads6 : Array (List Nat) := #[
  [],
  [209345,241601,347905,819137],
  [419586,476930,558146,628482,823874],
  [583939,669827,768387],
  [594244,650756],
  [66629,243205,519429,781829],
  [360582,814278],
  [407943,461703],
  [173640,612040],
  [284745,356489],
  [409866,792714],
  [47051,335563,376715,565259],
  [35340,208140,308300,346188,520588,737548,783116],
  [700109],
  [18638,433422],
  [686415],
  [112848,755536],
  [169297,408593,547729,631377],
  [292114,597394],
  [82963,566547],
  [105172,564692],
  [548437,765077,903573],
  [602838,651222,891286],
  [570583,650967],
  [192728],
  [166425,186073,557785,673113],
  [71194,322010,542810,636954],
  [196251,253659,936923],
  [22236,517148,663516,822940],
  [156189,417629],
  [151774,456094,671518],
  [],
  [724192,775904],
  [204321,847905],
  [69474,150690,492258,796706,806818,997346],
  [287907,471459,703139,889379],
  [],
  [7589,412965,569381],
  [729446,768870],
  [308199,569447,893479],
  [76264,455144],
  [439913,790889,797417,849129,870569,935913],
  [219498,859754,875178,979434],
  [360683,558187,718251,731371],
  [],
  [219309,542061,864813],
  [446638,727406,978158],
  [586351],
  [252016,291696],
  [521841,528369],
  [20018,761522,786418],
  [],
  [100724,529780],
  [23925,595765,954229],
  [348086,517494],
  [890103,905463],
  [89400,522040],
  [259321,672761,988537],
  [],
  [83259,185915,744699,953467],
  [396156,894076],
  [163389,253181,873021],
  [599166,827390],
  [524735,893567,951359]]

theorem cover6 : ∀ s ∈ scores6, indexedHead heads6 (s/modulus)=true := by
  apply List.all_eq_true.mp
  decide +kernel

def heads7 : Array (List Nat) := #[
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [81673],
  [],
  [543691,991499],
  [13708],
  [861965],
  [111118],
  [],
  [],
  [430929],
  [307410],
  [],
  [325268],
  [],
  [287510],
  [],
  [104216],
  [398745],
  [113882],
  [],
  [156828],
  [],
  [],
  [143519],
  [],
  [502369],
  [],
  [],
  [484580],
  [591781],
  [],
  [194471],
  [],
  [569577],
  [],
  [538859],
  [634988],
  [556269],
  [],
  [],
  [],
  [],
  [77234],
  [],
  [],
  [],
  [],
  [599991],
  [],
  [784889],
  [],
  [],
  [],
  [],
  [433022],
  [386943]]

theorem cover7 : ∀ s ∈ scores7, indexedHead heads7 (s/modulus)=true := by
  apply List.all_eq_true.mp
  decide +kernel

end Erdos132.FieldTables.Exceptional.Signature
#print axioms Erdos132.FieldTables.Exceptional.Signature.from_screen
#print axioms Erdos132.FieldTables.Exceptional.Signature.cover6
#print axioms Erdos132.FieldTables.Exceptional.Signature.cover7
