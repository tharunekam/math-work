import E19V3HintData

namespace E19V3FixedBanks
open E19ProceduralCensus E19LayerWitness E19AutomaticExtension
open E19V3HintData E19PhysicalPages

def allCandidates (p : Family) := E19RowOrderHints.choices p

def triples (p : Family) := (allCandidates p).filter (fun x => (points x).length == 3)

def crossed (p : Family) := (allCandidates p).filter (fun x =>
  (points x).length == 4 && p.all (fun y => (x &&& y) != 0))

def hasThree (p : Family) : Bool :=
  p.any (fun x => p.any (fun y => (x &&& y) == 0 &&
    p.any (fun z => ((x ||| y) &&& z) == 0)))

def noMatching (p : Family) := (triples p).filter (fun x => !(hasThree (x :: p)))

def build (eligible : Family → List Nat) (words : Nat → List Nat) : Nat → Pool
  | 0 => [[]]
  | n+1 => E19RefinedRowHints.step eligible (build eligible words n) (words n)

def generalSix := build allCandidates generalWords 6
def tripleSix := build triples triplesWords 6
def tripleEight := build triples triplesWords 8
def crossedSeven := E19RefinedRowHints.step crossed tripleSix quad7Words
def ninthParents := tripleEight.filter (fun p => !(hasThree p))
def nonmatchingNine := E19RefinedRowHints.step noMatching ninthParents nomatch9Words

def Painted (bank : Pool) := ∀ p ∈ bank, HasTwelve p

def sixCheck : Bool := (generalSix.length == 4823) && E19UnaryPalette.check sixColors generalSix
def sevenCheck : Bool := (crossedSeven.length == 455) && E19UnaryPalette.check quad7Colors crossedSeven
def eightCheck : Bool := (tripleEight.length == 5519) && E19UnaryPalette.check tri8Colors tripleEight
def nineCheck : Bool := (ninthParents.length == 599 && nonmatchingNine.length == 810) &&
  E19UnaryPalette.check nomatch9Colors nonmatchingNine

theorem six_of (pass : sixCheck = true) : Painted generalSix :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem seven_of (pass : sevenCheck = true) : Painted crossedSeven :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem eight_of (pass : eightCheck = true) : Painted tripleEight :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem nine_of (pass : nineCheck = true) : Painted nonmatchingNine :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

end E19V3FixedBanks
#print axioms E19V3FixedBanks.six_of
#print axioms E19V3FixedBanks.seven_of
#print axioms E19V3FixedBanks.eight_of
#print axioms E19V3FixedBanks.nine_of
