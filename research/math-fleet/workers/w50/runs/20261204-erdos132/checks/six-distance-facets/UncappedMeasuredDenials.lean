import UncappedMeasuredWord
import UncappedObserverBudget
import PhysicalWordRestriction

namespace Erdos132.UncappedObserverRegistration
open Erdos132.PackedSubword (Realizes)
open Erdos132.SevenPinGeometry (observerWord observerTag)
open Erdos132.SixPinReadout (packed edgeList)

def deniedWord (arity base key : Nat) :=
  if arity=8 then observerWord 8 base key 0 0 0 0 0
  else if arity=9 then observerWord 9 base (key/5/131072) (key/5%131072) 0 (key%5) 0 0
  else observerWord 10 base (key/125/131072/131072) (key/125/131072%131072) (key/125%131072)
    (key%125/25) (key%25/5) (key%5)

def checkedDenials (n base : Nat) (t : Index Nat) : Prop :=
  t.KeysHave (fun key=>¬Realizes n 5 (deniedWord n base key))

theorem signed_impossible {n w : Nat} {t : Index Nat} (checked : checkedDenials n w t)
    (key : Nat) (real : Realizes n 5 (deniedWord n w key)) : signed t key=false := by
  cases lookup : t.find key with
  | none => simp [signed,lookup]
  | some v => exact False.elim ((Index.KeysHave.at_key t checked lookup) real)

theorem edge_bounds {n : Nat} {p : Nat × Nat} (atEdge : p∈edgeList (List.range n)) :
    p.1<p.2 ∧ p.2<n := by
  obtain ⟨i,_,part⟩:=List.mem_flatMap.mp atEdge
  obtain ⟨j,member,rfl⟩:=List.mem_map.mp part
  obtain ⟨small,lt⟩:=List.mem_filter.mp member
  exact ⟨of_decide_eq_true lt,List.mem_range.mp small⟩

theorem ignore_late8 (w s t u ab ac bc : Nat) :
    observerWord 8 w s t u ab ac bc=deniedWord 8 w s := by
  change packed _=packed _
  apply congrArg packed
  apply List.map_congr_left
  intro p hp
  obtain ⟨i,j⟩:=p
  have ⟨lt,small⟩:=edge_bounds hp
  change i<j at lt; change j<8 at small
  by_cases h : j<7
  · simp [observerTag,h]
  · have final : j=7 := by omega
    have old : i<7 := by omega
    simp [observerTag,final,old]

theorem decode_pair (w s t h : Nat) (ts : t<131072) (hs : h<5) :
    deniedWord 9 w (edgeKey s t h)=observerWord 9 w s t 0 h 0 0 := by
  have q : (edgeKey s t h)/5=s*131072+t := by unfold edgeKey; omega
  have r : (edgeKey s t h)%5=h := by unfold edgeKey; omega
  change observerWord 9 w ((edgeKey s t h)/5/131072) ((edgeKey s t h)/5%131072) 0 ((edgeKey s t h)%5) 0 0=_
  rw [q,r]
  congr 1 <;> omega

theorem ignore_late9 (w s t u ab ac bc : Nat) :
    observerWord 9 w s t u ab ac bc=observerWord 9 w s t 0 ab 0 0 := by
  unfold observerWord
  apply congrArg packed
  apply List.map_congr_left
  intro p hp
  obtain ⟨i,j⟩:=p
  have ⟨lt,small⟩:=edge_bounds hp
  change i<j at lt; change j<9 at small
  by_cases h : j<7
  · simp [observerTag,h]
  · have endAt : j=7 ∨ j=8 := by omega
    rcases endAt with rfl|rfl
    · have old : i<7 := by omega
      simp [observerTag,old]
    · by_cases old : i<7
      · simp [observerTag,old]
      · have top : i=7 := by omega
        rw [top]
        rfl

theorem decode_triple (w a b c ab ac bc : Nat) (bb : b<131072) (cc : c<131072)
    (sab : ab<5) (sac : ac<5) (sbc : bc<5) :
    deniedWord 10 w (tripleKey a b c ab ac bc)=observerWord 10 w a b c ab ac bc := by
  let key:=tripleKey a b c ab ac bc
  have q : key/125=(a*131072+b)*131072+c := by dsimp [key,tripleKey]; omega
  have r : key%125=ab*25+ac*5+bc := by dsimp [key,tripleKey]; omega
  have r5 : key%5=bc := by dsimp [key,tripleKey]; omega
  have r25 : key%25=ac*5+bc := by dsimp [key,tripleKey]; omega
  change observerWord 10 w (key/125/131072/131072) (key/125/131072%131072) (key/125%131072)
    (key%125/25) (key%25/5) (key%5)=_
  rw [q,r,r25,r5]
  congr 1 <;> omega

end Erdos132.UncappedObserverRegistration
#print axioms Erdos132.UncappedObserverRegistration.signed_impossible
#print axioms Erdos132.UncappedObserverRegistration.decode_triple
