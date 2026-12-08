import TwelveFiveTables
import PhysicalWordRestriction

namespace Erdos132.TwelveFiveTables

open Erdos132.PackedSubword (Realizes restrict_realization)
open Erdos132.ReflectedPattern (colour)

structure Evidence where
  bank : Bank
  rejected : Array Paired
  address : Array Nat
  final : List (State × Final)

def Evidence.cell (E : Evidence) (a d h : Nat) : Nat :=
  E.address[(a*E.bank.stars.size+d)*5+h]?.getD 0

def sideOK (E : Evidence) (a d h : Nat) : Bool :=
  (E.bank.mask a d).testBit h ||
    (let i:=E.cell a d h
     let j:=(E.rejected[i-1]?).getD default
     decide (0<i ∧ i≤E.rejected.size ∧ j.a=a ∧ j.d=d ∧ j.h=h))

def allPairs (E : Evidence) : Bool :=
  (List.range E.bank.stars.size).all fun a=>(List.range E.bank.stars.size).all fun d=>
    decide (d≤a) || (List.range 5).all (sideOK E a d)

def Forbidden (C : Inclusion) : Prop := ∀[NeZero C.k],¬Realizes C.n C.k C.w

theorem Inclusion.incompatible (C : Inclusion) {n outer : Nat} (matched : C.matches n outer=true)
    (denied : Forbidden C) (physical : Realizes n 5 outer) : False := by
  obtain ⟨positive,emb⟩:=Bool.and_eq_true_iff.mp matched
  letI : NeZero C.k:=⟨Nat.ne_of_gt (of_decide_eq_true positive)⟩
  exact denied (restrict_realization emb physical)

theorem pair_allowed (E : Evidence) (cover : allPairs E=true)
    (valid : ∀i : Fin E.rejected.size,(E.rejected[i]).checked E.bank=true)
    (deny : ∀i : Fin E.rejected.size,Forbidden (E.rejected[i]).certificate)
    {a d h : Nat} (lt : a<d) (dSmall : d<E.bank.stars.size) (color : h<5)
    (actual : Realizes 9 5 (pairWord E.bank a d h)) :
    (E.bank.mask a d).testBit h=true := by
  have aSmall:=Nat.lt_trans lt dSmall
  have one:=List.all_eq_true.mp cover a (List.mem_range.mpr aSmall)
  have two:=List.all_eq_true.mp one d (List.mem_range.mpr dSmall)
  have three : (List.range 5).all (sideOK E a d)=true := by
    simpa only [show ¬d≤a from Nat.not_le_of_lt lt,decide_false,Bool.false_or] using two
  have four:=List.all_eq_true.mp three h (List.mem_range.mpr color)
  cases chosen : (E.bank.mask a d).testBit h with
  | true => rfl
  | false =>
    have hit:=Bool.or_eq_true_iff.mp four
    rcases hit with chosenAlso|found
    · rw [chosen] at chosenAlso
      cases chosenAlso
    · let z:=E.cell a d h
      let j:=(E.rejected[z-1]?).getD default
      have keys : 0<z ∧ z≤E.rejected.size ∧ j.a=a ∧ j.d=d ∧ j.h=h := of_decide_eq_true found
      let i : Fin E.rejected.size:=⟨z-1,by have pos:=keys.1;have top:=keys.2.1;omega⟩
      have row : j=E.rejected[i] := by
        change (E.rejected[z-1]?).getD default=_
        simp only [getElem?_eq_getElem i.isLt,Option.getD_some]
      have m:=valid i
      have x:=deny i
      rw [←row] at m x
      change j.certificate.matches 9 (pairWord E.bank j.a j.d j.h)=true at m
      rw [keys.2.2.1,keys.2.2.2.1,keys.2.2.2.2] at m
      exact False.elim (j.certificate.incompatible m x actual)

/-- Every checked surviving full assignment either transports to an already
excluded word or contains all twelve sites of the one stated pattern. -/
theorem terminal (E : Evidence) (T : State) (seen : T∈atDepth E.bank 5)
    (complete : atDepth E.bank 5=E.final.map Prod.fst)
    (verify : ∀r∈E.final,r.2.checked (word E.bank r.1)=true)
    (deny : ∀r∈E.final,r.2.positive=false → Forbidden r.2.certificate)
    (actual : Realizes 12 5 (word E.bank T)) :
    ∃sites colors,Erdos132.PackedSubword.accepts 12 5 12 5 (word E.bank T) target sites colors=true := by
  rw [complete] at seen
  obtain ⟨⟨st,f⟩,mem,eq⟩:=List.mem_map.mp seen
  change st=T at eq
  subst st
  obtain ⟨tag,embed⟩:=Bool.and_eq_true_iff.mp (verify _ mem)
  cases chosen : f.positive with
  | false => exact False.elim (f.certificate.incompatible embed (deny _ mem chosen) actual)
  | true =>
    have sig : f.certificate.n=12 ∧ f.certificate.k=5 ∧ f.certificate.w=target := by
      simpa [chosen] using tag
    obtain ⟨_,matchWord⟩:=Bool.and_eq_true_iff.mp embed
    refine ⟨f.certificate.sites,f.certificate.colors,?_⟩
    simpa only [sig.1,sig.2.1,sig.2.2] using matchWord

end Erdos132.TwelveFiveTables
#print axioms Erdos132.TwelveFiveTables.Inclusion.incompatible
#print axioms Erdos132.TwelveFiveTables.pair_allowed
#print axioms Erdos132.TwelveFiveTables.terminal
