import TwelveFivePhysicalTables
import PinReducerGeometry
import SixPinExcluded

namespace Erdos132.TwelveFiveTables
open Erdos132.PackedSubword (Realizes)
open Erdos132.PinReducer (hit Model matching_rule realizes_rule)
open Erdos132.SixPinExcluded (Every columnDenied)

def unbounded (r : Erdos132.PinReducer.Bank) (stars : Array Nat) (s : Nat) : Bool :=
  stars.contains s || r.columns.any (hit r.n s)

theorem retain_unbounded {r : Erdos132.PinReducer.Bank} {stars : Array Nat}
    (checked : r.checked=true) (excluded : Every columnDenied r.columns)
    (coverage : (List.range (5^r.n)).all (unbounded r stars)=true)
    {s : Nat} (small : s<5^r.n) (actual : Model r.n r.base s) : s∈stars := by
  have found:=List.all_eq_true.mp coverage s (List.mem_range.mpr small)
  rcases Bool.or_eq_true_iff.mp found with keep|reject
  · simpa using keep
  · obtain ⟨g,hg,matched⟩:=List.any_eq_true.mp reject
    obtain ⟨row,hr,positive,valid,fits⟩:=matching_rule (List.all_eq_true.mp checked g hg) matched
    letI : NeZero row.palette:=⟨Nat.ne_of_gt positive⟩
    have impossible:=Every.member (Every.member excluded hg) hr
    exact False.elim (impossible (realizes_rule row valid fits actual))

def PairValid (E : Evidence) : Prop := ∀i : Fin E.rejected.size,(E.rejected[i]).checked E.bank=true
def PairDenied (E : Evidence) : Prop := ∀i : Fin E.rejected.size,Forbidden (E.rejected[i]).certificate
def FinalValid (E : Evidence) : Prop := ∀r∈E.final,r.2.checked (word E.bank r.1)=true
def FinalDenied (E : Evidence) : Prop := ∀r∈E.final,r.2.positive=false → Forbidden r.2.certificate

theorem array_members {α : Type} (a : Array α) (p : α → Prop) (checked : Every p a.toList)
    (i : Fin a.size) : p a[i] :=
  Every.member checked (Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt))

theorem array_all {α : Type} (a : Array α) (p : α → Bool) (checked : a.toList.all p=true)
    (i : Fin a.size) : p a[i]=true :=
  List.all_eq_true.mp checked _ (Array.mem_toList_iff.mpr (Array.getElem_mem i.isLt))

structure Certified (E : Evidence) : Prop where
  all : allPairs E=true
  pairs : PairValid E
  rejected : PairDenied E
  complete : atDepth E.bank 5=E.final.map Prod.fst
  finalPassed : FinalValid E
  finalRejected : FinalDenied E
end Erdos132.TwelveFiveTables
#print axioms Erdos132.TwelveFiveTables.retain_unbounded
#print axioms Erdos132.TwelveFiveTables.array_members
#print axioms Erdos132.TwelveFiveTables.array_all
