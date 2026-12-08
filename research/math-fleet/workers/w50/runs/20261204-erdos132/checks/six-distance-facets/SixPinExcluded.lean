import SixPinBoundary
import AnchorObstructions
import SixPinSigned

namespace Erdos132.SixPinExcluded

open Erdos132.PackedSubword (Realizes signed_rejects)
open Erdos132.ReflectedPattern (Certificate checked)
open Erdos132.SixPinRules (Rule Column SingleBank)
open Erdos132.SixPinPairCensus (Ban Join Census)

def Denied (n k word : Nat) : Prop := ∀ [NeZero k], ¬Realizes n k word

theorem from_signed {n k word : Nat} [NeZero n] (width : k≤8)
    (cert : Certificate) (same : cert.word=word) (pass : checked n k cert=true) :
    Denied n k word := by
  subst word
  intro instanceK
  exact signed_rejects width cert pass

theorem at_index {α : Type} {p : α → Bool} (rows : List α)
    (all : rows.all p=true) (i : Fin rows.length) : p (rows.get i)=true :=
  List.all_eq_true.mp all _ (List.get_mem rows i)

/-- A right-nested product of exact exclusions, independent of decidability. -/
def Every {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: tail => p a ∧ Every p tail

theorem Every.member {α : Type} {p : α → Prop} {xs : List α} (all : Every p xs)
    {x : α} (member : x∈xs) : p x := by
  induction xs with
  | nil => simp at member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with eq|later
    · cases eq
      exact all.1
    · exact ih all.2 later

theorem Every.append {α : Type} {p : α → Prop} {xs ys : List α}
    (left : Every p xs) (right : Every p ys) : Every p (xs++ys) := by
  induction xs with
  | nil => exact right
  | cons a tail ih => exact ⟨left.1,ih left.2⟩

def ruleDenied (r : Rule) : Prop := Denied r.order r.palette r.word
def banDenied (r : Ban) : Prop := Denied r.n r.k r.word
def columnDenied (g : Column) : Prop := Every ruleDenied g.rules
def joinDenied (g : Join) : Prop := Every banDenied g.bans

theorem all_rules {bank : SingleBank} (all : Every columnDenied bank.columns) :
    ∀g∈bank.columns,∀r∈g.rules,Denied r.order r.palette r.word := by
  intro g hg r hr
  exact Every.member (Every.member all hg) hr

theorem all_bans {bank : Census} (all : Every joinDenied bank.groups) :
    ∀g∈bank.groups,∀r∈g.bans,Denied r.n r.k r.word := by
  intro g hg r hr
  exact Every.member (Every.member all hg) hr

/-- The remaining hypotheses are physical charts and multiplicity/coverage tests
on the observed subsets. All signed obstructions and finite cover checks are
discharged when the concrete bank is installed. -/
def LocalBound (single : SingleBank) (pairs : Census) : Prop :=
  ∀ (a b c d e : Nat) (hue : Nat → Nat → Nat), a<b ∧ b<c ∧ c<d ∧ d<e →
    (∀ s∈[a,b,c,d,e], s<15625 ∧ single.eligible s=true ∧
      Erdos132.SixPinRules.Model single.base s) →
    (∀ s∈[a,b,c,d,e], ∀ t∈[a,b,c,d,e], s<t → hue s t<5 ∧
      Erdos132.SixPinPairCensus.eligible pairs.bank s t (hue s t)=true ∧
      Realizes 8 5 (Erdos132.SixPinPairCensus.superword pairs.bank s t (hue s t))) →
    ∃ label<5,14≤(Erdos132.SixPinClique.distances pairs.bank
      (Erdos132.SixPinClique.fill a b c d e hue)).count label

theorem close {single : SingleBank} {pairs : Census}
    (same : single.accepted=pairs.bank.stars) (layout : single.valid=true)
    (covered : single.exhausts=true) (pairOK : pairs.valid=true)
    (cliqueOK : Erdos132.SixPinClique.checked pairs.bank=true)
    (singles : Every columnDenied single.columns)
    (pairsDenied : Every joinDenied pairs.groups) : LocalBound single pairs :=
  Erdos132.SixPinBoundary.five_extra_sites single pairs same layout covered pairOK cliqueOK
    (all_rules singles) (all_bans pairsDenied)

end Erdos132.SixPinExcluded
#print axioms Erdos132.SixPinExcluded.from_signed
#print axioms Erdos132.SixPinExcluded.at_index
#print axioms Erdos132.SixPinExcluded.Every.member
#print axioms Erdos132.SixPinExcluded.Every.append
#print axioms Erdos132.SixPinExcluded.all_rules
#print axioms Erdos132.SixPinExcluded.all_bans
#print axioms Erdos132.SixPinExcluded.close
