import SelectSet0
import SelectSet1
import SelectSet2
import SelectSet3
import SelectSet4
import SelectSet5
import SelectSet6
import SelectSet7
import SelectSet8
import SelectSet9
import SelectSet10
import SelectSet11
import SelectSet12
import SelectSet13
import SelectSet14
import SelectSet15
import SelectSet16
import SelectSet17
import SelectSet18
import SelectSet19
import SelectSet20
import SelectSet21
import SelectSet22
import SelectSet23
import SelectSet24
import SelectSet25
import SelectSet26
import SelectSet27
import SelectSet28
import SelectSet29
import SelectSet30
import SelectSet31
import SelectSet32
import SelectSet33
import SelectSet34
import SelectSet35
import SelectSet36
import SelectSet37
import SelectSet38
import SelectSet39
import SelectSet40
import SelectSet41
import SelectSet42
import SelectMeaning
import Catalogue26

/-! Transfer the signed selector proofs to both geometric orientations of each physical profile. -/
namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue

def buckets : Nat → List (List Int)
  | 0 => Batch0.cubes
  | 1 => Batch1.cubes
  | 2 => Batch2.cubes
  | 3 => Batch3.cubes
  | 4 => Batch4.cubes
  | 5 => Batch5.cubes
  | 6 => Batch6.cubes
  | 7 => Batch7.cubes
  | 8 => Batch8.cubes
  | 9 => Batch9.cubes
  | 10 => Batch10.cubes
  | 11 => Batch11.cubes
  | 12 => Batch12.cubes
  | 13 => Batch13.cubes
  | 14 => Batch14.cubes
  | 15 => Batch15.cubes
  | 16 => Batch16.cubes
  | 17 => Batch17.cubes
  | 18 => Batch18.cubes
  | 19 => Batch19.cubes
  | 20 => Batch20.cubes
  | 21 => Batch21.cubes
  | 22 => Batch22.cubes
  | 23 => Batch23.cubes
  | 24 => Batch24.cubes
  | 25 => Batch25.cubes
  | 26 => Batch26.cubes
  | 27 => Batch27.cubes
  | 28 => Batch28.cubes
  | 29 => Batch29.cubes
  | 30 => Batch30.cubes
  | 31 => Batch31.cubes
  | 32 => Batch32.cubes
  | 33 => Batch33.cubes
  | 34 => Batch34.cubes
  | 35 => Batch35.cubes
  | 36 => Batch36.cubes
  | 37 => Batch37.cubes
  | 38 => Batch38.cubes
  | 39 => Batch39.cubes
  | 40 => Batch40.cubes
  | 41 => Batch41.cubes
  | 42 => Batch42.cubes
  | _ => []

structure Entry where
  points : List Nat
  bucket : Nat
  index : Nat
  reverseBucket : Nat
  reverseIndex : Nat

def aligns (p : List Nat) (c : List Int) : Bool :=
  c.all fun l => decide (l.natAbs-1<139) && (decide (l.natAbs-1∈p)==required l)

def item (p : List Nat) (b i : Nat) : Bool :=
  (decide (b<43) && decide (i<(buckets b).length)) && aligns p ((buckets b)[i]?.getD [])

def checked (x : Entry) :=
  item x.points x.bucket x.index && item (mirror x.points) x.reverseBucket x.reverseIndex

def AllBuckets : Prop := ∀b : Nat,b<43 → ∀f : Nat → Bool,Coloring f →
  ∀j : Fin (buckets b).length,¬Matches f ((buckets b)[j.val]?.getD [])

private theorem both_true {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

private theorem matches_of_align {c : List Int} {p : List Nat} {f : Nat → Bool}
    (check : aligns p c=true) (pin : Pinned f p) : Matches f c := by
  intro l mem
  obtain ⟨bound,bit⟩:=both_true (List.all_eq_true.mp check l mem)
  have eqn : decide (l.natAbs-1∈p)=required l := by simpa using bit
  exact (pin (l.natAbs-1) (of_decide_eq_true bound)).trans eqn

theorem excluded_of_item (all : AllBuckets) (p : List Nat) (b i : Nat)
    (valid : item p b i=true) : Excluded p := by
  rcases both_true valid with ⟨h,align⟩
  rcases both_true h with ⟨bucketBound,indexBound⟩
  intro f m pin
  exact all b (of_decide_eq_true bucketBound) f m ⟨i,of_decide_eq_true indexBound⟩
    (matches_of_align align pin)

theorem both_of_checked (all : AllBuckets) {x : Entry} (valid : checked x=true) :
    Excluded x.points ∧ Excluded (mirror x.points) := by
  obtain ⟨a,b⟩:=both_true valid
  exact ⟨excluded_of_item all _ _ _ a,excluded_of_item all _ _ _ b⟩

#print axioms both_of_checked
end Green17Projected.Registry
