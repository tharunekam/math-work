module
prelude
public import SingletonBatchPatterns
public import SixSiteLocality
public import FiniteSortedSupport
public import SortedTripleMask

@[expose] public section
namespace Erdos41.AbsoluteB3Criterion
open PrefixTransplant AbsoluteB3Obstructions

private theorem empty : B3 (fun a => a∈([] : List Nat)) := by
  apply SortedTripleMask.b3_of_nodup
  decide

private theorem singleton (x : Nat) : B3 (fun a => a∈[x]) := by
  apply SortedTripleMask.b3_of_nodup
  simp [SortedTripleMask.triples,SortedTripleMask.block]

private theorem two (x y : Nat) (h : x<y) : B3 (fun a => a∈[y,x]) := by
  apply SortedTripleMask.b3_of_nodup
  have no : ¬y≤x := Nat.not_le_of_gt h
  simp [SortedTripleMask.triples,SortedTripleMask.block,Nat.le_of_lt h,no,List.nodup_cons] <;> omega

private theorem ordered_3 {P : Nat → Prop} (avoid : ¬Forbidden P) (x1 x2 x3 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3)
    (h12 : x1<x2) (h23 : x2<x3) : B3 (fun a => a∈[x3,x2,x1]) := by
  have below : ∀a∈[x1],a<x2 := by
    intro a ha
    have e : a=x1 := by simpa only [List.mem_singleton] using ha
    rw [e]
    exact h12
  apply (SevenPairClassification.iff_no_obstruction [x1] x1 x2 x3 (by simp) below h23
      (two x1 x2 (h12))
      (two x1 x3 (Nat.lt_trans h12 h23))
    ).mpr
  exact fun bad => avoid (SingletonBatchPatterns.from_3 x1 x2 x3 px1 px2 px3 h12 h23 bad)

private theorem ordered_4 {P : Nat → Prop} (avoid : ¬Forbidden P) (x1 x2 x3 x4 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4) : B3 (fun a => a∈[x4,x3,x2,x1]) := by
  have below : ∀a∈[x1],a<x2 := by
    intro a ha
    have e : a=x1 := by simpa only [List.mem_singleton] using ha
    rw [e]
    exact h12
  apply (ThreeSiteClassification.iff_no_obstruction [x1] x1 x2 x3 x4 (by simp) below h23 h34
      (ordered_3 avoid x1 x2 x3 px1 px2 px3 (h12) (h23))
      (ordered_3 avoid x1 x2 x4 px1 px2 px4 (h12) (Nat.lt_trans h23 h34))
      (ordered_3 avoid x1 x3 x4 px1 px3 px4 (Nat.lt_trans h12 h23) (h34))
    ).mpr
  exact fun bad => avoid (SingletonBatchPatterns.from_4 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 bad)

private theorem ordered_5 {P : Nat → Prop} (avoid : ¬Forbidden P) (x1 x2 x3 x4 x5 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4) (px5 : P x5)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4) (h45 : x4<x5) : B3 (fun a => a∈[x5,x4,x3,x2,x1]) := by
  have below : ∀a∈[x1],a<x2 := by
    intro a ha
    have e : a=x1 := by simpa only [List.mem_singleton] using ha
    rw [e]
    exact h12
  apply (FourSiteClassification.iff_no_obstruction [x1] x1 x2 x3 x4 x5 (by simp) below h23 h34 h45
      (ordered_4 avoid x1 x2 x3 x4 px1 px2 px3 px4 (h12) (h23) (h34))
      (ordered_4 avoid x1 x2 x3 x5 px1 px2 px3 px5 (h12) (h23) (Nat.lt_trans h34 h45))
      (ordered_4 avoid x1 x2 x4 x5 px1 px2 px4 px5 (h12) (Nat.lt_trans h23 h34) (h45))
      (ordered_4 avoid x1 x3 x4 x5 px1 px3 px4 px5 (Nat.lt_trans h12 h23) (h34) (h45))
    ).mpr
  exact fun bad => avoid (SingletonBatchPatterns.from_5 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 bad)

private theorem ordered_6 {P : Nat → Prop} (avoid : ¬Forbidden P) (x1 x2 x3 x4 x5 x6 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4) (px5 : P x5) (px6 : P x6)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4) (h45 : x4<x5) (h56 : x5<x6) : B3 (fun a => a∈[x6,x5,x4,x3,x2,x1]) := by
  have below : ∀a∈[x1],a<x2 := by
    intro a ha
    have e : a=x1 := by simpa only [List.mem_singleton] using ha
    rw [e]
    exact h12
  apply (FiveSiteClassification.iff_no_obstruction [x1] x1 x2 x3 x4 x5 x6 (by simp) below h23 h34 h45 h56
      (ordered_5 avoid x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 (h12) (h23) (h34) (h45))
      (ordered_5 avoid x1 x2 x3 x4 x6 px1 px2 px3 px4 px6 (h12) (h23) (h34) (Nat.lt_trans h45 h56))
      (ordered_5 avoid x1 x2 x3 x5 x6 px1 px2 px3 px5 px6 (h12) (h23) (Nat.lt_trans h34 h45) (h56))
      (ordered_5 avoid x1 x2 x4 x5 x6 px1 px2 px4 px5 px6 (h12) (Nat.lt_trans h23 h34) (h45) (h56))
      (ordered_5 avoid x1 x3 x4 x5 x6 px1 px3 px4 px5 px6 (Nat.lt_trans h12 h23) (h34) (h45) (h56))
    ).mpr
  exact fun bad => avoid (SingletonBatchPatterns.from_6 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 bad)

private theorem finite (P : Nat → Prop) (avoid : ¬Forbidden P) (q : List Nat)
    (supp : Supported P q) (order : q.Pairwise (· > ·)) (size : q.length≤6) : B3 (fun x => x∈q) := by
  rcases q with _|⟨a,q⟩
  · exact empty
  rcases q with _|⟨b,q⟩
  · exact singleton a
  rcases q with _|⟨c,q⟩
  · have step0 := List.pairwise_cons.mp order
    have l0 : b<a := step0.1 _ (by simp)
    exact two b a l0
  rcases q with _|⟨d,q⟩
  · have step0 := List.pairwise_cons.mp order
    have l0 : b<a := step0.1 _ (by simp)
    have step1 := List.pairwise_cons.mp step0.2
    have l1 : c<b := step1.1 _ (by simp)
    exact ordered_3 avoid c b a
      (supp c (by simp)) (supp b (by simp)) (supp a (by simp))
      l1 l0
  rcases q with _|⟨e,q⟩
  · have step0 := List.pairwise_cons.mp order
    have l0 : b<a := step0.1 _ (by simp)
    have step1 := List.pairwise_cons.mp step0.2
    have l1 : c<b := step1.1 _ (by simp)
    have step2 := List.pairwise_cons.mp step1.2
    have l2 : d<c := step2.1 _ (by simp)
    exact ordered_4 avoid d c b a
      (supp d (by simp)) (supp c (by simp)) (supp b (by simp)) (supp a (by simp))
      l2 l1 l0
  rcases q with _|⟨f,q⟩
  · have step0 := List.pairwise_cons.mp order
    have l0 : b<a := step0.1 _ (by simp)
    have step1 := List.pairwise_cons.mp step0.2
    have l1 : c<b := step1.1 _ (by simp)
    have step2 := List.pairwise_cons.mp step1.2
    have l2 : d<c := step2.1 _ (by simp)
    have step3 := List.pairwise_cons.mp step2.2
    have l3 : e<d := step3.1 _ (by simp)
    exact ordered_5 avoid e d c b a
      (supp e (by simp)) (supp d (by simp)) (supp c (by simp)) (supp b (by simp)) (supp a (by simp))
      l3 l2 l1 l0
  rcases q with _|⟨g,q⟩
  · have step0 := List.pairwise_cons.mp order
    have l0 : b<a := step0.1 _ (by simp)
    have step1 := List.pairwise_cons.mp step0.2
    have l1 : c<b := step1.1 _ (by simp)
    have step2 := List.pairwise_cons.mp step1.2
    have l2 : d<c := step2.1 _ (by simp)
    have step3 := List.pairwise_cons.mp step2.2
    have l3 : e<d := step3.1 _ (by simp)
    have step4 := List.pairwise_cons.mp step3.2
    have l4 : f<e := step4.1 _ (by simp)
    exact ordered_6 avoid f e d c b a
      (supp f (by simp)) (supp e (by simp)) (supp d (by simp)) (supp c (by simp)) (supp b (by simp)) (supp a (by simp))
      l4 l3 l2 l1 l0
  simp only [List.length_cons] at size
  omega

/-- A set of natural numbers, finite or infinite, is B3 exactly when none
of the 26 fixed ordered homogeneous relations occurs on its support. -/
theorem iff_avoids (P : Nat → Prop) : B3 P ↔ ¬Forbidden P := by
  refine ⟨AbsoluteB3Obstructions.excludes,?_⟩
  intro avoid
  have large : B3 (fun a => False ∨ P a) := by
    apply (SixSiteLocality.iff_six (fun _ => False) P).mpr
    intro q size supported
    let r := FiniteSortedSupport.sorted q
    have inside : Supported P r :=
      fun x hx => supported x ((FiniteSortedSupport.mem_sorted x q).mp hx)
    have pass := finite P avoid r inside (FiniteSortedSupport.sorted_strict q)
      (Nat.le_trans (FiniteSortedSupport.sorted_length q) size)
    apply SixSiteLocality.restrict pass
    intro x h
    rcases h with absurd|mem
    · exact absurd.elim
    · exact (FiniteSortedSupport.mem_sorted x q).mpr mem
  simpa only [false_or] using large

end Erdos41.AbsoluteB3Criterion
#print axioms Erdos41.AbsoluteB3Criterion.iff_avoids
