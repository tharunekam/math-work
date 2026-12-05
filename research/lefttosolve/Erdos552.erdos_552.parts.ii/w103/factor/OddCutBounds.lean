import FactorCuts

namespace Ramsey552.OddCutBounds
open Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses
open Ramsey552.NormalizedOdd Ramsey552.FactorCuts Ramsey552.GadgetCardinality

private theorem sumBound {I : Type} (is : List I) (f : I → Nat) :
    sumOn is (fun i=>f i%2) ≤ is.length := by
  induction is with
  | nil => exact Nat.le_refl 0
  | cons i is ih => simp only [sumOn,List.length_cons];omega

private theorem modulo {I : Type} (is : List I) (f : I → Nat) :
    (sumOn is (fun i=>f i%2))%2=(sumOn is f)%2 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sumOn];omega

private theorem nested {I J : Type} [DecidableEq J] (js : Enumeration J) (is : List I)
    (o : I → J) (f : I → Nat) :
    sumOn js.elems (fun j=>sumOn is (fun i=>if o i=j then f i else 0))=sumOn is f := by
  induction is with
  | nil => exact sumZero js.elems
  | cons i is ih =>
    simp only [sumOn,sumAdd,ih]
    have eq (j : J) : (if o i=j then f i else 0) = if j=o i then f i else 0 := by simp [eq_comm]
    rw [sumCongr js.elems _ _ (fun j _=>eq j),marker _ _ _ js.nodup]
    simp [js.covers]

private theorem filtered {I : Type} (xs : List I) (p : I → Prop) [DecidablePred p] (f : I → Nat) :
    ((xs.filter (fun i=> decide (p i))).map f).sum = sumOn xs (fun i=>if p i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons i is ih => by_cases t:p i <;> simp [t,sumOn,ih]

private theorem selectAll {I : Type} (xs : List I) (p : I → Prop) [DecidablePred p] (f : I → Nat)
    (all : ∀ i,p i) : sumOn (select p xs) (fun a=> f a.val)=sumOn xs f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [select,all,sumOn,ih]

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

theorem qBound (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat) :
    qOdd G s vs ps qs f ≤ (canonicalLabels (BEdge G s) (baseSymm G s) (uEnum G s vs)).elems.length :=
  sumBound _ _

theorem qParity (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat) :
    qOdd G s vs ps qs f % 2 =
      (sumOn (uEnum G s vs).elems (fun i => f i.val + ((cloudLists G s ps qs).leaves i).length))%2 := by
  classical
  let us := uEnum G s vs
  let js := canonicalLabels (BEdge G s) (baseSymm G s) us
  let o := (canonicalCode (BEdge G s) (baseSymm G s)).owner
  let w := fun i : U G s => f i.val + ((cloudLists G s ps qs).leaves i).length
  change (sumOn js.elems (fun j => ((baseVertices G s us j).map w).sum%2))%2 = _
  rw [modulo]
  have fibre (j : BC G s) : ((baseVertices G s us j).map w).sum =
      sumOn us.elems (fun i=>if o i=j then w i else 0) := by
    unfold baseVertices
    exact filtered _ _ _
  rw [sumCongr js.elems _ _ (fun j _ => fibre j), nested js us.elems o w]

/-- When both original cut sides are empty there are no pendant tokens,
so the sum of odd-component weights has the parity of total demand. -/
theorem emptyParity (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (all : ∀v, kind G s v=.u) : qOdd G s vs ps qs f % 2=(sumOn vs.elems f)%2 := by
  classical
  rw [qParity]
  have bare (i : U G s) : ((cloudLists G s ps qs).leaves i).length=0 := by
    simp only [cloudLists,subtypeEnum,selectLength]
    unfold num
    simpa only [all, reduceCtorEq, false_and, if_false] using sumZero ps.elems
  simp only [bare,Nat.add_zero]
  unfold uEnum subtypeEnum
  rw [selectAll _ _ f all]

#print axioms qBound
#print axioms qParity
#print axioms emptyParity
end Ramsey552.OddCutBounds
