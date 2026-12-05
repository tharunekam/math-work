import ComponentBoundary

/-! The odd-component summand of the normalized factor gadget is its actual T boundary modulo two. -/
namespace Ramsey552.OddBoundary
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses Ramsey552.CanonicalCount
open Ramsey552.FactorCuts Ramsey552.RestoreComponent Ramsey552.NormalizedOdd Ramsey552.ComponentBoundary
variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

private theorem exchange {A B : Type} (xs : List A) (ys : List B) (f : A→B→Nat) :
    sumOn xs (fun x=>sumOn ys (f x))=sumOn ys (fun y=>sumOn xs (fun x=>f x y)) := by
  induction xs with
  | nil => simp [sumOn,sumZero]
  | cons x xs ih => simp only [sumOn,GadgetCardinality.sumAdd,ih]

private theorem filtered {A : Type} (xs : List A) (pr : A→Prop) [DecidablePred pr] (f : A→Nat) :
    ((xs.filter (fun x=>decide (pr x))).map f).sum=sumOn xs (fun x=>if pr x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h:pr x <;> simp [h,ih,sumOn]

/-- Count actual T-to-component half-edges by their U endpoint. -/
theorem leaf_sum (us : Enumeration (U G s)) (ps : Enumeration P) (qs : Enumeration Q) (j : BC G s) :
    ((baseVertices G s us j).map (fun i=>((cloudLists G s ps qs).leaves i).length)).sum=incoming G s ps j .t := by
  classical
  let cls := fun i : U G s => Quotient.mk (pathSetoid (BEdge G s) (baseSymm G s)) i
  let tag := fun p => kind G s (G.atPort p)=.t
  let dest := fun p => G.atPort (G.opposite p)
  let cell := fun (i : U G s) (p : P) => if cls i=j ∧ tag p ∧ dest p=i.val then 1 else 0
  have row (i : U G s) : sumOn ps.elems (cell i) =
      if cls i=j then ((cloudLists G s ps qs).leaves i).length else 0 := by
    by_cases eq : cls i=j
    · simp only [if_pos eq,cloudLists,subtypeEnum,selectLength]
      unfold num;apply sumCongr;intro p _;simp [cell,eq,tag,dest]
    · simp only [if_neg eq]
      rw [sumCongr ps.elems _ (fun _=>0) (fun p _=>by simp [cell,eq]),sumZero]
  have column (p : P) : sumOn us.elems (fun i=>cell i p)=
      (if tag p ∧ labelOf G s (dest p)=some j then 1 else 0) := by
    by_cases success : tag p ∧ labelOf G s (dest p)=some j
    · let i : U G s := ⟨dest p,labeled_u G s success.2⟩
      have klass : cls i=j := by
        have id := label_u G s i
        change labelOf G s (dest p)=some (cls i) at id
        exact Option.some.inj (id.symm.trans success.2)
      have eq (x : U G s) : cell x p=if x=i then 1 else 0 := by
        by_cases same : x=i
        · subst x; simp [cell,i,klass,success.1]
        · have diff : dest p≠x.val := fun h=>same (Subtype.ext h.symm)
          simp [cell,diff,same]
      rw [sumCongr us.elems _ _ (fun x _=>eq x),marker _ _ _ us.nodup,if_pos (us.covers i),if_pos success]
    · have no (i : U G s) : ¬(cls i=j ∧ tag p ∧ dest p=i.val) := by
        rintro ⟨eq,ht,he⟩;apply success;refine ⟨ht,?_⟩
        rw [he,label_u];exact congrArg some eq
      rw [sumCongr us.elems _ (fun _=>0) (fun i _=>by simp [cell,no i]),sumZero,if_neg success]
  unfold baseVertices
  rw [filtered]
  change sumOn us.elems (fun i=>if cls i=j then _ else 0)=_
  rw [sumCongr us.elems _ _ (fun i _ => (row i).symm),exchange us.elems ps.elems cell,
    sumCongr ps.elems _ _ (fun p _=>column p)]
  unfold incoming num
  apply sumCongr;intro p _;by_cases h:tag p ∧ labelOf G s (dest p)=some j <;> simp_all only [tag,dest,if_false]

private theorem even_weights {A : Type} (xs : List A) (f g : A→Nat) (ev : ∀x,f x%2=0) :
    (xs.map (fun x=>f x+g x)).sum%2=(xs.map g).sum%2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons];have hx:=ev x;omega

/-- Each actual gadget weight agrees modulo two with the incoming T edge count. -/
theorem component_parity (us : Enumeration (U G s)) (ps : Enumeration P) (qs : Enumeration Q)
    (f : V→Nat) (ev : ∀x,f x%2=0) (j : BC G s) :
    ((baseVertices G s us j).map (fun i=>f i.val+((cloudLists G s ps qs).leaves i).length)).sum%2=
      incoming G s ps j .t%2 := by
  rw [← leaf_sum G s us ps qs j]
  exact even_weights _ _ _ (fun i=>ev i.val)

#print axioms leaf_sum
#print axioms component_parity
end Ramsey552.OddBoundary
