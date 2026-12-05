import NormalizedClasses

namespace Ramsey552.NormalizedOdd
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts Ramsey552.FiniteRestore
open Ramsey552.CoreEmbedding Ramsey552.TerminalPairs Ramsey552.CanonicalCount Ramsey552.CountInvariance
open Ramsey552.NormalizedClasses Ramsey552.TerminalCounting Ramsey552.GlobalNormalize Ramsey552.FullCoreCount

private def sumEnum {A B : Type} (xs : Enumeration A) (ys : Enumeration B) : Enumeration (Sum A B) where
  elems := xs.elems.map Sum.inl ++ ys.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (xs.nodup.imp (fun {a b} ne eq => ne (Sum.inl.inj eq))),
      List.pairwise_map.mpr (ys.nodup.imp (fun {a b} ne eq => ne (Sum.inr.inj eq))),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  covers := by intro i; cases i <;> simp [xs.covers,ys.covers]

private theorem sumAppend {A : Type} (xs ys : List A) (f : A → Nat) :
    sumOn (xs++ys) f=sumOn xs f+sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn,ih,Nat.add_assoc]

private theorem sumMap {A B : Type} (xs : List A) (f : A → B) (w : B → Nat) :
    sumOn (xs.map f) w=sumOn xs (fun x => w (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOn,ih]

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)
abbrev CC := canonicalCode (AEdge G s) (GlobalNormalize.symm G (target G s))

noncomputable def weight (xs : Enumeration (Ambient G s)) (v : AC G s) : Nat := by
  classical
  exact pop (CC G s).owner v xs.elems % 2

theorem singletonWeight (xs : Enumeration (Ambient G s)) (z : Iso G s) :
    weight G s xs (label G s (.inl z))=1 := by
  classical
  let C := CC G s
  have ok (y : Ambient G s) : y∈[z.val] ↔ C.owner y = C.owner z.val := by
    simp only [List.mem_singleton]
    exact ⟨congrArg C.owner,fun eq => (lonely G s z y).mp ((C.correct z.val y).mpr eq.symm)⟩
  have n := fibreLength C.owner (C.owner z.val) xs [z.val] (by simp) ok
  change pop C.owner (C.owner z.val) xs.elems%2=1
  rw [n]; simp

theorem pairedWeight (xs : Enumeration (Ambient G s)) (p : P)
    (t : kind G s (G.atPort p)=.t) (o : kind G s (G.atPort (G.opposite p))=.t)
    (z : Ambient G s) (eq : z.val=.inl p) : weight G s xs ((CC G s).owner z)=0 := by
  classical
  obtain ⟨hp,hq,distinct,comp⟩ := ttComponent G s p t o
  let u : Ambient G s := ⟨.inl p,hp⟩
  let v : Ambient G s := ⟨.inl (G.opposite p),hq⟩
  let C := CC G s
  have uv : u≠v := fun h => distinct (congrArg (fun z : Ambient G s => z.val) h)
  have uz : z=u := Subtype.ext eq
  have ok (y : Ambient G s) : y∈[u,v] ↔ C.owner y=C.owner u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro m
      have w : Walk (AEdge G s) u y := (comp y).mpr (m.imp
        (fun h => congrArg (fun t : Ambient G s=>t.val) h)
        (fun h => congrArg (fun t : Ambient G s=>t.val) h))
      exact ((C.correct u y).mp w).symm
    · intro h
      exact ((comp y).mp ((C.correct u y).mpr h.symm)).imp
        (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  have n := fibreLength C.owner (C.owner u) xs [u,v] (by simp [uv]) ok
  change pop C.owner (C.owner z) xs.elems%2=0
  rw [uz,n]; simp

noncomputable def baseVertices (us : Enumeration (U G s)) (k : BC G s) : List (U G s) := by
  classical
  exact us.elems.filter (fun i => decide (Quotient.mk (pathSetoid (BEdge G s) (baseSymm G s)) i=k))

theorem baseWeight (xs : Enumeration (Ambient G s)) (us : Enumeration (U G s)) (F : Lists G s)
    (f : U G s → Nat) (demand : ∀ i, (F.dummies i).length+f i=(F.ports i).length) (k : BC G s) :
    weight G s xs (label G s (.inr k)) =
      ((baseVertices G s us k).map (fun i => f i+(F.leaves i).length)).sum%2 := by
  classical
  induction k using Quotient.ind with
  | _ i =>
    let k : BC G s := Quotient.mk _ i
    let K := baseVertices G s us k
    let r := root G s i
    let C := CC G s
    have member (j : U G s) : j∈K ↔ Walk (BEdge G s) i j := by
      change j∈(us.elems.filter _) ↔ _
      simp only [List.mem_filter,us.covers,true_and,decide_eq_true_eq]
      exact ⟨fun eq => Quotient.exact (s:=pathSetoid (BEdge G s) _) eq.symm,
        fun w => (Quotient.sound (s:=pathSetoid (BEdge G s) _) w).symm⟩
    have uniq : K.Nodup := List.Nodup.sublist List.filter_sublist us.nodup
    have ok (y : Ambient G s) : y∈residualList G s F K ↔ C.owner y = C.owner (embed G s r) := by
      refine (residualMembership G s F K r member y).trans ?_
      exact ⟨fun w => ((C.correct _ _).mp w).symm,fun eq => (C.correct _ _).mpr eq.symm⟩
    have n := fibreLength C.owner (C.owner (embed G s r)) xs (residualList G s F K)
      (residualUnique G s F K uniq) ok
    change pop C.owner (C.owner (embed G s r)) xs.elems%2 = _
    rw [n]
    exact residualParity G s F f demand K

noncomputable def isoEnum (xs : Enumeration (Ambient G s)) : Enumeration (Iso G s) := by
  classical
  exact subtypeEnum xs (isolated G s)

/-- Exact odd-component sum for the entire normalized half-edge gadget.
The first term counts all S dummies and all T-side ports of S--T edges.
The second counts the original U components whose demand sum plus number
of T--U pendants is odd. Opposite pairs on T--T edges contribute zero. -/
theorem normalizedOddCount (xs : Enumeration (Ambient G s)) (us : Enumeration (U G s))
    (F : Lists G s) (f : U G s → Nat)
    (demand : ∀ i, (F.dummies i).length+f i=(F.ports i).length) :
    odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
      (isoEnum G s xs).elems.length +
      sumOn (canonicalLabels (BEdge G s) (baseSymm G s) us).elems (fun k =>
        ((baseVertices G s us k).map (fun i => f i+(F.leaves i).length)).sum%2) := by
  classical
  let C := CC G s
  let a := isoEnum G s xs
  let b := canonicalLabels (BEdge G s) (baseSymm G s) us
  let all := canonicalLabels (AEdge G s) (GlobalNormalize.symm G (target G s)) xs
  have start : odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
      sumOn all.elems (weight G s xs) := codedSum C xs.elems all.elems
  have missing (j : AC G s) (h : ¬∃ i, label G s i=j) : weight G s xs j=0 := by
    induction j using Quotient.ind with
    | _ z =>
      rcases alternatives G s z with hz | ⟨p,t,o,eq⟩ | ⟨v,eq⟩
      · exact False.elim (h ⟨.inl ⟨z,hz⟩,rfl⟩)
      · exact pairedWeight G s xs p t o z eq
      · have hit := coreLabel G s v
        rw [eq] at hit
        exact False.elim (h ⟨.inr (Quotient.mk _ v.1),hit.symm⟩)
  rw [start,sumImage (sumEnum a b) all (label G s) (labelInj G s) (weight G s xs) missing]
  change sumOn (a.elems.map Sum.inl ++ b.elems.map Sum.inr) _ = _
  rw [sumAppend,sumMap,sumMap,sumCongr a.elems _ (fun _=>1) (fun z _=>singletonWeight G s xs z),ones]
  apply congrArg (a.elems.length + ·)
  apply sumCongr
  intro k _
  exact baseWeight G s xs us F f demand k

#print axioms singletonWeight
#print axioms pairedWeight
#print axioms baseWeight
#print axioms normalizedOddCount
end Ramsey552.NormalizedOdd
