import NormalizedOdd
import GadgetCardinality

namespace Ramsey552.FactorCuts
open Ramsey552.RestoreComponent Ramsey552.FiniteRestore Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CanonicalCount Ramsey552.CountInvariance Ramsey552.CoreEmbedding Ramsey552.FullCoreCount
open Ramsey552.GlobalNormalize Ramsey552.NormalizedClasses Ramsey552.NormalizedOdd Ramsey552.GadgetCardinality

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

noncomputable def cloudLists (ps : Enumeration P) (qs : Enumeration Q) : Lists G s := by
  classical
  let a := fun i : U G s => subtypeEnum ps (fun p => G.atPort p=i.val)
  let b := fun i : U G s => subtypeEnum qs (fun q => G.atDummy q=i.val)
  let c := fun i : U G s => subtypeEnum ps (fun r =>
    kind G s (G.atPort r)=.t ∧ G.atPort (G.opposite r)=i.val)
  exact ⟨fun i=>(a i).elems,fun i=>(b i).elems,fun i=>(c i).elems,
    fun i=>(a i).covers,fun i=>(b i).covers,fun i=>(c i).covers,
    fun i=>(a i).nodup,fun i=>(b i).nodup,fun i=>(c i).nodup⟩

noncomputable def uEnum (vs : Enumeration V) : Enumeration (U G s) := by
  classical
  exact subtypeEnum vs (fun v=>kind G s v=.u)

noncomputable def qOdd (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q)
    (f : V → Nat) : Nat :=
  let us := uEnum G s vs
  let F := cloudLists G s ps qs
  sumOn (canonicalLabels (BEdge G s) (baseSymm G s) us).elems (fun k =>
    ((baseVertices G s us k).map (fun i => f i.val + (F.leaves i).length)).sum%2)

def rawIso : Tok P Q → Prop
  | .inl p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s
  | .inr q => kind G s (G.atDummy q)=.s

private theorem isoLives (z : Tok P Q) : rawIso G s z → target G s z := by
  cases z with
  | inl p =>
    intro h
    change kind G s (G.atPort p)≠.s
    rw [h.1];decide
  | inr q =>
    intro h
    change kind G s (G.atDummy q)≠.t
    rw [show kind G s (G.atDummy q)=.s from h];decide

/-- Number of surviving isolated tokens in a normalized cut, directly
expressed as S-side dummy slots plus original T-to-S half-edges. -/
theorem isolatedCount (ps : Enumeration P) (qs : Enumeration Q) :
    (isoEnum G s (liveEnum (tokens ps qs) (target G s))).elems.length =
    num ps.elems (fun p => kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s) +
    num qs.elems (fun q => kind G s (G.atDummy q)=.s) := by
  classical
  simp only [isoEnum,liveEnum,subtypeEnum,selectLength]
  have same (x : Ambient G s) : isolated G s x ↔ rawIso G s x.val := by
    obtain ⟨v,hv⟩ := x
    cases v <;> rfl
  rw [numCongr _ _ (fun x=>rawIso G s x.val) same]
  rw [sieve _ _ _ (isoLives G s),tokenCount]
  rfl

theorem deletedCount (ps : Enumeration P) (qs : Enumeration Q) :
    (tokens ps qs).elems.length =
      (liveEnum (tokens ps qs) (target G s)).elems.length +
      num ps.elems (fun p=>kind G s (G.atPort p)=.s) +
      num qs.elems (fun q=>kind G s (G.atDummy q)=.t) := by
  classical
  let all := tokens ps qs
  let live := target G s
  have p := numCongr ps.elems (fun p => ¬live (.inl p)) (fun p=>kind G s (G.atPort p)=.s)
    (by intro p;change (¬¬_) ↔ _;exact Classical.not_not)
  have q := numCongr qs.elems (fun q => ¬live (.inr q)) (fun q=>kind G s (G.atDummy q)=.t)
    (by intro q;change (¬¬_) ↔ _;exact Classical.not_not)
  have d : num all.elems (fun x=>¬live x) =
      num ps.elems (fun p=>kind G s (G.atPort p)=.s)+num qs.elems (fun q=>kind G s (G.atDummy q)=.t) := by
    exact (tokenCount ps qs (fun x=>¬live x)).trans (congr (congrArg Nat.add p) q)
  change all.elems.length = (liveEnum all live).elems.length + _ + _
  simp only [liveEnum,subtypeEnum,selectLength]
  rw [← splitCount all.elems live,d]
  omega

private theorem localDemand [DecidableEq V] (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) (i : U G s) :
    ((cloudLists G s ps qs).dummies i).length+f i.val = ((cloudLists G s ps qs).ports i).length := by
  classical
  simp only [cloudLists,subtypeEnum,selectLength]
  rw [←popNum,←popNum]
  exact law i.val

private theorem byClass (s : Tok P Q → Prop) [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat) (tag : NormalizeCuts.Class)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    num qs.elems (fun q => kind G s (G.atDummy q)=tag) +
      weighted vs.elems (fun v=>kind G s v=tag) f =
    num ps.elems (fun p => kind G s (G.atPort p)=tag) := by
  classical
  rw [← ownerSum vs qs.elems G.atDummy (fun v=>kind G s v=tag),
    ← ownerSum vs ps.elems G.atPort (fun v=>kind G s v=tag)]
  exact weightedSum vs.elems _ _ _ _ law

/-- Exact original f-factor deficiency in a normalized half-edge gadget.
Here q counts odd U components weighted by demand and T boundary edges.
The T-to-S count is taken once per original edge, on its T-side port. -/
theorem normalizedIdentity [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems) :
    deficiency G (tokens ps qs) (target G s) =
    (qOdd G s vs ps qs f:Int) +
    (num ps.elems (fun p=>kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s):Int) +
    (weighted vs.elems (fun v=>kind G s v=.t) f:Int) -
    (weighted vs.elems (fun v=>kind G s v=.s) f:Int) -
    (num ps.elems (fun p=>kind G s (G.atPort p)=.t):Int) := by
  classical
  let all := tokens ps qs
  let xs := liveEnum all (target G s)
  have oddN := normalizedOddCount G s xs (uEnum G s vs) (cloudLists G s ps qs)
    (fun i=>f i.val) (localDemand G s ps qs f law)
  change odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs =
    (isoEnum G s xs).elems.length+qOdd G s vs ps qs f at oddN
  rw [isolatedCount] at oddN
  have deleted := deletedCount G s ps qs
  have ss := byClass G s vs ps qs f .s law
  have tt := byClass G s vs ps qs f .t law
  change (odd (AEdge G s) (GlobalNormalize.symm G (target G s)) xs:Int) -
    ((all.elems.length:Int)-(xs.elems.length:Int)) = _
  change all.elems.length=xs.elems.length+_+_ at deleted
  omega

/-- If the original graph satisfies its prescribed-degree cut inequalities,
every deletion set of the matching gadget satisfies Tutte's necessary and
sufficient perfect-matching inequality. The finite ambient graph is
actual, with quotient connected components and canonical cardinality. -/
theorem tutteConditions [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems)
    (cuts : ∀ s : Tok P Q → Prop,
      qOdd G s vs ps qs f +
      num ps.elems (fun p=>kind G s (G.atPort p)=.t ∧ kind G s (G.atPort (G.opposite p))=.s) +
      weighted vs.elems (fun v=>kind G s v=.t) f ≤
      weighted vs.elems (fun v=>kind G s v=.s) f +
      num ps.elems (fun p=>kind G s (G.atPort p)=.t)) :
    ∀ live : Tok P Q → Prop,
      odd (Residual G live) (GlobalNormalize.symm G live) (liveEnum (tokens ps qs) live) ≤
        (tokens ps qs).elems.length - (liveEnum (tokens ps qs) live).elems.length := by
  classical
  intro live
  have norm := maximalAtNormalized G (tokens ps qs) live
  rw [normalizedIdentity G live vs ps qs f law] at norm
  have cut := cuts live
  unfold deficiency at norm
  omega

#print axioms isolatedCount
#print axioms deletedCount
#print axioms normalizedIdentity
#print axioms tutteConditions
end Ramsey552.FactorCuts
