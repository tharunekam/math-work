/- SPDX-License-Identifier: Apache-2.0
Localizing the obstruction to a full independent copy: the two asymmetric
filter labels occur at internal descendants of this particular physical tree.
-/
import W19StableOrdinalRamsey
namespace W19ReachableAsymmetry
open Ordinal Set W19PrefixTree W19PersistentOrdinalTree W19StableTreeFilters W19StableUltrafilter
universe u
noncomputable section
variable {V : Type u}

abbrev Reach (r : Node V) := W19FairPruning.Reaches r branch child
abbrev valFilter (base : V) (p : Node V) := label base p.1 p.2

def Asymmetric (G : SimpleGraph V) (base : V) (p q : Node V) : Prop :=
  Lift G (valFilter base p) (valFilter base q) ∧ ¬Lift G (valFilter base q) (valFilter base p)

private theorem child_reach (r p : Node V) (rp : Reach r p) (i : ℕ) : Reach r (child p i) := by
  rcases p with ⟨t,j⟩
  cases t with
  | empty | leaf => exact rp
  | node f => exact .next rp trivial i

/-- All the finite constraints supplied to the selector concern original
reachable nodes. Symmetry away from those nodes is unnecessary. -/
theorem local_prune (G : SimpleGraph V) (base : V) (r : Node V) (free : G.CliqueFree 3)
    (symm : ∀ p,Reach r p → ∀ q,Reach r q → Compatible G base p q → Compatible G base q p) :
    ∃ K : Set (Node V),r∈K ∧ (∀p∈K,Reach r p) ∧
      (∀p∈K,∀q∈K,Compatible G base p q) ∧
      ∀p∈K,branch p → ∃ h : ℕ→ℕ,StrictMono h ∧ ∀n,child p (h n)∈K := by
  classical
  let sub := {p : Node V // Reach r p}
  let next (p : sub) (n : ℕ) : sub := ⟨child p.1 n,child_reach r p.1 p.2 n⟩
  let rel (p q : sub) := Compatible G base p.1 q.1
  let root : sub := ⟨r,.rootMem⟩
  obtain ⟨A,hroot,good,many⟩ := W19FairPruning.selectSet root (fun p=>branch p.1) next rel
    (fun p=>compatible_refl G base free p.1) (fun p q=>symm p.1 p.2 q.1 q.2) (by
      intro p act F past m
      let image := F.image (fun x : sub=>x.1)
      have old : ∀ v∈image,Compatible G base p.1 v := by
        rintro v hv
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
        exact past w hw
      obtain ⟨n,gt,ok⟩ := localChoice G base p.1 act image old m
      exact ⟨n,gt,fun q hq=>ok q.1 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)⟩)
  refine ⟨Subtype.val '' A,⟨root,hroot,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.2
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact good p hp q hq
  · rintro _ ⟨p,hp,rfl⟩ act
    obtain ⟨h,mono,all⟩ := many p hp act
    exact ⟨h,mono,fun n=>⟨next p (h n),all n,rfl⟩⟩

/-- A graph's two filter evaluations commute if either input is principal. -/
theorem pure_commutes (G : SimpleGraph V) (v : V) (F : Ultrafilter V) :
    Lift G (pure v) F ↔ Lift G F (pure v) := by
  change G.neighborSet v∈F ↔ {x | G.Adj x v}∈F
  have eq : G.neighborSet v={x | G.Adj x v} :=
    Set.ext (fun x=>G.adj_comm v x)
  rw [eq]

private theorem not_branch_pure (base : V) (p : Node V) (h : ¬branch p) :
    ∃v,valFilter base p=pure v := by
  rcases p with ⟨t,j⟩
  cases t with
  | empty => exact ⟨base,rfl⟩
  | leaf => exact ⟨j PUnit.unit,rfl⟩
  | node f => exact (h trivial).elim

theorem branches (G : SimpleGraph V) (base : V) (p q : Node V) (asym : Asymmetric G base p q) :
    branch p ∧ branch q := by
  obtain ⟨yes,no⟩ := asym
  constructor
  · by_contra h
    obtain ⟨v,eq⟩ := not_branch_pure base p h
    rw [eq] at yes no
    exact no ((pure_commutes G v _).mp yes)
  · by_contra h
    obtain ⟨v,eq⟩ := not_branch_pure base q h
    rw [eq] at yes no
    exact no ((pure_commutes G v _).mpr yes)

/-- The witnesses lie below the same original root and are both internal. -/
theorem in_tree (t : Tree) (valid : NoEmpty t) (j : Leaf t→V) (base : V)
    (G : SimpleGraph V) (free : G.CliqueFree 3)
    (bad : ¬ ∃ I : Set V,G.IsIndepSet I ∧ Large t (j ⁻¹' I)) :
    ∃ p q : Node V,Reach ⟨t,j⟩ p ∧ Reach ⟨t,j⟩ q ∧ branch p ∧ branch q ∧ Asymmetric G base p q := by
  classical
  by_contra no
  have symm (p : Node V) (hp : Reach ⟨t,j⟩ p) (q : Node V) (hq : Reach ⟨t,j⟩ q)
      (co : Compatible G base p q) : Compatible G base q p := by
    intro pos
    have a : Asymmetric G base q p := ⟨pos,co⟩
    have br := branches G base q p a
    exact no ⟨q,p,hq,hp,br.1,br.2,a⟩
  obtain ⟨K,root,_,all,many⟩ := local_prune G base ⟨t,j⟩ free symm
  exact bad ⟨leaves K,independent G base K all,W19StableOrdinalRamsey.large K many t j valid root⟩

theorem ordinal (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0)
    (G : SimpleGraph (ω^δ).ToType) (free : G.CliqueFree 3)
    (bad : ¬∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ) :
    ∃ (t : Tree) (e : Leaf t ≃o (ω^δ).ToType) (base : (ω^δ).ToType),
      NoEmpty t ∧ (∀ S : Set (Leaf t),Large t S → typeLT S=ω^δ) ∧
      ∃ p q : Node (ω^δ).ToType,Reach ⟨t,e⟩ p ∧ Reach ⟨t,e⟩ q ∧ branch p ∧ branch q ∧
        Asymmetric G base p q := by
  classical
  obtain ⟨t,valid,_,ord,persistent⟩ := representsNE δ hc
  let α := (ω : Ordinal.{0})^δ
  let e : Leaf t ≃o α.ToType := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp (ord.trans (type_toType α).symm)).some
  obtain ⟨base⟩ : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r:=LT.lt)).mp
    (by rw [type_toType];exact opow_ne_zero _ omega0_ne_zero)
  refine ⟨t,e,base,valid,persistent,in_tree t valid e base G free ?_⟩
  rintro ⟨I,ind,hit⟩
  let f (v : e ⁻¹' I) : I := ⟨e v.1,v.2⟩
  exact bad ⟨I,ind,((type_set_le _).trans (type_toType α).le).antisymm
    ((persistent _ hit).ge.trans (W19NeighborhoodPruning.monoBound f (fun _ _ h=>e.strictMono h)))⟩
end
end W19ReachableAsymmetry
