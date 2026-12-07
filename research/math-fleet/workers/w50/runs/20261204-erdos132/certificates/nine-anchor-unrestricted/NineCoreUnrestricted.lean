import FrequencyBudget
import ReflectedGramSoundness

namespace Erdos132.NineCoreUnrestricted

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open OMA.S_erdos_132 (rareDistances)

/-- For thirteen sites the canonical rare-distance bound only needs its narrow-spectrum case. -/
theorem of_narrow (A : Finset Plane) (sites : A.card=13)
    (narrow : (A.offDiag.image (fun e => dist e.1 e.2)).card≤7 →
      3≤(rareDistances A).card) : 3≤(rareDistances A).card := by
  by_cases h : (A.offDiag.image (fun e => dist e.1 e.2)).card≤7
  · exact narrow h
  · have count := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    rw [sites] at count
    omega

/-- The given nine points can be kept in their supplied order in a numbering of the
entire finite set. -/
theorem extend_core (A : Finset Plane) (sites : A.card=13) (g : Fin 9 ↪ A) :
    ∃ f : Fin 13 ↪ Plane, univ.map f=A ∧ ∀ i : Fin 9, f (Fin.castAdd 4 i)=g i := by
  classical
  let S : Set A := Set.range g
  let left : Fin 9 ≃ S := Equiv.ofInjective g g.injective
  have old : Fintype.card S=9 := by rw [← Fintype.card_congr left,Fintype.card_fin]
  have extra : Fintype.card (↥(Sᶜ) : Type)=4 := by
    rw [Fintype.card_compl_set,Fintype.card_coe,sites,old]
  let right : Fin 4 ≃ (↥(Sᶜ) : Type) := (Fintype.equivFinOfCardEq extra).symm
  let e : Fin 13 ≃ A := (finSumFinEquiv (m:=9) (n:=4)).symm.trans
    ((Equiv.sumCongr left right).trans (Equiv.Set.sumCompl S))
  let f : Fin 13 ↪ Plane := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨f,?_,?_⟩
  · ext p
    constructor
    · intro member
      obtain ⟨i,_,rfl⟩ := mem_map.mp member
      exact (e i).property
    · intro hp
      have h := e.apply_symm_apply (⟨p,hp⟩ : A)
      exact mem_map.mpr ⟨e.symm ⟨p,hp⟩,mem_univ _,congrArg Subtype.val h⟩
  · intro i
    change ((Equiv.Set.sumCompl S ((Equiv.sumCongr left right)
      ((finSumFinEquiv (m:=9) (n:=4)).symm (Fin.castAdd 4 i)))) : Plane) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl

/-- An unlabelled shape specifies just the equality relation on the 36 physical chords. -/
def HasPattern {k : Nat} [NeZero k] (A : Finset Plane) (g : Fin 9 ↪ A) (word : Nat) : Prop :=
  ∀ i j a b : Fin 9,i<j → a<b →
    (sqDist (g i) (g j)=sqDist (g a) (g b) ↔
     colour (k:=k) word i j=colour (k:=k) word a b)

def Occupied (k word : Nat) [NeZero k] : Prop :=
  ∀ c : Fin k,∃ i j : Fin 9,i<j ∧ colour (k:=k) word i j=c

instance (k word : Nat) [NeZero k] : Decidable (Occupied k word) := by
  unfold Occupied
  infer_instance

/-- Expose the genuine positive squared lengths of the occupied colour classes. -/
theorem palette {k word : Nat} [NeZero k] (full : Occupied k word)
    {A : Finset Plane} (g : Fin 9 ↪ A) (metric : HasPattern (k:=k) A g word) :
    ∃ x : Fin k ↪ ℝ, (∀ c,0<x c) ∧
      ∀ i j : Fin 9,i<j → sqDist (g i) (g j)=x (colour (k:=k) word i j) := by
  classical
  have witness (c : Fin k) :
      ∃ q : Fin 9 × Fin 9, q.1<q.2 ∧ colour (k:=k) word q.1 q.2=c := by
    obtain ⟨i,j,lt,eq⟩ := full c
    exact ⟨(i,j),lt,eq⟩
  let q (c : Fin k) := Classical.choose (witness c)
  have spec (c : Fin k) : (q c).1<(q c).2 ∧ colour (k:=k) word (q c).1 (q c).2=c :=
    Classical.choose_spec (witness c)
  let value (c : Fin k) := sqDist (g (q c).1) (g (q c).2)
  have inj : Function.Injective value := by
    intro a b eq
    exact (spec a).2.symm.trans (((metric _ _ _ _ (spec a).1 (spec b).1).mp eq).trans (spec b).2)
  refine ⟨⟨value,inj⟩,?_,?_⟩
  · intro c
    have ne : ((g (q c).1 : A) : Plane) ≠ (g (q c).2 : Plane) := by
      intro eq
      exact (spec c).1.ne (g.injective (Subtype.ext eq))
    exact sq_pos_of_pos (dist_pos.mpr ne)
  · intro i j lt
    let c := colour (k:=k) word i j
    exact (metric i j (q c).1 (q c).2 lt (spec c).1).mpr (spec c).2.symm

def ForcesThree (k word : Nat) [NeZero k] : Prop :=
  ∀ A : Finset Plane,A.card=13 → ∀ g : Fin 9 ↪ A,HasPattern (k:=k) A g word →
    3≤(rareDistances A).card

/-- Upgrade a nine-chart classification to all thirteen-site sets containing the
shape. The four other sites can be anywhere in the plane. -/
theorem forces_three {k word : Nat} [NeZero k] (occupied : Occupied k word)
    (caseProof : ∀ (f : Fin 13 ↪ Plane) (x : Fin k → ℝ),Function.Injective x →
      (∀ c,0<x c) →
      (∀ i j : Fin 9,i<j → sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=
        x (colour (k:=k) word i j)) →
      (((univ.map f).offDiag).image (fun e => dist e.1 e.2)).card≤7 →
      3≤(rareDistances (univ.map f)).card) : ForcesThree k word := by
  intro A sites g metric
  obtain ⟨f,same,old⟩ := extend_core A sites g
  obtain ⟨x,pos,realized⟩ := palette occupied g metric
  apply of_narrow A sites
  intro small
  have fit (i j : Fin 9) (lt : i<j) :
      sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=x (colour (k:=k) word i j) := by
    rw [old,old]
    exact realized i j lt
  have narrow : (((univ.map f).offDiag).image (fun e => dist e.1 e.2)).card≤7 := same.symm ▸ small
  exact same ▸ caseProof f x x.injective pos fit narrow

end Erdos132.NineCoreUnrestricted

#print axioms Erdos132.NineCoreUnrestricted.of_narrow
#print axioms Erdos132.NineCoreUnrestricted.extend_core
#print axioms Erdos132.NineCoreUnrestricted.palette
#print axioms Erdos132.NineCoreUnrestricted.forces_three
