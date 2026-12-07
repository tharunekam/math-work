module
prelude
public import SixSlotSupersaturation
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
namespace Erdos41.SixSiteSupports
open scoped BigOperators
open SixSlotContraction SixSlotSupersaturation

def support {ι : Type} [DecidableEq ι] (v : Fin 6 → ι) : Finset ι := Finset.univ.image v

noncomputable def admissible {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) :
    Finset (Fin 6 → ι) := by
  classical
  exact Finset.univ.filter (fun v => Function.Injective v ∧ value (balance x) v=0)

/-- Unordered six-site supports admitting at least one equal-sum partition. -/
noncomputable def edges {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) : Finset (Finset ι) :=
  (admissible x).image support

noncomputable def edgeMass {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int)
    (w : ι → Nat) : Nat := ∑ s ∈ edges x,∏ i ∈ s,w i

private theorem good {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Int} {v : Fin 6 → ι}
    (h : v∈admissible x) : Function.Injective v ∧ value (balance x) v=0 :=
  (Finset.mem_filter.mp h).2

private theorem six {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Int} {s : Finset ι}
    (hs : s∈edges x) : s.card=6 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  change (Finset.univ.image v).card=6
  rw [Finset.card_image_of_injective _ (good hv).1]
  simp

/-- A fiber of ordered admissible records injects into the embeddings of six
positions in its actual six-element support. This gives 6!, even for a support
that has several different equal-sum partitions. -/
theorem orderings {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) (s : Finset ι)
    (hs : s∈edges x) : ((admissible x).filter (fun v => support v=s)).card≤720 := by
  classical
  let F := (admissible x).filter (fun v => support v=s)
  have facts (v : F) : v.1∈admissible x ∧ support v.1=s := Finset.mem_filter.mp v.2
  let encode (v : F) : Fin 6 ↪ ↥s :=
    { toFun := fun i => ⟨v.1 i,by
        rw [←(facts v).2]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      inj' := fun _ _ eq => (good (facts v).1).1 (congrArg Subtype.val eq) }
  have one : Function.Injective encode := by
    intro a b eq
    apply Subtype.ext
    funext i
    exact congrArg (fun e : Fin 6 ↪ ↥s => (e i).1) eq
  have bound := Fintype.card_le_of_injective encode one
  have fact : (6 : Nat).descFactorial 6=720 := by decide
  simpa only [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_fin,six hs,fact] using bound

theorem ordered_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) (w : ι → Nat) :
    SixSlotLedger.distinctMass Finset.univ id (record w (balance x) 0)≤720*edgeMass x w := by
  classical
  have all := fun v (hv : v∈admissible x) => Finset.mem_image.mpr
    (show ∃ u∈admissible x,support u=support v from ⟨v,hv,rfl⟩)
  have expand : SixSlotLedger.distinctMass Finset.univ id (record w (balance x) 0)=
      ∑ v ∈ admissible x,weighted w v := by
    unfold SixSlotLedger.distinctMass admissible
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases inj : Function.Injective v <;> by_cases eq : value (balance x) v=0 <;>
      simp [record,inj,eq]
  rw [expand,←Finset.sum_fiberwise_of_maps_to (s:=admissible x) (t:=edges x)
    (g:=support) all (weighted w)]
  calc
    _ ≤ ∑ s ∈ edges x,720*(∏ i ∈ s,w i) := by
      apply Finset.sum_le_sum
      intro s hs
      let F := (admissible x).filter (fun v => support v=s)
      calc
        _ = ∑ _v ∈ F,∏ i ∈ s,w i := by
          apply Finset.sum_congr rfl
          intro v hv
          obtain ⟨ad,eq⟩ := Finset.mem_filter.mp hv
          rw [←eq]
          exact (Finset.prod_image (good ad).1.injOn).symm
        _ = F.card*(∏ i ∈ s,w i) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (orderings x s hs)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- True support-hypergraph weighted supersaturation, in arbitrary known bins. -/
theorem energy {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) (w : ι → Nat)
    (bins : Finset Int) (covered : ∀ a : Fin 3 → ι,tripleSum x a∈bins) (K : Nat)
    (cap : ∀ i j k : Fin 6,∀ u,histogram w ![balance x i,balance x j,balance x k] u≤K) :
    (∑ i,w i)^6≤bins.card*(720*edgeMass x w+15*((∑ i,w i^2)*(∑ i,w i)*K)) :=
  (ordered x w bins covered K cap).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ordered_le x w) _))

/-- A true six-site hypergraph on positive integer sites through N, directly
in the denominator 3N used by the weighted container bound. -/
theorem positive_interval (S : Finset Nat) (N : Nat) (inside : ∀ a∈S,0<a ∧ a≤N)
    (w : ↥S → Nat) (K : Nat)
    (cap : ∀ i j k : Fin 6,∀ u,histogram w
      ![balance (fun a : ↥S => (a.1 : Int)) i,balance (fun a : ↥S => (a.1 : Int)) j,
        balance (fun a : ↥S => (a.1 : Int)) k] u≤K) :
    (∑ i,w i)^6≤(3*N)*(720*edgeMass (fun a : ↥S => (a.1 : Int)) w+
      15*((∑ i,w i^2)*(∑ i,w i)*K)) := by
  let x (a : ↥S) : Int := a.1
  let bins := (Finset.range (3*N)).image (fun j : Nat => (j : Int)+1)
  have card : bins.card=3*N := by
    have inject : Function.Injective (fun j : Nat => (j : Int)+1) := by intro a b e; omega
    change ((Finset.range (3*N)).image _).card=3*N
    rw [Finset.card_image_of_injective _ inject,Finset.card_range]
  have covered (v : Fin 3 → ↥S) : tripleSum x v∈bins := by
    have b0 := inside (v 0).1 (v 0).2
    have b1 := inside (v 1).1 (v 1).2
    have b2 := inside (v 2).1 (v 2).2
    let j := (v 0).1+(v 1).1+(v 2).1-1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),
      by dsimp [j,tripleSum,x]; omega⟩
  simpa only [card] using energy x w bins covered K cap

end Erdos41.SixSiteSupports
#print axioms Erdos41.SixSiteSupports.orderings
#print axioms Erdos41.SixSiteSupports.ordered_le
#print axioms Erdos41.SixSiteSupports.energy
#print axioms Erdos41.SixSiteSupports.positive_interval
