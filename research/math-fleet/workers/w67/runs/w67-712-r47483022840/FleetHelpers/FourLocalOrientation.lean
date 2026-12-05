import FleetHelpers.OrientationClasses
import FleetHelpers.SquareSampling

noncomputable section
namespace FleetHelpers.FourLocalOrientation
open Finset FleetHelpers.SubsetSampling FleetHelpers.OrientationClasses
variable {V : Type*} [Fintype V] [DecidableEq V]

def good (r : V→V→Prop) (S : Finset V) : Prop :=
  (∀ i∈S,∀ j∈S,∀ k∈S,blank r i j→blank r j k→blank r i k) ∧
  ∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S,blank r i k→blank r j l→r i j→r j k→r k l→r l i→False

def badFour (r : V→V→Prop) : Finset (Finset V) := by
  classical exact (univ.powersetCard 4).filter fun T=>¬good r T

theorem extend (S : Finset V) (hs : 4≤S.card) (i j k l : S) :
    ∃ T : Finset V,T⊆S ∧ T.card=4 ∧ i.1∈T ∧ j.1∈T ∧ k.1∈T ∧ l.1∈T := by
  let e : Finset V := {i.1,j.1,k.1,l.1}
  have le : e.card≤4 := by
    have h₁ := card_insert_le i.1 ({j.1,k.1,l.1}:Finset V)
    have h₂ := card_insert_le j.1 ({k.1,l.1}:Finset V)
    have h₃ := card_insert_le k.1 ({l.1}:Finset V)
    simp only [card_singleton] at h₃
    dsimp [e]; omega
  have sub : e⊆S := insert_subset i.2 (insert_subset j.2 (insert_subset k.2 (singleton_subset_iff.mpr l.2)))
  obtain ⟨T,et,ts,card⟩ := exists_subsuperset_card_eq sub le hs
  exact ⟨T,ts,card,et (by simp [e]),et (by simp [e]),et (by simp [e]),et (by simp [e])⟩

theorem hereditary (r : V→V→Prop) (S : Finset V) (hs : 4≤S.card)
    (clean : (inside (badFour r) S).card=0) :
    transitiveBlanks (fun a b:S=>r a.1 b.1) ∧ noSquare (fun a b:S=>r a.1 b.1) := by
  classical
  have yes (T : Finset V) (sub : T⊆S) (card : T.card=4) : good r T := by
    by_contra no
    have bad : T∈badFour r := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,no⟩
    have hit : T∈inside (badFour r) S := mem_filter.mpr ⟨bad,sub⟩
    exact notMem_empty T (card_eq_zero.mp clean ▸ hit)
  constructor
  · intro i j k
    obtain ⟨T,ts,card,hi,hj,hk,_⟩ := extend S hs i j k i
    exact (yes T ts card).1 _ hi _ hj _ hk
  · intro i j k l
    obtain ⟨T,ts,card,hi,hj,hk,hl⟩ := extend S hs i j k l
    exact (yes T ts card).2 _ hi _ hj _ hk _ hl

theorem density (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3) (r : V→V→Prop)
    (asym : ∀ {i j},r i j→¬r j i)
    (represented : ∀ i j k,({i,j,k}:Finset V)∈H→eligible r i j k)
    (m : ℕ) (hm : 4≤m) (hn : m≤Fintype.card V) :
    (H.card:ℝ)/(Fintype.card V).choose 3≤((5*m^3/54:ℕ):ℝ)/m.choose 3+
      (m.choose 4:ℝ)*(badFour r).card/(Fintype.card V).choose 4 := by
  apply normalize _ m H.card (badFour r).card _ hm hn
  apply count _ _ m _ hm hu (fun _ h=>(mem_powersetCard.mp (mem_filter.mp h).1).2)
  intro S sm clean
  obtain ⟨tr,free⟩ := hereditary r S (by omega) clean
  have uniform (e : Finset S) (he : e∈SquareSampling.lifted H S) : e.card=3 := by
    simpa only [card_map] using hu _ (mem_filter.mp he).2
  have represented' (i j k : S) (h : ({i,j,k}:Finset S)∈SquareSampling.lifted H S) :
      eligible (fun a b:S=>r a.1 b.1) i j k := by
    apply represented
    have h' := (mem_filter.mp h).2
    simpa [SquareSampling.valEmb] using h'
  have h := OrientationClasses.finite (SquareSampling.lifted H S) uniform _ (fun h=>asym h) tr free represented'
  rw [SquareSampling.local_card,Fintype.card_coe,sm] at h
  apply (Nat.le_div_iff_mul_le (by decide : 0<54)).mpr
  have basic : 54*(inside H S).card≤5*m^3 := by
    by_cases h3 : 3≤m
    · have step : 27*m≤9*m^2 := by nlinarith only [Nat.mul_le_mul_right m h3]
      omega
    · omega
  omega

#print axioms hereditary
#print axioms density
end FleetHelpers.FourLocalOrientation
