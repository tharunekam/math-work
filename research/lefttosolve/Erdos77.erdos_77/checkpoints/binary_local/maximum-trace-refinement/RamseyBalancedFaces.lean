import RamseyHypergeometricCaps
import Mathlib.Data.Finset.Interval

namespace Erdos77BalancedFaces

open Finset

variable {V : Type*} [DecidableEq V]

def representatives (I : Finset V) (pin : V) (t : ℕ) :=
  (I.powersetCard t).filter (pin∈·)

abbrev compatible (I T J : Finset V) : Prop := J⊆T ∨ I\J⊆T

private theorem double_complement (I J : Finset V) (sub : J⊆I) : I\(I\J)=J := by
  ext z
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hI,avoid⟩
    by_contra hJ
    exact avoid ⟨hI,hJ⟩
  · intro hJ
    exact ⟨sub hJ,fun h => h.2 hJ⟩

/-- A proper j-face is hit by exactly j.choose t complementary pairs. -/
theorem compatible_card (I T : Finset V) (pin : V) (t : ℕ) (hin : pin∈I)
    (ht : I.card=2*t) (sub : T⊆I) (proper : ¬I⊆T) :
    ((representatives I pin t).filter (compatible I T)).card=T.card.choose t := by
  classical
  let good := (representatives I pin t).filter (compatible I T)
  let orient := fun J : Finset V => if pin∈J then J else I\J
  let side := fun J : Finset V => if J⊆T then J else I\J
  have exclusive (J : Finset V) (a : J⊆T) : ¬I\J⊆T := by
    intro b
    apply proper
    intro z hz
    by_cases hJ : z∈J
    · exact a hJ
    · exact b (Finset.mem_sdiff.mpr ⟨hz,hJ⟩)
  have inv (J : Finset V) (h : J⊆I) (size : J.card=t) : (I\J).card=t := by
    rw [Finset.card_sdiff_of_subset h,ht,size]
    omega
  have count : (T.powersetCard t).card=good.card := by
    apply Finset.card_bij' (fun J _ => orient J) (fun J _ => side J)
    · intro J hJ
      have d := Finset.mem_powersetCard.mp hJ
      have inside := d.1.trans sub
      apply Finset.mem_filter.mpr
      by_cases pinJ : pin∈J
      · rw [show orient J=J by simp [orient,pinJ]]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨inside,d.2⟩,pinJ⟩,Or.inl d.1⟩
      · rw [show orient J=I\J by simp [orient,pinJ]]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,inv J inside d.2⟩,
          Finset.mem_sdiff.mpr ⟨hin,pinJ⟩⟩,Or.inr ?_⟩
        rwa [double_complement I J inside]
    · intro J hJ
      have mem := Finset.mem_filter.mp hJ
      have data := Finset.mem_powersetCard.mp (Finset.mem_filter.mp mem.1).1
      by_cases jsub : J⊆T
      · simpa only [side,if_pos jsub] using Finset.mem_powersetCard.mpr ⟨jsub,data.2⟩
      · have cc := mem.2.resolve_left jsub
        simpa only [side,if_neg jsub] using Finset.mem_powersetCard.mpr ⟨cc,inv J data.1 data.2⟩
    · intro J hJ
      have d := Finset.mem_powersetCard.mp hJ
      have inside := d.1.trans sub
      by_cases pinJ : pin∈J
      · simp only [orient,side,if_pos pinJ,if_pos d.1]
      · simp only [orient,side,if_neg pinJ,if_neg (exclusive J d.1),double_complement I J inside]
    · intro J hJ
      have mem := Finset.mem_filter.mp hJ
      have d := Finset.mem_filter.mp mem.1
      have inside := (Finset.mem_powersetCard.mp d.1).1
      by_cases jsub : J⊆T
      · simp only [side,orient,if_pos jsub,if_pos d.2]
      · have out : pin∉I\J := fun h => (Finset.mem_sdiff.mp h).2 d.2
        simp only [side,orient,if_neg jsub,if_neg out,double_complement I J inside]
  simpa only [good,Finset.card_powersetCard] using count.symm

/-- Choose the residual pairs simultaneously at every specified proper
face of the same coordinate set. Full cycles can be added afterward. -/
theorem choose_residual_faces (I : Finset V) (pin : V) (t r : ℕ)
    (ht : 0<t) (hin : pin∈I) (half : I.card=2*t)
    (faces : Finset (Finset V)) (valid : ∀ T∈faces,T⊆I ∧ ¬I⊆T)
    (cap : Finset V → ℕ)
    (room : (∑ T∈faces, ∑ i∈(Finset.range (r+1)).filter (cap T<·),
      (T.card.choose t).choose i*((I.card-1).choose (t-1)-T.card.choose t).choose (r-i)) <
      ((I.card-1).choose (t-1)).choose r) :
    ∃ S⊆representatives I pin t,S.card=r ∧
      ∀ T∈faces,(S.filter (compatible I T)).card≤cap T := by
  classical
  let A := representatives I pin t
  let H := fun T => A.filter (compatible I T)
  have acard : A.card=(I.card-1).choose (t-1) := by
    simpa only [A,representatives,Finset.singleton_subset_iff,Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset ({pin} : Finset V) I t
        (Finset.singleton_subset_iff.mpr hin) (by simpa using ht)
  have hcard (T) (hT : T∈faces) : (H T).card=T.card.choose t :=
    compatible_card I T pin t hin half (valid T hT).1 (valid T hT).2
  have scale : (∑ T∈faces, ∑ i∈(Finset.range (r+1)).filter (cap T<·),
      (H T).card.choose i*(A.card-(H T).card).choose (r-i)) < A.card.choose r := by
    rw [acard]
    apply lt_of_eq_of_lt ?_ room
    apply Finset.sum_congr rfl
    intro T hT
    rw [hcard T hT]
  obtain ⟨S,sub,n,fits⟩ := Erdos77Sampling.exists_residual A faces H
    (fun _ _ => Finset.filter_subset ..) r cap scale
  refine ⟨S,sub,n,?_⟩
  intro T hT
  have eq : S.filter (compatible I T)=S∩H T := by
    ext J
    simp only [H,Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨inS,ok⟩
      exact ⟨inS,sub inS,ok⟩
    · rintro ⟨inS,_,ok⟩
      exact ⟨inS,ok⟩
  rw [eq]
  exact fits T hT

end Erdos77BalancedFaces

#print axioms Erdos77BalancedFaces.compatible_card
#print axioms Erdos77BalancedFaces.choose_residual_faces
