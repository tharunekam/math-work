import SparseSixPalette

namespace Erdos132.SixPinMeasurements
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)

private theorem pad_positive (S : Finset ℝ) (pos : ∀r∈S,0<r) (n : Nat) :
    ∃T : Finset ℝ,S⊆T ∧ (∀r∈T,0<r) ∧ T.card=S.card+n := by
  classical
  induction n with
  | zero => exact ⟨S,fun _ h=>h,pos,by omega⟩
  | succ n ih =>
    obtain ⟨T,sub,good,card⟩:=ih
    let U:=insert 0 T
    have nonempty : U.Nonempty:=⟨0,mem_insert_self _ _⟩
    let m:=U.max' nonempty
    have nonneg : 0≤m:=le_max' U 0 (mem_insert_self _ _)
    have fresh : m+1∉T := by
      intro h
      have upper : m+1≤m:=le_max' U _ (mem_insert_of_mem h)
      linarith
    refine ⟨insert (m+1) T,fun x hx=>mem_insert_of_mem (sub hx),?_,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl|inside
      · linarith
      · exact good r inside
    · rw [card_insert_of_notMem fresh,card]
      omega

/-- Four positive colours cover every sparse pin set even if the ambient
eleven-site drawing uses fewer than five distances. Dummy colours are distinct,
and the full-chart frequency lemma discards unobserved colours. -/
theorem split_exists_le_five {A B : Finset Plane} (sub : B⊆A) (all : (spectrum A).card≤5)
    (few : (spectrum B).card≤4) : Nonempty (SplitPalette A B) := by
  classical
  by_cases exactFive : (spectrum A).card=5
  · exact split_exists sub exactFive few
  have positive {d : ℝ} (hd : d∈spectrum A) : 0<d := by
    obtain ⟨⟨x,y⟩,inside,eq⟩:=mem_image.mp hd
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp inside).2.2
  obtain ⟨T,cover,pos,card⟩:=pad_positive (spectrum A) (fun _ h=>positive h) (5-(spectrum A).card)
  have five : T.card=5 := by omega
  obtain ⟨fresh,inside,outside⟩:=exists_mem_notMem_of_card_lt_card (show (spectrum A).card<T.card by omega)
  let keep:=T.erase fresh
  have four : keep.card=4 := by rw [show keep=T.erase fresh from rfl,card_erase_of_mem inside,five]
  let enum : ↥keep ≃ Fin 4:=Finset.equivFinOfCardEq four
  let old : Fin 4 ↪ ℝ:=⟨fun i=>(enum.symm i).val,Subtype.val_injective.comp enum.symm.injective⟩
  have listed {d : ℝ} (hd : d∈spectrum A) : ∃i,old i=d := by
    let mem : d∈keep:=mem_erase.mpr ⟨fun eq=>outside (eq ▸ hd),cover hd⟩
    let x:↥keep:=⟨d,mem⟩
    exact ⟨enum x,congrArg Subtype.val (enum.symm_apply_apply x)⟩
  refine ⟨⟨old,fresh,fun i=>pos _ (mem_erase.mp (enum.symm i).property).2,pos _ inside,
    fun i=>(mem_erase.mp (enum.symm i).property).1,fun _ h=>Or.inr (listed h),?_⟩⟩
  intro d hd
  obtain ⟨⟨x,y⟩,mem,eq⟩:=mem_image.mp hd
  obtain ⟨hx,hy,apart⟩:=mem_offDiag.mp mem
  exact listed (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,apart⟩,eq⟩)
end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.split_exists_le_five
