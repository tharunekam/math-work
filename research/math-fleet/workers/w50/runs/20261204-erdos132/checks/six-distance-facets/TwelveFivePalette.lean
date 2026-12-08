import SparseSixPalette

namespace Erdos132.TwelveFiveTables
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixPinMeasurements (SplitPalette)

private theorem complete_positive (P : Finset ℝ) (positive : ∀x∈P,0<x)
    (n : Nat) (small : P.card≤n) : ∃Q : Finset ℝ,P⊆Q ∧ Q.card=n ∧ ∀x∈Q,0<x := by
  classical
  induction n with
  | zero => exact ⟨P,fun _ h=>h,by omega,positive⟩
  | succ n previous =>
    by_cases full : P.card=n+1
    · exact ⟨P,fun _ h=>h,full,positive⟩
    · obtain ⟨Q,sub,size,pos⟩:=previous (by omega)
      let S:=insert (0:ℝ) Q
      have existsS : S.Nonempty:=⟨0,mem_insert_self _ _⟩
      let x:=S.max' existsS+1
      have above (y : ℝ) (hy : y∈S) : y<x := by
        have h:=le_max' S y hy
        dsimp [x]
        linarith
      have fresh : x∉Q := fun h=>(lt_irrefl x) (above x (mem_insert_of_mem h))
      refine ⟨insert x Q,fun t ht=>mem_insert_of_mem (sub ht),by rw [card_insert_of_notMem fresh,size],?_⟩
      intro y hy
      rcases mem_insert.mp hy with eq|mem
      · subst y
        exact above 0 (mem_insert_self _ _)
      · exact pos _ mem

private theorem pos_distance {T : Finset Plane} {d : ℝ} (h : d∈spectrum T) : 0<d := by
  obtain ⟨⟨x,y⟩,inSet,eq⟩:=mem_image.mp h
  exact eq ▸ dist_pos.mpr (mem_offDiag.mp inSet).2.2

private theorem restrict_spectrum {A B : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro x hx
  obtain ⟨⟨p,q⟩,mem,eq⟩:=mem_image.mp hx
  obtain ⟨hp,hq,ne⟩:=mem_offDiag.mp mem
  exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨sub hp,sub hq,ne⟩,eq⟩

theorem palette_at_most {A B : Finset Plane} (sub : B⊆A) (all : (spectrum A).card≤5)
    (few : (spectrum B).card≤4) : Nonempty (SplitPalette A B) := by
  classical
  obtain ⟨P,includes,exactly,pos⟩:=complete_positive (spectrum A) (fun _ h=>pos_distance h) 5 all
  obtain ⟨t,ambient,absent⟩:=exists_mem_notMem_of_card_lt_card (show (spectrum B).card<P.card by omega)
  let choices:=P.erase t
  have four : choices.card=4 := by rw [show choices=P.erase t from rfl,card_erase_of_mem ambient,exactly]
  let e : ↥choices ≃ Fin 4:=Finset.equivFinOfCardEq four
  let old : Fin 4 ↪ ℝ:=⟨fun i=>(e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
  have listed {d : ℝ} (mem : d∈choices) : ∃i,old i=d := by
    let z:↥choices:=⟨d,mem⟩
    exact ⟨e z,congrArg Subtype.val (e.symm_apply_apply z)⟩
  refine ⟨⟨old,t,fun i=>pos _ (mem_erase.mp (e.symm i).property).2,
    pos _ ambient,fun i=>(mem_erase.mp (e.symm i).property).1,?_,?_⟩⟩
  · intro d hd
    by_cases eq : d=t
    · exact Or.inl eq
    · exact Or.inr (listed (mem_erase.mpr ⟨eq,includes hd⟩))
  · intro d hd
    exact listed (mem_erase.mpr ⟨fun eq=>absent (eq ▸ hd),includes (restrict_spectrum sub hd)⟩)

end Erdos132.TwelveFiveTables
#print axioms Erdos132.TwelveFiveTables.palette_at_most
