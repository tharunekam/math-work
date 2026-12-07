import NineDiameterLayout

namespace Erdos132.NineDiameterNormalization
open Finset
open Erdos132.CircleIncidence (Plane)
open NineDiameterPartition NineDiameterFrame NineDiameterLayout

private theorem leading {B : Finset Plane} (n : B.card=4) (u v : ↥B) :
    ∃ l : Fin 4 ≃ ↥B, ∃ s : Bool, l 0=u ∧ l (if s then 1 else 0)=v := by
  classical
  let e := (Finset.equivFinOfCardEq n).symm
  let f := (Equiv.swap (0:Fin 4) (e.symm u)).trans e
  have zero : f 0=u := by simp [f]
  by_cases same : u=v
  · exact ⟨f,false,zero,zero.trans same⟩
  let k := f.symm v
  have notzero : k≠0 := by
    intro eq
    have eval : f k=v := f.apply_symm_apply v
    rw [eq,zero] at eval
    exact same eval
  let g := (Equiv.swap (1:Fin 4) k).trans f
  have fix : Equiv.swap (1:Fin 4) k 0=0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) notzero.symm
  exact ⟨g,true,by simpa [g,fix] using zero,by simp [g,k]⟩

theorem normalized_layout {A : Finset Plane} {D : ℝ}
    (size : A.card=9) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : NoFive A D) :
    Nonempty (Layout A D) := by
  classical
  have present : ∃ a∈A, ∃ b∈A, a≠b ∧ dist a b=D := by
    by_contra! missed
    have free : Independent A D := fun x hx y hy ne => missed x hx y hy ne
    have bound := dense A (Subset.refl A) free
    omega
  obtain ⟨a,ha,b,hb,ne,ab⟩ := present
  obtain ⟨S⟩ := split size upper ha hb ne ab dense
  obtain ⟨u,hu,au⟩ := S.touches_big dense ha (fun hx => (S.big_inside hx).2.1 rfl)
  obtain ⟨v,hv,bv⟩ := S.touches_big dense hb (fun hx => (S.big_inside hx).1 rfl)
  obtain ⟨l,flag,lzero,lsecond⟩ := leading S.big_four ⟨u,hu⟩ ⟨v,hv⟩
  let r := (Finset.equivFinOfCardEq S.small_three).symm
  let L (i : Fin 4) : ↥A := ⟨(l i).val,(S.big_inside (l i).property).2.2⟩
  let R (i : Fin 3) : ↥A := ⟨(r i).val,(S.small_inside (r i).property).2.2⟩
  let raw : Fin 9 → ↥A := ![⟨a,ha⟩,⟨b,hb⟩,L 0,L 1,L 2,L 3,R 0,R 1,R 2]
  have eqL (i : Fin 4) : raw ⟨i.val+2,by omega⟩=L i := by fin_cases i <;> rfl
  have eqR (i : Fin 3) : raw ⟨i.val+6,by omega⟩=R i := by fin_cases i <;> rfl
  have sur : Function.Surjective raw := by
    intro x
    by_cases xa : x.val=a
    · exact ⟨0,Subtype.ext xa.symm⟩
    by_cases xb : x.val=b
    · exact ⟨1,Subtype.ext xb.symm⟩
    have mem : x.val∈S.big∪S.small := by
      rw [S.cover]
      exact mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,x.property⟩⟩
    rcases mem_union.mp mem with mem | mem
    · obtain ⟨i,eq⟩ := l.surjective ⟨x.val,mem⟩
      refine ⟨⟨i.val+2,by omega⟩,?_⟩
      rw [eqL]
      exact Subtype.ext (congrArg Subtype.val eq)
    · obtain ⟨i,eq⟩ := r.surjective ⟨x.val,mem⟩
      refine ⟨⟨i.val+6,by omega⟩,?_⟩
      rw [eqR]
      exact Subtype.ext (congrArg Subtype.val eq)
  let t := Finset.equivFinOfCardEq size
  have ir : Function.Injective (t ∘ raw) := Finite.injective_iff_surjective.mpr (t.surjective.comp sur)
  have inj : Function.Injective raw := fun _ _ e => ir (congrArg t e)
  let p := Equiv.ofBijective raw ⟨inj,sur⟩
  have distinct : Function.Injective (fun i : Fin 9 => (p i : Plane)) := Subtype.val_injective.comp p.injective
  have big (i : Fin 9) (lo : 2≤i.val) (hi : i.val<6) : (p i : Plane)∈S.big := by
    let j : Fin 4 := ⟨i.val-2,by omega⟩
    have eq : i=⟨j.val+2,by omega⟩ := Fin.ext (by dsimp [j]; omega)
    change (raw i : Plane)∈S.big
    rw [eq,eqL]
    exact (l j).property
  have tiny (i : Fin 9) (lo : 6≤i.val) : (p i : Plane)∈S.small := by
    let j : Fin 3 := ⟨i.val-6,by omega⟩
    have eq : i=⟨j.val+6,by omega⟩ := Fin.ext (by dsimp [j]; omega)
    change (raw i : Plane)∈S.small
    rw [eq,eqR]
    exact (r j).property
  have atv : (p (if flag then 3 else 2) : Plane)=v := by
    have h := congrArg Subtype.val lsecond
    cases flag <;> exact h
  have atu : (p 2 : Plane)=u := congrArg Subtype.val lzero
  refine ⟨⟨p,flag,ab,?_,?_,?_,?_⟩⟩
  · rw [atu]; exact au
  · rw [atv]; exact bv
  · intro i j li hi lj hj ij
    exact S.big_independent _ (big i li hi) _ (big j lj hj) (distinct.ne ij)
  · intro i j li lj ij
    exact S.small_independent _ (tiny i li) _ (tiny j lj) (distinct.ne ij)

/-- With no diameter-independent five, all distances are rare, with at least
four distinct distances witnessed from one site. -/
theorem all_rare_of_no_five {A : Finset Plane} {D : ℝ}
    (size : A.card=9) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : NoFive A D) :
    (∀ d : ℝ, OMA.S_erdos_132.pairMultiplicity A d≤A.card) ∧ 4≤(OMA.S_erdos_132.rareDistances A).card := by
  obtain ⟨L⟩ := normalized_layout size upper dense
  obtain ⟨F⟩ := NineDiameterLayout.frame L upper size dense
  obtain ⟨p,e⟩ := geometric_cycle F upper size dense
  exact ⟨fun d => NineDiameterPhysical.all_rare p D d e upper,NineDiameterPhysical.four_rare p D e upper⟩

theorem dichotomy {A : Finset Plane} {D : ℝ}
    (size : A.card=9) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) :
    (∃ B⊆A, B.card=5 ∧ Independent B D) ∨
    ((∀ d : ℝ, OMA.S_erdos_132.pairMultiplicity A d≤A.card) ∧ 4≤(OMA.S_erdos_132.rareDistances A).card) := by
  classical
  by_cases dense : NoFive A D
  · exact Or.inr (all_rare_of_no_five size upper dense)
  · left
    unfold NoFive at dense
    push_neg at dense
    obtain ⟨S,sub,free,large⟩ := dense
    obtain ⟨B,inside,card⟩ := Finset.exists_subset_card_eq (by omega : 5≤S.card)
    exact ⟨B,inside.trans sub,card,fun x hx y hy => free x (inside hx) y (inside hy)⟩

end Erdos132.NineDiameterNormalization
#print axioms Erdos132.NineDiameterNormalization.normalized_layout
#print axioms Erdos132.NineDiameterNormalization.all_rare_of_no_five
#print axioms Erdos132.NineDiameterNormalization.dichotomy
