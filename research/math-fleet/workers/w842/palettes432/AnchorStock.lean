import OMAReductions.R_opg_exact_colorings_of_graphs_R2

open scoped Sym2
open Finset

namespace EricksonUpper.Anchors

set_option maxHeartbeats 2000000 in
/-- Convert a finite anchor coloring that never sees exactly d internal colors
into an infinite example. The shift b specifies whether the edges from an
anchor to the infinite tail have a separate shared color. -/
theorem avoid_from_anchors {n k d b : Nat} (budget : n≤2*(k+b+1)) (nb : 0<n)
    (shift : b≤1) (pos : 0<d) (shade : Fin n → Fin n → Fin k)
    (sym : ∀ i j, shade i j=shade j i)
    (onto : ∀ z, ∃ i j, i≠j ∧ shade i j=z)
    (avoid : ∀ (A : Fin n → Prop) (S : Finset (Fin k)),
      (∀ z, z∈S ↔ ∃ i, A i ∧ ∃ j, A j ∧ i≠j ∧ shade i j=z) → S.card≠d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  classical
  let base : Fin (k+b+1) := ⟨0,by omega⟩
  let mark : Fin (k+b+1) := ⟨b,by omega⟩
  let lift (z : Fin k) : Fin (k+b+1) := ⟨z.val+b+1,by have := z.isLt; omega⟩
  have inj : Function.Injective lift := by
    intro x y h
    have h' := congrArg Fin.val h
    apply Fin.ext
    change x.val+b+1=y.val+b+1 at h'
    omega
  let edge : Option (Fin n) → Option (Fin n) → Fin (k+b+1)
    | none, none => base
    | some _, none => mark
    | none, some _ => mark
    | some i, some j => lift (shade i j)
  have edgeSym (i j) : edge i j=edge j i := by
    cases i <;> cases j <;> simp [edge,sym]
  let code : Sym2 (Option (Fin n)) → Fin (k+b+1) := Sym2.lift ⟨edge,edgeSym⟩
  let pal (U : Finset (Option (Fin n))) := insert base
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  have pm (U : Finset (Option (Fin n))) (z : Fin (k+b+1)) :
      z∈pal U ↔ z=base ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=z := by
    constructor
    · intro hz
      rcases Finset.mem_insert.mp hz with hb | hi
      · exact Or.inl hb
      · obtain ⟨⟨u,v⟩, huv, he⟩ := Finset.mem_image.mp hi
        obtain ⟨hm,hne⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
        exact Or.inr ⟨u,hu,v,hv,hne,he⟩
    · rintro (hb | ⟨u,hu,v,hv,hne,he⟩)
      · exact Finset.mem_insert.mpr (Or.inl hb)
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_image.mpr
        exact ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hne⟩,he⟩
  let core (U : Finset (Option (Fin n))) := (univ : Finset (Fin k)).filter
    (fun z => ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z)
  have cm (U : Finset (Option (Fin n))) (z : Fin k) :
      z∈core U ↔ ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z := by
    simp only [core,mem_filter,mem_univ,true_and]
  let extra : Finset (Fin (k+b+1)) := {base,mark}
  have esize : extra.card=b+1 := by
    by_cases zero : b=0
    · have e : mark=base := by apply Fin.ext; exact zero
      simp [extra,e,zero]
    · have ne : base≠mark := by
        intro eq
        exact zero (congrArg Fin.val eq).symm
      rw [show extra.card=2 from Finset.card_pair ne]
      omega
  have pd (U : Finset (Option (Fin n))) : Disjoint extra ((core U).image lift) := by
    apply Finset.disjoint_left.mpr
    intro z ez iz
    obtain ⟨v,_,rfl⟩ := mem_image.mp iz
    have cases : lift v=base ∨ lift v=mark := by simpa only [extra,mem_insert,mem_singleton] using ez
    rcases cases with eq | eq <;> have hi := congrArg Fin.val eq
    · change v.val+b+1=0 at hi
      omega
    · change v.val+b+1=b at hi
      omega
  have palette (U : Finset (Option (Fin n))) (hn : none∈U) (i : Fin n) (hi : some i∈U) :
      pal U=extra ∪ (core U).image lift := by
    ext z
    rw [pm,mem_union,mem_image]
    change _ ↔ (z∈({base,mark} : Finset _) ∨ ∃ v∈core U, lift v=z)
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl | ⟨u,hu,v,hv,uv,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · cases u with
        | none =>
          cases v with
          | none => exact (uv rfl).elim
          | some t => exact Or.inl (Or.inr rfl)
        | some a =>
          cases v with
          | none => exact Or.inl (Or.inr rfl)
          | some t =>
            exact Or.inr ⟨shade a t,(cm U _).mpr ⟨a,hu,t,hv,fun eq => uv (congrArg some eq),rfl⟩,rfl⟩
    · rintro ((rfl | rfl) | ⟨v,hv,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨none,hn,some i,hi,by simp,rfl⟩
      · obtain ⟨a,ha,t,ht,ne,rfl⟩ := (cm U _).mp hv
        exact Or.inr ⟨some a,ha,some t,ht,fun eq => ne (Option.some.inj eq),rfl⟩
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mpr
  refine ⟨n,budget,code,?_,?_⟩
  · change pal univ=univ
    let i : Fin n := ⟨0,nb⟩
    rw [palette univ (mem_univ _) i (mem_univ _)]
    apply Finset.eq_univ_of_forall
    intro z
    by_cases small : z.val≤b
    · apply mem_union.mpr
      left
      have dis : z.val=0 ∨ z.val=b := by omega
      rcases dis with e | e
      · exact mem_insert.mpr (Or.inl (Fin.ext e))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext e)))
    · let v : Fin k := ⟨z.val-(b+1),by have := z.isLt; omega⟩
      obtain ⟨a,t,ne,eq⟩ := onto v
      apply mem_union.mpr
      right
      apply mem_image.mpr
      refine ⟨v,(cm univ _).mpr ⟨a,mem_univ _,t,mem_univ _,ne,eq⟩,?_⟩
      apply Fin.ext
      change z.val-(b+1)+b+1=z.val
      omega
  · intro U hn
    change (pal U).card ≠ d+b+1
    by_cases live : ∃ i, some i∈U
    · obtain ⟨i,hi⟩ := live
      rw [palette U hn i hi, Finset.card_union_of_disjoint (pd U),esize,card_image_of_injective _ inj]
      have bound := avoid (fun a => some a∈U) (core U) (cm U)
      omega
    · have singleton : pal U={base} := by
        ext z
        rw [pm,mem_singleton]
        refine ⟨?_,Or.inl⟩
        rintro (e | ⟨u,hu,v,hv,ne,_⟩)
        · exact e
        · cases u with
          | some a => exact (live ⟨a,hu⟩).elim
          | none =>
            cases v with
            | none => exact (ne rfl).elim
            | some a => exact (live ⟨a,hv⟩).elim
      rw [singleton,card_singleton]
      omega

end EricksonUpper.Anchors
