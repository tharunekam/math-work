import ColorRoot

/-! The cooccurrence graph of a stopped Johnson component is complete multipartite.
A local clique bound in each initial component gives the registered extension. -/
namespace W112.CliqueCompletion
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

def Together {m : ℕ} (C : Family m) (a b : Fin m) : Prop :=
  ∃ s∈C,a∈s ∧ b∈s

def CliqueBound {m : ℕ} (C : Family m) (d : ℕ) : Prop :=
  ∀ V : Face m,(∀ a∈V,∀ b∈V,a≠b → Together C a b) → V.card≤d

def ComponentBound {m : ℕ} (X : Family m) (p : ℕ) : Prop :=
  ∀ e∈missing X p,∃ C : Family m,e∈C ∧ W112.StoppingComponents.Isolated C X p ∧ CliqueBound C (p+2)

private def Apart {m : ℕ} (C : Family m) (a b : Fin m) : Prop :=
  a=b ∨ ¬Together C a b

private theorem apart_symm {m : ℕ} {C : Family m} {a b : Fin m} (h : Apart C a b) :
    Apart C b a := by
  rcases h with eq | none
  · exact Or.inl eq.symm
  · exact Or.inr fun ⟨s,hs,bh,ah⟩ => none ⟨s,hs,ah,bh⟩

private theorem apart_trans {m p : ℕ} {C : Family m} (grade : ∀ s∈C,s.card=p)
    (stop : Stopping C) {a b c : Fin m} (ab : Apart C a b) (bc : Apart C b c) :
    Apart C a c := by
  classical
  rcases ab with rfl | nab
  · exact bc
  rcases bc with rfl | nbc
  · exact Or.inr nab
  by_cases ac : a=c
  · exact Or.inl ac
  apply Or.inr
  rintro ⟨s,hs,as_,cs⟩
  have bs : b∉s := fun h => nab ⟨s,hs,as_,h⟩
  obtain ⟨t,ht,bt,ts⟩ := stop s hs b bs
  have at_ : a∉t := fun h => nab ⟨t,ht,h,bt⟩
  have shaped : t=(insert b s).erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.mpr ⟨fun eq => at_ (eq ▸ hz),ts hz⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem as_),Finset.card_insert_of_notMem bs,
        grade s hs,grade t ht]
      omega
  have ct : c∈t := by
    rw [shaped]
    exact Finset.mem_erase.mpr ⟨Ne.symm ac,Finset.mem_insert_of_mem cs⟩
  exact nbc ⟨t,ht,bt,ct⟩

/-- A finite stopped family admits a proper coloring whose actually used colors
are a physical cooccurrence clique of the original vertices. -/
theorem clique_palette {m p : ℕ} {C : Family m} (pos : 0< m)
    (grade : ∀ s∈C,s.card=p) (stop : Stopping C) :
    ∃ color : Fin m → Fin m,(∀ s∈C,Set.InjOn color (↑s : Set (Fin m))) ∧
      ∀ a∈Finset.univ.image color,∀ b∈Finset.univ.image color,a≠b → Together C a b := by
  classical
  let group (a : Fin m) := Finset.univ.filter (Apart C a)
  let pick (t : Face m) : Fin m := if ht : t.Nonempty then t.min' ht else ⟨0,pos⟩
  let color (a : Fin m) := pick (group a)
  have gr (a b : Fin m) : b∈group a ↔ Apart C a b := by simp [group]
  have related (a : Fin m) : Apart C a (color a) := by
    have ne : (group a).Nonempty := ⟨a,(gr a a).mpr (Or.inl rfl)⟩
    apply (gr _ _).mp
    simpa only [color,pick,dif_pos ne] using (Finset.min'_mem (group a) ne)
  have agree {a b : Fin m} (h : Apart C a b) : color a=color b := by
    apply congrArg pick
    ext x
    rw [gr,gr]
    exact ⟨apart_trans grade stop (apart_symm h),apart_trans grade stop h⟩
  have fixed (a : Fin m) : color (color a)=color a := (agree (related a)).symm
  refine ⟨color,?_,?_⟩
  · intro s hs a ah b bh eq
    have rb : Apart C b (color a) := eq.symm ▸ related b
    rcases apart_trans grade stop (related a) (apart_symm rb) with h | no
    · exact h
    · exact (no ⟨s,hs,ah,bh⟩).elim
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    by_contra no
    have h := agree (a:=color x) (b:=color y) (Or.inr no)
    rw [fixed,fixed] at h
    exact ne h

private theorem lower_of_components {m n : ℕ} {X Y : Family m} (hn : 2≤n) (large : n+2< m)
    (hy : IsComplex Y) (grow : X⊆Y) (stop : Stopping (missing Y (n-1)))
    (bounded : ComponentBound X n) (q : Face m) (dq : q.card=n-1) : q∈Y := by
  classical
  by_contra out
  have qm : q∈missing Y (n-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dq,out⟩
  have extend (s : Face m) (ds : s.card=n-1) (b : Fin m) :
      ∃ T : Face m,T.card=n ∧ s⊆T ∧ b∈T := by
    by_cases bs : b∈s
    · have positive : 0<sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,ds]; omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp positive
      have js : j∉s := Finset.mem_compl.mp hj
      exact ⟨insert j s,by rw [Finset.card_insert_of_notMem js,ds]; omega,
        Finset.subset_insert _ _,Finset.mem_insert_of_mem bs⟩
    · exact ⟨insert b s,by rw [Finset.card_insert_of_notMem bs,ds]; omega,
        Finset.subset_insert _ _,Finset.mem_insert_self _ _⟩
  have absent (s T : Face m) (sm : s∈missing Y (n-1)) (dt : T.card=n) (st : s⊆T) :
      T∈missing X n := by
    obtain ⟨ds,no⟩ := (Finset.mem_filter.mp sm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => no
      (hy.2 T (grow h) s (Finset.card_pos.mp (by omega)) st)⟩
  have adjacent (s T U : Face m) (ds : s.card=n-1) (dt : T.card=n) (du : U.card=n)
      (st : s⊆T) (su : s⊆U) : (T∪U).card≤n+1 := by
    have one := Finset.card_le_card (Finset.subset_inter st su)
    have two := Finset.card_union_add_card_inter T U
    omega
  obtain ⟨E,de,qe,_⟩ := extend q dq ⟨0,by omega⟩
  obtain ⟨B,eb,iso,cap⟩ := bounded E (absent q E qm de qe)
  have graph (a b : Fin m) : Together B a b := by
    obtain ⟨U,du,qu,au⟩ := extend q dq a
    have ub := iso.2 E eb U (absent q U qm du qu) (adjacent q E U dq de du qe qu)
    have chosen : ∃ s∈missing Y (n-1),a∈s ∧ s⊆U := by
      by_cases aq : a∈q
      · exact ⟨q,qm,aq,qu⟩
      · obtain ⟨s,sm,as_,sub⟩ := stop q qm a aq
        exact ⟨s,sm,as_,sub.trans (Finset.insert_subset au qu)⟩
    obtain ⟨s,sm,as_,su⟩ := chosen
    have ds := (Finset.mem_filter.mp sm).2.1
    obtain ⟨T,dt,st,bt⟩ := extend s ds b
    have tb := iso.2 U ub T (absent s T sm dt st) (adjacent s U T ds du dt su st)
    exact ⟨T,tb,st as_,bt⟩
  have upper := cap Finset.univ (fun a _ b _ _ => graph a b)
  simp only [Finset.card_univ,Fintype.card_fin] at upper
  omega

/-- The registered complex extends when every initially missing face belongs to
an isolated Johnson cluster whose physical cooccurrence cliques have ≤n+2 vertices. -/
theorem registered_of_component_clique_bound {m n : ℕ} {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (ac : Acyclic X) (vertices : ∀ v : Fin m,{v}∈X)
    (bounded : ComponentBound X n) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s∈Y := by
  classical
  by_cases small : m≤n+3
  · exact small_codimension_extension small hn hX hd ac
  by_cases one : n=1
  · subst n
    exact dimension_one X hX hd vertices ac
  let F := Finset.univ.filter (fun Y : Family m => X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have first : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ac⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,first⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  have monotone : missing Y n⊆missing X n := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  have prior : Stopping (missing Y (n-1)) := by
    have st := missing_stops (d:=n-2) hY dy ay (by omega) maximal
    rwa [show n-2+1=n-1 by omega] at st
  have lower := lower_of_components (by omega : 2≤n) (by omega : n+2< m) hY grow prior bounded
  have top : Stopping (missing Y n) := by
    have st := missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [show n-1+1=n by omega] at st
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra out
  have ey : e∈missing Y n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,out⟩
  obtain ⟨I,ei,isolated,cap⟩ := bounded e (monotone ey)
  let C := I∩missing Y n
  have cg : C⊆missing Y n := Finset.inter_subset_right
  have grade (s : Face m) (sc : s∈C) : s.card=n := (Finset.mem_filter.mp (cg sc)).2.1
  have stop : Stopping C := by
    intro s sc j js
    obtain ⟨t,tm,jt,ts⟩ := top s (cg sc) j js
    have near := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j s) ts)
    rw [Finset.card_insert_of_notMem js,grade s sc] at near
    exact ⟨t,Finset.mem_inter.mpr ⟨isolated.2 s (Finset.mem_inter.mp sc).1 t (monotone tm) near,tm⟩,jt,ts⟩
  obtain ⟨color,proper,clique⟩ := clique_palette (by omega : 0< m) grade stop
  let labels := Finset.univ.image color
  let colors := C.image (fun t => t.image color)
  have size : labels.card≤n+2 := by
    apply cap
    intro a ha b hb ne
    obtain ⟨s,sc,as_,bs⟩ := clique a ha b hb ne
    exact ⟨s,(Finset.mem_inter.mp sc).1,as_,bs⟩
  have degrees (t : Face m) (tm : t∈colors) : t.card=n := by
    obtain ⟨s,sc,rfl⟩ := Finset.mem_image.mp tm
    rw [Finset.card_image_of_injOn (proper s sc),grade s sc]
  have onBoard (t : Face m) (tm : t∈colors) : t⊆labels := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp tm
    exact Finset.image_subset_image (Finset.subset_univ _)
  have occupied : colors.Nonempty := ⟨e.image color,
    Finset.mem_image.mpr ⟨e,Finset.mem_inter.mpr ⟨ei,ey⟩,rfl⟩⟩
  apply W112.ColorCounting.impossible_two_exteriors labels colors size degrees onBoard occupied
  · intro T dt tb oc
    exact W112.ColorRoot.quotient_stops color grade proper stop dt tb oc
  · intro D dc nonempty
    apply W112.ColorQuotient.odd_color_subfamily color grade proper stop _ dc nonempty
    intro A sub occ
    exact W112.StoppingIncidence.odd_in_subfamily (by omega : 2≤n) ay lower (sub.trans cg) occ

#print axioms W112.CliqueCompletion.clique_palette
#print axioms W112.CliqueCompletion.registered_of_component_clique_bound

end W112.CliqueCompletion
