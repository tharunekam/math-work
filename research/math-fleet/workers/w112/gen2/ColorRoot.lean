import ColorCounting

/-! The complete registered extension for (n+2)-colorable missing cooccurrence graphs. -/
namespace W112.ColorRoot
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- A stopped family on physical vertices gives no singleton coface in the
quotient on the actually used colors. -/
theorem quotient_stops {m k p : ℕ} {C : Family m} (color : Fin m → Fin k)
    (degrees : ∀ s∈C,s.card=p) (proper : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C) {T : Face k} (dt : T.card=p+1) (board : T⊆Finset.univ.image color)
    (occ : ((C.image (fun s => s.image color)).filter (· ⊆ T)).Nonempty) :
    2≤((C.image (fun s => s.image color)).filter (· ⊆ T)).card := by
  classical
  obtain ⟨e,he⟩ := occ
  obtain ⟨es,et⟩ := Finset.mem_filter.mp he
  obtain ⟨s,sc,rfl⟩ := Finset.mem_image.mp es
  have ds : (s.image color).card=p := by rw [Finset.card_image_of_injOn (proper s sc),degrees s sc]
  have notsub : ¬T⊆s.image color := by intro h; have := Finset.card_le_card h; omega
  obtain ⟨z,zt,zs⟩ := Finset.not_subset.mp notsub
  obtain ⟨j,_,jz⟩ := Finset.mem_image.mp (board zt)
  have js : j∉s := fun h => zs (Finset.mem_image.mpr ⟨j,h,jz⟩)
  obtain ⟨q,qc,jq,qs⟩ := stop s sc j js
  have zq : z∈q.image color := Finset.mem_image.mpr ⟨j,jq,jz⟩
  have qt : q.image color⊆T := by
    intro label hl
    obtain ⟨u,uq,rfl⟩ := Finset.mem_image.mp hl
    rcases Finset.mem_insert.mp (qs uq) with eq | us
    · rw [eq,jz]
      exact zt
    · exact et (Finset.mem_image.mpr ⟨u,us,rfl⟩)
  have diff : q.image color≠s.image color := fun eq => zs (eq ▸ zq)
  exact Finset.one_lt_card.mpr ⟨q.image color,
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,qc,rfl⟩,qt⟩,
    s.image color,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s,sc,rfl⟩,et⟩,diff⟩

/-- If every initially missing physical n-face is rainbow for a coloring
with at most n+2 colors, the registered integral-acyclic extension exists
on the original vertices in its original dimension. -/
theorem registered_of_n_add_two_colors {m n k : ℕ} {X : Family m} (hn : 0<n) (palette : k≤n+2)
    (hX : IsComplex X) (hd : HasDim X n) (ac : Acyclic X) (vertices : ∀ v : Fin m,{v}∈X)
    (color : Fin m → Fin k) (rainbow : ∀ s∈missing X n,Set.InjOn color (↑s : Set (Fin m))) :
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
  let C := missing Y n
  have inc : C ⊆ missing X n := by
    intro s hs
    obtain ⟨ds,out⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun h => out (grow h)⟩
  have proper (s : Face m) (sc : s∈C) := rainbow s (inc sc)
  have duplicates : ∃ a b : Fin m,a≠b ∧ color a=color b := by
    by_contra no
    have injection : Function.Injective color := by
      intro a b equal
      by_contra ne
      exact no ⟨a,b,ne,equal⟩
    have count := Fintype.card_le_of_injective color injection
    simp only [Fintype.card_fin] at count
    omega
  obtain ⟨v,w,distinct,same⟩ := duplicates
  have pair (T : Face m) (dt : T.card=n) (vt : v∈T) (wt : w∈T) : T∈Y := by
    by_contra out
    have mem : T∈C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,out⟩
    exact distinct ((proper T mem) vt wt same)
  have lower := W112.RainbowFaces.lower_of_complete_pair (by omega : 2≤n) (by omega : n≤ m) hY dy ay v w pair maximal
  have stop : Stopping C := by
    have st := missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [show n-1+1=n by omega] at st
  have grade (s : Face m) (sc : s∈C) : s.card=n := (Finset.mem_filter.mp sc).2.1
  let colors := C.image (fun s => s.image color)
  let B := Finset.univ.image color
  have size : B.card≤n+2 := by
    have count := Finset.card_le_univ B
    simpa only [Fintype.card_fin] using count.trans (show Fintype.card (Fin k)≤n+2 by simpa using palette)
  have degrees (e : Face k) (es : e∈colors) : e.card=n := by
    obtain ⟨s,sc,rfl⟩ := Finset.mem_image.mp es
    rw [Finset.card_image_of_injOn (proper s sc),grade s sc]
  have onBoard (e : Face k) (es : e∈colors) : e⊆B := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp es
    exact Finset.image_subset_image (Finset.subset_univ _)
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra out
  have ec : e∈C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,out⟩
  have ne : colors.Nonempty := ⟨e.image color,Finset.mem_image.mpr ⟨e,ec,rfl⟩⟩
  apply W112.ColorCounting.impossible_two_exteriors B colors size degrees onBoard ne
  · intro T dt tb oc
    exact quotient_stops color grade proper stop dt tb oc
  · intro D dc occupied
    apply W112.ColorQuotient.odd_color_subfamily color grade proper stop _ dc occupied
    intro A ca occ
    exact W112.StoppingIncidence.odd_in_subfamily (by omega : 2≤n) ay lower ca occ

#print axioms W112.ColorRoot.registered_of_n_add_two_colors

end W112.ColorRoot
