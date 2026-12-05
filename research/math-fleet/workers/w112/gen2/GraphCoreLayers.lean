import GraphCore

/-! A codimension-two core condition on one initial layer propagates down
the actual missing-face clusters, yielding completion on the original mesh. -/
namespace W112.GraphCoreLayers
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

def Blocks {m : ℕ} (X : Family m) (p : ℕ) : Prop :=
  ∀ e∈missing X p, ∃ C : Family m, e∈C ∧
    W112.StoppingComponents.Isolated C X p ∧ ∃ F : Face m, F.card+2=p ∧ ∀ s∈C, F⊆s

/-- All one-vertex enlargements of a missing face sit in the same original
cluster. Neighboring missing faces share an enlargement, so a core on the
upper layer induces a core on every lower component. -/
theorem descend {m q : ℕ} {X : Family m} (hq : 2 ≤ q) (room : q+2 ≤ m)
    (cx : IsComplex X) (upper : Blocks X (q+1)) : Blocks X q := by
  classical
  have liftFace (f : Face m) (hf : f∈missing X q) (w : Fin m) (wf : w∉f) :
      insert w f∈missing X (q+1) := by
    obtain ⟨df,absent⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem wf,df],?_⟩
    intro yes
    exact absent (cx.2 _ yes _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  intro e he
  have de := (Finset.mem_filter.mp he).2.1
  have outside : 0<eᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,de];omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp outside
  have ae := Finset.mem_compl.mp ha
  obtain ⟨C,seed,isol,F,df,core⟩ := upper (insert a e) (liftFace e he a ae)
  let D := (missing X q).filter (fun f => ∀ v : Fin m, v∉f → insert v f∈C)
  have saturate (f z : Face m) (hf : f∈missing X q) (hz : z∈C) (fz : f⊆z) :
      ∀ v : Fin m, v∉f → insert v f∈C := by
    intro v vf
    have sz := (Finset.mem_filter.mp (isol.1 hz)).2.1
    have inc : z ∪ insert v f ⊆ insert v z := Finset.union_subset (Finset.subset_insert _ _)
      (Finset.insert_subset (Finset.mem_insert_self _ _) (fz.trans (Finset.subset_insert _ _)))
    have count := (Finset.card_le_card inc).trans (Finset.card_insert_le v z)
    exact isol.2 z hz (insert v f) (liftFace f hf v vf) (by omega)
  have inD : e∈D := Finset.mem_filter.mpr ⟨he,saturate e _ he seed (Finset.subset_insert _ _)⟩
  have closed : W112.StoppingComponents.Isolated D X q := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro f hf t ht near
    obtain ⟨hf0,lifts⟩ := Finset.mem_filter.mp hf
    have df0 := (Finset.mem_filter.mp hf0).2.1
    have dt := (Finset.mem_filter.mp ht).2.1
    by_cases sub : t⊆f
    · have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      simpa only [eq] using hf
    · obtain ⟨x,xt,xf⟩ := Finset.not_subset.mp sub
      have contained : insert x f ⊆ f ∪ t := Finset.insert_subset
        (Finset.mem_union_right _ xt) Finset.subset_union_left
      have eq : insert x f=f ∪ t := Finset.eq_of_subset_of_card_le contained (by
        rw [Finset.card_insert_of_notMem xf,df0]
        exact near)
      have incl : t⊆insert x f := eq ▸ Finset.subset_union_right
      exact Finset.mem_filter.mpr ⟨ht,saturate t _ ht (lifts x xf) incl⟩
  have shared (f : Face m) (hf : f∈D) : F⊆f := by
    obtain ⟨hf0,lifts⟩ := Finset.mem_filter.mp hf
    have size := (Finset.mem_filter.mp hf0).2.1
    intro x hx
    by_contra xf
    have out : 0<(insert x f)ᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_insert_of_notMem xf,size]
      omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp out
    have off := Finset.mem_compl.mp hv
    have vf : v∉f := fun h => off (Finset.mem_insert_of_mem h)
    have vx : v≠x := fun eq => off (eq ▸ Finset.mem_insert_self x f)
    have inside := core _ (lifts v vf) hx
    exact vx ((Finset.mem_insert.mp inside).resolve_right xf).symm
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<F.card by omega)
  exact ⟨D,inD,closed,F.erase x,by rw [Finset.card_erase_of_mem hx];omega,
    fun f hf => (Finset.erase_subset _ _).trans (shared f hf)⟩

end W112.GraphCoreLayers
