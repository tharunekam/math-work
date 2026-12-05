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


private theorem complete_step {m n p : ℕ} {X Y : Family m}
    (hp : 2 ≤ p) (pn : p≤n) (grow : X⊆Y) (hY : IsComplex Y) (dy : HasDim Y n) (ay : Acyclic Y)
    (maximal : ∀ Z : Family m,Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (blocks : Blocks X p) (lower : ∀ s : Face m,s.card=p-1 → s∈Y)
    (e : Face m) (de : e.card=p) : e∈Y := by
  classical
  by_contra miss
  have current : e∈missing Y p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have inc : missing Y p ⊆ missing X p := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  obtain ⟨C,ec,closed,Fcore,dcore,core⟩ := blocks e (inc current)
  let D := C ∩ missing Y p
  have keep : W112.StoppingComponents.Isolated D Y p := by
    refine ⟨Finset.inter_subset_right,?_⟩
    intro f hf q hq near
    exact Finset.mem_inter.mpr ⟨closed.2 f (Finset.mem_inter.mp hf).1 q (inc hq) near,hq⟩
  have shift : p-1+1=p := by omega
  have allstop : Stopping (missing Y p) := by
    have result := W112.StoppingFamilies.missing_stops (d:=p-1) hY dy ay (by omega) maximal
    rwa [shift] at result
  have stop : Stopping D := by
    intro t ht j off
    obtain ⟨q,hq,jq,sub⟩ := allstop t (keep.1 ht) j off
    have cap := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j t) sub)
    rw [Finset.card_insert_of_notMem off,(Finset.mem_filter.mp (keep.1 ht)).2.1] at cap
    exact ⟨q,keep.2 t ht q hq cap,jq,sub⟩
  have ne : D.Nonempty := ⟨e,Finset.mem_inter.mpr ⟨ec,current⟩⟩
  have complete (s : Face m) (ds : s.card=p-1) := lower s ds
  exact W112.GraphCore.no_rank_two_core hp ay complete keep.1 stop ne dcore
    (fun s hs => core s (Finset.mem_inter.mp hs).1)


/-- One initial target-layer condition suffices for the complete skeleton on
the original vertex set. In particular p=n is the registered conclusion and
p=n-1 is the first hard reduction, without an initial complete lower layer. -/
theorem extend_target_layer {m n p : ℕ} {X : Family m} (hp : 2 ≤ p) (pn : p≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (vertices : ∀ v : Fin m, {v}∈X) (target : Blocks X p) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=p → e∈Y := by
  classical
  obtain ⟨top,_,dtop⟩ := hd.1
  have dim : n+1≤ m := by simpa [dtop] using Finset.card_le_univ top
  have ancestors (k : ℕ) : ∀ q : ℕ, p-q=k → 2≤q → q≤p → Blocks X q := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q diff low high
      by_cases eq : q=p
      · simpa only [eq] using target
      · have next := ih (p-(q+1)) (by omega) (q+1) rfl (by omega) (by omega)
        exact descend low (by omega) hX next
  let F := Finset.univ.filter (fun Y : Family m => X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  have complete (q : ℕ) : 1≤q → q≤p → ∀ e : Face m, e.card=q → e∈Y := by
    induction q with
    | zero => omega
    | succ j ih =>
      intro pos bound e de
      by_cases singleton : j=0
      · obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show e.card=1 by omega)
        exact eq ▸ grow (vertices v)
      · have low : 2≤j+1 := by omega
        have prev (s : Face m) (ds : s.card=j+1-1) : s∈Y := ih (by omega) (by omega) s (by omega)
        exact complete_step low (by omega) grow hY dy ay maximal
          (ancestors (p-(j+1)) (j+1) rfl low bound) prev e de
  exact ⟨Y,grow,hY,dy,ay,complete p (by omega) (by omega)⟩

end W112.GraphCoreLayers
