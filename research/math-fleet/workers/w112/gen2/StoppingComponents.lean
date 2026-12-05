import StoppingFamilies

/-! Completion from separated small groups of missing faces, with arbitrary
total number of missing faces. Adjacency means sharing a codimension-one face. -/
namespace W112.StoppingComponents
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

def Isolated {m : ℕ} (C X : Family m) (p : ℕ) : Prop :=
  C ⊆ missing X p ∧ ∀ e ∈ C, ∀ t ∈ missing X p, (e ∪ t).card ≤ p+1 → t∈C

def SmallComponents {m : ℕ} (X : Family m) (p : ℕ) : Prop :=
  ∀ e ∈ missing X p, ∃ C : Family m, e∈C ∧ Isolated C X p ∧ C.card < 2*(m-p)

/-- The signed boundary of a physical face with a complete boundary in the
complex cannot involve a ridge having no coface in the complex. -/
private theorem local_filler {m d : ℕ} {Y : Family m} (pos : 1≤d)
    (ac : Acyclic Y) {r : Face m} (dr : r.card=d) {u : Fin m} (ur : u∉r)
    (facets : ∀ s : Face m, s ⊆ insert u r → s.card=d → s∈Y) :
    ∃ v : Fin m, v∉r ∧ insert v r∈Y := by
  classical
  let t := insert u r
  let b (s : Face m) : ℤ := if t=s then 1 else 0
  have dt : t.card=d+1 := by change (insert u r).card=_;rw [Finset.card_insert_of_notMem ur,dr]
  have chain : IsChain Y (d-1) (bd b) := by
    intro s hs
    obtain ⟨sub,sz⟩ := bd_unit_support hs
    exact ⟨facets s sub (by omega),by omega⟩
  obtain ⟨c,hc,fill⟩ := ac (d-1) _ chain (bd_bd b)
  by_contra none
  have zero : bd c r=0 := by
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    have off := (Finset.mem_sdiff.mp hv).2
    have no : c (insert v r)=0 := by
      by_contra ne
      exact none ⟨v,off,(hc _ ne).1⟩
    rw [no,mul_zero]
  have coef := fill r
  rw [zero] at coef
  have sign : sgn (insert u r) u=0 := by
    simpa [b,t,bd_unit_insert r ur] using coef.symm
  have sq := sgn_square (insert u r) u
  rw [sign] at sq
  norm_num at sq

/-- Maximality excludes every isolated deficient group smaller than the
second stopping weight, independently of all other missing faces. -/
theorem isolated_count_of_maximal {m n d : ℕ} {Y C : Family m} (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y) (pos : 1≤d) (size : d+1≤n)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (isolated : Isolated C Y (d+1)) (occupied : C.Nonempty) : 2*(m-(d+1)) ≤ C.card := by
  classical
  obtain ⟨top,_,htop⟩ := hd.1
  have dim : n+1≤ m := by simpa [htop] using Finset.card_le_univ top
  obtain ⟨members,neighbors⟩ := isolated
  have degrees (e : Face m) (he : e∈C) : e.card=d+1 := (Finset.mem_filter.mp (members he)).2.1
  have stop : Stopping C := by
    intro t ht j off
    obtain ⟨q,hq,jq,sub⟩ := W112.StoppingFamilies.missing_stops hY hd ha size maximal t (members ht) j off
    have cap := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j t) sub)
    rw [Finset.card_insert_of_notMem off,degrees t ht] at cap
    exact ⟨q,neighbors t ht q hq cap,jq,sub⟩
  by_contra! few
  obtain ⟨r,dr,shape⟩ := star_of_small C degrees stop (by omega) occupied few
  have full (u : Fin m) (ur : u∉r) : insert u r∈C := by
    rw [shape]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem ur,dr],
      Finset.subset_insert _ _⟩
  have out : 0<rᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dr];omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp out
  have ur := Finset.mem_compl.mp hu
  let t := insert u r
  have dt : t.card=d+1 := by change (insert u r).card=_;rw [Finset.card_insert_of_notMem ur,dr]
  have next : 0<tᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dt];omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp next
  have vt := Finset.mem_compl.mp hv
  have other (g : Face m) (gt : g⊆t) (dg : g.card=d) (ne : g≠r) : g∈Y := by
    have ng : ¬r⊆g := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨x,xr,xg⟩ := Finset.not_subset.mp ng
    have vg : v∉g := fun h => vt (gt h)
    have yes : insert v g∈Y := by
      by_contra no
      have absent : insert v g∈missing Y (d+1) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem vg,dg],no⟩
      have inc : t ∪ insert v g ⊆ insert v t := Finset.union_subset
        (Finset.subset_insert _ _) (Finset.insert_subset (Finset.mem_insert_self _ _) (gt.trans (Finset.subset_insert _ _)))
      have bound := Finset.card_le_card inc
      rw [Finset.card_insert_of_notMem vt,dt] at bound
      have hit := neighbors t (full u ur) _ absent bound
      rw [shape] at hit
      have hx := (Finset.mem_filter.mp hit).2.2 xr
      exact (Finset.mem_insert.mp hx).elim (fun eq => vt (eq ▸ (Finset.mem_insert_of_mem xr : x∈t))) xg
    exact hY.2 _ yes _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _)
  have present : r∈Y := by
    by_contra no
    have sides (x : Fin m) (xr : x∈r) : (insert u r).erase x ∈ Y := by
      apply other _ (Finset.erase_subset _ _)
      · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem xr),Finset.card_insert_of_notMem ur,dr]
        omega
      · intro eq
        have hit : u∈(insert u r).erase x := Finset.mem_erase.mpr
          ⟨fun ux => ur (ux ▸ xr),Finset.mem_insert_self _ _⟩
        exact ur (eq ▸ hit)
    obtain ⟨strict,_,_,complex,dimension,acyclic,_⟩ :=
      expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) no ur (by omega) sides
    exact maximal _ strict complex dimension acyclic
  have facets (g : Face m) (gt : g⊆t) (dg : g.card=d) : g∈Y := by
    by_cases eq : g=r
    · exact eq ▸ present
    · exact other g gt dg eq
  obtain ⟨w,wr,yes⟩ := local_filler pos ha dr ur facets
  exact (Finset.mem_filter.mp (members (full w wr))).2.2 yes

/-- Arbitrarily many separated small clusters of missing faces can be
completed simultaneously without adding any vertex or changing dimension. -/
theorem extend_layer_of_small_components {m n d : ℕ} {X : Family m} (hX : IsComplex X)
    (hd : HasDim X n) (ha : Acyclic X) (pos : 1≤d) (size : d+1≤n)
    (small : SmallComponents X (d+1)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=d+1 → e∈Y := by
  classical
  let F := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra miss
  have current : e∈missing Y (d+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have inc : missing Y (d+1) ⊆ missing X (d+1) := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  obtain ⟨C,ec,closed,few⟩ := small e (inc current)
  let D := C ∩ missing Y (d+1)
  have keep : Isolated D Y (d+1) := by
    refine ⟨Finset.inter_subset_right,?_⟩
    intro f hf q hq near
    exact Finset.mem_inter.mpr ⟨closed.2 f (Finset.mem_inter.mp hf).1 q (inc hq) near,hq⟩
  have bound := isolated_count_of_maximal hY dy ay pos size maximal keep
    ⟨e,Finset.mem_inter.mpr ⟨ec,current⟩⟩
  have cap : D.card≤C.card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- The original extension conclusion under a componentwise deficit bound,
with no global upper bound on the number of missing ridges or bad cofaces. -/
theorem registered_extension_of_small_components {m n : ℕ} {X : Family m}
    (hn : 2≤n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (small : SmallComponents X n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n → e∈Y := by
  have shift : n-1+1=n := by omega
  have result := extend_layer_of_small_components (d:=n-1) hX hd ha (by omega) (by omega)
  rw [shift] at result
  exact result small

end W112.StoppingComponents
