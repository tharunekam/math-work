import BinarySecondWeight
import OMAReductions.R_mo_364725_R2

/-! Sharp rigidity for stopping families of physical simplices. This uses only
the availability of a second facet in every one-vertex enlargement. -/
namespace W112.StoppingFamilies
open W112.SecondWeight
open OMA.S_mo_364725 OMA.R_mo_364725_R2

def Stopping {m : ℕ} (S : Family m) : Prop :=
  ∀ t ∈ S, ∀ j : Fin m, j ∉ t → ∃ q ∈ S, j ∈ q ∧ q ⊆ insert j t

private def marked {m : ℕ} (O : Family m) (r : Face m) : Finset (Fin m) :=
  rᶜ.filter (fun i => insert i r ∈ O)

private theorem star_occupied {m n : ℕ} (O : Family m) (r : Face m) (hr : r.card=n) :
    (O ∩ star n r).card = (marked O r).card := by
  classical
  let A := marked O r
  have e : O ∩ star n r = A.image (fun i => insert i r) := by
    ext t
    constructor
    · intro h
      obtain ⟨htO,hts⟩ := Finset.mem_inter.mp h
      obtain ⟨ht,hrt⟩ := (Finset.mem_filter.mp hts).2
      have hn : ¬ t ⊆ r := by
        intro htr
        have := Finset.card_le_card htr
        omega
      obtain ⟨i,hit,hir⟩ := Finset.not_subset.mp hn
      have hi : insert i r=t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hit hrt)
        (by rw [Finset.card_insert_of_notMem hir,hr,ht])
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hir,by rw [hi]; exact htO⟩,hi⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hir,hiO⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hiO,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hir),hr],Finset.subset_insert _ _⟩⟩
  rw [e,Finset.card_image_of_injOn]
  intro a ha b _ h
  change insert a r = insert b r at h
  have hb : a ∈ insert b r := by rw [←h];exact Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hb).resolve_right (Finset.mem_compl.mp (Finset.mem_filter.mp ha).1)

/-- A marked and an unmarked apex force a distinct two-exterior-vertex face. -/
private theorem mixed_pair {m d : ℕ} (S : Family m) (deg : ∀ s ∈ S, s.card=d+1) (stop : Stopping S)
    {r : Face m} {i j : Fin m} (hi : i ∈ marked S r)
    (hj : j ∈ rᶜ \ marked S r) :
    ∃ t ∈ S, t \ r = {i,j} := by
  classical
  obtain ⟨hir,hio⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjr,hjno⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun e => hjno (e ▸ hi)
  have hn : insert j r ∉ S :=
    fun h => hjno (Finset.mem_filter.mpr ⟨hjr,h⟩)
  have hiout := Finset.mem_compl.mp hir
  have hjout := Finset.mem_compl.mp hjr
  have hjnot : j ∉ insert i r := by simpa only [Finset.mem_insert,not_or] using And.intro hij.symm hjout
  obtain ⟨t,hto,hjt,sub⟩ := stop _ hio j hjnot
  have hit : i ∈ t := by
    by_contra h
    have sub' : t ⊆ insert j r := by
      intro x hx
      rcases Finset.mem_insert.mp (sub hx) with eq | rest
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · rcases Finset.mem_insert.mp rest with rfl | old
        · exact False.elim (h hx)
        · exact Finset.mem_insert_of_mem old
    have he : t=insert j r := Finset.eq_of_subset_of_card_le sub' (by
      have a := deg t hto
      have b := deg (insert i r) hio
      rw [Finset.card_insert_of_notMem hiout] at b
      rw [Finset.card_insert_of_notMem hjout];omega)
    exact hn (he ▸ hto)
  refine ⟨t,hto,?_⟩
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hrx⟩
    have h := sub hx
    simp only [Finset.mem_insert] at h
    tauto
  · rintro (rfl | rfl)
    · exact ⟨hit,hiout⟩
    · exact ⟨hjt,hjout⟩

private theorem initial_pair {m d : ℕ} (room : d+2≤m) (S : Family m)
    (deg : ∀ s ∈ S, s.card=d+1) (stop : Stopping S) {t : Face m} (ht : t ∈ S) :
    ∃ r : Face m, r.card=d ∧ r⊆t ∧ 2 ≤ (marked S r).card := by
  classical
  have htc := deg t ht
  have hp : 0<tᶜ.card := by rw [Finset.card_compl, Fintype.card_fin];omega
  obtain ⟨j,hj'⟩ := Finset.card_pos.mp hp
  have hj := Finset.mem_compl.mp hj'
  obtain ⟨q,hq,hjq,sub⟩ := stop _ ht j hj
  let r := q.erase j
  have hqc := deg q hq
  have hrc : r.card=d := by dsimp [r];rw [Finset.card_erase_of_mem hjq,hqc];omega
  have hrt : r ⊆ t := by
    intro x hx
    exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
  have hns : ¬ t ⊆ r := by intro h;have := Finset.card_le_card h;omega
  obtain ⟨i,hit,hir⟩ := Finset.not_subset.mp hns
  have hi : insert i r=t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hit hrt)
    (by rw [Finset.card_insert_of_notMem hir,hrc,htc])
  have mi : i ∈ marked S r :=
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hir,by rw [hi];exact ht⟩
  have mj : j ∈ marked S r :=
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (Finset.notMem_erase _ _),by
      change insert j (q.erase j) ∈ _
      rw [Finset.insert_erase hjq];exact hq⟩
  have ne : i ≠ j := fun eq => hj (eq ▸ hit)
  have sel : ({i,j} : Finset (Fin m)) ⊆ marked S r := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mi
    · exact mj
  exact ⟨r,hrc,hrt,by simpa [ne] using Finset.card_le_card sel⟩

private theorem pair_count {m d : ℕ} (S : Family m) (deg : ∀ s ∈ S, s.card=d+1) (stop : Stopping S)
    (r : Face m) (hr : r.card=d) :
    let O := S
    let A := marked O r
    let B := rᶜ \ A
    A.card*B.card ≤ (O \ star d r).card := by
  classical
  let O := S
  let A := marked O r
  let B := rᶜ \ A
  let D := Prod (↥A) (↥B)
  let f (x : D) := (mixed_pair S deg stop x.1.property x.2.property).choose
  have spec (x : D) : f x ∈ O ∧ f x \ r = {x.1.val,x.2.val} :=
    (mixed_pair S deg stop x.1.property x.2.property).choose_spec
  have cross (i : ↑A) (j : ↑B) : i.val ≠ j.val := fun eq =>
    (Finset.mem_sdiff.mp j.property).2 (eq ▸ i.property)
  have unique : Function.Injective f := by
    intro x y h
    have he : ({x.1.val,x.2.val} : Finset (Fin m)) = {y.1.val,y.2.val} := by
      rw [←(spec x).2,←(spec y).2,h]
    have h₁ : x.1.val ∈ ({y.1.val,y.2.val} : Finset (Fin m)) := by rw [←he];exact Finset.mem_insert_self _ _
    have h₂ : x.2.val ∈ ({y.1.val,y.2.val} : Finset (Fin m)) := by rw [←he];simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (Subtype.ext (h₁.resolve_right (cross x.1 y.2)))
      (Subtype.ext (h₂.resolve_left (cross y.1 x.2).symm))
  let T := (Finset.univ : Finset D).image f
  have cardT : T.card=A.card*B.card := by
    change (Finset.univ.image f).card = _
    rw [Finset.card_image_of_injective _ unique]
    simp [D]
  have two (x : D) : (f x \ r).card=2 := by rw [(spec x).2];simp [cross x.1 x.2]
  have sub : T ⊆ O \ star d r := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_sdiff.mpr ⟨(spec x).1,?_⟩
    intro h
    obtain ⟨hc,hs⟩ := (Finset.mem_filter.mp h).2
    have cnt := two x
    rw [Finset.card_sdiff_of_subset hs,hc,hr] at cnt
    omega
  change A.card * B.card ≤ (O \ star d r).card
  rw [←cardT]
  exact Finset.card_le_card sub

private theorem whole_star_at {m d : ℕ} (S : Family m)
    (deg : ∀ s ∈ S, s.card=d+1) (stop : Stopping S) (room : d+2≤m)
    (few : S.card < 2*(m-(d+1))) {t : Face m} (ht : t ∈ S) :
    ∃ r : Face m, r.card=d ∧ r⊆t ∧ star d r ⊆ S := by
  classical
  obtain ⟨r,hr,rt,two⟩ := initial_pair room S deg stop ht
  let A := marked S r
  let B := rᶜ \ A
  have subA : A⊆rᶜ := Finset.filter_subset _ _
  have total : B.card+A.card=m-d := by
    change (rᶜ \ A).card+A.card=m-d
    rw [Finset.card_sdiff_of_subset subA,Finset.card_compl,Fintype.card_fin,hr]
    have := Finset.card_le_card subA
    rw [Finset.card_compl,Fintype.card_fin,hr] at this
    omega
  have occ : (S ∩ star d r).card=A.card := star_occupied S r hr
  have bound := pair_count S deg stop r hr
  change A.card*B.card ≤ (S \ star d r).card at bound
  have sum := Finset.card_sdiff_add_card_inter S (star d r)
  rw [occ] at sum
  change 2≤A.card at two
  have zero : B.card=0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le two
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 1≤B.card by omega)
    have low : 2*(m-(d+1)) ≤ A.card + A.card*B.card := by
      have eq : m-(d+1)=a+b+2 := by omega
      rw [eq,ha,hb]
      nlinarith
    omega
  have full : S ∩ star d r = star d r :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
      rw [occ,W112.BinarySecondWeight.card_star r hr]; omega)
  exact ⟨r,hr,rt,fun s h => (Finset.mem_inter.mp (full ▸ h)).1⟩

/-- A nonempty uniform stopping family of cardinality below the second
stopping weight is precisely one complete physical star. -/
theorem star_of_small {m d : ℕ} (S : Family m) (deg : ∀ s ∈ S, s.card=d+1)
    (stop : Stopping S) (room : d+2≤m) (hn : S.Nonempty)
    (few : S.card<2*(m-(d+1))) : ∃ r : Face m, r.card=d ∧ S=star d r := by
  classical
  obtain ⟨t,ht⟩ := hn
  obtain ⟨r,hr,_,sub⟩ := whole_star_at S deg stop room few ht
  refine ⟨r,hr,Finset.Subset.antisymm ?_ sub⟩
  intro t ht
  obtain ⟨s,hs,st,sub'⟩ := whole_star_at S deg stop room few ht
  by_cases eq : s=r
  · subst s
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,deg t ht,st⟩
  have shared : (star d r ∩ star d s).card≤1 := by
    by_cases exists_ : (star d r ∩ star d s).Nonempty
    · obtain ⟨q,hq⟩ := exists_
      have union_eq (z : Face m) (hz : z ∈ star d r ∩ star d s) : r ∪ s = z := by
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
        exact W112.BinarySecondWeight.union_eq_common hr hs (Ne.symm eq)
          (Finset.mem_filter.mp a).2.1 (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp b).2.2
      have inc : star d r ∩ star d s ⊆ {q} := fun z hz =>
        Finset.mem_singleton.mpr ((union_eq z hz).symm.trans (union_eq q hq))
      simpa only [Finset.card_singleton] using Finset.card_le_card inc
    · rw [Finset.not_nonempty_iff_eq_empty.mp exists_]
      decide
  have sum := Finset.card_union_add_card_inter (star d r) (star d s)
  have cap := Finset.card_le_card (Finset.union_subset sub sub')
  rw [W112.BinarySecondWeight.card_star r hr,W112.BinarySecondWeight.card_star s hs] at sum
  omega

def missing {m : ℕ} (X : Family m) (p : ℕ) : Family m :=
  Finset.univ.filter (fun e : Face m => e.card=p ∧ e∉X)

private theorem missing_stops {m n d : ℕ} {Y : Family m} (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y) (size : d+1≤n)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False) :
    Stopping (missing Y (d+1)) := by
  classical
  intro t ht j jt
  obtain ⟨dt,miss⟩ := (Finset.mem_filter.mp ht).2
  by_contra none
  have other (x : Fin m) (xt : x∈t) : (insert j t).erase x ∈ Y := by
    by_contra absent
    apply none
    let q := (insert j t).erase x
    have xjt : x∈insert j t := Finset.mem_insert_of_mem xt
    have dq : q.card=d+1 := by
      dsimp [q]
      rw [Finset.card_erase_of_mem xjt,Finset.card_insert_of_notMem jt,dt]
      omega
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dq,absent⟩,
      Finset.mem_erase.mpr ⟨fun eq => jt (eq ▸ xt),Finset.mem_insert_self _ _⟩,
      Finset.erase_subset _ _⟩
  obtain ⟨strict,_,_,complex,dim,acyclic,_⟩ :=
    expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) miss jt (by omega) other
  exact maximal _ strict complex dim acyclic

/-- Every missing positive-dimensional layer of a maximal acyclic extension
has at least twice its ambient codimension many missing physical faces. -/
theorem missing_count_of_maximal {m n d : ℕ} {Y : Family m} (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y) (pos : 1≤d) (size : d+1≤n)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (absent : (missing Y (d+1)).Nonempty) : 2*(m-(d+1)) ≤ (missing Y (d+1)).card := by
  classical
  obtain ⟨top,_,sz⟩ := hd.1
  have dim : n+1 ≤ m := by simpa [sz] using Finset.card_le_univ top
  by_contra! few
  obtain ⟨r,dr,shape⟩ := star_of_small (missing Y (d+1))
    (fun _ h => (Finset.mem_filter.mp h).2.1) (missing_stops hY hd ha size maximal)
    (by omega) absent few
  have off_present (g : Face m) (dg : g.card=d) (ne : g≠r) : g∈Y := by
    have notsub : ¬r⊆g := fun h => ne (Finset.eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨x,xr,xg⟩ := Finset.not_subset.mp notsub
    have outside : 1<gᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dg];omega
    obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp outside
    obtain ⟨v,vg,vx⟩ : ∃ v : Fin m, v∉g ∧ v≠x := by
      by_cases eq : u=x
      · exact ⟨v,Finset.mem_compl.mp hv,fun h => uv (eq.trans h.symm)⟩
      · exact ⟨u,Finset.mem_compl.mp hu,eq⟩
    have ext : insert v g ∈ Y := by
      by_contra h
      have miss : insert v g ∈ missing Y (d+1) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem vg,dg],h⟩
      rw [shape] at miss
      have hit := (Finset.mem_filter.mp miss).2.2 xr
      exact (Finset.mem_insert.mp hit).elim (Ne.symm vx) xg
    exact hY.2 _ ext _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _)
  have center : r∈Y := by
    by_contra miss
    have outside : 0<rᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dr];omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp outside
    have ur := Finset.mem_compl.mp hu
    have all_other (v : Fin m) (vr : v∈r) : (insert u r).erase v ∈ Y := by
      apply off_present
      · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem vr),Finset.card_insert_of_notMem ur,dr]
        omega
      · intro eq
        have h : u∈(insert u r).erase v := Finset.mem_erase.mpr
          ⟨fun uv => ur (uv ▸ vr),Finset.mem_insert_self _ _⟩
        exact ur (eq ▸ h)
    obtain ⟨strict,_,_,complex,dim',acyclic,_⟩ :=
      expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) miss ur (by omega) all_other
    exact maximal _ strict complex dim' acyclic
  have lower (g : Face m) (dg : g.card=d+1-1) : g ∈ Y := by
    by_cases eq : g=r
    · exact eq ▸ center
    · exact off_present g (by omega) eq
  obtain ⟨u,ur,yes⟩ := no_missing_star (n:=d+1) (by omega) ha lower (r:=r) (by omega) (by omega)
  have star_mem : insert u r ∈ star d r := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem ur,dr],Finset.subset_insert _ _⟩
  rw [←shape] at star_mem
  exact (Finset.mem_filter.mp star_mem).2.2 yes

/-- A small layer in an arbitrary initial complex can be filled on the
original vertices while preserving dimension and integral acyclicity. -/
theorem extend_layer_of_few_missing {m n d : ℕ} {X : Family m} (hX : IsComplex X)
    (hd : HasDim X n) (ha : Acyclic X) (pos : 1≤d) (size : d+1≤n)
    (few : (missing X (d+1)).card<2*(m-(d+1))) :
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
  have bad : (missing Y (d+1)).Nonempty :=
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩⟩
  have inc : missing Y (d+1) ⊆ missing X (d+1) := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  have bound := (missing_count_of_maximal hY dy ay pos size maximal bad).trans (Finset.card_le_card inc)
  omega

end W112.StoppingFamilies
