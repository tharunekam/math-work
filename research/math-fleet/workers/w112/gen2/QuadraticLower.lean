import QuantitativeLower

/-! Two-vertex cofaces of a missing codimension-two face in a maximal extension
force a quadratic number of bad physical top cofaces. -/
namespace W112.QuadraticLower

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.LocalCompletion W112.Quantitative

variable {m n : ℕ}

private theorem bad_monotone {X Y : Family m} (sub : X ⊆ Y) :
    badCofaces Y n ⊆ badCofaces X n := by
  intro t ht
  obtain ⟨_,dt,big⟩ := Finset.mem_filter.mp ht
  have inc : absent Y n t ⊆ absent X n t := by
    intro r hr
    obtain ⟨dr,miss,rt⟩ := mem_absent.mp hr
    exact mem_absent.mpr ⟨dr,fun old => miss (sub old),rt⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,big.trans (Finset.card_le_card inc)⟩

/-- Every two-exterior-vertex top coface of a missing codimension-two face
is bad in a maximal extension. -/
theorem all_exterior_pairs_bad {Y : Family m} (hn : 2≤n) (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    {e : Face m} (de : e.card=n-1) (missing : e ∉ Y)
    {q : Face m} (hq : q ∈ eᶜ.powersetCard 2) : e ∪ q ∈ badCofaces Y n := by
  classical
  obtain ⟨exterior,size⟩ := Finset.mem_powersetCard.mp hq
  obtain ⟨u,v,uv,rfl⟩ := Finset.card_eq_two.mp size
  have eu : u ∉ e := Finset.mem_compl.mp (exterior (Finset.mem_insert_self _ _))
  have ev : v ∉ e := Finset.mem_compl.mp (exterior (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have off : v ∉ insert u e := fun h => (Finset.mem_insert.mp h).elim uv.symm ev
  have hit := all_enlargements_bad hn hY hd ha maximal de missing eu
  have mem : insert v (insert u e) ∈ (insert u e)ᶜ.image (fun b => insert b (insert u e)) :=
    Finset.mem_image.mpr ⟨v,Finset.mem_compl.mpr off,rfl⟩
  have eq : e ∪ {u,v}=insert v (insert u e) := by
    ext y
    simp [or_left_comm,or_comm,or_assoc]
  rw [eq]
  exact hit mem

/-- Absence of a complete family of bad two-vertex enlargements suffices to
complete the next lower skeleton on the original vertices. -/
theorem extend_lower_of_no_bad_pair_star {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (escape : ∀ e : Face m, e.card=n-1 → e ∉ X → ∃ q ∈ eᶜ.powersetCard 2, e ∪ q ∉ badCofaces X n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n-1 → e ∈ Y := by
  classical
  let S := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image S Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dimY,acY⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (hs : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp hs).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (best Z hz)
  refine ⟨Y,grow,hY,dimY,acY,?_⟩
  intro e de
  by_contra miss
  obtain ⟨q,hq,free⟩ := escape e de (fun old => miss (grow old))
  exact free (bad_monotone grow (all_exterior_pairs_bad hn hY dimY acY maximal de miss hq))

/-- Fewer than binom(m−n+1,2) bad top cofaces suffice for the complete
(n−2)-skeleton conclusion, in the registered dimension and coefficient ring. -/
theorem extend_lower_of_binomial_bound {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (few : (badCofaces X n).card < (m-n+1).choose 2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n-1 → e ∈ Y := by
  classical
  apply extend_lower_of_no_bad_pair_star hn hX hd ha
  intro e de _
  by_contra! allBad
  let Q := eᶜ.powersetCard 2
  have recover (q : Face m) (hq : q ∈ Q) : (e ∪ q) \ e=q := by
    ext v
    constructor
    · intro hv
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hv
      exact (Finset.mem_union.mp inside).resolve_left out
    · intro hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv,Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hq).1 hv)⟩
  have inj : Set.InjOn (fun q : Face m => e ∪ q) (Q : Set (Face m)) := by
    intro a ha b hb same
    have eq := congrArg (fun s : Face m => s \ e) same
    simpa only [recover a ha,recover b hb] using eq
  have count : Q.card ≤ (badCofaces X n).card :=
    Finset.card_le_card_of_injOn (fun q : Face m => e ∪ q) allBad inj
  obtain ⟨t,_,dt⟩ := hd.1
  have room : n+1 ≤ m := by simpa [dt] using Finset.card_le_univ t
  have extCount : eᶜ.card=m-n+1 := by rw [Finset.card_compl,Fintype.card_fin,de]; omega
  have qCount : Q.card=(m-n+1).choose 2 := by
    change (eᶜ.powersetCard 2).card=(m-n+1).choose 2
    rw [Finset.card_powersetCard,extCount]
  omega

/-- A missing (n−1)-element face with only bad two-vertex enlargements forces
one distinct missing ridge per exterior singleton and per exterior pair.
The bound concerns the original complex itself. -/
theorem missing_ridge_bound_of_bad_pair_star {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) {e : Face m} (de : e.card=n-1) (missing : e ∉ X)
    (allBad : ∀ q ∈ eᶜ.powersetCard 2, e ∪ q ∈ badCofaces X n) :
    (m-n+2).choose 2 ≤ (Finset.univ.filter (fun r : Face m => r.card=n ∧ r ∉ X)).card := by
  classical
  let M := Finset.univ.filter (fun r : Face m => r.card=n ∧ r ∉ X)
  let A := eᶜ.powersetCard 1
  let B := eᶜ.powersetCard 2
  let outer := M.image (fun r : Face m => r \ e)
  have single (q : Face m) (hq : q ∈ A) : q ∈ outer := by
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp size
    have off := Finset.mem_compl.mp (sub (Finset.mem_singleton_self _))
    have ru : insert u e ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Finset.card_insert_of_notMem off,de]; omega,
      fun h => missing (hX.2 _ h e (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))⟩
    refine Finset.mem_image.mpr ⟨insert u e,ru,?_⟩
    ext z
    by_cases eq : z=u
    · subst z
      simp [off]
    · simp [eq]
  have pair (q : Face m) (hq : q ∈ B) : q ∈ outer := by
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp size
    have eu : u ∉ e := Finset.mem_compl.mp (sub (Finset.mem_insert_self _ _))
    have ev : v ∉ e := Finset.mem_compl.mp (sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let t := e ∪ {u,v}
    have big : 3 ≤ (absent X n t).card := (Finset.mem_filter.mp (allBad _ hq)).2.2
    let ru := insert u e
    let rv := insert v e
    have cap : ({ru,rv} : Family m).card ≤ 2 := by by_cases eq : ru=rv <;> simp [eq]
    have notsub : ¬absent X n t ⊆ {ru,rv} := by
      intro contained
      have bound := Finset.card_le_card contained
      omega
    obtain ⟨r,hr,new_⟩ := Finset.not_subset.mp notsub
    obtain ⟨dr,miss,rt⟩ := mem_absent.mp hr
    have iu : u ∈ r := by
      by_contra out
      have subr : r ⊆ rv := by
        intro z hz
        rcases Finset.mem_union.mp (rt hz) with ze | zuv
        · exact Finset.mem_insert_of_mem ze
        · have zv := (Finset.mem_insert.mp zuv).resolve_left (fun eq => out (eq ▸ hz))
          exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp zv))
      have eq : r=rv := Finset.eq_of_subset_of_card_le subr (by
        change (insert v e).card≤r.card
        rw [Finset.card_insert_of_notMem ev,dr,de]; omega)
      exact new_ (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have iv : v ∈ r := by
      by_contra out
      have subr : r ⊆ ru := by
        intro z hz
        rcases Finset.mem_union.mp (rt hz) with ze | zuv
        · exact Finset.mem_insert_of_mem ze
        · have zeq := (Finset.mem_insert.mp zuv).resolve_right
            (fun h => out ((Finset.mem_singleton.mp h) ▸ hz))
          exact Finset.mem_insert.mpr (Or.inl zeq)
      have eq : r=ru := Finset.eq_of_subset_of_card_le subr (by
        change (insert u e).card≤r.card
        rw [Finset.card_insert_of_notMem eu,dr,de]; omega)
      exact new_ (eq ▸ Finset.mem_insert_self _ _)
    refine Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dr,miss⟩,?_⟩
    ext z
    constructor
    · intro h
      obtain ⟨zr,ne⟩ := Finset.mem_sdiff.mp h
      exact (Finset.mem_union.mp (rt zr)).resolve_left ne
    · intro h
      rcases Finset.mem_insert.mp h with eq | singleton
      · subst z
        exact Finset.mem_sdiff.mpr ⟨iu,eu⟩
      · have eq := Finset.mem_singleton.mp singleton
        subst z
        exact Finset.mem_sdiff.mpr ⟨iv,ev⟩
  have coverage : A ∪ B ⊆ outer := fun q h => (Finset.mem_union.mp h).elim (single q) (pair q)
  have disjoint : Disjoint A B := Finset.disjoint_left.mpr (fun q ha hb => by
    have one := (Finset.mem_powersetCard.mp ha).2
    have two := (Finset.mem_powersetCard.mp hb).2
    omega)
  have cap := (Finset.card_le_card coverage).trans (show outer.card≤M.card from Finset.card_image_le)
  rw [Finset.card_union_of_disjoint disjoint] at cap
  obtain ⟨t,_,dt⟩ := hd.1
  have room : n+1 ≤ m := by simpa [dt] using Finset.card_le_univ t
  have exterior : eᶜ.card=m-n+1 := by rw [Finset.card_compl,Fintype.card_fin,de]; omega
  change (m-n+2).choose 2 ≤ M.card
  calc
    _ = (m-n+1).choose 1+(m-n+1).choose 2 := Nat.choose_succ_succ _ _
    _ = A.card+B.card := by simp only [A,B,Finset.card_powersetCard,exterior]
    _ ≤ _ := cap

/-- The lower-skeleton extension in R2.H1 is automatic whenever the number
of missing ridges is strictly below binom(m−n+2,2). -/
theorem extend_lower_of_missing_ridge_count {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ac : Acyclic X)
    (few : (Finset.univ.filter (fun r : Face m => r.card=n ∧ r ∉ X)).card < (m-n+2).choose 2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n-1 → e ∈ Y := by
  classical
  apply extend_lower_of_no_bad_pair_star hn hX hd ac
  intro e de missing
  by_contra! allBad
  exact (Nat.not_le_of_gt few) (missing_ridge_bound_of_bad_pair_star hn hX hd de missing allBad)

end W112.QuadraticLower
