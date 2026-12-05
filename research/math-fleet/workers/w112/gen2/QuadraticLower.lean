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
    (escape : ∀ e : Face m, e.card=n-1 → ∃ q ∈ eᶜ.powersetCard 2, e ∪ q ∉ badCofaces X n) :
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
  obtain ⟨q,hq,free⟩ := escape e de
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
  intro e de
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

end W112.QuadraticLower
