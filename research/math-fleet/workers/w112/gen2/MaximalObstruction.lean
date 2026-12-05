import QuantitativeLower
import OddCofaceCount

/-! An incomplete maximal acyclic extension forces a nonempty binary coboundary
supported entirely on the original bad top cofaces. -/
namespace W112.MaximalObstruction

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.LocalCompletion W112.Quantitative

variable {m n : ℕ}

/-- The binary coboundary of the singleton ridge is exactly its physical star. -/
theorem odd_singleton_star (r : Face m) (dr : r.card=n) :
    W112.oddCofaces n {r}=rᶜ.image (fun v => insert v r) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨_,size,odd⟩ := Finset.mem_filter.mp ht
    have sub : r ⊆ t := by
      by_contra miss
      change (({r} : Family m).filter (fun q => q ⊆ t)).card%2=1 at odd
      rw [Finset.filter_singleton,if_neg miss] at odd
      contradiction
    have room : 0<(t \ r).card := by rw [Finset.card_sdiff_of_subset sub,size,dr]; omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp room
    obtain ⟨vt,off⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_image.mpr ⟨v,Finset.mem_compl.mpr off,?_⟩
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset vt sub)
    rw [Finset.card_insert_of_notMem off,dr,size]
  · intro ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hv),dr]
    · change (({r} : Family m).filter (fun q => q ⊆ insert v r)).card%2=1
      rw [Finset.filter_singleton,if_pos (Finset.subset_insert v r)]
      rfl

private theorem maximal_no_single {Y : Family m} (hn : 2≤n)
    (hY : IsComplex Y) (hd : HasDim Y n) (ac : Acyclic Y)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (t : Face m) (dt : t.card=n+1) : (absent Y n t).card≠1 := by
  classical
  intro one
  obtain ⟨r,eq⟩ := Finset.card_eq_one.mp one
  have hr : r ∈ absent Y n t := eq ▸ Finset.mem_singleton_self r
  obtain ⟨dr,missing,sub⟩ := mem_absent.mp hr
  have room : 0<(t \ r).card := by rw [Finset.card_sdiff_of_subset sub,dt,dr]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp room
  obtain ⟨vt,off⟩ := Finset.mem_sdiff.mp hv
  have other (q : Face m) (qs : q ⊆ insert v r) (dq : q.card=n) (ne : q≠r) : q ∈ Y := by
    by_contra no
    have hq : q ∈ absent Y n t := mem_absent.mpr ⟨dq,no,qs.trans (Finset.insert_subset vt sub)⟩
    exact ne (Finset.mem_singleton.mp (eq ▸ hq))
  obtain ⟨larger,cz,dz,az,_,_⟩ := expand_missing_ridge hY hd ac hn dr missing off other
  exact maximal _ larger cz dz az

/-- A complex with no acyclic completion exposes a nonzero odd-coface family
on genuinely missing ridges. Every coface in its support contains at least
three of the original missing ridges. -/
theorem extension_or_odd_obstruction {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ac : Acyclic X) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y) ∨
    ∃ W : Family m, W.Nonempty ∧ (∀ r ∈ W, r.card=n ∧ r ∉ X) ∧
      (W112.oddCofaces n W).Nonempty ∧ W112.oddCofaces n W ⊆ badCofaces X n := by
  classical
  let S := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ac⟩
  obtain ⟨Y,hy,hmax⟩ := Finset.exists_max_image S Finset.card ⟨X,start⟩
  obtain ⟨grow,hyc,hyd,hya⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (hs : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp hs).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hz)
  have monotone : badCofaces Y n ⊆ badCofaces X n := by
    intro t ht
    obtain ⟨_,dt,big⟩ := Finset.mem_filter.mp ht
    have sub : absent Y n t ⊆ absent X n t := by
      intro q hq
      obtain ⟨sz,miss,joint⟩ := mem_absent.mp hq
      exact mem_absent.mpr ⟨sz,fun yes => miss (grow yes),joint⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,big.trans (Finset.card_le_card sub)⟩
  by_cases done_ : ∀ r : Face m, r.card=n → r ∈ Y
  · exact Or.inl ⟨Y,grow,hyc,hyd,hya,done_⟩
  right
  by_cases lower : ∀ e : Face m, e.card=n-1 → e ∈ Y
  · push Not at done_
    obtain ⟨e,de,miss⟩ := done_
    let W := Finset.univ.filter (fun r : Face m => r.card=n ∧ r ∉ Y)
    have inW : e ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
    obtain ⟨t,dt,odd⟩ := exists_odd_missing_coface hn hya lower de miss
    change Odd (absent Y n t).card at odd
    obtain ⟨k,hk⟩ := odd
    have bit : (absent Y n t).card%2=1 := by omega
    have nonzero : t ∈ W112.oddCofaces n W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,bit⟩
    refine ⟨W,⟨e,inW⟩,?_,⟨t,nonzero⟩,?_⟩
    · intro r hr
      obtain ⟨_,sz,no⟩ := Finset.mem_filter.mp hr
      exact ⟨sz,fun yes => no (grow yes)⟩
    · intro q hq
      obtain ⟨_,size,parity⟩ := Finset.mem_filter.mp hq
      change (absent Y n q).card%2=1 at parity
      have ne := maximal_no_single hn hyc hyd hya maximal q size
      exact monotone (Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,by omega⟩)
  · push Not at lower
    obtain ⟨e,de,missing⟩ := lower
    obtain ⟨t,_,dt⟩ := hyd.1
    have room : n+1 ≤ m := by simpa [dt] using Finset.card_le_univ t
    have exterior : 0 < eᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,de]; omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp exterior
    have off := Finset.mem_compl.mp hu
    let r := insert u e
    have dr : r.card=n := by
      change (insert u e).card=n
      rw [Finset.card_insert_of_notMem off,de]
      omega
    have rm : r ∉ X := fun old =>
      missing (hyc.2 r (grow old) e (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
    have star := all_enlargements_bad hn hyc hyd hya maximal de missing off
    have size : (W112.oddCofaces n {r}).card=m-n := by rw [odd_singleton_star r dr,card_enlargements,dr]
    refine ⟨{r},Finset.singleton_nonempty _,?_,Finset.card_pos.mp (by omega),?_⟩
    · intro q hq
      have eq := Finset.mem_singleton.mp hq
      simpa only [eq] using And.intro dr rm
    · rw [odd_singleton_star r dr]
      exact star.trans monotone

/-- An extension follows whenever every nonzero odd family on missing ridges
has at least one coface outside the original bad set. -/
theorem extension_of_no_bad_coboundary {X : Family m} (hn : 2≤n)
    (hX : IsComplex X) (hd : HasDim X n) (ac : Acyclic X)
    (witness : ∀ W : Family m, W.Nonempty → (∀ r ∈ W, r.card=n ∧ r ∉ X) →
      (W112.oddCofaces n W).Nonempty → ¬W112.oddCofaces n W ⊆ badCofaces X n) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  rcases extension_or_odd_obstruction hn hX hd ac with h | ⟨W,ne,missing,odd,sub⟩
  · exact h
  · exact (witness W ne missing odd sub).elim

end W112.MaximalObstruction
