import Layers
import Patterns

namespace W01MO364725.DenseThree

open W01MO364725.Stopping W01MO364725.ThreeLayers

/-- The n-element faces of T containing r. -/
def parents {m : ℕ} (n : ℕ) (T r : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (T.powersetCard n).filter (r ⊆ ·)

theorem parent_card {m n : ℕ} {T r : Finset (Fin m)} (hT : T.card = n+1)
    (hr : r.card+1=n) (hrt : r ⊆ T) : (parents n T r).card = 2 := by
  classical
  have heq : parents n T r = (T \ r).image (fun x => insert x r) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsT, hrs⟩ := Finset.mem_filter.mp hs
      obtain ⟨hst, hsc⟩ := Finset.mem_powersetCard.mp hsT
      have hd : (s \ r).card = 1 := by rw [Finset.card_sdiff_of_subset hrs]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (s \ r).card by omega)
      obtain ⟨hxs, hxr⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hst hxs, hxr⟩,
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hxs hrs) (by rw [Finset.card_insert_of_notMem hxr]; omega)⟩
    · intro hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hxt, hxr⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hxt hrt, by rw [Finset.card_insert_of_notMem hxr, hr]⟩, Finset.subset_insert _ _⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hrt, hT]
  · omega
  · intro x hx y _ heq
    change insert x r = insert y r at heq
    have hmem : x ∈ insert y r := heq ▸ Finset.mem_insert_self x r
    exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp hx).2

theorem child_subface {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (_hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : Stops M) (hw : w ∉ T)
    {s : Finset (Fin m)} (hs : s ∈ M) (hst : s ⊆ T) :
    ∃ r ∈ children M n T w, r ⊆ s := by
  classical
  have hws : w ∉ s := fun h => hw (hst h)
  obtain ⟨t, htM, hne, hts⟩ := hstop s hs w hws
  have hwt : w ∈ t := by
    by_contra hno
    apply hne
    apply Finset.eq_of_subset_of_card_le _ ((hcard s hs).trans (hcard t htM).symm).le
    intro x hx
    exact (Finset.mem_insert.mp (hts hx)).resolve_left (fun eq => hno (eq ▸ hx))
  have hrs : t.erase w ⊆ s := by
    intro x hx
    exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨t.erase w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hrs.trans hst, ?_⟩, ?_⟩, hrs⟩
  · rw [Finset.card_erase_of_mem hwt, hcard t htM]
  · simpa [Finset.insert_erase hwt] using htM

/-- Every parent outside the selected family adjacent to one child must be
adjacent to a second one. -/
theorem second_child {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : Stops M) (hw : w ∉ T)
    {r s : Finset (Fin m)} (hr : r ∈ children M n T w) (hs : s ∈ parents n T r) (hsm : s ∉ M) :
    ∃ r' ∈ children M n T w, r' ≠ r ∧ r' ⊆ s := by
  classical
  obtain ⟨hrT, hwr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrt, hrc⟩ := Finset.mem_powersetCard.mp hrT
  obtain ⟨hsT, hrs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hst, hsc⟩ := Finset.mem_powersetCard.mp hsT
  have hdiff : (s \ r).card=1 := by rw [Finset.card_sdiff_of_subset hrs, hsc, hrc]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (s \ r).card by omega)
  obtain ⟨hvs,hvr⟩ := Finset.mem_sdiff.mp hv
  have hws : w ∉ s := fun h => hw (hst h)
  have hvw : v ≠ w := fun eq => hws (eq ▸ hvs)
  have heq : insert v r = s := Finset.eq_of_subset_of_card_le (Finset.insert_subset hvs hrs)
    (by rw [Finset.card_insert_of_notMem hvr, hrc, hsc]; omega)
  obtain ⟨t,htM,hne,hts⟩ := hstop (insert w r) hwr v (by simp [hvw,hvr])
  rw [Finset.insert_comm, heq] at hts
  have hwt : w ∈ t := by
    by_contra hno
    apply hsm
    have eq : t = s := Finset.eq_of_subset_of_card_le (fun x hx =>
      (Finset.mem_insert.mp (hts hx)).resolve_left (fun e => hno (e ▸ hx))) ((hsc.trans (hcard t htM).symm).le)
    exact eq ▸ htM
  have hsub : t.erase w ⊆ s := by
    intro x hx
    exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨t.erase w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hst, ?_⟩, ?_⟩, ?_, hsub⟩
  · rw [Finset.card_erase_of_mem hwt, hcard t htM]
  · simpa [Finset.insert_erase hwt] using htM
  · intro eq
    apply hne
    rw [←eq, Finset.insert_erase hwt]

theorem cover_count {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : Stops M) (hw : w ∉ T) (hT : T.card=n+1) :
    (M.filter (· ⊆ T)).card ≤ 2 * (children M n T w).card := by
  classical
  let D := children M n T w
  have hsub : M.filter (· ⊆ T) ⊆ D.biUnion (parents n T) := by
    intro s hs
    obtain ⟨hm,hst⟩ := Finset.mem_filter.mp hs
    obtain ⟨r, hr, hrs⟩ := child_subface hn hcard hstop hw hm hst
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hst,hcard s hm⟩,hrs⟩⟩
  have hv (r : Finset (Fin m)) (hr : r ∈ D) : (parents n T r).card=2 := by
    obtain ⟨hrt,hrc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
    exact parent_card hT (by omega) hrt
  have k := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_congr rfl hv] at k
  simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using k

/-- Each child in a minimum two-child pattern has both of its parents selected. -/
theorem parents_selected {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : Stops M) (hw : w ∉ T) (hT : T.card=n+1)
    (hthree : (M.filter (· ⊆ T)).card=3) (htwo : (children M n T w).card=2)
    {r : Finset (Fin m)} (hr : r ∈ children M n T w) :
    parents n T r ⊆ M.filter (· ⊆ T) := by
  classical
  intro s hs
  obtain ⟨hsT,_⟩ := Finset.mem_filter.mp hs
  have hst := (Finset.mem_powersetCard.mp hsT).1
  refine Finset.mem_filter.mpr ⟨?_,hst⟩
  by_contra hsm
  obtain ⟨q,hq,hqr,hqs⟩ := second_child hn hcard hstop hw hr hs hsm
  have hd : ({r,q} : Finset (Finset (Fin m))).card=2 := Finset.card_pair hqr.symm
  have heq : ({r,q} : Finset (Finset (Fin m))) = children M n T w :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hq)) (by omega)
  let A := M.filter (· ⊆ T)
  let U := parents n T r ∪ parents n T q
  have hsub : insert s A ⊆ U := by
    apply Finset.insert_subset (Finset.mem_union_left _ hs)
    intro t ht
    obtain ⟨htM,htt⟩ := Finset.mem_filter.mp ht
    obtain ⟨r',hr',hrt⟩ := child_subface hn hcard hstop hw htM htt
    have hmem : r' ∈ ({r,q} : Finset (Finset (Fin m))) := heq ▸ hr'
    have hp : t ∈ parents n T r' := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨htt,hcard t htM⟩,hrt⟩
    rcases Finset.mem_insert.mp hmem with e | e
    · exact Finset.mem_union_left _ (e ▸ hp)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mp e ▸ hp)
  have hrc (x : Finset (Fin m)) (hx : x ∈ children M n T w) : (parents n T x).card=2 := by
    obtain ⟨hxt,hxc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1
    exact parent_card hT (by omega) hxt
  have hsi : s ∈ parents n T r ∩ parents n T q :=
    Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨hsT,hqs⟩⟩
  have hpos : 0 < (parents n T r ∩ parents n T q).card := Finset.card_pos.mpr ⟨s,hsi⟩
  have hcnt := Finset.card_union_add_card_inter (parents n T r) (parents n T q)
  change U.card + _ = _ at hcnt
  rw [hrc r hr, hrc q hq] at hcnt
  have hsA : s ∉ A := fun h => hsm (Finset.mem_filter.mp h).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hsA] at hle
  change A.card=3 at hthree
  omega

/-- The marked children are determined by the pair of their parents. -/
def marked {m : ℕ} (A : Finset (Finset (Fin m))) (n : ℕ) (T : Finset (Fin m)) :=
  (T.powersetCard (n-1)).filter (fun r => parents n T r ⊆ A)

theorem marked_card {m n : ℕ} {A : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (hT : T.card=n+1) (hA : A.card=3) : (marked A n T).card ≤ 3 := by
  classical
  have hgeom (r : Finset (Fin m)) (hr : r ∈ marked A n T) : r ⊆ T ∧ r.card=n-1 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
  have hmap : Set.MapsTo (parents n T) (marked A n T) (A.powersetCard 2) := by
    intro r hr
    obtain ⟨hrt,hrc⟩ := hgeom r hr
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hr).2,parent_card hT (by omega) hrt⟩
  have hinj : Set.InjOn (parents n T) (marked A n T) := by
    intro r hr q hq e
    obtain ⟨a,b,hab,hp⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hmap hr)).2
    have hrp (x : Finset (Fin m)) (hx : x ∈ marked A n T) (hxp : parents n T x={a,b}) : x=a∩b := by
      have ha : a ∈ parents n T x := by rw [hxp]; simp
      have hb : b ∈ parents n T x := by rw [hxp]; simp
      have hxa := (Finset.mem_filter.mp ha).2
      have hxb := (Finset.mem_filter.mp hb).2
      have hca := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ha).1).2
      have hcb := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
      have hlt : (a∩b).card < a.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
        intro hi
        have hsub : a ⊆ b := hi ▸ Finset.inter_subset_right
        exact hab (Finset.eq_of_subset_of_card_le hsub (by omega))
      exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hxa hxb) (by have := (hgeom x hx).2; omega)
    exact (hrp r hr hp).trans (hrp q hq (e ▸ hp)).symm
  have hh := Finset.card_le_card_of_injOn (parents n T) hmap hinj
  rw [Finset.card_powersetCard,hA] at hh
  exact hh

end W01MO364725.DenseThree
