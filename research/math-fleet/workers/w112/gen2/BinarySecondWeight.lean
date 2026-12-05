import SecondWeightInterface

namespace W112.BinarySecondWeight
open W112.SecondWeight

/-- Toggling a physical ridge toggles exactly its cofaces. -/
def toggle {α : Type*} [DecidableEq α] (s : Finset α) (x : α) : Finset α :=
  if x ∈ s then s.erase x else insert x s

theorem toggle_degree {m n : ℕ} (W : Family m) (hW : ∀ s ∈ W, s.card = n)
    (r : Face m) (hr : r.card = n) : ∀ s ∈ toggle W r, s.card = n := by
  classical
  by_cases hw : r ∈ W
  · rw [toggle, if_pos hw]
    intro s hs
    exact hW s (Finset.mem_erase.mp hs).2
  · rw [toggle, if_neg hw]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hr
    · exact hW s hs

theorem toggle_cofaces {m n : ℕ} (W : Family m) (r : Face m) :
    W112.oddCofaces n (toggle W r) =
      (W112.oddCofaces n W \ star n r) ∪ (star n r \ W112.oddCofaces n W) := by
  classical
  ext t
  simp only [W112.oddCofaces, W112.SecondWeight.star, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff]
  by_cases hcard : t.card = n+1
  · simp only [hcard, true_and]
    let E := W.filter (fun s => s ⊆ t)
    by_cases hw : r ∈ W
    · rw [toggle, if_pos hw]
      have he : (W.erase r).filter (fun s => s ⊆ t) = E.erase r := by
        ext s; simp [E, and_left_comm, and_comm]
      rw [he]
      by_cases hr : r ⊆ t
      · have hm : r ∈ E := Finset.mem_filter.mpr ⟨hw,hr⟩
        have hp := Finset.card_pos.mpr ⟨r,hm⟩
        rw [Finset.card_erase_of_mem hm]
        change (E.card-1)%2 = 1 ↔ E.card%2=1 ∧ ¬r⊆t ∨ r⊆t ∧ ¬E.card%2=1
        simp only [hr, not_true_eq_false, and_false, false_or, true_and]
        omega
      · have hn : r ∉ E := fun x => hr (Finset.mem_filter.mp x).2
        rw [Finset.erase_eq_of_notMem hn]
        simp [E,hr]
    · rw [toggle, if_neg hw]
      by_cases hr : r ⊆ t
      · have he : (insert r W).filter (fun s => s ⊆ t) = insert r E := by
          ext s
          by_cases hs : s = r
          · subst s; simp [hr]
          · simp [E, hs]
        have hn : r ∉ E := fun x => hw (Finset.mem_filter.mp x).1
        rw [he,Finset.card_insert_of_notMem hn]
        change (E.card+1)%2 = 1 ↔ E.card%2=1 ∧ ¬r⊆t ∨ r⊆t ∧ ¬E.card%2=1
        simp only [hr, not_true_eq_false, and_false, false_or, true_and]
        omega
      · have he : (insert r W).filter (fun s => s ⊆ t) = E := by
          ext s
          by_cases hs : s = r
          · subst s; simp [E,hr]
          · simp [E,hs]
        rw [he]
        simp [E,hr]
  · simp [hcard]

/-- If two different ridges occur in a common top face, their union is that face. -/
theorem union_eq_common {m n : ℕ} {r s t : Face m} (hr : r.card=n) (hs : s.card=n)
    (hne : r ≠ s) (ht : t.card=n+1) (hrt : r ⊆ t) (hst : s ⊆ t) : r ∪ s = t := by
  have hh : r ⊂ r ∪ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left, ?_⟩
    intro he
    have hsr : s ⊆ r := he.symm ▸ (Finset.subset_union_right : s ⊆ r ∪ s)
    exact hne (Finset.eq_of_subset_of_card_le hsr (by omega)).symm
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset hrt hst) (by
    have := Finset.card_lt_card hh
    omega)

/-- The size of a physical ridge star includes exactly one face for each outside vertex. -/
theorem card_star {m n : ℕ} (r : Face m) (hr : r.card=n) : (star n r).card=m-n := by
  classical
  let V := (Finset.univ : Finset (Fin m)) \ r
  have he : star n r = V.image (fun w => insert w r) := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,hrt⟩ := (Finset.mem_filter.mp h).2
      have lone : (t \ r).card=1 := by rw [Finset.card_sdiff_of_subset hrt,ht,hr]; omega
      obtain ⟨v,hv⟩ := Finset.card_eq_one.mp lone
      have hm : v ∈ t \ r := by rw [hv]; exact Finset.mem_singleton_self _
      obtain ⟨hvt,hvr⟩ := Finset.mem_sdiff.mp hm
      refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvr⟩,?_⟩
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hvt hrt)
      rw [Finset.card_insert_of_notMem hvr,hr,ht]
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      have hn := (Finset.mem_sdiff.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem hn,hr],
        Finset.subset_insert _ _⟩
  rw [he, Finset.card_image_of_injOn]
  · change (Finset.univ \ r).card=m-n
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hr]
  · intro a ha b _ h
    change insert a r = insert b r at h
    have hb : a ∈ insert b r := by rw [←h];exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hb).resolve_right (Finset.mem_sdiff.mp ha).2


private theorem xor_count {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A \ B) ∪ (B \ A)).card + 2*(A ∩ B).card = A.card+B.card := by
  have dis : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  rw [Finset.card_union_of_disjoint dis]
  omega

private theorem xor_cancel {α : Type*} [DecidableEq α] (A B : Finset α) :
    let C := (A \ B) ∪ (B \ A)
    A = (B \ C) ∪ (C \ B) := by
  dsimp only
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- A ridge missing at most one of its odd cofaces determines the first or
second support shape. The two-star case includes the exact weight. -/
theorem shape_of_near_star {m n : ℕ} (hk : 3 ≤ m-n) (W : Family m)
    (deg : ∀ s ∈ W, s.card=n) (hn : (W112.oddCofaces n W).Nonempty)
    (small : (W112.oddCofaces n W).card ≤ 2*(m-n)-2)
    (r : Face m) (hr : r.card=n)
    (near : m-n-1 ≤ (W112.oddCofaces n W ∩ star n r).card) :
    (∃ s : Face m, s.card=n ∧ W112.oddCofaces n W=star n s) ∨
    ∃ s t : Face m, s.card=n ∧ t.card=n ∧ s≠t ∧ (s ∪ t).card=n+1 ∧
      (W112.oddCofaces n W).card=2*(m-n)-2 ∧
      W112.oddCofaces n W=((star n s \ star n t) ∪ (star n t \ star n s)) := by
  classical
  let O := W112.oddCofaces n W
  let P := W112.oddCofaces n (toggle W r)
  have cancel : O=(star n r \ P) ∪ (P \ star n r) := by
    change O=(star n r \ W112.oddCofaces n (toggle W r)) ∪
      (W112.oddCofaces n (toggle W r) \ star n r)
    rw [toggle_cofaces]
    exact xor_cancel O (star n r)
  by_cases emp : P=∅
  · left; refine ⟨r,hr,?_⟩; simpa only [emp,Finset.sdiff_empty,Finset.empty_sdiff,
      Finset.union_empty] using cancel
  have hxor : P.card+2*(O ∩ star n r).card=O.card+(m-n) := by
    change (W112.oddCofaces n (toggle W r)).card+_= _
    rw [toggle_cofaces,←card_star r hr]
    exact xor_count O (star n r)
  change m-n-1 ≤ (O ∩ star n r).card at near
  change O.card ≤ 2*(m-n)-2 at small
  have low := W112.oddCofaceCount (toggle W r) (toggle_degree W deg r hr)
    (Finset.nonempty_iff_ne_empty.mpr emp)
  change m-n ≤ P.card at low
  have eq : P.card=m-n := by omega
  obtain ⟨s,hs,hstar⟩ := W112.oddCofaceMinimumStar (toggle W r) (toggle_degree W deg r hr)
    (by omega : 2 ≤ m-n) eq
  change P=star n s at hstar
  rw [hstar] at cancel
  have hrs : r ≠ s := by
    rintro rfl
    have empty : O=∅ := by simpa using cancel
    exact hn.ne_empty empty
  have count := xor_count (star n r) (star n s)
  rw [←cancel,card_star r hr,card_star s hs] at count
  have pos : 0 < (star n r ∩ star n s).card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
  obtain ⟨htr,hts⟩ := Finset.mem_inter.mp ht
  obtain ⟨htc,hrt⟩ := (Finset.mem_filter.mp htr).2
  have hst := (Finset.mem_filter.mp hts).2.2
  have hu := union_eq_common hr hs hrs htc hrt hst
  have only : star n r ∩ star n s = {t} := by
    ext u
    constructor
    · intro h
      obtain ⟨hur,hus⟩ := Finset.mem_inter.mp h
      obtain ⟨huc,hru⟩ := (Finset.mem_filter.mp hur).2
      have hsu := (Finset.mem_filter.mp hus).2.2
      exact Finset.mem_singleton.mpr ((union_eq_common hr hs hrs huc hru hsu).symm.trans hu)
    · intro h
      simpa only [Finset.mem_singleton.mp h] using ht
  rw [only,Finset.card_singleton] at count
  exact Or.inr ⟨r,s,hr,hs,hrs,by rw [hu,htc],by change O.card = 2*(m-n)-2;omega,cancel⟩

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

/-- For a marked and an unmarked apex, odd parity forces a face whose new
vertices are exactly this pair. -/
private theorem mixed_pair {m n : ℕ} (W : Family m) (deg : ∀ s ∈ W, s.card=n)
    {r : Face m} {i j : Fin m} (hi : i ∈ marked (W112.oddCofaces n W) r)
    (hj : j ∈ rᶜ \ marked (W112.oddCofaces n W) r) :
    ∃ t ∈ W112.oddCofaces n W, t \ r = {i,j} := by
  classical
  obtain ⟨hir,hio⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjr,hjno⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun e => hjno (e ▸ hi)
  have hn : insert j r ∉ W112.oddCofaces n W :=
    fun h => hjno (Finset.mem_filter.mpr ⟨hjr,h⟩)
  have hiout := Finset.mem_compl.mp hir
  have hjout := Finset.mem_compl.mp hjr
  have hjnot : j ∉ insert i r := by simpa only [Finset.mem_insert,not_or] using And.intro hij.symm hjout
  obtain ⟨t,hto,hjt,sub⟩ := W112.oddNeighbor W deg hio j hjnot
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
      have a := (Finset.mem_filter.mp hto).2.1
      have b := (Finset.mem_filter.mp hio).2.1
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

private theorem initial_pair {m n : ℕ} (hk : 3 ≤ m - n) (W : Family m)
    (deg : ∀ s ∈ W, s.card=n) (hn : (W112.oddCofaces n W).Nonempty) :
    ∃ r : Face m, r.card=n ∧ 2 ≤ (marked (W112.oddCofaces n W) r).card := by
  classical
  obtain ⟨t,ht⟩ := hn
  have htc := (Finset.mem_filter.mp ht).2.1
  have hp : 0<tᶜ.card := by rw [Finset.card_compl, Fintype.card_fin];omega
  obtain ⟨j,hj'⟩ := Finset.card_pos.mp hp
  have hj := Finset.mem_compl.mp hj'
  obtain ⟨q,hq,hjq,sub⟩ := W112.oddNeighbor W deg ht j hj
  let r := q.erase j
  have hqc := (Finset.mem_filter.mp hq).2.1
  have hrc : r.card=n := by dsimp [r];rw [Finset.card_erase_of_mem hjq,hqc];omega
  have hrt : r ⊆ t := by
    intro x hx
    exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
  have hns : ¬ t ⊆ r := by intro h;have := Finset.card_le_card h;omega
  obtain ⟨i,hit,hir⟩ := Finset.not_subset.mp hns
  have hi : insert i r=t := Finset.eq_of_subset_of_card_le (Finset.insert_subset hit hrt)
    (by rw [Finset.card_insert_of_notMem hir,hrc,htc])
  have mi : i ∈ marked (W112.oddCofaces n W) r :=
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hir,by rw [hi];exact ht⟩
  have mj : j ∈ marked (W112.oddCofaces n W) r :=
    Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (Finset.notMem_erase _ _),by
      change insert j (q.erase j) ∈ _
      rw [Finset.insert_erase hjq];exact hq⟩
  have ne : i ≠ j := fun eq => hj (eq ▸ hit)
  have sel : ({i,j} : Finset (Fin m)) ⊆ marked (W112.oddCofaces n W) r := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mi
    · exact mj
  exact ⟨r,hrc,by simpa [ne] using Finset.card_le_card sel⟩

private theorem pair_count {m n : ℕ} (W : Family m) (deg : ∀ s ∈ W, s.card=n)
    (r : Face m) (hr : r.card=n) :
    let O := W112.oddCofaces n W
    let A := marked O r
    let B := rᶜ \ A
    A.card*B.card ≤ (O \ star n r).card ∧
      (A.card*B.card = (O \ star n r).card → ∀ t ∈ O \ star n r, (t \ r).card=2) := by
  classical
  let O := W112.oddCofaces n W
  let A := marked O r
  let B := rᶜ \ A
  let D := Prod (↥A) (↥B)
  let f (x : D) := (mixed_pair W deg x.1.property x.2.property).choose
  have spec (x : D) : f x ∈ O ∧ f x \ r = {x.1.val,x.2.val} :=
    (mixed_pair W deg x.1.property x.2.property).choose_spec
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
  have sub : T ⊆ O \ star n r := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_sdiff.mpr ⟨(spec x).1,?_⟩
    intro h
    obtain ⟨hc,hs⟩ := (Finset.mem_filter.mp h).2
    have cnt := two x
    rw [Finset.card_sdiff_of_subset hs,hc,hr] at cnt
    omega
  change A.card * B.card ≤ (O \ star n r).card ∧ _
  refine ⟨by rw [←cardT];exact Finset.card_le_card sub,?_⟩
  intro same t ht
  change A.card * B.card = (O \ star n r).card at same
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [cardT,same])
  change t ∈ O \ star n r at ht
  rw [←eq] at ht
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
  exact two x

private theorem common_omission {m n : ℕ} (hk : 3 ≤ m - n) (W : Family m)
    (deg : ∀ s ∈ W, s.card=n) (r : Face m) (hr : r.card=n)
    (size : (W112.oddCofaces n W \ star n r).card=2*(m-n)-4)
    (mixed : ∀ t ∈ W112.oddCofaces n W \ star n r, (t \ r).card=2) :
    ∃ v ∈ r, ∀ t ∈ W112.oddCofaces n W \ star n r, r \ t = {v} := by
  classical
  let O := W112.oddCofaces n W
  let T := O \ star n r
  change T.card=2*(m-n)-4 at size
  change ∀ t ∈ T, (t \ r).card=2 at mixed
  have one (t : Face m) (ht : t ∈ T) : (r \ t).card=1 := by
    have htc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.1
    have a := Finset.card_sdiff_add_card_inter r t
    have b := Finset.card_sdiff_add_card_inter t r
    have c := mixed t ht
    rw [Finset.inter_comm t r] at b
    omega
  have hn : 0<T.card := by omega
  obtain ⟨t₀,ht₀⟩ := Finset.card_pos.mp hn
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (one t₀ ht₀)
  have hv₀ : v ∈ r \ t₀ := by rw [hv];simp
  have vr := (Finset.mem_sdiff.mp hv₀).1
  let E (a : Fin m) := O.filter (fun t => ¬ ({a} : Face m) ⊆ t)
  have esub (a : Fin m) (ar : a ∈ r) : E a ⊆ T := by
    intro t h
    obtain ⟨hto,hnot⟩ := Finset.mem_filter.mp h
    refine Finset.mem_sdiff.mpr ⟨hto,?_⟩
    intro hs
    exact hnot (Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp hs).2.2 ar))
  have lower (a : Fin m) (t : Face m) (ht : t ∈ T) (ha : a ∉ t) : m-n-1 ≤ (E a).card := by
    apply W112.oddCofaceCountAvoidingRidge W deg {a}
    exact ⟨t,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1,fun h => ha (h (Finset.mem_singleton_self _))⟩⟩
  have lv := lower v t₀ ht₀ (Finset.mem_sdiff.mp hv₀).2
  refine ⟨v,vr,?_⟩
  intro t ht
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (one t ht)
  have hw₀ : w ∈ r \ t := by rw [hw];simp
  obtain ⟨wr,wt⟩ := Finset.mem_sdiff.mp hw₀
  suffices eq : w=v by rw [hw,eq]
  by_contra ne
  have lw := lower w t ht wt
  have dis : Disjoint (E w) (E v) := by
    apply Finset.disjoint_left.mpr
    intro q hqw hqv
    have hq := one q (esub w wr hqw)
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hq
    have a : w ∈ r \ q := Finset.mem_sdiff.mpr ⟨wr,fun h =>
      (Finset.mem_filter.mp hqw).2 (Finset.singleton_subset_iff.mpr h)⟩
    have b : v ∈ r \ q := Finset.mem_sdiff.mpr ⟨vr,fun h =>
      (Finset.mem_filter.mp hqv).2 (Finset.singleton_subset_iff.mpr h)⟩
    rw [hu,Finset.mem_singleton] at a b
    exact ne (a.trans b.symm)
  have cap := Finset.card_le_card (Finset.union_subset (esub w wr) (esub v vr))
  rw [Finset.card_union_of_disjoint dis] at cap
  omega

private theorem replace_apex {m n : ℕ} (W : Family m) (deg : ∀ s ∈ W, s.card=n)
    (r : Face m) (hr : r.card=n) (v : Fin m) (hv : v ∈ r)
    (omission : ∀ t ∈ W112.oddCofaces n W \ star n r, r \ t={v})
    (i : Fin m) (hi : i ∈ marked (W112.oddCofaces n W) r) :
    ∃ r' : Face m, r'.card=n ∧ (rᶜ \ marked (W112.oddCofaces n W) r).card+1 ≤
      (marked (W112.oddCofaces n W) r').card := by
  classical
  let O := W112.oddCofaces n W
  let B := rᶜ \ marked O r
  let r' := insert i (r.erase v)
  obtain ⟨hir',hio⟩ := Finset.mem_filter.mp hi
  have hir := Finset.mem_compl.mp hir'
  have iev : i ≠ v := fun eq => hir (eq.symm ▸ hv)
  have hir' : i ∉ r.erase v := fun h => hir (Finset.mem_erase.mp h).2
  have hc : r'.card=n := by
    change (insert i (r.erase v)).card=n
    have hp := Finset.card_pos.mpr ⟨v,hv⟩
    rw [Finset.card_insert_of_notMem hir',Finset.card_erase_of_mem hv,hr];omega
  have vB : v ∉ B := fun h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) hv
  have vnot : v ∉ r' := by simp [r',iev.symm]
  have vmark : v ∈ marked O r' := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr vnot,by
    change insert v (insert i (r.erase v)) ∈ O
    rw [Finset.insert_comm,Finset.insert_erase hv];exact hio⟩
  have sub : insert v B ⊆ marked O r' := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact vmark
    obtain ⟨t,hto,ht⟩ := mixed_pair W deg hi hj
    have jnt := Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1
    have ji : j ≠ i := by intro eq;exact (Finset.mem_sdiff.mp hj).2 (eq.symm ▸ hi)
    have jnr : j ∉ r' := by simp [r',ji,jnt]
    have two : (t \ r).card=2 := by rw [ht];simp [ji.symm]
    have hto' : t ∈ O \ star n r := Finset.mem_sdiff.mpr ⟨hto,by
      intro h
      obtain ⟨hc',sub'⟩ := (Finset.mem_filter.mp h).2
      rw [Finset.card_sdiff_of_subset sub',hc',hr] at two;omega⟩
    have rem  := omission t hto'
    have it : i ∈ t := (Finset.mem_sdiff.mp (show i ∈ t \ r by rw [ht];simp)).1
    have jt : j ∈ t := (Finset.mem_sdiff.mp (show j ∈ t \ r by rw [ht];simp)).1
    have incl : r.erase v ⊆ t := by
      intro x hx
      by_contra hn
      obtain ⟨hne,hxr⟩ := Finset.mem_erase.mp hx
      have hm := Finset.mem_sdiff.mpr ⟨hxr,hn⟩
      rw [rem,Finset.mem_singleton] at hm
      exact hne hm
    have top := (Finset.mem_filter.mp hto).2.1
    have e : insert j r'=t := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset jt (Finset.insert_subset it incl)) (by rw [Finset.card_insert_of_notMem jnr,hc,top])
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr jnr,by rw [e];exact hto⟩
  refine ⟨r',hc,?_⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem vB] at le
  exact le

/-- For any nonempty binary support through the second weight, one actual ridge
has at least k−1 of its k cofaces present. -/
theorem exists_near_star {m n : ℕ} (hk : 3 ≤ m - n) (W : Family m)
    (deg : ∀ s ∈ W, s.card=n) (hn : (W112.oddCofaces n W).Nonempty)
    (small : (W112.oddCofaces n W).card≤2*(m-n)-2) :
    ∃ r : Face m, r.card=n ∧ m-n-1 ≤ (W112.oddCofaces n W ∩ star n r).card := by
  classical
  let O := W112.oddCofaces n W
  obtain ⟨r,hr,two⟩ := initial_pair hk W deg hn
  let A := marked O r
  let B := rᶜ \ A
  change 2≤A.card at two
  by_cases enough : m-n-1 ≤ A.card
  · exact ⟨r,hr,by rw [star_occupied O r hr];exact enough⟩
  have sub : A ⊆ rᶜ := Finset.filter_subset _ _
  have split : B.card+A.card=m-n := by
    change (rᶜ \ A).card+A.card=m-n
    have b := Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset sub,Finset.card_compl,Fintype.card_fin,hr]
    rw [Finset.card_compl,Fintype.card_fin,hr] at b
    omega
  obtain ⟨le,eq⟩ := pair_count W deg r hr
  change A.card*B.card ≤ (O \ star n r).card at le
  have sum := Finset.card_sdiff_add_card_inter O (star n r)
  rw [star_occupied O r hr] at sum
  change (O \ star n r).card+A.card=O.card at sum
  change O.card ≤ 2*(m-n)-2 at small
  have bound : A.card*B.card+A.card≤2*(m-n)-2 := by omega
  have bmin : 2≤B.card := by omega
  have aeq : A.card=2 := by
    by_contra na
    have ap : 0 < A.card-2 := by omega
    have bp : 0 < B.card-1 := by omega
    have prod := Nat.mul_pos ap bp
    have ma : A.card = (A.card-2)+2 := by omega
    have mb : B.card = (B.card-1)+1 := by omega
    have total : 2*(m-n)-2 = 2*A.card+2*B.card-2 := by omega
    rw [total] at bound
    have upper : A.card*B.card+A.card+2 ≤ 2*A.card+2*B.card := by omega
    have identity : A.card * B.card + A.card + 2 =
        2 * A.card + 2 * B.card + (A.card - 2) * (B.card - 1) := by
      conv_lhs => rw [ma,mb]
      conv_rhs => lhs; rw [ma,mb]
      ring
    omega
  have eqnum : A.card*B.card=(O \ star n r).card := by rw [aeq] at le sum split ⊢;omega
  have size : (O \ star n r).card=2*(m-n)-4 := by rw [←eqnum,aeq];omega
  obtain ⟨v,hvr,common⟩ := common_omission hk W deg r hr size (eq eqnum)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨s,hs,many⟩ := replace_apex W deg r hr v hvr common i hi
  change B.card+1 ≤ (marked O s).card at many
  refine ⟨s,hs,?_⟩
  rw [star_occupied O s hs]
  omega

/-- Classification of every odd coboundary at or below its second weight. -/
theorem classification {m n : ℕ} (hk : 3 ≤ m-n) : W112.SecondWeight.Classification m n := by
  intro W deg hn small
  obtain ⟨r,hr,near⟩ := exists_near_star hk W deg hn small
  exact shape_of_near_star hk W deg hn small r hr near

end W112.BinarySecondWeight
