import Stage

namespace W01MO364725.CodimThree

open OMA.S_mo_364725 W01MO364725.ConeCollapse

/-- A crossing missing pair allows the next opposite simplex to collapse. -/
theorem grow_stage {m n : ℕ} {X Y : Finset (Finset (Fin m))} {S : Finset (Fin m)}
    (hm : m=n+3) (hd : HasDim X n) (ha : Acyclic X) (hS : Stage n X S Y)
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ∃ v : Fin m, v ∉ S ∧ ∃ Z : Finset (Finset (Fin m)), Stage n X (insert v S) Z := by
  classical
  obtain ⟨u,hu,v,hv,hmiss⟩ := missing_pair_across hm hd ha S hs hc
  have hne : u≠v := fun eq => hv (eq ▸ hu)
  let e := pairComplement u v
  change e ∉ X at hmiss
  let f := Finset.univ.erase v
  let Z := (Y.erase e).erase f
  have hec : e.card = n+1 := by change (pairComplement u v).card=n+1; rw [pairComplement_card hne]; omega
  have hfc : f.card = n+2 := by simp [f,hm]
  have he : e.Nonempty := Finset.card_pos.mp (by omega)
  have hue : u ∉ e := fun h => (mem_pairComplement.mp h).2 rfl
  have hfeq : insert u e=f := add_first hne
  have hf : f ∈ Y := (hS.opposite v).2 hv
  have hco (t : Finset (Fin m)) (ht : t∈Y) (hes : e ⊆ t) : t=e ∨ t=insert u e := by
    rcases supersets_pair hes with eq | eq | eq | eq
    · exact Or.inl eq
    · exact ((hS.opposite u).1 (eq ▸ ht) hu).elim
    · exact Or.inr (eq.trans hfeq.symm)
    · exact (hS.proper (eq ▸ ht)).elim
  obtain ⟨hcomplex,hacyclic⟩ := collapse_free_pair hS.complex hS.acyclic he hue (hfeq ▸ hf) hco
  rw [hfeq] at hcomplex hacyclic
  refine ⟨v,hv,Z,?_,hcomplex,hacyclic,?_,?_,?_⟩
  · intro t ht
    have hte : t ≠ e := fun eq => hmiss (eq ▸ ht)
    have htf : t ≠ f := by
      intro eq
      have hsize := hd.2 t ht
      rw [eq,hfc] at hsize
      omega
    exact Finset.mem_erase.mpr ⟨htf,Finset.mem_erase.mpr ⟨hte,hS.contains ht⟩⟩
  · intro s hsc
    have hse : s≠e := fun eq => by have := congrArg Finset.card eq; omega
    have hsf : s≠f := fun eq => by have := congrArg Finset.card eq; omega
    exact Finset.mem_erase.mpr ⟨hsf,Finset.mem_erase.mpr ⟨hse,hS.full_ridges s hsc⟩⟩
  · exact fun h => hS.proper (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  · intro x
    have hxc : (Finset.univ.erase x).card=n+2 := by simp [hm]
    have hxe : Finset.univ.erase x ≠ e := fun eq => by have := congrArg Finset.card eq; omega
    change Finset.univ.erase x ∈ (Y.erase e).erase (Finset.univ.erase v) ↔ x ∉ insert v S
    constructor
    · intro hx hxin
      obtain ⟨hxv, hxrest⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp hxin with eq | xs
      · exact hxv (opposite_eq.mpr eq)
      · exact (hS.opposite x).1 (Finset.mem_of_mem_erase hxrest) xs
    · intro hx
      have hxv : x ≠ v := fun eq => hx (Finset.mem_insert.mpr (Or.inl eq))
      have hxs : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
      exact Finset.mem_erase.mpr ⟨fun eq => hxv (opposite_eq.mp eq),
        Finset.mem_erase.mpr ⟨hxe,(hS.opposite x).2 hxs⟩⟩

/-- The integral-acyclic extension conjecture on every vertex set with n+3
vertices, in every positive dimension n. -/
theorem codim_three_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+3) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  let r : Fin m := ⟨0, by omega⟩
  let candidates := Finset.univ.filter (fun S : Finset (Fin m) =>
    S.Nonempty ∧ ∃ Y : Finset (Finset (Fin m)), Stage n X S Y)
  have hinit : {r} ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,
    startingCone n r, initial_stage hn hm hX hd r⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_,hinit⟩
  obtain ⟨hs,Y,hY⟩ := (Finset.mem_filter.mp hS).2
  have hfull (v : Fin m) : v ∈ S := by
    by_contra hv
    obtain ⟨w,hw,Z,hZ⟩ := grow_stage hm hd ha hY hs ⟨v,Finset.mem_compl.mpr hv⟩
    have hmem : insert w S ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Z,hZ⟩
    have hlt := hmax _ hmem
    rw [Finset.card_insert_of_notMem hw] at hlt
    omega
  refine ⟨Y,hY.contains,hY.complex,?_,hY.acyclic,hY.full_ridges⟩
  obtain ⟨t,ht,htc⟩ := hd.1
  refine ⟨⟨t,hY.contains ht,htc⟩,?_⟩
  intro s hsY
  by_contra hbig
  have hproper : s ≠ Finset.univ := fun eq => hY.proper (eq ▸ hsY)
  have hout : ∃ v : Fin m, v ∉ s := by
    by_contra! hall
    exact hproper (Finset.eq_univ_of_forall hall)
  obtain ⟨v,hv⟩ := hout
  have hsub : s ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hx),Finset.mem_univ _⟩
  have hvc : (Finset.univ.erase v).card = n+2 := by simp [hm]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact (hY.opposite v).1 (heq ▸ hsY) (hfull v)

end W01MO364725.CodimThree
