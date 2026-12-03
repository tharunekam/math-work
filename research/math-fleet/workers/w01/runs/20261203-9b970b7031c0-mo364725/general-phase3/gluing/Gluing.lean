import OMAReductions.R_mo_364725_R1

namespace W01MO364725.Gluing

open OMA.S_mo_364725 OMA.R_mo_364725_R1

variable {m p : ℕ} {A B : Finset (Finset (Fin m))}
  {c d : Finset (Fin m) → ℤ}

private theorem chain_mono (h : A ⊆ B) (hc : IsChain A p c) : IsChain B p c :=
  fun s hs => ⟨h (hc s hs).1, (hc s hs).2⟩

private theorem chain_inter (hA : IsChain A p c) (hB : IsChain B p c) :
    IsChain (A ∩ B) p c :=
  fun s hs => ⟨Finset.mem_inter.mpr ⟨(hA s hs).1, (hB s hs).1⟩, (hA s hs).2⟩

private theorem chain_add (hc : IsChain A p c) (hd : IsChain A p d) :
    IsChain A p (c + d) := by
  intro s hs
  by_cases h : c s = 0
  · exact hd s (fun h' => hs (by simp [h, h']))
  · exact hc s h

private theorem chain_neg (hc : IsChain A p c) : IsChain A p (-c) :=
  fun s hs => hc s (fun h => hs (by simp [h]))

private theorem chain_sub (hc : IsChain A p c) (hd : IsChain A p d) : IsChain A p (c - d) := by
  simpa [sub_eq_add_neg] using chain_add hc (chain_neg hd)

private theorem bd_sum (c d : Finset (Fin m) → ℤ) (t : Finset (Fin m)) :
    bd (c + d) t = bd c t + bd d t := by
  have eq : c + d = fun s => c s + d s := by funext s; exact Pi.add_apply c d s
  rw [eq]
  simpa using bd_add_mul c d 1 t

private theorem bd_diff (c d : Finset (Fin m) → ℤ) (t : Finset (Fin m)) :
    bd (c - d) t = bd c t - bd d t := by
  have eq : c - d = fun s => c s - d s := by funext s; exact Pi.sub_apply c d s
  rw [eq]
  simpa [sub_eq_add_neg] using bd_add_mul c d (-1) t

private theorem boundary_support (hc : IsChain A p c) {t : Finset (Fin m)} (h : bd c t ≠ 0) :
    t.card = p ∧ ∃ s ∈ A, t ⊆ s := by
  classical
  have hw : ∃ v ∈ Finset.univ \ t, c (insert v t) ≠ 0 := by
    by_contra! hall
    apply h
    unfold bd
    exact Finset.sum_eq_zero fun v hv => by rw [hall v hv, mul_zero]
  obtain ⟨v,hv,hc'⟩ := hw
  obtain ⟨hm,hcard⟩ := hc _ hc'
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hcard
  exact ⟨by omega, insert v t, hm, Finset.subset_insert _ _⟩

private theorem chain_boundary (hA : IsComplex A) (hc : IsChain A (p+1) c) :
    IsChain A p (bd c) := by
  intro t ht
  obtain ⟨hcard,s,hs,hsub⟩ := boundary_support hc ht
  exact ⟨hA.2 s hs t (Finset.card_pos.mp (by omega)) hsub, hcard⟩

private theorem split_union (hc : IsChain (A ∪ B) p c) :
    ∃ a b : Finset (Fin m) → ℤ, IsChain A p a ∧ IsChain B p b ∧ a + b = c := by
  classical
  let a : Finset (Fin m) → ℤ := fun s => if s ∈ A then c s else 0
  let b : Finset (Fin m) → ℤ := fun s => if s ∈ A then 0 else c s
  refine ⟨a,b,?_,?_,?_⟩
  · intro s hs
    by_cases h : s ∈ A
    · exact ⟨h, (hc s (by simpa [a,h] using hs)).2⟩
    · simp [a,h] at hs
  · intro s hs
    by_cases h : s ∈ A
    · simp [b,h] at hs
    · obtain ⟨hm,hc'⟩ := hc s (by simpa [b,h] using hs)
      exact ⟨(Finset.mem_union.mp hm).resolve_left h,hc'⟩
  · funext s
    by_cases h : s ∈ A <;> simp [a,b,h]

/-- A multiple of a shared vertex absorbs the augmentation of any zero-chain. -/
private theorem balance_zero (a : Fin m) (ha : {a} ∈ A ∩ B) (hc : IsChain A 0 c) :
    ∃ e : Finset (Fin m) → ℤ, IsChain (A ∩ B) 0 e ∧ ∀ t, bd e t = bd c t := by
  classical
  let e : Finset (Fin m) → ℤ := fun s => if s = {a} then bd c ∅ else 0
  have he : IsChain (A ∩ B) 0 e := by
    intro s hs
    by_cases h : s = {a}
    · subst s; exact ⟨ha, by simp⟩
    · simp [e,h] at hs
  refine ⟨e,he,?_⟩
  intro t
  by_cases h : t = ∅
  · subst t
    change (∑ v ∈ Finset.univ \ (∅ : Finset (Fin m)), sgn (insert v ∅) v * e (insert v ∅)) = bd c ∅
    rw [Finset.sum_eq_single a]
    · have hempty : ({a} : Finset (Fin m)).filter (· < a) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro v hv
        simpa only [Finset.mem_singleton.mp hv] using lt_irrefl a
      simp [e,sgn,hempty]
    · intro v _ hva
      simp [e, hva]
    · simp
  · have vanishes {K : Finset (Finset (Fin m))} {f : Finset (Fin m) → ℤ}
        (hf : IsChain K 0 f) : bd f t = 0 := by
      by_contra hn
      exact h (Finset.card_eq_zero.mp (boundary_support hf hn).1)
    rw [vanishes he,vanishes hc]

private theorem balance_split (hA : IsComplex A) (hB : IsComplex B) (a : Fin m)
    (ha : {a} ∈ A ∩ B) (hI : Acyclic (A ∩ B)) (hc : IsChain A p c) (hd : IsChain B p d)
    (hz : ∀ t, bd c t + bd d t = 0) :
    ∃ e : Finset (Fin m) → ℤ, IsChain (A ∩ B) p e ∧ ∀ t, bd e t = bd c t := by
  cases p with
  | zero => exact balance_zero a ha hc
  | succ q =>
    have eq : bd c = -bd d := by
      funext t
      change bd c t = -bd d t
      have := hz t
      omega
    have hb : IsChain B q (bd c) := eq ▸ chain_neg (chain_boundary hB hd)
    exact hI q (bd c) (chain_inter (chain_boundary hA hc) hb) (bd_bd c)

theorem acyclic_union_of_inter (hA : IsComplex A) (hB : IsComplex B) (a : Fin m)
    (haA : {a} ∈ A) (haB : {a} ∈ B) (hAcA : Acyclic A) (hAcB : Acyclic B)
    (hI : Acyclic (A ∩ B)) : Acyclic (A ∪ B) := by
  classical
  intro k z hzc hz
  obtain ⟨x,y,hx,hy,hxy⟩ := split_union hzc
  have hz' (t : Finset (Fin m)) : bd x t + bd y t = 0 := by
    rw [←bd_sum, hxy, hz]
  obtain ⟨e,he,hbe⟩ := balance_split hA hB a (Finset.mem_inter.mpr ⟨haA,haB⟩) hI hx hy hz'
  have heA := chain_mono (Finset.inter_subset_left : A ∩ B ⊆ A) he
  have heB := chain_mono (Finset.inter_subset_right : A ∩ B ⊆ B) he
  obtain ⟨u,hu,hbu⟩ := hAcA k (x-e) (chain_sub hx heA) (fun t => by rw [bd_diff,hbe,sub_self])
  obtain ⟨v,hv,hbv⟩ := hAcB k (y+e) (chain_add hy heB) (fun t => by rw [bd_sum,hbe,add_comm,hz'])
  refine ⟨u+v,chain_add (chain_mono Finset.subset_union_left hu)
    (chain_mono Finset.subset_union_right hv),?_⟩
  intro t
  rw [bd_sum,hbu,hbv,←hxy]
  simp only [Pi.sub_apply,Pi.add_apply]
  omega

theorem acyclic_inter_of_union (hA : IsComplex A) (hB : IsComplex B)
    (hAcA : Acyclic A) (hAcB : Acyclic B) (hU : Acyclic (A ∪ B)) : Acyclic (A ∩ B) := by
  classical
  intro k z hzc hz
  obtain ⟨u,hu,hbu⟩ := hAcA k z (chain_mono Finset.inter_subset_left hzc) hz
  obtain ⟨v,hv,hbv⟩ := hAcB k z (chain_mono Finset.inter_subset_right hzc) hz
  obtain ⟨f,hf,hbf⟩ := hU (k+1) (u-v)
    (chain_sub (chain_mono Finset.subset_union_left hu) (chain_mono Finset.subset_union_right hv))
    (fun t => by rw [bd_diff,hbu,hbv,sub_self])
  obtain ⟨x,y,hx,hy,hxy⟩ := split_union hf
  have heq : u - bd x = v + bd y := by
    funext t
    have he := hbf t
    rw [←hxy,bd_sum] at he
    simp only [Pi.add_apply,Pi.sub_apply] at he ⊢
    omega
  have hleft := chain_sub hu (chain_boundary hA hx)
  have hright := chain_add hv (chain_boundary hB hy)
  refine ⟨u - bd x, chain_inter hleft (heq ▸ hright), ?_⟩
  intro t
  rw [bd_diff,bd_bd,hbu,sub_zero]

/-- The gluing criterion for the original augmented integral chains. -/
theorem acyclic_union_iff_inter (hA : IsComplex A) (hB : IsComplex B) (a : Fin m)
    (haA : {a} ∈ A) (haB : {a} ∈ B) (hAcA : Acyclic A) (hAcB : Acyclic B) :
    Acyclic (A ∪ B) ↔ Acyclic (A ∩ B) :=
  ⟨acyclic_inter_of_union hA hB hAcA hAcB, acyclic_union_of_inter hA hB a haA haB hAcA hAcB⟩

theorem isComplex_union (hA : IsComplex A) (hB : IsComplex B) : IsComplex (A ∪ B) := by
  refine ⟨fun s hs => (Finset.mem_union.mp hs).elim (hA.1 s) (hB.1 s), ?_⟩
  intro s hs t ht hsub
  exact (Finset.mem_union.mp hs).elim
    (fun h => Finset.mem_union_left _ (hA.2 s h t ht hsub))
    (fun h => Finset.mem_union_right _ (hB.2 s h t ht hsub))

theorem hasDim_union_of_card_le {n : ℕ} (hd : HasDim A n) (hb : ∀ s ∈ B, s.card ≤ n+1) :
    HasDim (A ∪ B) n := by
  obtain ⟨s,hs,hc⟩ := hd.1
  exact ⟨⟨s,Finset.mem_union_left B hs,hc⟩,
    fun t ht => (Finset.mem_union.mp ht).elim (hd.2 t) (hb t)⟩

end W01MO364725.Gluing
