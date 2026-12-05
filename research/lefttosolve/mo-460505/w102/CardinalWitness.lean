import ClosedRestriction

namespace OMA.S_mo_460505.CardinalWitness

open PlaneIntersection ClosedRestriction

variable {S : Type} [Finite S] {L : Set (Set S)}

/-- If a plane has more than k² points, the k secants through an exterior
point and any one additional line through it cannot cover the plane. -/
theorem lobachevsky_of_large_planes (hL : IsLinearSpace L) {k : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ a ∈ L, a.ncard = k) (hm : ∀ P, IsPlane L P → k^2 < P.ncard) :
    IsLobachevsky L := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  intro P hP D hD hDP x hx
  have hxt (d : D) : x ≠ d.val := fun e => hx.2 (e.symm ▸ d.property)
  have exists_secant (d : D) : ∃ a : Set S, a ∈ L ∧ x ∈ a ∧ d.val ∈ a :=
    (hL.2 x d.val (hxt d)).exists
  let sec (d : D) : Set S := Classical.choose (exists_secant d)
  have hs (d : D) : sec d ∈ L ∧ x ∈ sec d ∧ d.val ∈ sec d :=
    Classical.choose_spec (exists_secant d)
  have another (b : Set S) (hb : b ∈ L) (hxb : x ∈ b) :
      ∃ a ∈ L, x ∈ a ∧ a ⊆ P \ D ∧ a ≠ b := by
    let row : Option D → Set S := fun i => i.elim b sec
    have row_spec (i : Option D) : row i ∈ L ∧ x ∈ row i := by
      cases i with
      | none => exact ⟨hb, hxb⟩
      | some d => exact ⟨(hs d).1, (hs d).2.1⟩
    have escape : ∃ y ∈ P, ∀ i, y ∉ row i := by
      by_contra h
      push_neg at h
      let part (i : Option D) := (row i).toFinset.erase x
      have cover : P.toFinset.erase x ⊆ Finset.univ.biUnion part := by
        intro y hy
        obtain ⟨hne, hyP⟩ := Finset.mem_erase.mp hy
        obtain ⟨i, hi⟩ := h y (by simpa using hyP)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_erase.mpr
          ⟨hne, by simpa using hi⟩⟩
      have size (i : Option D) : (part i).card = k-1 := by
        have he := Finset.card_erase_add_one (s := (row i).toFinset) (a := x)
          (by simpa using (row_spec i).2)
        rw [← Set.ncard_eq_toFinset_card', hk _ (row_spec i).1] at he
        dsimp [part]
        omega
      have bound := (Finset.card_le_card cover).trans Finset.card_biUnion_le
      simp only [size, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
        Fintype.card_option, Set.fintypeCard_eq_ncard, hk D hD] at bound
      have he := Finset.card_erase_add_one (s := P.toFinset) (a := x) (by simpa using hx.1)
      rw [← Set.ncard_eq_toFinset_card'] at he
      have hsq : (k+1)*(k-1)+1 = k^2 := by
        cases k with
        | zero => omega
        | succ j => simp only [Nat.succ_sub_one]; ring
      have hbig := hm P hP
      omega
    obtain ⟨y, hyP, avoid⟩ := escape
    have hxy : x ≠ y := fun e => avoid none (e ▸ hxb)
    obtain ⟨a, ⟨ha, hxa, hya⟩, _⟩ := hL.2 x y hxy
    have haP := plane_isClosed hP a ha x hx.1 y hyP hxy hxa hya
    refine ⟨a, ha, hxa, ?_, fun he => avoid none (show y ∈ b from he ▸ hya)⟩
    intro t hta
    refine ⟨haP hta, ?_⟩
    intro htd
    let d : D := ⟨t, htd⟩
    have he : a = sec d := (hL.2 x t (hxt d)).unique
      ⟨ha, hxa, hta⟩ (hs d)
    exact avoid (some d) (show y ∈ sec d from he ▸ hya)
  obtain ⟨d, hd, _⟩ := hL.1 D hD
  let p : D := ⟨d, hd⟩
  obtain ⟨a, ha, hxa, haa, _⟩ := another (sec p) (hs p).1 (hs p).2.1
  obtain ⟨b, hb, hxb, hbb, hba⟩ := another a ha hxa
  exact ⟨a, ha, b, hb, Ne.symm hba, hxa, hxb, haa, hbb⟩

/-- Uniform lines and triangle hulls with k² < m < v already give a
witness on the closed hull of a noncoplanar quadruple. -/
theorem witness_of_cardinalities (hL : IsLinearSpace L) {k m : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ a ∈ L, a.ncard = k) (hm : ∀ P, IsPlane L P → P.ncard = m)
    (hkm : k^2 < m) (hmv : m < (Set.univ : Set S).ncard) :
    ∃ (T : Type) (_ : Fintype T) (M : Set (Set T)),
      IsLinearSpace M ∧ IsThreeDim M ∧ IsBalanced M ∧ IsLobachevsky M := by
  have hk_sq : k ≤ k^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right k (by omega)
  have hkv : k < (Set.univ : Set S).ncard := hk_sq.trans_lt (hkm.trans hmv)
  have h2v : 1 < (Set.univ : Set S).ncard := by omega
  obtain ⟨x, _, y, _, hxy⟩ := (Set.one_lt_ncard_iff_nontrivial (s := Set.univ)).mp h2v
  obtain ⟨D, ⟨hD, hxD, hyD⟩, _⟩ := hL.2 x y hxy
  have hDv : D.ncard < (Set.univ : Set S).ncard := by rwa [hk _ hD]
  obtain ⟨z, _, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hDv
  have hxz : x ≠ z := fun e => hz (e ▸ hxD)
  have hyz : y ≠ z := fun e => hz (e ▸ hyD)
  have hn : ¬ Collinear L {x,y,z} := by
    rintro ⟨a, ha, hs⟩
    have he : a = D := (hL.2 x y hxy).unique
      ⟨ha, hs (by simp), hs (by simp)⟩ ⟨hD, hxD, hyD⟩
    exact hz (he ▸ hs (show z ∈ ({x,y,z} : Set S) by simp))
  have hP : IsPlane L (hull L {x,y,z}) := ⟨x,y,z,hxy,hxz,hyz,hn,rfl⟩
  have hPv : (hull L {x,y,z}).ncard < (Set.univ : Set S).ncard := by rwa [hm _ hP]
  obtain ⟨w, _, hw⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hPv
  have hb : IsBalanced L :=
    ⟨fun a ha b hb => (hk a ha).trans (hk b hb).symm,
      fun P Q hP' hQ => (hm P hP').trans (hm Q hQ).symm⟩
  have hLo := lobachevsky_of_large_planes hL hk2 hk (fun P hp => (hm P hp).symm ▸ hkm)
  exact witness_of_triangle_exterior hL hb hLo hxy hxz hyz hn hw

#print axioms lobachevsky_of_large_planes
#print axioms witness_of_cardinalities

end OMA.S_mo_460505.CardinalWitness
