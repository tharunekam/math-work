import CardinalWitness
import LobachevskyBound

namespace OMA.S_mo_460505.CardinalWitness

/-- The registered finite existence question is equivalent to finding a
linear space with two uniform flat sizes separated by k² < m < v. -/
theorem existence_iff_uniform_sizes :
    (∃ (T : Type) (_ : Fintype T) (M : Set (Set T)),
      IsLinearSpace M ∧ IsThreeDim M ∧ IsBalanced M ∧ IsLobachevsky M) ↔
    (∃ (S : Type) (_ : Fintype S) (L : Set (Set S)) (k m : ℕ),
      IsLinearSpace L ∧ 2 ≤ k ∧ (∀ a ∈ L, a.ncard = k) ∧
      (∀ P, IsPlane L P → P.ncard = m) ∧ k^2 < m ∧ m < (Set.univ : Set S).ncard) := by
  constructor
  · rintro ⟨S, hs, L, hL, h3, hb, hLo⟩
    letI : Fintype S := hs
    obtain ⟨x,y,z,w,hd,hn,hNo,_⟩ := h3
    have hxy : x ≠ y := by
      intro he
      apply (List.nodup_cons.mp hd).1
      simp [he]
    obtain ⟨D, ⟨hD, hxD, hyD⟩, _⟩ := hL.2 x y hxy
    have escape : ∃ c : S, c ∉ D := by
      by_contra h
      push_neg at h
      exact hn ⟨D, hD, fun c _ => h c⟩
    obtain ⟨c, hc⟩ := escape
    have hnc : ¬ Collinear L {x,y,c} := by
      rintro ⟨a, ha, hAa⟩
      have he : a = D := (hL.2 x y hxy).unique
        ⟨ha, hAa (by simp), hAa (by simp)⟩ ⟨hD, hxD, hyD⟩
      exact hc (he ▸ hAa (show c ∈ ({x,y,c} : Set S) by simp))
    let P := hull L {x,y,c}
    have hP : IsPlane L P := ⟨x,y,c,hxy,fun he => hc (he ▸ hxD),
      fun he => hc (he ▸ hyD),hnc,rfl⟩
    have hproper : P ≠ Set.univ := fun he => hNo P hP (he.symm ▸ Set.subset_univ _)
    have hk : ∀ a ∈ L, a.ncard = D.ncard := fun a ha => hb.1 a ha D hD
    have h2 := (LobachevskyBound.plane_pencil_lower_bound hL hLo hP hk).1
    exact ⟨S, hs, L, D.ncard, P.ncard, hL, h2, hk, fun Q hQ => hb.2 Q P hQ hP,
      LobachevskyBound.plane_larger_than_square hL hLo hP hk,
      Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hproper)⟩
  · rintro ⟨S, hs, L, k, m, hL, h2, hk, hm, hkm, hmv⟩
    letI : Fintype S := hs
    exact witness_of_cardinalities hL h2 hk hm hkm hmv

#print axioms existence_iff_uniform_sizes

end OMA.S_mo_460505.CardinalWitness
