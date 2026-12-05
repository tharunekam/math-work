namespace Fleet661

open scoped BigOperators

/-- The bounded split-prime family yields a palette cutoff depending only on
the large population n and the number r of selected split primes. -/
theorem bounded_split_family_planar_masks (r : ℕ) (hr : 0 < r) :
    ∃ H : ℕ, 0 < H ∧ H ≤ (2 * (((4^(2*r))*r)^2 + 1))^r ∧
      ∀ n : ℕ, H^2 ≤ n →
        ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
          A.card = n ∧ B.card = n/H ∧ Disjoint A B ∧
          (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (16*n/2^r)).card := by
  classical
  obtain ⟨P,hcard,hspec,_⟩ := exists_bounded_splitPrime_family r
  let M : ℕ := ∏ p ∈ P, p
  let F : ℕ := ∏ p ∈ P, (2*p-1)
  let H := F-1
  let Q := ((4^(2*r))*r)^2+1
  have hP : ∀ p ∈ P, p.Prime ∧ p%4=1 := fun p hp => ⟨(hspec p hp).1,(hspec p hp).2.1⟩
  have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨p₀,hp₀⟩ := Finset.card_pos.mp (show 0 < P.card by rwa [hcard])
  have hMdvd : p₀ ∣ M := Finset.dvd_prod_of_mem (fun p : ℕ => p) hp₀
  have hMtwo := (hP p₀ hp₀).1.two_le.trans (Nat.le_of_dvd hM hMdvd)
  have hpow : 2 ≤ (2:ℕ)^r := by
    cases r with
    | zero => omega
    | succ j =>
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
  have hfour : 4 ≤ 2^r*M := Nat.mul_le_mul hpow hMtwo
  have hgain : 3*(2^r*M) ≤ 4*F := by
    simpa only [mul_assoc] using large_split_factors_product_lower P r hr hcard
      (fun p hp => (hspec p hp).2.2.1)
  have hcredit : 2^r*M ≤ 2*H := by
    dsimp only [H]
    omega
  have hH : 0 < H := by omega
  have hFbound : F ≤ (2*Q)^r := by
    calc
      F ≤ ∏ _p ∈ P, (2*Q) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hh : p ≤ Q := (hspec p hp).2.2.2
        omega
      _ = (2*Q)^r := by rw [Finset.prod_const,hcard]
  refine ⟨H,hH,(Nat.sub_le F 1).trans hFbound,?_⟩
  intro n hn
  let T := (n/H).sqrt+1
  have hcap := interpolation_color_card_upper H n T hH hn rfl
  have hlarge := interpolation_color_card_lower H n T hH rfl
  have hsmall : n/H ≤ T^2 := (Nat.lt_succ_sqrt' (n/H)).le
  have hcut : 2*M*T^2 ≤ 16*n/2^r := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^r)).mpr
    calc
      (2*M*T^2)*2^r = 2*(2^r*M)*T^2 := by ring
      _ ≤ 2*(2*H)*T^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcredit)
      _ = 4*(H*T^2) := by ring
      _ ≤ 4*(4*n) := Nat.mul_le_mul_left 4 hcap
      _ = 16*n := by ring
  obtain ⟨A,B,hA,hB,hd,hk⟩ := exists_splitPrimeProduct_plane_colors P M T rfl hP
  have hnA : n ≤ A.card := by rw [hA]; exact hlarge
  have hnB : n/H ≤ B.card := hB.symm ▸ hsmall
  have hmono : representedNatUpTo (2*M*T^2) ⊆ representedNatUpTo (16*n/2^r) := by
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_representedNatUpTo_iff.mp hs
    exact mem_representedNatUpTo_iff.mpr ⟨hs₁.trans hcut,hs₂⟩
  have hmin := unequalCrossMinimum_le_of_large_masks hnA hnB hd
  obtain ⟨U,V,hu,hv,huv,hcount⟩ := unequalCrossMinimum_attained n (n/H)
  exact ⟨U,V,hu,hv,huv,hcount.trans_le (hmin.trans (hk.trans (Finset.card_le_card hmono)))⟩

end Fleet661
