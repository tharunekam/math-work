namespace Fleet661

/-- An integer coordinate in a translated copy of the standard residue box. -/
def residueTileCoord (M u : ℕ) (r : ZMod M) : ℤ :=
  (M : ℤ) * (u : ℤ) + (r.val : ℤ)

lemma residueTileCoord_cast (M u : ℕ) [NeZero M] (r : ZMod M) :
    ((residueTileCoord M u r : ℤ) : ZMod M) = r := by
  simp only [residueTileCoord, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

lemma residueTileCoord_eq_iff (M : ℕ) [NeZero M] {u v : ℕ} {r s : ZMod M} :
    residueTileCoord M u r = residueTileCoord M v s ↔ u = v ∧ r = s := by
  constructor
  · intro h
    have hrs : r = s := by
      simpa only [residueTileCoord_cast] using congrArg (fun z : ℤ => (z : ZMod M)) h
    subst s
    have hmul : (M : ℤ) * (u : ℤ) = (M : ℤ) * (v : ℤ) := add_right_cancel h
    have hM : (M : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have huv : (u : ℤ) = (v : ℤ) := mul_left_cancel₀ hM hmul
    exact ⟨by exact_mod_cast huv, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def residueTilePoint (M : ℕ) (z : (ZMod M × ZMod M) × (ℕ × ℕ)) : ℤ × ℤ :=
  (residueTileCoord M z.2.1 z.1.1, residueTileCoord M z.2.2 z.1.2)

lemma residueTilePoint_injective (M : ℕ) [NeZero M] :
    Function.Injective (residueTilePoint M) := by
  rintro ⟨⟨r,s⟩,u,v⟩ ⟨⟨r',s'⟩,u',v'⟩ he
  have h1 := (residueTileCoord_eq_iff M).mp
    (show residueTileCoord M u r = residueTileCoord M u' r' from congrArg Prod.fst he)
  have h2 := (residueTileCoord_eq_iff M).mp
    (show residueTileCoord M v s = residueTileCoord M v' s' from congrArg Prod.snd he)
  exact Prod.ext (Prod.ext h1.2 h2.2) (Prod.ext h1.1 h2.1)

def residueTileSet (M T : ℕ) (S : Finset (ZMod M × ZMod M)) : Finset (ℤ × ℤ) :=
  (S ×ˢ ((Finset.range T) ×ˢ (Finset.range T))).image (residueTilePoint M)

theorem residueTileSet_card (M T : ℕ) [NeZero M] (S : Finset (ZMod M × ZMod M)) :
    (residueTileSet M T S).card = S.card * T ^ 2 := by
  rw [residueTileSet, Finset.card_image_of_injective _ (residueTilePoint_injective M)]
  simp only [Finset.card_product, Finset.card_range, pow_two]

lemma residueTileSet_mem_residue {M T : ℕ} [NeZero M] {S : Finset (ZMod M × ZMod M)}
    {z : ℤ × ℤ} (hz : z ∈ residueTileSet M T S) :
    ((z.1 : ZMod M), (z.2 : ZMod M)) ∈ S := by
  obtain ⟨⟨⟨r,s⟩,u,v⟩, h, rfl⟩ := Finset.mem_image.mp hz
  simpa only [residueTilePoint, residueTileCoord_cast] using (Finset.mem_product.mp h).1

lemma residueTileCoord_bounds (M T u : ℕ) [NeZero M] (r : ZMod M) (hu : u < T) :
    0 ≤ residueTileCoord M u r ∧ residueTileCoord M u r ≤ (M : ℤ) * T := by
  have hr : (r.val : ℤ) < (M : ℤ) := by exact_mod_cast r.val_lt
  have hu' : (u : ℤ) + 1 ≤ (T : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt hu)
  have hm := mul_le_mul_of_nonneg_left hu' (show (0 : ℤ) ≤ (M : ℤ) by positivity)
  unfold residueTileCoord
  constructor
  · positivity
  · nlinarith

lemma residueTileSet_bounds {M T : ℕ} [NeZero M] {S : Finset (ZMod M × ZMod M)}
    {z : ℤ × ℤ} (hz : z ∈ residueTileSet M T S) :
    (0 ≤ z.1 ∧ z.1 ≤ (M : ℤ) * T) ∧ (0 ≤ z.2 ∧ z.2 ≤ (M : ℤ) * T) := by
  obtain ⟨⟨⟨r,s⟩,u,v⟩, h, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_product.mp h).2
  exact ⟨residueTileCoord_bounds M T u r (Finset.mem_range.mp hu),
    residueTileCoord_bounds M T v s (Finset.mem_range.mp hv)⟩

lemma residueTileSet_squaredDelta_le {M T : ℕ} [NeZero M]
    {S U : Finset (ZMod M × ZMod M)} {a b : ℤ × ℤ}
    (ha : a ∈ residueTileSet M T S) (hb : b ∈ residueTileSet M T U) :
    integerSquaredDelta a b ≤ (M : ℤ) * ((2 * M * T^2 : ℕ) : ℤ) := by
  obtain ⟨ha1, ha2⟩ := residueTileSet_bounds ha
  obtain ⟨hb1, hb2⟩ := residueTileSet_bounds hb
  have hsq {x y L : ℤ} (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L) :
      (x - y)^2 ≤ L^2 := by
    have hprod := mul_nonneg (show 0 ≤ L - (x - y) by omega)
      (show 0 ≤ L + (x - y) by omega)
    nlinarith
  calc
    integerSquaredDelta a b ≤ ((M : ℤ) * T)^2 + ((M : ℤ) * T)^2 :=
      add_le_add (hsq ha1 hb1) (hsq ha2 hb2)
    _ = (M : ℤ) * ((2 * M * T^2 : ℕ) : ℤ) := by push_cast; ring

/-- Any set of nonzero isotropic residues gives a full mask of tiles opposite
the zero class, with exact Euclidean cardinalities and a represented quotient palette. -/
theorem exists_residueTile_plane_colors (M T : ℕ) [NeZero M]
    (S : Finset (ZMod M × ZMod M))
    (hzero : (0, 0) ∉ S) (hnorm : ∀ r ∈ S, r.1^2 + r.2^2 = 0)
    (hRepM : ∃ x y : ℕ, M = x^2 + y^2) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = S.card * T^2 ∧ B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2 * M * T^2)).card := by
  classical
  let U : Finset (ZMod M × ZMod M) := {(0,0)}
  let A := residueTileSet M T S
  let B := residueTileSet M T U
  have hzB (b : ℤ × ℤ) (hb : b ∈ B) : ((b.1 : ZMod M), (b.2 : ZMod M)) = (0,0) :=
    Finset.mem_singleton.mp (residueTileSet_mem_residue hb)
  have hd : Disjoint (A.image integerPlanePoint) (B.image integerPlanePoint) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hz'
    have hba := integerPlanePoint_injective heq
    subst b
    have hra := residueTileSet_mem_residue ha
    rw [hzB a hb] at hra
    exact hzero hra
  refine ⟨A.image integerPlanePoint, B.image integerPlanePoint, ?_, ?_, hd, ?_⟩
  · rw [Finset.card_image_of_injective _ integerPlanePoint_injective]
    exact residueTileSet_card M T S
  · rw [Finset.card_image_of_injective _ integerPlanePoint_injective]
    simpa [B, U] using residueTileSet_card M T U
  · apply integer_crossDistanceSet_card_le_represented_quotients A B M _
      (Nat.pos_of_ne_zero (NeZero.ne M)) hRepM
    · intro a ha
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [Int.cast_add, Int.cast_pow] using hnorm _ (residueTileSet_mem_residue ha)
    · intro b hb
      have h := hzB b hb
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.fst h),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.snd h)⟩
    · intro a ha b hb
      exact residueTileSet_squaredDelta_le ha hb

/-- All nonzero isotropic residues versus the zero residue. -/
theorem exists_unequal_normZero_plane_colors (M T : ℕ) [NeZero M]
    (hRepM : ∃ x y : ℕ, M = x^2 + y^2) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = ((normZeroResidues (ZMod M)).card - 1) * T^2 ∧
      B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2 * M * T^2)).card := by
  classical
  let S := (normZeroResidues (ZMod M)).erase (0,0)
  have hmem : ((0,0) : ZMod M × ZMod M) ∈ normZeroResidues (ZMod M) := by
    simp [mem_normZeroResidues]
  have hc : S.card = (normZeroResidues (ZMod M)).card - 1 :=
    Finset.card_erase_of_mem hmem
  obtain ⟨A, B, ha, hb, hd, hk⟩ := exists_residueTile_plane_colors M T S
    (Finset.notMem_erase _ _) (fun r hr => mem_normZeroResidues.mp (Finset.mem_of_mem_erase hr))
    hRepM
  exact ⟨A, B, ha.trans (congrArg (fun n : ℕ => n * T^2) hc), hb, hd, hk⟩

end Fleet661
