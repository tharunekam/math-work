namespace Fleet661

/-- The residue pairs whose sum of two squares is zero in a finite ring. -/
noncomputable def normZeroResidues (R : Type*) [CommRing R] [Fintype R] :
    Finset (R × R) := by
  classical
  exact Finset.univ.filter fun z : R × R => z.1 ^ 2 + z.2 ^ 2 = 0

@[simp] lemma mem_normZeroResidues {R : Type*} [CommRing R] [Fintype R] {z : R × R} :
    z ∈ normZeroResidues R ↔ z.1 ^ 2 + z.2 ^ 2 = 0 := by
  classical
  simp [normZeroResidues]

lemma natCast_mem_normZeroResidues_iff (m : ℕ) [NeZero m] (x y : ℕ) :
    ((x : ZMod m), (y : ZMod m)) ∈ normZeroResidues (ZMod m) ↔ m ∣ x ^ 2 + y ^ 2 := by
  rw [mem_normZeroResidues]
  simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (x ^ 2 + y ^ 2) m)

/-- At a split prime the two isotropic lines meet only at the origin. -/
theorem split_prime_normZeroResidues_card {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (normZeroResidues (ZMod p)).card = 2 * p - 1 := by
  classical
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    norm_num at hp4
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p % 4 ≠ 3)
  have hr2 : r ^ 2 = -1 := by
    rw [pow_two]
    exact hr.symm
  let V : Finset (ZMod p × ZMod p) :=
    ({0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let H : Finset (ZMod p × ZMod p) :=
    ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ ({0} : Finset (ZMod p))
  have hVH : Disjoint V H := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y⟩ hx hy
    have hx0 : x = 0 := by simpa [V] using hx
    simpa [H, hx0] using hy
  have haxes (w : ZMod p × ZMod p) : w ∈ V ∪ H ↔ w.1 * w.2 = 0 := by
    rcases w with ⟨x, y⟩
    by_cases hx : x = 0 <;> simp [V, H, hx, mul_eq_zero]
  have hprod (a : ZMod p × ZMod p) :
      (splitCoordinates r a).1 * (splitCoordinates r a).2 = a.1 ^ 2 + a.2 ^ 2 := by
    simpa [splitCoordinates] using (splitCoordinates_cross_product r hr2 a (0, 0))
  have hi := splitCoordinates_injective hp2 r hr2
  have hs := Finite.surjective_of_injective hi
  have he : (normZeroResidues (ZMod p)).image (splitCoordinates r) = V ∪ H := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      exact (haxes _).mpr ((hprod a).trans (mem_normZeroResidues.mp ha))
    · intro hw
      obtain ⟨a, rfl⟩ := hs w
      exact Finset.mem_image.mpr ⟨a, mem_normZeroResidues.mpr
        ((hprod a).symm.trans ((haxes _).mp hw)), rfl⟩
  have hV : V.card = p := by simp [V, ZMod.card]
  have hH : H.card = p - 1 := by
    simp [H, Finset.card_erase_of_mem, ZMod.card]
  calc
    (normZeroResidues (ZMod p)).card =
        ((normZeroResidues (ZMod p)).image (splitCoordinates r)).card :=
      (Finset.card_image_of_injective _ hi).symm
    _ = 2 * p - 1 := by
      rw [he, Finset.card_union_of_disjoint hVH, hV, hH]
      have hp : Nat.Prime p := Fact.out
      have hp0 := hp.pos
      omega

end Fleet661
