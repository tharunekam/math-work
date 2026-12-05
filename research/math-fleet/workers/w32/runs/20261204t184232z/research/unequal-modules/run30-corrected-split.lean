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
  change ((x : ZMod m)^2 + (y : ZMod m)^2 = 0) ↔ m ∣ x^2 + y^2
  calc
    _ ↔ (Nat.castRingHom (ZMod m) (x^2 + y^2) = 0) := by
      simp only [map_add, map_pow] <;> rfl
    _ ↔ _ := CharP.cast_eq_zero_iff (ZMod m) m (x^2 + y^2)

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
    have hx0 : x = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have hxne : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hy).1).1
    exact hxne hx0
  have haxes (w : ZMod p × ZMod p) : w ∈ V ∪ H ↔ w.1 * w.2 = 0 := by
    rcases w with ⟨x, y⟩
    change (x, y) ∈ V ∪ H ↔ x * y = 0
    simp only [V, H, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, Finset.mem_singleton, and_true, mul_eq_zero]
    tauto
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

namespace Fleet661

lemma normZeroResidues_card_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] (e : R ≃+* S) :
    (normZeroResidues R).card = (normZeroResidues S).card := by
  classical
  refine Finset.card_bij (fun z _ => (e z.1, e z.2)) ?_ ?_ ?_
  · intro z hz
    apply mem_normZeroResidues.mpr
    simpa only [map_add, map_pow, map_zero] using congrArg (e : R → S) (mem_normZeroResidues.mp hz)
  · intro a ha b hb he
    apply Prod.ext
    · exact e.injective (congrArg (Prod.fst : S × S → S) he)
    · exact e.injective (congrArg (Prod.snd : S × S → S) he)
  · intro z hz
    refine ⟨(e.symm z.1, e.symm z.2), mem_normZeroResidues.mpr ?_, ?_⟩
    · simpa only [map_add, map_pow, map_zero] using
        congrArg (e.symm : S → R) (mem_normZeroResidues.mp hz)
    · exact Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

lemma normZeroResidues_card_prod (R S : Type*) [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] :
    (normZeroResidues (R × S)).card = (normZeroResidues R).card * (normZeroResidues S).card := by
  classical
  let e := ringPointProductEquiv R S
  have hm (z : (R × S) × (R × S)) :
      z ∈ normZeroResidues (R × S) ↔ e z ∈ normZeroResidues R ×ˢ normZeroResidues S := by
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [Finset.mem_product]
    simp only [mem_normZeroResidues]
    change ((a ^ 2 + c ^ 2, b ^ 2 + d ^ 2) : R × S) = (0, 0) ↔
      a ^ 2 + c ^ 2 = 0 ∧ b ^ 2 + d ^ 2 = 0
    constructor
    · intro h
      exact ⟨congrArg (Prod.fst : R × S → R) h, congrArg (Prod.snd : R × S → S) h⟩
    · rintro ⟨hr, hs⟩
      exact Prod.ext hr hs
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => e z) (fun z hz => (hm z).mp hz) ?_ ?_
  · intro a ha b hb he
    exact e.injective he
  · intro z hz
    exact ⟨e.symm z, (hm _).mpr (by simpa only [e.apply_symm_apply] using hz),
      e.apply_symm_apply z⟩

theorem zmod_normZeroResidues_card_coprime (m n : ℕ) [NeZero m] [NeZero n]
    (hc : m.Coprime n) :
    (normZeroResidues (ZMod (m * n))).card =
      (normZeroResidues (ZMod m)).card * (normZeroResidues (ZMod n)).card :=
  (normZeroResidues_card_ringEquiv (ZMod.chineseRemainder hc)).trans
    (normZeroResidues_card_prod (ZMod m) (ZMod n))

lemma normZeroResidues_zmod_one_card : (normZeroResidues (ZMod 1)).card = 1 := by
  classical
  have hfull : normZeroResidues (ZMod 1) = Finset.univ := by
    ext z
    simp only [mem_normZeroResidues, Finset.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hfull, Finset.card_univ, Fintype.card_prod, ZMod.card, one_mul]

/-- Exact count of the lattice residue pairs of norm divisible by a product
of distinct split primes. -/
theorem splitPrimeProduct_normZeroResidues_card (P : Finset ℕ) (M : ℕ) [NeZero M]
    (hM : M = ∏ p ∈ P, p) (hP : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    (normZeroResidues (ZMod M)).card = ∏ p ∈ P, (2 * p - 1) := by
  classical
  have result (S : Finset ℕ) : ∀ (m : ℕ) [NeZero m], m = (∏ p ∈ S, p) →
      (∀ p ∈ S, Nat.Prime p ∧ p % 4 = 1) →
      (normZeroResidues (ZMod m)).card = ∏ p ∈ S, (2 * p - 1) := by
    induction S using Finset.induction_on with
    | empty =>
      intro m _ hm _
      have hm1 : m = 1 := by simpa only [Finset.prod_empty] using hm
      rw [Finset.prod_empty]
      exact (normZeroResidues_card_ringEquiv (ZMod.ringEquivCongr hm1)).trans
        normZeroResidues_zmod_one_card
    | @insert p S hps ih =>
      intro m _ hm hall
      let d : ℕ := ∏ q ∈ S, q
      have hp := hall p (Finset.mem_insert_self p S)
      have hS : ∀ q ∈ S, Nat.Prime q ∧ q % 4 = 1 :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hd : 0 < d := Finset.prod_pos fun q hq => (hS q hq).1.pos
      let : NeZero d := ⟨hd.ne'⟩
      let : Fact p.Prime := ⟨hp.1⟩
      have hmd : m = p * d := by simpa only [Finset.prod_insert hps, d] using hm
      have hcop : p.Coprime d := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        apply (Nat.coprime_primes hp.1 (hS q hq).1).mpr
        intro he
        subst q
        exact hps hq
      calc
        (normZeroResidues (ZMod m)).card = (normZeroResidues (ZMod (p * d))).card :=
          normZeroResidues_card_ringEquiv (ZMod.ringEquivCongr hmd)
        _ = (normZeroResidues (ZMod p)).card * (normZeroResidues (ZMod d)).card :=
          zmod_normZeroResidues_card_coprime p d hcop
        _ = ∏ q ∈ insert p S, (2 * q - 1) := by
          rw [split_prime_normZeroResidues_card hp.2, ih d rfl hS, Finset.prod_insert hps]
  exact result P M hM hP

end Fleet661

namespace Fleet661

open scoped BigOperators

theorem exists_prime_one_mod_four_finset_card (k : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧ S.card = k := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq
    (q := 4) (a := 1) (by decide) (by decide)
  obtain ⟨S, hS, hk⟩ := hinf.exists_subset_card_eq k
  exact ⟨S, fun _ hp => hS hp, hk⟩

theorem exists_prime_one_mod_four_split_product_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
      C < ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨S, hS, hcard⟩ := exists_prime_one_mod_four_finset_card k
  refine ⟨S, hS, hk.trans_le ?_⟩
  calc
    (3 / 2 : ℝ) ^ k = ∏ _p ∈ S, (3 / 2 : ℝ) := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => by norm_num)
      intro p hp
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
      have hpos : 0 < (p : ℝ) := by linarith
      have hfrac : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
      linarith

end Fleet661
