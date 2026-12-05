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
      subst m
      simpa only [Finset.prod_empty] using normZeroResidues_zmod_one_card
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
