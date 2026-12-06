import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R2

/-! An affine form of the canonical coherent-center theorem for Erdős 687(iii).
The cost of a center is the product of the small primes which miss it. -/

namespace Fleet687.AffineCenter

open Finset Nat Real Filter

private theorem affine_at {M W x : ℕ}
    (near : ∀ t : ℕ, (∀ p ∈ primesLE x, M*p ≤ x → p ∣ t) →
      ∃ q ∈ primesLE (W*x), x < q ∧ (t+q).Coprime (primorial x))
    (s B : ℕ) (cop : B.Coprime s)
    (aligned : ∀ p ∈ primesLE x, M*p ≤ x → p ∣ s ∨ p ∣ B) :
    ∃ q ∈ primesLE (W*x), x < q ∧ (s+B*q).Coprime (primorial x) := by
  classical
  let S := (primesLE x).filter fun p => ¬p ∣ B
  let D := ∏ p ∈ S, p
  have two : (B*B).Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨prime, miss⟩ := mem_filter.mp hp
    have pp := (mem_primesLE.mp prime).2
    exact (pp.coprime_iff_not_dvd.mpr (fun h => (pp.dvd_mul.mp h).elim miss miss)).symm
  obtain ⟨N, zero, one⟩ := Nat.chineseRemainder two 0 1
  obtain ⟨u, hu⟩ := Nat.modEq_zero_iff_dvd.mp zero
  rw [hu] at one
  let t := s*B*u
  have aligned' (p : ℕ) (hp : p ∈ primesLE x) (small : M*p ≤ x) : p ∣ t := by
    rcases aligned p hp small with ps | pB
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ps B) u
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pB s) u
  obtain ⟨q, prime, high, safe⟩ := near t aligned'
  refine ⟨q, prime, high, ?_⟩
  by_contra bad
  obtain ⟨p, pp, psum, pprim⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  by_cases pB : p ∣ B
  · have ps : p ∣ s := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub psum (dvd_mul_of_dvd_left pB q)
    exact pp.ne_one (Nat.eq_one_of_dvd_coprimes cop pB ps)
  · have hp : p ∈ S := mem_filter.mpr ⟨mem_primesLE.mpr ⟨pp.dvd_primorial_iff.mp pprim, pp⟩, pB⟩
    have pD : p ∣ D := Finset.dvd_prod_of_mem _ hp
    have inv : (B*B)*u ≡ 1 [MOD p] := one.of_dvd pD
    have mt : B*t ≡ s [MOD p] := calc
      B*t = s*((B*B)*u) := by dsimp [t]; ring
      _ ≡ s*1 [MOD p] := inv.mul_left s
      _ = s := Nat.mul_one s
    have tr : B*(t+q) ≡ s+B*q [MOD p] := by
      rw [Nat.mul_add]
      exact mt.add_right _
    have divides : p ∣ B*(t+q) :=
      Nat.modEq_zero_iff_dvd.mp (tr.trans (Nat.modEq_zero_iff_dvd.mpr psum))
    exact pp.ne_one (Nat.eq_one_of_dvd_coprimes safe ((pp.dvd_mul.mp divides).resolve_left pB) pprim)

/-- The constants are uniform in the affine multiplier and the center. -/
theorem affine_near_center (M : ℕ) (hM : 1 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∃ X : ℕ, ∀ x ≥ X, ∀ s B : ℕ, B.Coprime s →
      (∀ p ∈ primesLE x, M*p ≤ x → p ∣ s ∨ p ∣ B) →
      ∃ q ∈ primesLE (W*x), x < q ∧ (s+B*q).Coprime (primorial x) := by
  obtain ⟨W, hW, X, near⟩ := OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.near_center M hM
  exact ⟨W, hW, X, fun x hx => affine_at (near x hx)⟩

def exceptions (M x s : ℕ) : Finset ℕ :=
  (primesLE x).filter fun p => M*p ≤ x ∧ ¬p ∣ s

def cost (M x s : ℕ) : ℕ := ∏ p ∈ exceptions M x s, p

/-- The exceptional product is a positive admissible multiplier coprime to its center. -/
theorem cost_spec (M x s : ℕ) :
    0 < cost M x s ∧ (cost M x s).Coprime s ∧
    ∀ p ∈ primesLE x, M*p ≤ x → p ∣ s ∨ p ∣ cost M x s := by
  classical
  refine ⟨Finset.prod_pos ?_, Nat.coprime_prod_left_iff.mpr ?_, ?_⟩
  · intro p hp
    exact (mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  · intro p hp
    obtain ⟨prime, _, miss⟩ := mem_filter.mp hp
    exact (mem_primesLE.mp prime).2.coprime_iff_not_dvd.mpr miss
  · intro p prime small
    by_cases ps : p ∣ s
    · exact Or.inl ps
    · have hp : p ∈ exceptions M x s := mem_filter.mpr ⟨prime, small, ps⟩
      exact Or.inr (Finset.dvd_prod_of_mem _ hp)

/-- A center with affordable exceptional product yields a survivor in the given interval. -/
theorem affordable_window (M : ℕ) (hM : 1 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∃ X : ℕ, ∀ x ≥ X, ∀ b L c : ℕ,
      c + cost M x (b+c)*(W*x) ≤ L →
      ∃ m ∈ Icc 1 L, (b+m).Coprime (primorial x) := by
  obtain ⟨W, hW, X, near⟩ := affine_near_center M hM
  refine ⟨W, hW, X, ?_⟩
  intro x hx b L c room
  let B := cost M x (b+c)
  obtain ⟨positive, cop, aligned⟩ := cost_spec M x (b+c)
  obtain ⟨q, prime, high, safe⟩ := near x hx (b+c) B cop aligned
  have cap := (mem_primesLE.mp prime).1
  have lower : 0 < B*q := Nat.mul_pos positive (by omega)
  refine ⟨c+B*q, mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left B cap) c).trans room
  · simpa only [Nat.add_assoc] using safe

/-- The remaining intervals have expensive exceptional products at every center. -/
def CostlyResidual : Prop := ∃ M : ℕ, 1 ≤ M ∧ ∀ W : ℕ, 0 < W →
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ)^(1+ε)⌉₊
    ∀ b : ℕ, L^3 < b^2 → 2*b+L < primorial x →
      (∀ c : ℕ, L < c + cost M x (b+c)*(W*x)) →
      ∃ m ∈ Icc 1 L, (b+m).Coprime (primorial x)

theorem residual_iff_costly :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.H2 ↔ CostlyResidual := by
  classical
  constructor
  · rintro ⟨M, hM, residual⟩
    refine ⟨M, hM, ?_⟩
    intro W hW ε hε
    filter_upwards [residual W hW ε hε] with x hx
    intro b hb hprim costly
    apply hx b hb hprim
    intro c room
    by_contra! aligned
    have empty : exceptions M x (b+c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨prime, small, miss⟩ := mem_filter.mp hp
      exact miss (aligned p prime small)
    have h := costly c
    simp only [cost, empty, Finset.prod_empty, Nat.one_mul] at h
    omega
  · rintro ⟨M, hM, residual⟩
    obtain ⟨C, hC, X, affordable⟩ := affordable_window M hM
    refine ⟨M, hM, ?_⟩
    intro W _hW ε hε
    filter_upwards [residual C hC ε hε, eventually_ge_atTop X] with x hx hX
    intro b hb hprim _incoherent
    by_contra none
    apply none
    apply hx b hb hprim
    intro c
    by_contra! room
    exact none (affordable x hX b _ c room)

#print axioms affine_near_center
#print axioms cost_spec
#print axioms affordable_window
#print axioms residual_iff_costly

end Fleet687.AffineCenter
