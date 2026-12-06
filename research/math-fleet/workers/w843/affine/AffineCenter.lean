import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R2

/-! An affine form of the canonical coherent-center theorem for Erdős 687(iii).
The cost of a center is the product of the small primes which miss it. -/

namespace Fleet687.AffineCenter

open Finset Nat Real Filter

/-- Lift an affine progression to an additive center. Divisibility by a
factor of either input aligns the lift, and every surviving translate
transfers back to the affine progression. -/
theorem affine_lift (x s B : ℕ) (cop : B.Coprime s) :
    ∃ t : ℕ, (∀ p : ℕ, p ∣ s ∨ p ∣ B → p ∣ t) ∧
      ∀ q : ℕ, (t+q).Coprime (primorial x) → (s+B*q).Coprime (primorial x) := by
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
  refine ⟨t, ?_, ?_⟩
  · intro p divides
    rcases divides with ps | pB
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ps B) u
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pB s) u
  intro q safe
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

private theorem affine_at {M W x : ℕ}
    (near : ∀ t : ℕ, (∀ p ∈ primesLE x, M*p ≤ x → p ∣ t) →
      ∃ q ∈ primesLE (W*x), x < q ∧ (t+q).Coprime (primorial x))
    (s B : ℕ) (cop : B.Coprime s)
    (aligned : ∀ p ∈ primesLE x, M*p ≤ x → p ∣ s ∨ p ∣ B) :
    ∃ q ∈ primesLE (W*x), x < q ∧ (s+B*q).Coprime (primorial x) := by
  obtain ⟨t, align, survive⟩ := affine_lift x s B cop
  obtain ⟨q, hq, high, safe⟩ := near t (fun p hp small => align p (aligned p hp small))
  exact ⟨q, hq, high, survive q safe⟩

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


/-- An affine multiplier aligns all the small primes precisely when it is a
multiple of the exceptional product. -/
theorem cost_dvd_iff (M x s B : ℕ) : cost M x s ∣ B ↔
    ∀ p ∈ primesLE x, M*p ≤ x → p ∣ s ∨ p ∣ B := by
  constructor
  · intro h p hp small
    rcases (cost_spec M x s).2.2 p hp small with ps | divides
    · exact Or.inl ps
    · exact Or.inr (divides.trans h)
  · intro aligned
    apply Finset.prod_primes_dvd B
    · intro p hp
      exact (mem_primesLE.mp (mem_filter.mp hp).1).2.prime
    · intro p hp
      obtain ⟨prime, small, miss⟩ := mem_filter.mp hp
      exact (aligned p prime small).resolve_left miss

/-- The exact cost times the primorial factor already supplied by the center
is the full small primorial; the identity includes the empty-prime case. -/
theorem cost_mul_gcd (M x s : ℕ) (hM : 0 < M) :
    cost M x s * Nat.gcd (primorial (x/M)) s = primorial (x/M) := by
  classical
  let P := primesLE (x/M)
  let G := ∏ p ∈ P with p ∣ s, p
  have filt : exceptions M x s = P.filter (fun p => ¬p ∣ s) := by
    ext p
    simp only [exceptions, P, mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨_, pp⟩, small, miss⟩
      exact ⟨⟨(Nat.le_div_iff_mul_le hM).mpr (by simpa only [Nat.mul_comm] using small), pp⟩, miss⟩
    · rintro ⟨⟨low, pp⟩, miss⟩
      have small := (Nat.le_div_iff_mul_le hM).mp low
      exact ⟨⟨low.trans (Nat.div_le_self x M), pp⟩, by simpa only [Nat.mul_comm] using small, miss⟩
  have part : cost M x s * G = primorial (x/M) := by
    rw [cost, filt, primorial_eq_prod_primesLE]
    exact Finset.prod_filter_not_mul_prod_filter P (fun p => p ∣ s) id
  have divides : G ∣ s := by
    apply Finset.prod_primes_dvd s
    · intro p hp
      exact (mem_primesLE.mp (mem_filter.mp hp).1).2.prime
    · intro p hp
      exact (mem_filter.mp hp).2
  have g : Nat.gcd (primorial (x/M)) s = G := by
    rw [← part]
    exact Nat.gcd_mul_of_coprime_of_dvd (cost_spec M x s).2.1 divides
  rw [g, part]

theorem cost_eq_primorial_div_gcd (M x s : ℕ) (hM : 0 < M) :
    cost M x s = primorial (x/M) / Nat.gcd (primorial (x/M)) s := by
  have positive := Nat.gcd_pos_of_pos_left s (primorial_pos (x/M))
  calc
    cost M x s = (cost M x s * Nat.gcd (primorial (x/M)) s) /
        Nat.gcd (primorial (x/M)) s := (Nat.mul_div_cancel _ positive).symm
    _ = _ := by rw [cost_mul_gcd M x s hM]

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
    intro _length b hb hprim costly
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
    intro _length b hb hprim _incoherent
    by_contra none
    apply none
    apply hx b hb hprim
    intro c
    by_contra! room
    exact none (affordable x hX b _ c room)

#print axioms affine_lift
#print axioms affine_near_center
#print axioms cost_spec
#print axioms cost_dvd_iff
#print axioms cost_mul_gcd
#print axioms cost_eq_primorial_div_gcd
#print axioms affordable_window
#print axioms residual_iff_costly

end Fleet687.AffineCenter
