import Mathlib

namespace MO518349

/-- A common factor in a congruence can be replaced by any multiple of its gcd
with the modulus. This also covers a factor equal to zero. -/
private theorem replace_factor {m a b d t : ℕ} (hm : 0 < m)
    (h : d * a ≡ d * b [MOD m]) (ht : Nat.gcd m d ∣ t) :
    t * a ≡ t * b [MOD m] := by
  have h₁ := Nat.ModEq.cancel_left_div_gcd hm h
  have h₂ := h₁.mul_left' (Nat.gcd m d)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)] at h₂
  obtain ⟨q, rfl⟩ := ht
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₂.mul_left q

/-- A 2-periodic string with equal endpoints and odd length is constant. -/
private theorem constant_on_odd_walk {α : Type*} (f : ℕ → α) {L : ℕ}
    (hodd : Odd L) (hclose : f L = f 0)
    (hstep : ∀ i, i + 2 ≤ L → f (i + 2) = f i) :
    ∀ i, i ≤ L → f i = f 0 := by
  have hpar : ∀ i, i ≤ L → f i = f (i % 2) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hsmall : i < 2
      · rw [Nat.mod_eq_of_lt hsmall]
      · have hback : i - 2 + 2 = i := by omega
        have hs := hstep (i - 2) (by omega)
        rw [hback] at hs
        calc
          f i = f (i - 2) := hs
          _ = f ((i - 2) % 2) := ih (i - 2) (by omega) (by omega)
          _ = f (i % 2) := congrArg f (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hlast : L % 2 = 1 := by omega
  have h₁ := hpar L le_rfl
  rw [hlast] at h₁
  have hone : f 1 = f 0 := h₁.symm.trans hclose
  intro i hi
  rw [hpar i hi]
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with ha | ha
  · rw [ha]
  · rw [ha, hone]

/-- An odd closed walk with constant powered edge products modulo a prime power
produces a loop modulo that prime power. The maximum is taken among the powers
of `p` dividing both a vertex label raised to `E` and the modulus. -/
theorem local_loop (p e E c L : ℕ) (hp : p.Prime) (_hE : 0 < E) (hL : Odd L)
    (x : ℕ → ℕ) (hclose : x L = x 0)
    (hedge : ∀ i < L, (x i * x (i + 1)) ^ E ≡ c [MOD p ^ e]) :
    ∃ y : ℕ, y ^ (2 * E) ≡ c [MOD p ^ e] := by
  classical
  let u (i : ℕ) := x i ^ E
  have hpos : 0 < L := by obtain ⟨s, hs⟩ := hL; omega
  have hmod : 0 < p ^ e := pow_pos hp.pos _
  have he : ∀ i < L, u i * u (i + 1) ≡ c [MOD p ^ e] := by
    intro i hi
    simpa only [u, mul_pow] using hedge i hi
  have hg (i : ℕ) : ∃ k : ℕ, Nat.gcd (p ^ e) (u i) = p ^ k := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ e) (u i))
    exact ⟨k, hk⟩
  choose k hk using hg
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hpos⟩
  obtain ⟨j, hj, hmax⟩ := (Finset.range L).exists_max_image k hne
  have hj' := Finset.mem_range.mp hj
  let f (i : ℕ) := (u j * u i) % (p ^ e)
  have hstep (i : ℕ) (hi : i + 2 ≤ L) : f (i + 2) = f i := by
    have h₁ : u (i + 1) * u (i + 2) ≡ c [MOD p ^ e] := he (i + 1) (by omega)
    have h₂ : c ≡ u (i + 1) * u i [MOD p ^ e] := by
      simpa only [Nat.mul_comm] using (he i (by omega)).symm
    have hd : Nat.gcd (p ^ e) (u (i + 1)) ∣ u j := by
      rw [hk (i + 1)]
      have hv : p ^ k (i + 1) ∣ p ^ k j :=
        pow_dvd_pow _ (hmax (i + 1) (Finset.mem_range.mpr (by omega)))
      rw [← hk j] at hv
      exact hv.trans (Nat.gcd_dvd_right _ _)
    exact replace_factor hmod (h₁.trans h₂) hd
  have hc : f L = f 0 := by simp only [f, u, hclose]
  have hconstant := constant_on_odd_walk f hL hc hstep
  have hfinal : u j * u j ≡ u j * u (j + 1) [MOD p ^ e] :=
    (hconstant j (by omega)).trans (hconstant (j + 1) (by omega)).symm
  refine ⟨x j, ?_⟩
  simpa only [u, two_mul, pow_add] using hfinal.trans (he j hj')

end MO518349


namespace MO518349

/-- The two equations defining the edge relation in MathOverflow question 518349. -/
def sourceEdge {N : ℕ} (D D₂ A : ℕ) (u v : ZMod N) : Prop :=
  ∃ w : ZMod N, (u * v) ^ D - w = 0 ∧ w ^ D₂ + (A : ZMod N) = 0

theorem sourceEdge_iff {N D D₂ A : ℕ} {u v : ZMod N} :
    sourceEdge D D₂ A u v ↔ (u * v) ^ (D * D₂) = -(A : ZMod N) := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    rw [← (sub_eq_zero.mp h₁), ← pow_mul] at h₂
    linear_combination h₂
  · intro h
    refine ⟨(u * v) ^ D, sub_self _, ?_⟩
    rw [← pow_mul, h, neg_add_cancel]

/-- Under the question's looplessness assumption, adjacency is exactly the stated relation. -/
def sourceGraph (N D D₂ A : ℕ) (h : ∀ u : ZMod N, ¬ sourceEdge D D₂ A u u) :
    SimpleGraph (ZMod N) where
  Adj := sourceEdge D D₂ A
  symm := ⟨fun u v huv => by simpa only [sourceEdge, mul_comm v u] using huv⟩
  loopless := ⟨h⟩

/-- Join the single-prime-power witnesses for an odd closed walk. The vertices are
represented by naturals so the same list projects to every divisor of the modulus. -/
theorem global_loop (E c L : ℕ) (hE : 0 < E) (hL : Odd L)
    (x : ℕ → ℕ) (hclose : x L = x 0) :
    ∀ N : ℕ, 0 < N → (∀ i < L, (x i * x (i+1)) ^ E ≡ c [MOD N]) →
      ∃ y : ℕ, y ^ (2 * E) ≡ c [MOD N] := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp _ _ he
    exact local_loop p e E c L hp hE hL x hclose he
  · intro h
    exact (Nat.lt_irrefl 0 h).elim
  · intro _ _
    exact ⟨0, Nat.modEq_one⟩
  · intro a b ha hb hab ia ib _ he
    obtain ⟨ya, hya⟩ := ia (by omega) (fun i hi => (he i hi).of_dvd (dvd_mul_right a b))
    obtain ⟨yb, hyb⟩ := ib (by omega) (fun i hi => (he i hi).of_dvd (dvd_mul_left b a))
    let y := Nat.chineseRemainder hab ya yb
    refine ⟨y.val, (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ?_⟩
    exact ⟨(y.property.1.pow (2*E)).trans hya, (y.property.2.pow (2*E)).trans hyb⟩

/-- Every graph in the original question, for arbitrary positive modulus, is bipartite. -/
theorem source_bipartite (N D D₂ A : ℕ) (hN : 0 < N) (hD : 0 < D)
    (hD₂ : 0 < D₂) (_hA : 0 < A) (h : ∀ u : ZMod N, ¬ sourceEdge D D₂ A u u) :
    (sourceGraph N D D₂ A h).IsBipartite := by
  letI : NeZero N := ⟨hN.ne'⟩
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro v w
  apply Nat.not_odd_iff_even.mp
  intro hodd
  let x (i : ℕ) := (w.getVert i).val
  let c := (-(A : ZMod N)).val
  have he (i : ℕ) (hi : i < w.length) :
      (x i * x (i+1)) ^ (D * D₂) ≡ c [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ N).mp
    simpa only [x, c, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
      (sourceEdge_iff.mp (w.adj_getVert_succ hi))
  have hc : x w.length = x 0 := by simp only [x, w.getVert_length, w.getVert_zero]
  obtain ⟨y, hy⟩ := global_loop (D * D₂) c w.length (Nat.mul_pos hD hD₂) hodd x hc N hN he
  have hcast : (y : ZMod N) ^ (2 * (D * D₂)) = -(A : ZMod N) := by
    simpa only [Nat.cast_pow, c, ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff _ _ N).mpr hy
  apply h (y : ZMod N)
  apply sourceEdge_iff.mpr
  simpa only [two_mul, pow_add, mul_pow] using hcast

end MO518349
