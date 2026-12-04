module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finset.Prod

public section

namespace A154258.Counting

/-- The registered witness conditions for the Fibonacci-plus-square problem. -/
def Witness (n p s t : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

/-- Every two Fibonacci steps at least double a positive starting value. -/
theorem pow_two_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two, pow_succ]
    have h := Nat.fib_le_fib_succ (n := 2 * k + 2)
    omega

/-- If a Fibonacci number is below the dyadic cutoff, its index is below a linear cutoff. -/
theorem index_lt_of_fib_lt {i k : ℕ} (h : Nat.fib i < 2 ^ k) : i < 2 * k + 2 := by
  by_contra! hi
  exact (not_lt_of_ge ((pow_two_le_fib k).trans (Nat.fib_mono hi))) h

/-- At a dyadic cutoff, finitely many possible prime terms yield only quadratically many sums. -/
def candidates (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P ×ˢ (Finset.range (2*k+2) ×ˢ Finset.range (2*k+2))).image
    (fun x => x.1 + Nat.fib x.2.1 + Nat.fib x.2.2 ^ 2)

theorem card_candidates_le (P : Finset ℕ) (k : ℕ) :
    (candidates P k).card ≤ P.card * (2*k+2)^2 := by
  unfold candidates
  exact Finset.card_image_le.trans_eq (by simp [pow_two])

theorem mem_candidates {P : Finset ℕ} {k n p s t : ℕ}
    (hn : n < 2 ^ k) (hp : p ∈ P) (hw : Witness n p s t) : n ∈ candidates P k := by
  rcases hw with ⟨_, _, _, _, _, he⟩
  have hs : Nat.fib s < 2 ^ k := by omega
  have htsq : Nat.fib t ^ 2 < 2 ^ k := by omega
  have ht : Nat.fib t < 2 ^ k := lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) _) htsq
  exact Finset.mem_image.mpr ⟨(p,s,t),
    Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (index_lt_of_fib_lt hs), Finset.mem_range.mpr (index_lt_of_fib_lt ht)⟩⟩,
    he⟩


/-- The numerical estimate used for the effective cutoff. -/
private theorem cutoff_bound {x : ℕ} (hx : 128 ≤ x) :
    x + x * (8*x+2)^2 < 2^(4*x) := by
  have hsmall : 8*x+2 ≤ 10*x := by omega
  have hquartic : 128*x^3 ≤ x^4 := by
    calc 128*x^3 ≤ x*x^3 := Nat.mul_le_mul_right _ hx
         _ = _ := by ring
  have hx3 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have hpow := Nat.pow_le_pow_left (Nat.two_mul_sq_add_one_le_two_pow_two_mul x) 2
  calc
    _ ≤ x + x*(10*x)^2 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 2)) _
    _ = x + 100*x^3 := by ring
    _ ≤ 128*x^3 := by omega
    _ ≤ x^4 := hquartic
    _ = (x^2)^2 := by ring
    _ < (2*x^2+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (2^(2*x))^2 := hpow
    _ = _ := by rw [← pow_mul]; congr 1; omega

/-- A finite set of allowed residuals cannot cover an arithmetic progression beyond any bound.
The index returned is bounded effectively in the proof via the pigeonhole principle. -/
def blockLength (r M B : ℕ) (P : Finset ℕ) : ℕ :=
  P.card * (8 * (128 + r + M*B + M*P.card) + 2)^2

theorem escape (r M B : ℕ) (hM : 0 < M) (P : Finset ℕ) :
    ∃ j ≥ B, j ≤ B + blockLength r M B P ∧ ∀ p ∈ P, ∀ s t : ℕ, ¬ Witness (r + M*j) p s t := by
  classical
  let x := 128 + r + M*B + M*P.card
  let k := 4*x
  let L := P.card * (2*k+2)^2
  let f := fun j : ℕ => r + M*(B+j)
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h))
  have hcard : (candidates P k).card < ((Finset.range (L+1)).image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
    exact Nat.lt_succ_of_le (card_candidates_le P k)
  obtain ⟨n, hn, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
  have hjle : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbase : r+M*B ≤ x := by dsimp [x]; omega
  have hcount : M*P.card ≤ x := by dsimp [x]; omega
  have hnlt : f j < 2^k := by
    calc
      _ ≤ f L := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hjle _)) _
      _ = r + M*B + (M*P.card)*(8*x+2)^2 := by dsimp [f,L,k]; ring
      _ ≤ x + x*(8*x+2)^2 := Nat.add_le_add hbase (Nat.mul_le_mul_right _ hcount)
      _ < _ := cutoff_bound (by dsimp [x]; omega)
  have hL : L = blockLength r M B P := by dsimp [L,k,x,blockLength]; ring
  refine ⟨B+j, by omega, Nat.add_le_add_left (hL ▸ hjle) _, ?_⟩
  intro p hp s t hw
  exact hmiss (mem_candidates hnlt hp hw)

/-- A certified modular cover forcing primes into a finite exception set yields
arbitrarily large counterexamples to the exact registered statement. -/
theorem unbounded_counterexamples (r M : ℕ) (hM : 0 < M) (P : Finset ℕ)
    (hcover : ∀ j p s t, Witness (r+M*j) p s t → p ∈ P) (B : ℕ) :
    ∃ j, B ≤ r+M*j ∧ ¬ ∃ p s t, Witness (r+M*j) p s t := by
  obtain ⟨j, hj, _, hes⟩ := escape r M B hM P
  refine ⟨j, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right j (show 1 ≤ M by omega)
    simp only [one_mul] at h
    omega
  · rintro ⟨p,s,t,hw⟩
    exact hes p (hcover j p s t hw) s t hw

/-- In particular, a cover forcing each residual prime to divide the modulus suffices. -/
theorem unbounded_of_residual_dvd (r M : ℕ) (hM : 0 < M)
    (hcover : ∀ j p s t, Witness (r+M*j) p s t → p ∣ M) (B : ℕ) :
    ∃ j, B ≤ r+M*j ∧ ¬ ∃ p s t, Witness (r+M*j) p s t := by
  refine unbounded_counterexamples r M hM (Finset.range (M+1)) ?_ B
  intro j p s t hw
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hM (hcover j p s t hw)))

end A154258.Counting

#print axioms A154258.Counting.escape
#print axioms A154258.Counting.unbounded_counterexamples

#print axioms A154258.Counting.unbounded_of_residual_dvd
