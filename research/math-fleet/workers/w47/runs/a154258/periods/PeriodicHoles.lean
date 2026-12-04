module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public section

namespace A154258.Period

/-- Cassini's determinant in a form adapted to reduction modulo a Fibonacci number. -/
private theorem invariant {R : Type*} [CommRing R] (k : ℕ) :
    (Nat.fib (k+1) : R)^2 - (Nat.fib k : R) * Nat.fib (k+1) - (Nat.fib k : R)^2 =
      (-1 : R)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+1 = k+2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : R) k, ← ih]
    ring

/-- Translation by k on Fibonacci values reduces to scalar multiplication mod F_k. -/
private theorem shift (k i : ℕ) :
    (Nat.fib (k+i) : ZMod (Nat.fib k)) = (Nat.fib (k+1) : ZMod (Nat.fib k)) * Nat.fib i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h₀ h₁ =>
    rw [← Nat.add_assoc, Nat.fib_add_two, Nat.fib_add_two, Nat.cast_add, Nat.cast_add, h₀,
        show k+i+1 = k+(i+1) by omega, h₁]
    ring

/-- Every F_k is a modulus with an explicit index period of at most 4k. -/
theorem short_period (k i : ℕ) :
    (Nat.fib (4*k+i) : ZMod (Nat.fib k)) = (Nat.fib i : ZMod (Nat.fib k)) := by
  have h := invariant (R := ZMod (Nat.fib k)) k
  simp only [ZMod.natCast_self, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have h4 : (Nat.fib (k+1) : ZMod (Nat.fib k))^4 = 1 := by
    calc
      _ = ((Nat.fib (k+1) : ZMod (Nat.fib k))^2)^2 := by ring
      _ = ((-1 : ZMod (Nat.fib k))^2)^k := by rw [h, ← pow_mul, ← pow_mul, Nat.mul_comm k 2]
      _ = 1 := by simp
  rw [show 4*k+i = k+(k+(k+(k+i))) by omega, shift k (k+(k+(k+i))),
    shift k (k+(k+i)), shift k (k+i), shift k i]
  linear_combination (Nat.fib i : ZMod (Nat.fib k)) * h4

#print axioms short_period
/-- An explicit period allows all indices to be reduced to a bounded range. -/
theorem reduce_index (k i : ℕ) :
    (Nat.fib (i % (4*k)) : ZMod (Nat.fib k)) = (Nat.fib i : ZMod (Nat.fib k)) := by
  obtain hk | hk := Nat.eq_zero_or_pos k
  · simp [hk]
  have hper : Function.Periodic (fun j : ℕ => (Nat.fib j : ZMod (Nat.fib k))) (4*k) := by
    intro j
    simpa only [Nat.add_comm j (4*k)] using short_period k j
  exact hper.map_mod_nat i

/-- When residuals are restricted to P, one entire subprogression avoids even the
unrestricted Fibonacci sums. The hypothesis on F_k is an explicit numerical cutoff. -/
theorem periodic_hole (r M k : ℕ) (hM : 0 < M) (P : Finset ℕ)
    (hsize : r + M*(P.card*(4*k)^2) < Nat.fib k) :
    ∃ b, b ≡ r [MOD M] ∧ ∀ j p, p ∈ P → ∀ s t : ℕ,
      b + M * Nat.fib k * j ≠ p + Nat.fib s + Nat.fib t ^ 2 := by
  classical
  let F := Nat.fib k
  have hF : 0 < F := by dsimp [F]; omega
  let : NeZero F := ⟨hF.ne'⟩
  let U := P.card*(4*k)^2
  let sums : Finset (ZMod F) := (P ×ˢ (Finset.range (4*k) ×ˢ Finset.range (4*k))).image
      (fun u => ((u.1 + Nat.fib u.2.1 + Nat.fib u.2.2 ^ 2 : ℕ) : ZMod F))
  have hcard : sums.card ≤ U := Finset.card_image_le.trans_eq (by simp [U, pow_two])
  let f := fun i : ℕ => ((r + M * i : ℕ) : ZMod F)
  have hinj : Set.InjOn f (↑(Finset.range (U+1))) := by
    intro a ha b hb hab
    have ha' : a ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have haF : r + M*a < F := lt_of_le_of_lt (by gcongr) hsize
    have hbF : r + M*b < F := lt_of_le_of_lt (by gcongr) hsize
    have heq := (ZMod.natCast_eq_natCast_iff' (r + M*a) (r + M*b) F).mp hab
    rw [Nat.mod_eq_of_lt haF, Nat.mod_eq_of_lt hbF] at heq
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel heq)
  have hlt : sums.card < ((Finset.range (U+1)).image f).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  obtain ⟨x, hx, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨r + M*i, by simp [Nat.ModEq], ?_⟩
  intro j p hp s t he
  have hk : 0 < 4*k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hsize
  apply hmiss
  refine Finset.mem_image.mpr ⟨(p, s%(4*k), t%(4*k)),
    Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk), Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩⟩, ?_⟩
  have hcast := congrArg (fun a : ℕ => (a : ZMod F)) he
  change ((p + Nat.fib (s % (4*k)) + Nat.fib (t % (4*k)) ^ 2 : ℕ) : ZMod F) = f i
  push_cast
  rw [reduce_index, reduce_index]
  simpa [f, F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self] using hcast.symm

#print axioms periodic_hole

private theorem fib_lower (n : ℕ) : 2^n ≤ Nat.fib (2*n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+2 by omega, Nat.fib_add_two, pow_succ]
    have := Nat.fib_le_fib_succ (n := 2*n+2)
    omega

/-- A Fibonacci modulus large enough for the periodic pigeonhole argument always exists. -/
theorem exists_large_period_modulus (r C : ℕ) :
    ∃ k, r + C*(4*k)^2 < Nat.fib k := by
  let x := 2048 + r + C
  have hr : r ≤ x := by dsimp [x]; omega
  have hC : C ≤ x := by dsimp [x]; omega
  have hx : 2048 ≤ x := by dsimp [x]; omega
  refine ⟨2*(4*x)+2, lt_of_lt_of_le ?_ (fib_lower (4*x))⟩
  have hs : 4*(2*(4*x)+2) ≤ 40*x := by omega
  have hq : 2048*x^3 ≤ x^4 := by
    calc 2048*x^3 ≤ x*x^3 := Nat.mul_le_mul_right _ hx
         _ = _ := by ring
  have h1 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have h2 := Nat.pow_le_pow_left (Nat.two_mul_sq_add_one_le_two_pow_two_mul x) 2
  calc
    _ ≤ x + x*(40*x)^2 := Nat.add_le_add hr (Nat.mul_le_mul hC (Nat.pow_le_pow_left hs 2))
    _ < (2*x^2+1)^2 := by nlinarith only [hq, h1, Nat.zero_le (x^2)]
    _ ≤ (2^(2*x))^2 := h2
    _ = _ := by rw [← pow_mul]; congr 1; omega

/-- Every progression has a subprogression on which no residual from a prescribed
finite set can occur, even after dropping the restrictions on Fibonacci indices. -/
theorem subprogression_avoids (r M : ℕ) (hM : 0 < M) (P : Finset ℕ) :
    ∃ b d : ℕ, 0 < d ∧ M ∣ d ∧ b ≡ r [MOD M] ∧
      ∀ j p, p ∈ P → ∀ s t : ℕ, b+d*j ≠ p + Nat.fib s + Nat.fib t^2 := by
  obtain ⟨k, hk⟩ := exists_large_period_modulus r (M*P.card)
  rw [Nat.mul_assoc] at hk
  obtain ⟨b, hb, ha⟩ := periodic_hole r M k hM P hk
  have hF : 0 < Nat.fib k := by omega
  exact ⟨b, M*Nat.fib k, Nat.mul_pos hM hF, dvd_mul_right _ _, hb, ha⟩

/-- If the prime term is locally forced into a finite set, an entire
subprogression has no witness to the registered representation statement. -/
theorem subprogression_of_local_cover {r M : ℕ} (hM : 0 < M) (P : Finset ℕ)
    (hc : ∀ n p s t : ℕ, n ≡ r [MOD M] → p.Prime → Odd p → 1 < s → 1 < t →
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) → p + Nat.fib s + Nat.fib t^2 = n → p ∈ P) :
    ∃ b d : ℕ, 0 < d ∧ M ∣ d ∧ b ≡ r [MOD M] ∧ ∀ j : ℕ,
      ¬ ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
        (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = b+d*j := by
  obtain ⟨b,d,hd,hMd,hb,havoid⟩ := subprogression_avoids r M hM P
  refine ⟨b,d,hd,hMd,hb,?_⟩
  rintro j ⟨p,s,t,hp,ho,hs,ht,hpar,he⟩
  have hz : d*j ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hMd _)
  have hclass : b+d*j ≡ r [MOD M] := by simpa using hb.add hz
  exact havoid j p (hc _ _ _ _ hclass hp ho hs ht hpar he) s t he.symm

#print axioms subprogression_of_local_cover
#print axioms subprogression_avoids

end A154258.Period
