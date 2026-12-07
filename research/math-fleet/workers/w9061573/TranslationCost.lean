import Init.Data.Nat.Lemmas

/-! Exact finite estimates for a single delayed residue and for changing a translation.
    The integer weight D/n represents D times the reciprocal when n divides D. -/

namespace Erdos25.TranslationCost

def hit (a : Nat → Nat) (z q n : Nat) : Prop :=
  q ≤ n ∧ n % q = (a q + z) % q

def covered (qs : List Nat) (a : Nat → Nat) (z n : Nat) : Prop :=
  ∃ q ∈ qs, hit a z q n

theorem hit_congr (a : Nat → Nat) {z w q n : Nat} (h : z % q = w % q) :
    hit a z q n ↔ hit a w q n := by
  unfold hit
  rw [Nat.add_mod (a q) z, Nat.add_mod (a q) w, h]

/-- A point lost when changing the translation has a witness among the changed moduli. -/
theorem lost_point {qs : List Nat} {a : Nat → Nat} {z w n : Nat}
    (hz : covered qs a z n) (hw : ¬ covered qs a w n) :
    ∃ q ∈ qs, z % q ≠ w % q ∧ hit a z q n := by
  obtain ⟨q, hq, hn⟩ := hz
  exact ⟨q, hq, fun he => hw ⟨q, hq, (hit_congr a he).mp hn⟩, hn⟩

/-- The allowed integers in a delayed residue have positive quotient, including residue zero. -/
theorem delayed_iff_ray {q r n : Nat} (hq : 0 < q) (hr : r < q) :
    (q ≤ n ∧ n % q = r) ↔ ∃ k, 0 < k ∧ n = k*q + r := by
  constructor
  · rintro ⟨hle, he⟩
    refine ⟨n/q, (Nat.div_pos hle hq), ?_⟩
    have h := Nat.mod_add_div n q
    rw [he, Nat.mul_comm q (n/q)] at h
    omega
  · rintro ⟨k, hk, rfl⟩
    have hle : q ≤ k*q := by simpa using Nat.mul_le_mul_right q hk
    exact ⟨by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]⟩

def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum f n + f (n+1)

def rayMass (D q r N : Nat) : Nat :=
  partialSum (fun k => if k*q+r ≤ N then D / (k*q+r) else 0) (N/q)

def harmonic (D N : Nat) : Nat := partialSum (fun k => D/k) N

theorem ray_term_le {D q k r : Nat} (hq : 0 < q) (hk : 0 < k) :
    q * (D / (k*q+r)) ≤ D/k := by
  have hdiv : D / (k*q+r) ≤ D/(k*q) :=
    Nat.div_le_div_left (by omega) (Nat.mul_pos hk hq)
  calc
    q * (D / (k*q+r)) ≤ q * (D/(k*q)) := Nat.mul_le_mul_left _ hdiv
    _ = q * ((D/k)/q) := by rw [Nat.div_div_eq_div_mul]
    _ ≤ D/k := Nat.mul_div_le _ _

theorem partialSum_le {f g : Nat → Nat} {q : Nat}
    (h : ∀ k, 0 < k → q * f k ≤ g k) (m : Nat) :
    q * partialSum f m ≤ partialSum g m := by
  induction m with
  | zero => simp [partialSum]
  | succ k ih =>
    simp only [partialSum, Nat.mul_add]
    exact Nat.add_le_add ih (h _ (Nat.succ_pos _))

/-- The cutoff ray costs at most the harmonic mass through N/q divided by q. -/
theorem single_class_budget {D q r N : Nat} (hq : 0 < q) :
    q * rayMass D q r N ≤ harmonic D (N/q) := by
  apply partialSum_le
  intro k hk
  split
  · exact ray_term_le hq hk
  · simp

/-- The restricted sum defining rayMass indexes every activated hit exactly once. -/
theorem ray_index_unique {q r n N : Nat} (hq : 0 < q) (hr : r < q)
    (h : q ≤ n ∧ n % q = r) (hn : n ≤ N) :
    ∃ k, 0 < k ∧ k ≤ N/q ∧ n = k*q+r ∧
      ∀ j, n = j*q+r → j = k := by
  obtain ⟨k, hk, he⟩ := (delayed_iff_ray hq hr).mp h
  have idiv (j : Nat) : (j*q+r)/q = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hkdiv : n/q = k := by rw [he, idiv]
  refine ⟨k, hk, hkdiv ▸ Nat.div_le_div_right hn, he, ?_⟩
  intro j hj
  rw [hj, idiv] at hkdiv
  exact hkdiv

#print axioms hit_congr
#print axioms ray_term_le
#print axioms partialSum_le
#print axioms lost_point
#print axioms delayed_iff_ray
#print axioms single_class_budget
#print axioms ray_index_unique

end Erdos25.TranslationCost
