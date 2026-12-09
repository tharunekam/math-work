module
prelude
public import Force8191Euler

@[expose] public section

namespace Force8191ListBalance

open Force8191Euler

/-- The entries outside the fixed nine-prime core, in their original order. -/
def outside (P : List Nat) : List Nat := P.filter (fun p => decide (p ∉ core))

@[simp] theorem mem_outside {p : Nat} {P : List Nat} : p ∈ outside P ↔ p ∈ P ∧ p ∉ core := by
  simp [outside]

theorem nodup_outside {P : List Nat} (nd : P.Nodup) : (outside P).Nodup :=
  List.Pairwise.filter _ nd

private theorem perm_prod {P Q : List Nat} (h : P.Perm Q) : P.prod = Q.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Each fixed prime is removed exactly once, independently of list order. -/
theorem split_perm {P : List Nat} (nd : P.Nodup) (included : ∀ p ∈ core, p ∈ P) :
    P.Perm (core ++ outside P) := by
  have nr : (core ++ outside P).Nodup := List.nodup_append.mpr
    ⟨by decide +kernel, nodup_outside nd, by
      intro a ha b hb h
      exact (mem_outside.mp hb).2 (h ▸ ha)⟩
  apply List.perm_iff_count.mpr
  intro p
  rw [nd.count, nr.count]
  have hm : p ∈ core ++ outside P ↔ p ∈ P := by
    rw [List.mem_append, mem_outside]
    by_cases hp : p ∈ core
    · exact ⟨fun _ => included p hp, fun _ => Or.inl hp⟩
    · simp [hp]
  simp only [hm]

theorem split {P : List Nat} (nd : P.Nodup) (included : ∀ p ∈ core, p ∈ P) :
    P.prod = core.prod * (outside P).prod ∧
    eulerNum P = eulerNum core * eulerNum (outside P) := by
  have h := split_perm nd included
  exact ⟨(perm_prod h).trans List.prod_append, by
    simpa only [eulerNum, List.map_append, List.prod_append] using
      perm_prod (h.map (fun p => p+1))⟩

private theorem prod_le_euler (P : List Nat) : P.prod ≤ eulerNum P := by
  induction P with
  | nil => exact Nat.le_refl 1
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

/-- The raw unitary-perfect balance forces a positive exponent even before
any valuation or supplier theorem is used. -/
theorem exponent_pos {P : List Nat} {a e : Nat} (positive : 0 < P.prod)
    (balance : (2^a+1)*(1+41^e)*eulerNum P = 2^(a+1)*41^e*P.prod) : 0 < e := by
  cases e with
  | succ e => omega
  | zero =>
    have strict : 2^a * P.prod < (2^a+1)*eulerNum P :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive)
        (Nat.mul_le_mul_left _ (prod_le_euler P))
    have equal : 2*((2^a+1)*eulerNum P) = 2*(2^a*P.prod) := by
      simpa only [Nat.pow_zero, Nat.pow_succ, Nat.mul_one, Nat.one_mul, show 1+1=2 by rfl,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
    omega

/-- An odd divisor q of p+1 has a cofactor at least two when p is odd. -/
theorem edge {p q : Nat} (hp : p % 2 = 1) (hq : q % 2 = 1) (hd : q ∣ p+1) :
    2*q ≤ p+1 := by
  obtain ⟨k, hk⟩ := hd
  cases k with
  | zero => simp at hk
  | succ k =>
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      rw [hk,Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q (by omega)

end Force8191ListBalance
