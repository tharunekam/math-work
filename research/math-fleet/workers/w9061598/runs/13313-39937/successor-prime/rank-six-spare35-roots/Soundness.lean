import Mathlib

/-! Finite modular filtering and exact root enclosure for the residual spare equation. -/

namespace E1052.ResidualRootFilter

/-- Odd exponents below e admitting a nonzero solution of the polynomial congruence. -/
def allowedAt (C H e p : ℕ) : Finset ℕ :=
  (Finset.range e).filter fun a => a % 2 = 1 ∧
    (((Finset.range p).erase 0).filter fun x =>
      (C + x^a) % p = (2*H*x^e) % p).Nonempty

/-- The same exponent must survive at every modulus. -/
def allowedAcross (C H e : ℕ) (moduli : Finset ℕ) : Finset ℕ :=
  (Finset.range e).filter fun a =>
    (moduli.filter fun p => a ∉ allowedAt C H e p) = ∅

private theorem add_back {C H r a b : ℕ} (hH : 0 < H) (hr : 0 < r)
    (h : C = r^a * (2*H*r^b - 1)) : C + r^a = 2*H*r^(a+b) := by
  have geom : 1 ≤ 2*H*r^b := by positivity
  calc
    C + r^a = r^a * (2*H*r^b - 1) + r^a := by rw [h]
    _ = r^a * ((2*H*r^b - 1) + 1) := by ring
    _ = 2*H*r^(a+b) := by rw [Nat.sub_add_cancel geom, pow_add]; ring

theorem witness_allowed_at {C H r a b p : ℕ}
    (hH : 0 < H) (hr : 0 < r) (hb : 0 < b) (hp : 0 < p)
    (hu : r % p ≠ 0) (odd : a % 2 = 1)
    (h : C = r^a * (2*H*r^b - 1)) : a ∈ allowedAt C H (a+b) p := by
  have residue : r % p ≡ r [MOD p] := Nat.mod_mod _ _
  have balance := add_back hH hr h
  unfold allowedAt
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), odd, r % p, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_range.mpr (Nat.mod_lt _ hp)⟩, ?_⟩
  calc
    (C + (r % p)^a) % p = (C+r^a) % p := Nat.ModEq.add_left C (Nat.ModEq.pow a residue)
    _ = (2*H*r^(a+b)) % p := congrArg (fun x => x % p) balance
    _ = (2*H*(r % p)^(a+b)) % p := Nat.ModEq.mul_left (2*H) (Nat.ModEq.pow (a+b) residue.symm)

theorem witness_allowed_across {C H r a b : ℕ} {moduli : Finset ℕ}
    (hH : 0 < H) (hr : 0 < r) (hb : 0 < b) (odd : a % 2 = 1)
    (units : ∀ p ∈ moduli, 0 < p ∧ r % p ≠ 0)
    (h : C = r^a * (2*H*r^b - 1)) : a ∈ allowedAcross C H (a+b) moduli := by
  unfold allowedAcross
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Finset.filter_eq_empty_iff.mpr ?_⟩
  intro p hp bad
  exact bad (witness_allowed_at hH hr hb (units p hp).1 (units p hp).2 odd h)

/-- The inverse used by the precomputed table gives precisely the same field equation. -/
theorem solve_field_residue {K : Type*} [Field K] {C H x : K} {a e : ℕ}
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) :
    C + x^a = 2*H*x^e ↔ H = (C + x^a)/(2*x^e) := by
  rw [eq_div_iff (mul_ne_zero h2 (pow_ne_zero _ hx))]
  constructor
  · intro h
    calc H*(2*x^e) = 2*H*x^e := by ring
         _ = C+x^a := h.symm
  · intro h
    calc C+x^a = H*(2*x^e) := h.symm
         _ = 2*H*x^e := by ring

private theorem power_gap {r k : ℕ} (hr : 0 < r) :
    (r-1)^(k+1) + r^k ≤ r^(k+1) := by
  calc
    (r-1)^(k+1) + r^k = (r-1)^k*(r-1) + r^k := by rw [pow_succ]
    _ ≤ r^k*(r-1) + r^k :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le r 1) k)) _
    _ = r^k*((r-1)+1) := by ring
    _ = r^(k+1) := by rw [Nat.sub_add_cancel hr, pow_succ]

theorem root_bracket {C H r a b : ℕ} (hH : 0 < H) (hr : 0 < r) (hb : 0 < b)
    (h : C = r^a * (2*H*r^b - 1)) :
    (r-1)^(a+b) ≤ C/(2*H) ∧ C/(2*H) < r^(a+b) := by
  have balance := add_back hH hr h
  have expE : a+b-1+1 = a+b := by omega
  have gap : (r-1)^(a+b) + r^(a+b-1) ≤ r^(a+b) := by
    simpa only [expE] using power_gap (k := a+b-1) hr
  have factor : r^a ≤ (2*H)*r^(a+b-1) := by
    calc
      r^a ≤ r^(a+b-1) := Nat.pow_le_pow_right hr (by omega)
      _ = 1 * r^(a+b-1) := by simp
      _ ≤ (2*H) * r^(a+b-1) := Nat.mul_le_mul_right _ (by omega)
  have lower : (2*H)*(r-1)^(a+b)+r^a ≤ (2*H)*r^(a+b) :=
    calc
      _ ≤ (2*H)*(r-1)^(a+b)+(2*H)*r^(a+b-1) := Nat.add_le_add_left factor _
      _ = (2*H)*((r-1)^(a+b)+r^(a+b-1)) := by ring
      _ ≤ (2*H)*r^(a+b) := Nat.mul_le_mul_left _ gap
  have lb : 2*H*(r-1)^(a+b) ≤ C := by omega
  have ub : C < 2*H*r^(a+b) := by have hp : 0 < r^a := pow_pos hr a; omega
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*H)).mpr
    simpa only [Nat.mul_comm] using lb
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*H)).mpr
    simpa only [Nat.mul_comm] using ub

theorem recover_from_root {C H r a b t : ℕ} (hH : 0 < H) (hr : 0 < r) (hb : 0 < b)
    (h : C = r^a * (2*H*r^b - 1))
    (lower : t^(a+b) ≤ C/(2*H)) (upper : C/(2*H) < (t+1)^(a+b)) : r = t+1 := by
  obtain ⟨lo,hi⟩ := root_bracket hH hr hb h
  have left : t < r := by
    by_contra! ge
    exact (not_le_of_gt hi) ((Nat.pow_le_pow_left ge _).trans lower)
  have right : r ≤ t+1 := by
    by_contra! gt
    have order : t+1 ≤ r-1 := by omega
    exact (not_le_of_gt upper) ((Nat.pow_le_pow_left order _).trans lo)
  omega

end E1052.ResidualRootFilter

#print axioms E1052.ResidualRootFilter.witness_allowed_at
#print axioms E1052.ResidualRootFilter.witness_allowed_across
#print axioms E1052.ResidualRootFilter.solve_field_residue
#print axioms E1052.ResidualRootFilter.root_bracket
#print axioms E1052.ResidualRootFilter.recover_from_root
