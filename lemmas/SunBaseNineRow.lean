import lemmas.SunBaseNineStep
import lemmas.PrimitiveFermat

/-! Iterating the local base-nine digit step on one moving row. All
congruences use the same chosen digit sequence, before a CRT witness or
a putative representation is chosen. -/
namespace SunBaseNine

open PrimitiveSelector

structure RowParameters where
  vertex : Nat → Nat
  period : Nat → Nat
  level : Nat → Nat
  cofactor : Nat → Nat
  modulus : Nat → Nat
  prime : ∀ i, PrimeByDivisors (vertex i)
  inert : ∀ i, vertex i % 4 = 3
  large : ∀ i, 5 ≤ vertex i
  unitNine : ∀ i, (vertex i).Coprime 9
  unitCofactor : ∀ i, (vertex i).Coprime (cofactor i)
  unitModulus : ∀ i, (vertex i).Coprime (modulus i)
  base : ∀ i, 9^(period i) = 1+(vertex i)^(2*level i+1)*cofactor i
  divides : ∀ i, period i ∣ modulus i
  positive : 0 < modulus 0
  update : ∀ i, modulus (i+1) = modulus i * vertex i
  nextOrder : ∀ i d, 9^d % vertex (i+1) = 1 ↔ vertex i ∣ d

private theorem noReturn (r : RowParameters) (i : Nat) :
    ¬ r.vertex (i+1) ∣ 9^(r.modulus i)-1 := by
  intro h
  have hp : 0 < 9^(r.modulus i) := Nat.pow_pos (by decide)
  obtain ⟨z,hz⟩ := h
  have identity : 9^(r.modulus i) = 1+r.vertex (i+1)*z := by omega
  have nextLarge := r.large (i+1)
  have hit : 9^(r.modulus i) % r.vertex (i+1) = 1 := by
    rw [identity,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have dv := (r.nextOrder i _).mp hit
  have self := Nat.dvd_gcd (Nat.dvd_refl _) dv
  have unit := r.unitModulus i
  change (r.vertex i).gcd (r.modulus i) = 1 at unit
  rw [unit] at self
  have := Nat.le_of_dvd (by decide : 0 < 1) self
  have := r.large i
  omega

private noncomputable def digit (r : RowParameters) (C T i a : Nat) : Nat :=
  Classical.choose (chooseUpperDigit (A:=a) (B:=r.modulus i) (C:=C) (T:=T)
    (r.large i) (r.unitNine (i+1)) (noReturn r i))

private theorem digit_spec (r : RowParameters) (C T i a : Nat) :
    (r.vertex i+1)/2 ≤ digit r C T i a ∧ digit r C T i a < r.vertex i ∧
    (C+9^(a+digit r C T i a*r.modulus i)) % r.vertex (i+1) ≠ T % r.vertex (i+1) :=
  Classical.choose_spec (chooseUpperDigit (A:=a) (B:=r.modulus i) (C:=C) (T:=T)
    (r.large i) (r.unitNine (i+1)) (noReturn r i))

noncomputable def anchor (r : RowParameters) (C T a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => let old := anchor r C T a i
           old + digit r C T i old * r.modulus i

theorem anchor_lt (r : RowParameters) (C T a : Nat) (init : a < r.modulus 0) (i : Nat) :
    anchor r C T a i < r.modulus i := by
  induction i with
  | zero => exact init
  | succ i ih =>
    let A := anchor r C T a i
    let t := digit r C T i A
    have small : t < r.vertex i := (digit_spec r C T i A).2.1
    have upper := Nat.mul_le_mul_right (r.modulus i) (Nat.succ_le_of_lt small)
    rw [Nat.succ_mul,Nat.mul_comm (r.vertex i)] at upper
    rw [r.update]
    change A+t*r.modulus i < _
    change A < r.modulus i at ih
    omega

theorem anchor_upper_half (r : RowParameters) (C T a i : Nat) :
    r.modulus (i+1) ≤ 2*anchor r C T a (i+1) := by
  let A := anchor r C T a i
  let t := digit r C T i A
  have lower : (r.vertex i+1)/2 ≤ t := (digit_spec r C T i A).1
  have h := Nat.mul_le_mul_right (r.modulus i) (show r.vertex i ≤ 2*t by omega)
  rw [Nat.mul_comm (r.vertex i), Nat.mul_assoc] at h
  rw [r.update]
  change _ ≤ 2*(A+t*r.modulus i)
  omega

/-- Every chosen local target leaves a unit square-sum target at the
same prime, including the initial source. -/
theorem local_target_unit (r : RowParameters) (C T a i : Nat)
    (initial : (C+9^a)%r.vertex 0 ≠ T%r.vertex 0) :
    (C+9^(anchor r C T a (i+1)))%r.vertex i ≠ T%r.vertex i := by
  let A := anchor r C T a i
  let t := digit r C T i A
  have old : (C+9^A)%r.vertex i ≠ T%r.vertex i := by
    cases i with
    | zero => exact initial
    | succ j => exact (digit_spec r C T j (anchor r C T a j)).2.2
  have hq := r.large i
  have ret : 9^(r.period i)%r.vertex i=1 := by
    rw [r.base, Nat.pow_succ]
    have d : r.vertex i ∣ ((r.vertex i)^(2*r.level i)*r.vertex i)*r.cofactor i :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,hv⟩ := Nat.dvd_trans (r.divides i) (Nat.dvd_mul_left (r.modulus i) t)
  have repeatPow : 9^(t*r.modulus i)%r.vertex i=1 := by
    rw [hv,Nat.pow_mul,Nat.pow_mod,ret,Nat.one_pow,Nat.mod_eq_of_lt (by omega)]
  change (C+9^(A+t*r.modulus i))%r.vertex i ≠ _
  rw [Nat.pow_add,Nat.add_mod,Nat.mul_mod,repeatPow,Nat.mul_one,Nat.mod_mod,← Nat.add_mod]
  exact old

/-- The full inheritance of a congruence class along the row. -/
theorem row_forces (r : RowParameters) (C T a n b x y h : Nat) (init : a < r.modulus 0)
    (row : b%r.modulus 0=a) (repr : n=C+9^b+x^2+y^2)
    (targets : ∀ i, i<h → n%(r.vertex i)^(2*r.level i+2) =
      (C+9^(anchor r C T a (i+1)))%(r.vertex i)^(2*r.level i+2)) :
    b%r.modulus h = anchor r C T a h := by
  induction h with
  | zero => exact row
  | succ i ih =>
    have old := ih (fun j hj => targets j (Nat.lt_succ_of_lt hj))
    let A := anchor r C T a i
    let H := anchor r C T a (i+1)
    have reduced : H%r.modulus i = A := by
      change (A+digit r C T i A*r.modulus i)%r.modulus i = A
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (anchor_lt r C T a init i)]
    have large := r.large i
    have forced := retarget (C:=C) (H:=H) (hq:=show 1<r.vertex i by omega)
      (primeBinaryNormCoordinates (r.prime i) (r.inert i)) (r.unitNine i)
      (r.unitCofactor i) (r.unitModulus i) (r.base i) (r.divides i)
      (targets i (Nat.lt_succ_self i)) repr (old.trans reduced.symm)
    rw [← r.update] at forced
    exact forced.trans (Nat.mod_eq_of_lt (anchor_lt r C T a init (i+1)))

theorem row_excludes (r : RowParameters) (C T a n b x y i E : Nat) (init : a < r.modulus 0)
    (row : b%r.modulus 0=a) (repr : n=C+9^b+x^2+y^2)
    (targets : ∀ j, j<i+1 → n%(r.vertex j)^(2*r.level j+2) =
      (C+9^(anchor r C T a (j+1)))%(r.vertex j)^(2*r.level j+2))
    (stop : 2*E < r.modulus (i+1)) : E < b := by
  have h := row_forces r C T a n b x y (i+1) init row repr targets
  have lower := anchor_upper_half r C T a i
  have := Nat.mod_le b (r.modulus (i+1))
  omega

#print axioms anchor_lt
#print axioms anchor_upper_half
#print axioms local_target_unit
#print axioms row_forces
#print axioms row_excludes
end SunBaseNine
