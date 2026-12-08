import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Prime.Int

open scoped BigOperators

namespace RamseyCharacteristic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each selected row whose entries are multiples of p contributes a factor
p to the determinant. This holds in any commutative ring. -/
theorem selected_rows_dvd {R : Type*} [CommRing R] (D : Matrix ι ι R)
    (p : R) (S : Finset ι) (h : ∀ i ∈ S, ∀ j, p ∣ D i j) :
    p ^ S.card ∣ D.det := by
  classical
  let C : Matrix ι ι R := fun i j => if hi : i ∈ S then (h i hi j).choose else D i j
  let d (i : ι) : R := if i ∈ S then p else 1
  have decomp : D = Matrix.of (fun i j => d i * C i j) := by
    ext i j
    by_cases hi : i ∈ S
    · change D i j = (if i ∈ S then p else 1) * (if hm : i ∈ S then (h i hm j).choose else D i j)
      rw [if_pos hi,dif_pos hi]
      exact (h i hi j).choose_spec
    · simp [d,C,hi]
  have product : (∏ i, d i) = p ^ S.card := by
    exact (Fintype.prod_ite_mem S (fun _ => p)).trans (by simp)
  refine ⟨C.det,?_⟩
  calc
    D.det = (Matrix.of (fun i j => d i * C i j)).det := congrArg Matrix.det decomp
    _ = (∏ i, d i) * C.det := Matrix.det_mul_column d C
    _ = p ^ S.card * C.det := by rw [product]

/-- The rank defect of the actual entrywise reduction of the integer
matrix. This definition also makes sense for composite moduli. -/
noncomputable def modularDefect (A : Matrix ι ι ℤ) (p : ℕ) : ℕ :=
  Fintype.card ι - ((Int.castRingHom (ZMod p)).mapMatrix A).rank

/-- Wilson's determinant valuation lemma. Integral lifts of the two
invertible factors in the field rank normal form have determinants prime
to p. The normal form has exactly the indicated number of zero rows. -/
theorem modular_defect_dvd (A : Matrix ι ι ℤ) (p : ℕ) [hp : Fact p.Prime] :
    (p : ℤ) ^ modularDefect A p ∣ A.det := by
  classical
  let f := Int.castRingHom (ZMod p)
  let M := f.mapMatrix A
  let lift (X : Matrix ι ι (ZMod p)) : Matrix ι ι ℤ := fun i j => (X i j).val
  have restore (X : Matrix ι ι (ZMod p)) : f.mapMatrix (lift X) = X := by
    ext i j
    change (((X i j).val : ℤ) : ZMod p) = X i j
    simp
  have primeTo (X : Matrix ι ι (ZMod p)) (hu : IsUnit X) : ¬ (p : ℤ) ∣ (lift X).det := by
    intro divides
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (lift X).det p).mpr divides
    apply ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
    calc
      X.det = (f.mapMatrix (lift X)).det := congrArg Matrix.det (restore X).symm
      _ = f (lift X).det := (f.map_det _).symm
      _ = 0 := hz
  obtain ⟨V,U,e,hV,hU,form⟩ := M.exists_rank_normal_form
  let embed : Fin (Fintype.card ι - M.rank) ↪ ι :=
    ⟨fun z => e.symm (Sum.inr z),e.symm.injective.comp Sum.inr_injective⟩
  let S := Finset.univ.map embed
  have count : S.card = modularDefect A p := by
    change (Finset.univ.map embed).card = Fintype.card ι - M.rank
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  have multiples (i : ι) (hi : i ∈ S) (j : ι) :
      (p : ℤ) ∣ (lift V * A * lift U) i j := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change f.mapMatrix (lift V * A * lift U) (embed z) j = 0
    rw [map_mul,map_mul,restore V,restore U]
    change (V * M * U) (embed z) j = 0
    rw [form]
    change (Matrix.fromBlocks 1 0 0 0) (e (embed z)) (e j) = 0
    have hrow : e (embed z) = Sum.inr z := e.apply_symm_apply _
    rw [hrow]
    cases e j <;> rfl
  have hd := selected_rows_dvd (lift V * A * lift U) (p : ℤ) S multiples
  rw [count,Matrix.det_mul,Matrix.det_mul] at hd
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  exact prime.pow_dvd_of_dvd_mul_left _ (primeTo V hV)
    (prime.pow_dvd_of_dvd_mul_right _ (primeTo U hU) hd)

/-- Natural-number form, suitable for arbitrary pairwise-coprime products. -/
theorem modular_defect_dvd_natAbs (A : Matrix ι ι ℤ) (p : ℕ) [Fact p.Prime] :
    p ^ modularDefect A p ∣ A.det.natAbs := by
  obtain ⟨z,hz⟩ := modular_defect_dvd A p
  refine ⟨z.natAbs,?_⟩
  rw [hz, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

private theorem coprime_product {J : Type*} (a : ℕ) (b : J → ℕ) (S : Finset J)
    (each : ∀ j ∈ S, a.Coprime (b j)) : a.Coprime (∏ j ∈ S, b j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj]
    exact (each j (Finset.mem_insert_self ..)).mul_right
      (ih (fun i hi => each i (Finset.mem_insert_of_mem hi)))

/-- One integer determinant simultaneously pays for all modular rank
defects in any finite collection of distinct primes. -/
theorem simultaneous_defects_dvd (A : Matrix ι ι ℤ) (P : Finset ℕ)
    (primes : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, p ^ modularDefect A p) ∣ A.det.natAbs := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp]
    have pp := primes p (Finset.mem_insert_self ..)
    let : Fact p.Prime := ⟨pp⟩
    have tail (q : ℕ) (hq : q ∈ P) := primes q (Finset.mem_insert_of_mem hq)
    have cop : (p ^ modularDefect A p).Coprime (∏ q ∈ P, q ^ modularDefect A q) := by
      apply coprime_product
      intro q hq
      exact Nat.coprime_pow_primes _ _ pp (tail q hq) (by rintro rfl; exact hp hq)
    exact cop.mul_dvd_of_dvd_of_dvd (modular_defect_dvd_natAbs A p) (ih tail)

end RamseyCharacteristic

#print axioms RamseyCharacteristic.selected_rows_dvd
#print axioms RamseyCharacteristic.modular_defect_dvd
#print axioms RamseyCharacteristic.modular_defect_dvd_natAbs
#print axioms RamseyCharacteristic.simultaneous_defects_dvd
