import HigherDerivativeRegistered
import DerivativeFamilies

set_option maxHeartbeats 3500000

namespace E138Regularity.Higher

open Finset E138Regularity E138Regularity.Cubic OMA.AP4Counting OMA.E138Regularity
open scoped BigOperators

private theorem list_filter_count {ι : Type*} (l : List ι) (test : ι → Bool) :
    (l.filter test).length = (l.map (fun i => if test i then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : test i <;> simp [h, ih, Nat.add_comm]

private theorem tuple_row_mass {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
    (S : Finset (Fin (n+1) → G)) :
    let tails := (univ : Finset (Fin n → G)).toList
    let shifts := (univ : Finset G).toList
    (tails.map (fun t => (shifts.filter (fun v => decide (Fin.cons v t ∈ S))).length)).sum =
      S.card := by
  classical
  intro tails shifts
  let F (w : Fin (n+1) → G) : ℕ := if w ∈ S then 1 else 0
  have row (t : Fin n → G) : (shifts.filter (fun v => decide (Fin.cons v t ∈ S))).length =
      ∑ v : G, F (Fin.cons v t) := by
    rw [list_filter_count]
    simpa only [shifts, decide_eq_true_eq, F] using
      (Finset.sum_map_toList (univ : Finset G) (fun v => F (Fin.cons v t)))
  simp only [row, tails, Finset.sum_map_toList]
  calc
    (∑ t : Fin n → G, ∑ v : G, F (Fin.cons v t)) =
        ∑ v : G, ∑ t : Fin n → G, F (Fin.cons v t) := sum_comm
    _ = ∑ z : G × (Fin n → G), F (Fin.cons z.1 z.2) := (Fintype.sum_prod_type (fun z : G × (Fin n → G) => F (Fin.cons z.1 z.2))).symm
    _ = ∑ w : Fin (n+1) → G, F w := (Fin.consEquiv fun _ : Fin (n+1) => G).sum_comp F
    _ = S.card := by simp [F, Finset.sum_boole]

private theorem denom_mul_delta (k : ℕ) :
    (derivativeFiberDenom k : ℝ) * (derivativeDelta k)^8 = 1 := by
  unfold derivativeFiberDenom derivativeDelta deltaExponent
  push_cast
  rw [inv_pow, ← pow_mul, Nat.mul_comm 8]
  exact mul_inv_cancel₀ (by positivity)

/-- An (n+1)-fold cube derivative is an ordinary multiplicative derivative
of the same n-fold derivative for every choice of the first coordinate. -/
theorem multiDerivative_cons_eq {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (f : K → ℝ) (t : Fin n → K) (v x : K) :
    multiDerivative f (Fin.cons v t) x = derivative (multiDerivative f t) v x := by
  classical
  let F (w : Fin (n+1) → Bool) :=
    f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, derivative, multiDerivative, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    if_true, if_false, Bool.false_eq_true, zero_add, add_assoc]
  exact mul_comm _ _

/-- For real-valued derivatives the coincident midpoint contributes its
square, including at zeros of the supported balanced function. -/
theorem derivative_cocycle_weighted {K : Type*} [Field K] [Fintype K]
    (g : K → ℝ) (u v x : K) :
    derivative g u x * derivative g v (x+u) = derivative g (u+v) x * g (x+u)^2 := by
  simp only [derivative, add_assoc]
  ring

/-- A dense set of good derivative tuples yields many common lower-order
functions with many nonzero increments and an individual quadratic
correlation for each increment. -/
theorem registered_common_derivative_families {k n M P : ℕ} (hk : 6 ≤ k)
    (hn : order k=(n+1)+3) (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (hM : 0 < M) (inside : 2*M < P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    let D := derivativeFiberDenom k
    let cost := (2:ℝ)^220*Real.log (3/derivativeDelta k)^12
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ tails : List (Fin n → ZMod (P+1)), tails.Nodup ∧
      Fintype.card (Fin n → ZMod (P+1)) ≤ (2*D)*tails.length ∧
      ∀ t ∈ tails, ∃ shifts : List (ZMod (P+1)), shifts.Nodup ∧
        P+1 ≤ (4*D)*shifts.length ∧ ∀ v ∈ shifts, v ≠ 0 ∧
          ∃ (L : ℕ) (q : ZMod (P+1)) (A B : ZMod (P+1) → ℝ),
            q ≠ 0 ∧ Real.exp (Real.log ((P+1:ℕ):ℝ)/cost) ≤ (L:ℝ) ∧ L ≤ P+1 ∧
            ((P+1:ℕ):ℝ)*(L:ℝ)*Real.exp (-cost) ≤
              ∑ a : ZMod (P+1), ‖∑ j ∈ range L,
                ((multiDerivative f t (a+j • q) * multiDerivative f t ((a+j • q)+v) : ℝ) : ℂ)*
                  quadraticPhase (A a) (B a) j‖ := by
  classical
  intro D cost f
  let : Fact ((P+1).Prime) := ⟨prime⟩
  obtain ⟨S, lots, models⟩ := registered_derivative_orbits hk hn χ prime hM inside res failure
  let tails := (univ : Finset (Fin n → ZMod (P+1))).toList
  let shifts := (univ : Finset (ZMod (P+1))).toList
  let test (t : Fin n → ZMod (P+1)) (v : ZMod (P+1)) := decide (Fin.cons v t ∈ S)
  have pcard : shifts.length = P+1 := by simp [shifts, ZMod.card]
  have tcard : tails.length = Fintype.card (Fin n → ZMod (P+1)) := by simp [tails]
  have count : Fintype.card (Fin (n+1) → ZMod (P+1)) ≤ D*S.card := by
    have hD : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
    have h := mul_le_mul_of_nonneg_left lots hD
    rw [← mul_assoc, denom_mul_delta, one_mul] at h
    exact_mod_cast h
  have mass : tails.length * shifts.length ≤ D*(tails.map (fun t =>
      (shifts.filter (test t)).length)).sum := by
    rw [show (tails.map (fun t => (shifts.filter (test t)).length)).sum = S.card from tuple_row_mass S]
    rw [tcard, pcard]
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ] using count
  have oneM : (1:ℝ) ≤ M := by exact_mod_cast hM
  have θle : stepGain k ≤ 1 := by
    unfold stepGain
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have upper : stepGain k*(M:ℝ)^stepGain k ≤ M := calc
    _ ≤ 1*(M:ℝ)^(1:ℝ) := mul_le_mul θle (Real.rpow_le_rpow_of_exponent_le oneM θle)
      (Real.rpow_nonneg (by positivity) _) (by norm_num)
    _ = _ := by simp
  have pbig : 2^(2^(3*2^(k+7))) ≤ shifts.length := by
    rw [pcard]
    have h := (res.trans upper).trans (show (M:ℝ) ≤ ((P+1:ℕ):ℝ) by exact_mod_cast (show M ≤ P+1 by omega))
    rw [stepGain, inv_inv] at h
    change 2 ^ lossExponent k ≤ P+1
    exact_mod_cast h
  obtain ⟨good,sub,size,families⟩ := registered_derivative_families k tails shifts 0 test
    (Finset.nodup_toList _) (by rw [pcard]; omega) pbig mass
  refine ⟨good, List.Nodup.sublist sub (Finset.nodup_toList _), tcard ▸ size, ?_⟩
  intro t ht
  obtain ⟨V,unique,len,hV⟩ := families t ht
  refine ⟨V,unique,pcard.symm.le.trans len,?_⟩
  intro v hv
  obtain ⟨nz,_,model⟩ := hV v hv
  have member : Fin.cons v t ∈ S := of_decide_eq_true model
  refine ⟨nz, ?_⟩
  simpa only [multiDerivative_cons_eq, derivative] using models _ member

end E138Regularity.Higher
