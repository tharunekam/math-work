import GeneralPowerRecurrence

namespace E138Regularity.Higher

/-- The dependency on degree in the monomial recurrence suffices for the
ordinary-interval phase-partition budget. -/
private theorem bounded_sum {Q a b X Y : ℕ} (q : 2≤Q) (hx : X≤Q^a) (hy : Y≤Q^b) :
    X+Y≤Q^(a+b+1) := by
  have qp : 0<Q := by omega
  have x := hx.trans (Nat.pow_le_pow_right qp (show a≤a+b by omega))
  have y := hy.trans (Nat.pow_le_pow_right qp (show b≤a+b by omega))
  calc
    X+Y ≤ Q^(a+b)+Q^(a+b) := Nat.add_le_add x y
    _ = Q^(a+b)*2 := (Nat.mul_two _).symm
    _ ≤ Q^(a+b)*Q := Nat.mul_le_mul_left _ q
    _ = _ := (pow_succ _ _).symm

private theorem overlap_sized (j Q : ℕ) (q : 2≤Q) (A e : ℕ) (a : A≤Q^e) :
    overlapLoss A j ≤ Q^((e+4)*8^j) ∧
    overlapProduct A j ≤ Q^((e+4)*8^j) ∧
    overlapFinal A j ≤ Q^((e+4)*8^j) := by
  have qp : 0<Q := by omega
  induction j generalizing A e with
  | zero =>
    refine ⟨Nat.zero_le _,Nat.one_le_pow _ _ qp,?_⟩
    exact a.trans (Nat.pow_le_pow_right qp (by omega : e≤(e+4)*8^0))
  | succ j ih =>
    have sq : A^2≤Q^(e*2) := by rw [pow_mul]; exact Nat.pow_le_pow_left a 2
    have four : 4≤Q^2 := by simpa using (Nat.pow_le_pow_left q 2)
    have eight : 8≤Q^3 := by simpa using (Nat.pow_le_pow_left q 3)
    have next : 4*A^2≤Q^(e*2+2) := by
      rw [pow_add,mul_comm (Q^(e*2))]
      exact Nat.mul_le_mul four sq
    have cap : 8*A^2≤Q^(e*2+3) := by
      rw [pow_add,mul_comm (Q^(e*2))]
      exact Nat.mul_le_mul eight sq
    obtain ⟨loss,prod,final⟩ := ih _ _ next
    have large : e*2+3+(e*2+2+4)*8^j+1≤(e+4)*8^(j+1) := by
      rw [pow_succ]
      have pos : 1≤(8:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      nlinarith only [pos,Nat.mul_le_mul_left e pos]
    have mono {c : ℕ} (hc : c≤e*2+3+(e*2+2+4)*8^j+1) :
        Q^c≤Q^((e+4)*8^(j+1)) := Nat.pow_le_pow_right qp (hc.trans large)
    refine ⟨(bounded_sum q cap loss).trans (mono (le_refl _)),?_,final.trans (mono (by omega))⟩
    change 8*A^2*overlapProduct (4*A^2) j≤_
    calc
      _ ≤ Q^(e*2+3)*Q^((e*2+2+4)*8^j) := Nat.mul_le_mul cap prod
      _ = Q^(e*2+3+(e*2+2+4)*8^j) := (pow_add _ _ _).symm
      _ ≤ _ := mono (by omega)

private theorem factorial_sized (j Q : ℕ) (q : 2≤Q) :
    (j+1).factorial≤Q^(8^(j+1)) := by
  have qp : 0<Q := by omega
  induction j with
  | zero => exact Nat.one_le_pow _ _ qp
  | succ j ih =>
    have h : j+1<8^(j+1) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2≤8) (j+1))
    have base : j+2≤Q^(8^(j+1)) := by
      have h' : 8^(j+1)<2^(8^(j+1)) := Nat.lt_two_pow_self
      exact (show j+2≤8^(j+1) by omega).trans
        (h'.le.trans (Nat.pow_le_pow_left q _))
    rw [Nat.factorial_succ]
    calc
      _ ≤ Q^(8^(j+1))*Q^(8^(j+1)) := Nat.mul_le_mul base ih
      _ = Q^(8^(j+1)+8^(j+1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right qp (by rw [pow_succ 8 (j+1)]; omega)

theorem explicit_all_degree_horizon (j Q : ℕ) (q : 2≤Q) :
    powerRecurrenceHorizon j Q≤Q^(2^(6*j+8)) := by
  let A := 4*Q^2
  let D := 8^(j+1)
  let V := (j+1).factorial*Q^2*overlapProduct A j
  let C := (3*j+4)*D+1
  have qp : 0<Q := by omega
  have d : 8≤D := by
    dsimp [D]
    exact Nat.le_self_pow (by omega) _
  have f : 4≤Q^2 := by simpa using (Nat.pow_le_pow_left q 2)
  have a : A≤Q^4 := by
    change 4*Q^2≤Q^(2+2)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ f
  obtain ⟨loss,prod,final⟩ := overlap_sized j Q q A 4 a
  have eqd : (4+4)*8^j=D := by dsimp [D]; rw [pow_succ]; omega
  rw [eqd] at loss prod final
  have v : V≤Q^(3*D) := by
    have raw := Nat.mul_le_mul
      (Nat.mul_le_mul_right (Q^2) (factorial_sized j Q q)) prod
    change V≤_ at raw
    rw [←pow_add,←pow_add] at raw
    exact raw.trans (Nat.pow_le_pow_right qp (by omega))
  have double {X a : ℕ} (hx : X≤Q^a) : 2*X≤Q^(a+1) := by
    rw [pow_succ,mul_comm (Q^a)]
    exact Nat.mul_le_mul q hx
  have jd : 0≤j*D := Nat.zero_le _
  have l : 2*overlapLoss A j≤Q^C := (double loss).trans
    (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have v' : 2*V≤Q^C := (double v).trans
    (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have w : overlapFinal A j*V^j*Q≤Q^C := by
    have pv := Nat.pow_le_pow_left v j
    rw [←pow_mul] at pv
    have h := Nat.mul_le_mul_right Q (Nat.mul_le_mul final pv)
    rw [←pow_add,←pow_succ] at h
    exact h.trans (Nat.pow_le_pow_right qp (by dsimp [C]; nlinarith))
  have one : 1≤Q^C := Nat.one_le_pow _ _ qp
  have jsmall : j+4≤D := by
    have h : j<8^j := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide : 2≤8) j)
    dsimp [D]
    rw [pow_succ]
    omega
  have expbound : C+2≤4*D^2 := by
    have mult := Nat.mul_le_mul_right D jsmall
    dsimp [C]
    nlinarith only [mult,d]
  have closed : 4*D^2=2^(6*j+8) := by
    change 2^2*((2^3)^(j+1))^2=2^(6*j+8)
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  have q4 : 4*Q^C≤Q^(C+2) := by
    rw [pow_add,mul_comm (Q^C)]
    exact Nat.mul_le_mul_right _ f
  change 2*overlapLoss A j+2*V+overlapFinal A j*V^j*Q+1≤_
  calc
    _ ≤ 4*Q^C := by omega
    _ ≤ Q^(C+2) := q4
    _ ≤ _ := Nat.pow_le_pow_right qp (expbound.trans_eq closed)

/-- A uniform polynomial-in-accuracy return with singly exponential
degree dependence in its exponent. -/
theorem real_monomial_return (j : ℕ) (α : ℝ) (Q : ℕ) (q : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤Q^(2^(6*j+8)) ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q with rfl|hq
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  obtain ⟨r,z,pos,hi,dist⟩ := power_recurrence_all_degrees j α Q hq.le
  exact ⟨r,z,pos,hi.trans (explicit_all_degree_horizon j Q hq),dist⟩

theorem phase_budget_power_recurrence (j : ℕ) (α : ℝ) (Q : ℕ) (q : 1≤Q) :
    ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤Q^(2^(2^(j+1+2))) ∧
      |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  rcases eq_or_lt_of_le q with rfl|hq
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  obtain ⟨r,z,pos,hi,distance⟩ := power_recurrence_all_degrees j α Q hq.le
  have exponent (i : ℕ) : 6*i+8≤2^(i+1+2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i+1+1+2=(i+1+2)+1 by omega,pow_succ]
      omega
  exact ⟨r,z,pos,hi.trans ((explicit_all_degree_horizon j Q hq).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (exponent j)))),distance⟩

end E138Regularity.Higher
