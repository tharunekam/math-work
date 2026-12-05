import Mathlib

namespace GaussianProduct

private def unitRoot (i : Fin 4) : GaussianInt :=
  ![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩] i

private theorem unitRoot_cover (z : GaussianInt) (hz : z.norm = 1) :
    ∃ i : Fin 4, unitRoot i = z := by
  obtain ⟨a,b⟩ := z
  have h : a ^ 2 + b ^ 2 = 1 := by
    calc
      a ^ 2 + b ^ 2 = (⟨a,b⟩ : GaussianInt).norm := by rw [Zsqrtd.norm]; ring
      _ = 1 := hz
  have al : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have au : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have bl : -1 ≤ b := by nlinarith [sq_nonneg (b + 1), sq_nonneg a]
  have bu : b ≤ 1 := by nlinarith [sq_nonneg (b - 1), sq_nonneg a]
  have four : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    interval_cases a <;> interval_cases b <;> norm_num at *
  rcases four with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

noncomputable def unitEquivFin4 : GaussianIntˣ ≃ Fin 4 := by
  classical
  have unit (i : Fin 4) : IsUnit (unitRoot i) := by
    apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mp
    fin_cases i <;> decide
  let f (i : Fin 4) : GaussianIntˣ := (unit i).unit
  have fv (i : Fin 4) : (f i : GaussianInt) = unitRoot i := (unit i).unit_spec
  have distinct : Function.Injective unitRoot := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro i j hij
    apply distinct
    exact (fv i).symm.trans ((congrArg (fun u : GaussianIntˣ => u.val) hij).trans (fv j))
  · intro u
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u.val).mpr u.isUnit
    obtain ⟨i,hi⟩ := unitRoot_cover u.val hn
    exact ⟨i, Units.ext ((fv i).trans hi)⟩

theorem coprime_of_norms {a b : ℕ} (hab : a.Coprime b) {x y : GaussianInt}
    (hx : x.norm = (a : ℤ)) (hy : y.norm = (b : ℤ)) : IsCoprime x y := by
  have hone : Nat.gcd a b = 1 := hab
  have bez := Nat.gcd_eq_gcd_ab a b
  rw [hone] at bez
  have hZ : IsCoprime (a : ℤ) (b : ℤ) := by
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    simpa [mul_comm] using bez.symm
  have hG : IsCoprime (a : GaussianInt) (b : GaussianInt) := by
    simpa using hZ.map (Int.castRingHom GaussianInt)
  have divides (t : GaussianInt) (n : ℕ) (ht : t.norm = (n : ℤ)) :
      t ∣ (n : GaussianInt) := by
    refine ⟨star t, ?_⟩
    calc
      (n : GaussianInt) = ((t.norm : ℤ) : GaussianInt) := by rw [ht] <;> simp
      _ = t * star t := Zsqrtd.norm_eq_mul_conj t
  exact (hG.of_isCoprime_of_dvd_left (divides x a hx)).of_isCoprime_of_dvd_right (divides y b hy)

theorem unique_unit_twist {a b : ℕ} (hab : a.Coprime b) {x y x' y' : GaussianInt}
    (hx : x.norm = (a : ℤ)) (hy : y.norm = (b : ℤ))
    (hx' : x'.norm = (a : ℤ)) (hy' : y'.norm = (b : ℤ))
    (hn : x ≠ 0) (hp : x * y = x' * y') :
    ∃! u : GaussianIntˣ, x' = x * (u : GaussianInt) ∧ y = (u : GaussianInt) * y' := by
  have d : x ∣ x' :=
    (coprime_of_norms hab hx hy').dvd_of_dvd_mul_right ⟨y, hp.symm⟩
  have d' : x' ∣ x :=
    (coprime_of_norms hab hx' hy).dvd_of_dvd_mul_right ⟨y', hp⟩
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd d d'
  have hyu : y = (u : GaussianInt) * y' := by
    apply mul_left_cancel₀ hn
    simpa only [← hu, mul_assoc] using hp
  refine ⟨u, ⟨hu.symm, hyu⟩, ?_⟩
  intro v hv
  apply Units.ext
  exact mul_left_cancel₀ hn (hv.1.symm.trans hu.symm)

end GaussianProduct
