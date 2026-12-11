import Mathlib

namespace Fleet661

/-- An actual norm collision conserves each row's total valuation and forces bit changes. -/
theorem residualParity_row (a b c d x y : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (h₁ : a+(1-x)=c+(1-y)) (h₂ : b+x=d+y) :
    a+b=c+d ∧ a≤c+1 ∧ c≤a+1 ∧ (x=y ↔ a=c) := by
  omega

/-- A newly chosen prime absent from the old common factor must divide its residual. -/
theorem residualParity_changed_prime {p f g r t : ℕ}
    (hp : Nat.Prime p) (hg : p ∣ g) (hf : ¬ p ∣ f)
    (h : f*r=g*t) : p ∣ r := by
  have hd : p ∣ f*r := by
    rw [h]
    obtain ⟨k,hk⟩ := hg
    refine ⟨k*t, ?_⟩
    rw [hk]
    ring
  exact (hp.dvd_mul.mp hd).resolve_left hf

/-- If signatures distinguish equal-label points, every fiber injects into the
powerset of the groups in which a fixed representative may change. -/
theorem residualParity_fiber_bound {X I L : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq L]
    (S : Finset X) (label : X → L) (sig : X → I → Bool)
    (bad : X → Finset I)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, label x=label y → sig x=sig y → x=y)
    (hbad : ∀ x ∈ S, ∀ y ∈ S, label x=label y →
      ∀ i, sig x i ≠ sig y i → i ∈ bad x)
    {x : X} (hx : x ∈ S) :
    (S.filter (fun y => label y=label x)).card ≤ 2^(bad x).card := by
  classical
  let D : X → Finset I := fun y => Finset.univ.filter (fun i => sig x i ≠ sig y i)
  calc
    _ ≤ (bad x).powerset.card := by
      apply Finset.card_le_card_of_injOn D
      · intro y hy
        apply Finset.mem_powerset.mpr
        intro i hi
        exact hbad x hx y (Finset.mem_filter.mp hy).1
          (Finset.mem_filter.mp hy).2.symm i (Finset.mem_filter.mp hi).2
      · intro y hy z hz heq
        apply hinj y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
          ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm)
        funext i
        have he : (i ∈ D y) ↔ (i ∈ D z) := by rw [heq]
        have hd : (sig x i ≠ sig y i) ↔ (sig x i ≠ sig z i) := by
          simpa [D] using he
        cases hxv : sig x i <;> cases hyv : sig y i <;> cases hzv : sig z i <;>
          simp_all
    _ = _ := Finset.card_powerset _

/-- Uniform group budget gives the actual palette lower bound. -/
theorem residualParity_palette_bound {X I L : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq L]
    (S : Finset X) (label : X → L) (sig : X → I → Bool)
    (bad : X → Finset I) (b : ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, label x=label y → sig x=sig y → x=y)
    (hbad : ∀ x ∈ S, ∀ y ∈ S, label x=label y →
      ∀ i, sig x i ≠ sig y i → i ∈ bad x)
    (hbudget : ∀ x ∈ S, (bad x).card ≤ b) :
    S.card ≤ 2^b * (S.image label).card := by
  classical
  refine Finset.card_le_mul_card_image S (2^b) ?_
  intro l hl
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  exact (residualParity_fiber_bound S label sig bad hinj hbad hx).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hbudget x hx))

end Fleet661
