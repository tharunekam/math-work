import Mathlib

namespace MO364725.Resume.AdmissibleEdge

variable {P A B C D Q U V W : Type*}
variable [AddCommGroup P] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable [AddCommGroup D] [AddCommGroup Q] [AddCommGroup U] [AddCommGroup V]
variable [AddCommGroup W]

/-- The signed pair complex of duplicated and contracted faces is exact. -/
theorem pair_kernel_exact (f : P →+ A) (d : A →+ B) (e : B →+ C)
    (df : ∀ u, d (f u) = 0) (ed : ∀ v, e (d v) = 0) (x : A) (y : B) :
    (-d x + y = 0 ∧ e y = 0) ↔
      ∃ u : P, ∃ v : A, -f u + v = x ∧ d v = y := by
  constructor
  · rintro ⟨h, _⟩
    have hy : y = d x := by
      calc
        y = d x + (-d x + y) := by abel
        _ = d x := by rw [h, add_zero]
    exact ⟨0, x, by simp, hy.symm⟩
  · rintro ⟨u, v, rfl, rfl⟩
    constructor
    · rw [map_add, map_neg, df]
      simp
    · exact ed v

/-- A degreewise surjective chain map with exact kernel transfers quotient
exactness to the source. -/
theorem exact_source_of_quotient
    (a : A →+ B) (d : P →+ A) (p : A →+ U) (q : P →+ V) (r : B →+ W)
    (a' : U →+ W) (d' : V →+ U)
    (ha : ∀ x, r (a x) = a' (p x)) (hd : ∀ y, p (d y) = d' (q y))
    (sq : ∀ y, a (d y) = 0) (surj : Function.Surjective q)
    (quot : ∀ x, a' x = 0 → ∃ y, d' y = x)
    (ker : ∀ x, p x = 0 → a x = 0 → ∃ y, d y = x) :
    ∀ x, a x = 0 ↔ ∃ y, d y = x := by
  intro x
  constructor
  · intro hx
    have hqx : a' (p x) = 0 := by rw [← ha, hx, map_zero]
    obtain ⟨v, hv⟩ := quot (p x) hqx
    obtain ⟨y, hy⟩ := surj v
    have hz : p (x - d y) = 0 := by rw [map_sub, hd, hy, hv, sub_self]
    have haz : a (x - d y) = 0 := by rw [map_sub, hx, sq, sub_zero]
    obtain ⟨z, h⟩ := ker (x - d y) hz haz
    refine ⟨z + y, ?_⟩
    rw [map_add, h]
    abel
  · rintro ⟨y, rfl⟩
    exact sq y

/-- A surjective chain map with exact kernel transfers source exactness
to the quotient. The kernel hypothesis is at the preceding degree. -/
theorem exact_quotient_of_source
    (b : B →+ C) (a : A →+ B) (d : P →+ A)
    (p : A →+ U) (q : P →+ V) (r : B →+ W)
    (a' : U →+ W) (d' : V →+ U)
    (ha : ∀ x, r (a x) = a' (p x)) (hd : ∀ y, p (d y) = d' (q y))
    (ba : ∀ x, b (a x) = 0) (ad' : ∀ y, a' (d' y) = 0)
    (surj : Function.Surjective p)
    (source : ∀ x, a x = 0 → ∃ y, d y = x)
    (ker : ∀ z, r z = 0 → b z = 0 → ∃ c, p c = 0 ∧ a c = z) :
    ∀ x, a' x = 0 ↔ ∃ y, d' y = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := surj x
    have hrc : r (a c) = 0 := by rw [ha, hc, hx]
    obtain ⟨k, hk, hak⟩ := ker (a c) hrc (ba c)
    have hcycle : a (c - k) = 0 := by rw [map_sub, hak, sub_self]
    obtain ⟨y, hy⟩ := source (c - k) hcycle
    refine ⟨q y, ?_⟩
    rw [← hd, hy, map_sub, hc, hk, sub_zero]
  · rintro ⟨y, rfl⟩
    exact ad' y

end MO364725.Resume.AdmissibleEdge
