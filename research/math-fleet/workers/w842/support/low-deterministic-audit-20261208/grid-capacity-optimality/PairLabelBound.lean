import Mathlib

namespace Erickson.ModularCapacity

/-- Compress a pair of congruent labels into one label and one quotient.
This is the counting step of the modular line-partition upper bound. -/
theorem pairLabelBound {P : Type*} [Fintype P] {q g t : ℕ}
    (hg : 0 < g) (hqt : q = g * t) (u v : P → Fin q)
    (hcong : ∀ p, (u p).val % g = (v p).val % g)
    (hinj : Function.Injective (fun p => (u p, v p))) :
    Fintype.card P ≤ q * t := by
  let f (p : P) : Fin q × Fin t :=
    (u p, ⟨(v p).val / g, (Nat.div_lt_iff_lt_mul hg).2 (by
      rw [Nat.mul_comm, ← hqt]
      exact (v p).isLt)⟩)
  have hf : Function.Injective f := by
    intro p p' h
    have hu : u p = u p' := congrArg Prod.fst h
    have hd : (v p).val / g = (v p').val / g :=
      congrArg (fun z : Fin q × Fin t => z.2.val) h
    have hm : (v p).val % g = (v p').val % g := by
      rw [← hcong p, ← hcong p', hu]
    have hv : v p = v p' := Fin.ext (by
      calc
        (v p).val = (v p).val % g + g * ((v p).val / g) :=
          (Nat.mod_add_div _ _).symm
        _ = (v p').val % g + g * ((v p').val / g) := by rw [hm, hd]
        _ = (v p').val := Nat.mod_add_div _ _)
    exact hinj (Prod.ext hu hv)
  simpa using Fintype.card_le_of_injective f hf

end Erickson.ModularCapacity
