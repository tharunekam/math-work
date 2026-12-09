import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace BealCM

private theorem projector_trace {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    (A : Matrix n n k) (U : Submodule k (n → k)) (h : LinearMap.IsProj U A.mulVecLin) :
    A.trace=(Module.finrank k U : k) := by
  have ht := h.trace
  rwa [← Matrix.toLin'_apply',Matrix.trace_toLin'_eq] at ht

/-- An integral projector has fixed-space dimensions in Q_p and F_p that agree
when the ambient dimension is less than p. This applies to inertia averaging
projectors on each ramification subgroup. -/
theorem projection_dimensions_under_reduction {p : ℕ} [Fact (Nat.Prime p)] {n : Type*}
    [Fintype n] [DecidableEq n] (hdim : Fintype.card n<p)
    (A : Matrix n n ℤ_[p]) (U : Submodule ℚ_[p] (n → ℚ_[p]))
    (W : Submodule (ZMod p) (n → ZMod p))
    (hU : LinearMap.IsProj U (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A).mulVecLin))
    (hW : LinearMap.IsProj W (((PadicInt.toZMod (p := p)).mapMatrix A).mulVecLin)) :
    Module.finrank ℚ_[p] U = Module.finrank (ZMod p) W := by
  let inc := algebraMap ℤ_[p] ℚ_[p]
  let red := PadicInt.toZMod (p := p)
  have hi : A.trace=(Module.finrank ℚ_[p] U : ℤ_[p]) := by
    apply Subtype.coe_injective
    change inc A.trace=inc (Module.finrank ℚ_[p] U : ℤ_[p])
    rw [map_natCast,AddMonoidHom.map_trace]
    exact projector_trace _ U hU
  have hr : (Module.finrank ℚ_[p] U : ZMod p)=(Module.finrank (ZMod p) W : ZMod p) := by
    calc
      (Module.finrank ℚ_[p] U : ZMod p) = red A.trace := by rw [hi,map_natCast]
      _ = _ := by rw [AddMonoidHom.map_trace]; exact projector_trace _ W hW
  have bound {k : Type*} [Field k] (V : Submodule k (n → k)) :
      Module.finrank k V<p := by
    have h : Module.finrank k V ≤ Fintype.card n := by
      simpa using Submodule.finrank_le V
    exact h.trans_lt hdim
  have hv := congrArg ZMod.val hr
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (bound U),Nat.mod_eq_of_lt (bound W)] using hv

/-- Equality of the tame or wild codimension term for a Frey representation of
dimension at most four and each of its integral averaging projectors. -/
theorem registered_fixed_codimension {p : ℕ} [Fact (Nat.Prime p)]
    {n : Type*} [Fintype n] [DecidableEq n] (hp : 113≤p) (hn : Fintype.card n≤4)
    (A : Matrix n n ℤ_[p]) (U : Submodule ℚ_[p] (n → ℚ_[p]))
    (W : Submodule (ZMod p) (n → ZMod p))
    (hU : LinearMap.IsProj U (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A).mulVecLin))
    (hW : LinearMap.IsProj W (((PadicInt.toZMod (p := p)).mapMatrix A).mulVecLin)) :
    Fintype.card n-Module.finrank ℚ_[p] U = Fintype.card n-Module.finrank (ZMod p) W := by
  rw [projection_dimensions_under_reduction (by omega : Fintype.card n<p) A U W hU hW]

#print axioms projection_dimensions_under_reduction
#print axioms registered_fixed_codimension
end BealCM
