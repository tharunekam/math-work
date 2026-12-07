import CyclotomicSplitCertificate

namespace Erdos132.CyclotomicPhysicalSpokes

open ComplexConjugate
open Erdos132.SplitCircle Erdos132.CyclotomicChordReflection

theorem euclidean_square (x u : ℂ) (unit : ‖u‖=1) :
    square (x,conj x) u = (dist x u : ℂ)^2 := by
  change (x-u)*(conj x-u⁻¹) = _
  rw [Complex.inv_eq_conj unit, ←map_sub, Complex.dist_eq]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (x-u)

theorem polygon_chord (u : ℂ) (unit : ‖u‖=1) :
    chord u = (dist 1 u : ℂ)^2 := by
  rw [dist_comm]
  have nonzero : u≠0 := by intro e; simp [e] at unit
  calc
    chord u = square (u,u⁻¹) 1 := (square_one u nonzero).symm
    _ = square (u,conj u) 1 := by rw [Complex.inv_eq_conj unit]
    _ = (dist u 1 : ℂ)^2 := euclidean_square u 1 (by simp)

/-- The original point may have arbitrary complex coordinates. Only three
old Euclidean distances and their anchor labels are inputs. -/
theorem physical_outsider {p t : ℕ} [Fact p.Prime] (large : 3<p) (ht : 0<t)
    {z : ℂ} {g : ZMod p} (hz : IsPrimitiveRoot z t) (order : orderOf g=t)
    (x : ℂ) (noncentral : x≠0) (outside : ‖x‖≠1)
    (I E : Fin 3 → Fin t) (inj : Function.Injective I)
    (old : ∀ a, dist x (z^(I a).val)=dist 1 (z^(E a).val)) :
    ∃ Q : ZMod p × ZMod p, Q≠(0,0) ∧ Q.1*Q.2≠1 ∧
      (∀ (a b : Fin t), dist x (z^a.val)=dist 1 (z^b.val) →
        square Q (g^a.val)=chord (g^b.val)) ∧
      (∀ (a b : Fin t), dist x (z^a.val)=dist x (z^b.val) →
        square Q (g^a.val)=square Q (g^b.val)) := by
  have units (a : Fin t) : ‖z^a.val‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one ht.ne',one_pow]
  have center : (x,conj x)≠(0,0) := fun h => noncentral (congrArg Prod.fst h)
  have off : x*conj x≠1 := by
    intro e
    have normProd : x*conj x=(‖x‖:ℂ)^2 := by
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' x
    have complexSq : (‖x‖:ℂ)^2=1 := normProd.symm.trans e
    have realSq : ‖x‖^2=(1:ℝ) := by exact_mod_cast complexSq
    apply outside
    nlinarith [norm_nonneg x]
  have oldSq (a b : Fin t) (e : dist x (z^a.val)=dist 1 (z^b.val)) :
      square (x,conj x) (z^a.val)=chord (z^b.val) := by
    rw [euclidean_square x _ (units a),polygon_chord _ (units b),e]
  obtain ⟨Q,nc,oc,save,same⟩ := Erdos132.CyclotomicSplitCertificate.finite_outsider large ht
    hz (IsPrimitiveRoot.iff_orderOf.mpr order) (x,conj x) center off I E inj (fun a => oldSq _ _ (old a))
  refine ⟨Q,nc,oc,fun a b e => save a b (oldSq _ _ e),?_⟩
  intro a b e
  apply same a b
  rw [euclidean_square x _ (units a),euclidean_square x _ (units b),e]

#print axioms Erdos132.CyclotomicPhysicalSpokes.euclidean_square
#print axioms Erdos132.CyclotomicPhysicalSpokes.physical_outsider

end Erdos132.CyclotomicPhysicalSpokes
