import CyclotomicExceptionalResidues

namespace Erdos132.CyclotomicSplitCertificate

open Erdos132.SplitCircle Erdos132.CyclotomicTrilateration Erdos132.CyclotomicExceptionalResidues

/-- A genuine characteristic-zero outsider with three old measurements
produces one enumerated finite-field outsider. Every old measurement and
every equality among its measurements persist in this same finite-field point. -/
theorem finite_outsider {p t : ℕ} [Fact p.Prime] (large : 3<p) (ht : 0<t)
    {z : ℂ} {g : ZMod p} (hz : IsPrimitiveRoot z t) (hg : IsPrimitiveRoot g t)
    (P : ℂ × ℂ) (noncentral : P≠(0,0)) (off : P.1*P.2≠1)
    (I E : Fin 3 → Fin t) (inj : Function.Injective I)
    (old : ∀ a, square P (z^(I a).val)=chord (z^(E a).val)) :
    ∃ Q : ZMod p × ZMod p, Q≠(0,0) ∧ Q.1*Q.2≠1 ∧
      (∀ (a b : Fin t), square P (z^a.val)=chord (z^b.val) →
        square Q (g^a.val)=chord (g^b.val)) ∧
      (∀ (a b : Fin t), square P (z^a.val)=square P (z^b.val) →
        square Q (g^a.val)=square Q (g^b.val)) := by
  have nz (k : ℕ) (hk : 0<k) (small : k<p) : (k : ZMod p)≠0 := by
    intro h
    exact (Nat.not_le_of_lt small) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast nz 3 (by decide) large
  obtain ⟨Q,vals,eqs⟩ := simultaneous ht hz hg P (I 0) (I 1) (I 2) (E 0) (E 1) (E 2)
    (inj.ne (by decide : (1:Fin 3)≠0)) (inj.ne (by decide : (2:Fin 3)≠0))
    (inj.ne (by decide : (1:Fin 3)≠2)) (old 0) (old 1) (old 2)
  have exc := exceptional_lifts ht hz hg h2 h3 P Q I E inj old
    (fun a => vals (I a) (E a) (old a))
  refine ⟨Q,fun zero => noncentral (exc.1 zero),?_,vals,eqs⟩
  intro conic
  obtain ⟨m,hm⟩ := exc.2 conic
  apply off
  rw [hm]
  exact mul_inv_cancel₀ (pow_ne_zero m (hz.isUnit ht.ne').ne_zero)

#print axioms Erdos132.CyclotomicSplitCertificate.finite_outsider

end Erdos132.CyclotomicSplitCertificate
