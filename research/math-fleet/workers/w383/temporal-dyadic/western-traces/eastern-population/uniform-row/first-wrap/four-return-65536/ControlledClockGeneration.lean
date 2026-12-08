import ControlledStripGeneration
import AffineControlDetection

namespace Rule30PhysicalMask

open Rule30Control (Gate All legalGroup asGroup word)
open Rule30Character (Signal)
open Rule30PhysicalStrip (evolve)
abbrev PhaseBit := Multiplicative (ZMod 2)
abbrev onPhase : PhaseBit := Multiplicative.ofAdd (1 : ZMod 2)

private theorem signed_is_two_group (w : Nat) : IsPGroup 2 (legalGroup w × PhaseBit) := by
  rintro ⟨g,b⟩
  obtain ⟨k,hg⟩ := Rule30Control.legalGroup_two_group w g
  refine ⟨k+1,?_⟩
  apply Prod.ext
  · change g^(2^(k+1))=1
    rw [Nat.pow_succ,pow_mul,hg,one_pow]
  · change b^(2^(k+1))=1
    have h2 : ∀ b : PhaseBit, b^2=1 := by decide
    rw [Nat.pow_succ,Nat.mul_comm,pow_mul,h2,one_pow]

def signedBlocks (w T : Nat) : Set (legalGroup w × PhaseBit) :=
  {x | x.1 ∈ physicalBlocks w T ∧ x.2=onPhase}

theorem controlled_strip_clock_generation (r m w : Nat) (clock : w≤2*2^r)
    (lengthBound : w≤2*(2^r*m)) :
    Subgroup.closure (signedBlocks w (2^r*m))=⊤ := by
  classical
  let H := Subgroup.closure (signedBlocks w (2^r*m))
  apply W383Control.subgroup_eq_top_of_characters (signed_is_two_group w) H
  intro f surj kernel
  let F : legalGroup w →* PhaseBit := f.comp (MonoidHom.inl (legalGroup w) PhaseBit)
  let d := f (1,onPhase)
  obtain ⟨χ,res,sig⟩ := Rule30Control.hom_gate_character w F
  have cut (g : legalGroup w) : f (g,onPhase)=F g*d := by
    change f (g,onPhase)=f (g,1)*f (1,onPhase)
    rw [←map_mul]
    simp
  have killed : ∀ p q gs (hg : All (Gate.valid w) gs), word gs=drivenMap p q (2^r*m) w →
      Rule30Control.signature χ gs=decide (d⁻¹≠1) := by
    intro p q gs hg he
    let g := asGroup w gs hg
    have hb : g∈physicalBlocks w (2^r*m) := by
      refine ⟨p,q,?_⟩
      intro x
      change (asGroup w gs hg).val x=_
      rw [Rule30Control.asGroup_apply,he]
      change Rule30Control.pack w (drivenMap p q (2^r*m) w (Rule30Control.unpack w x)) =
        evolve p q w x (2^r*m)
      rw [driven_pack,Rule30Control.pack_unpack]
    have hz : f (g,onPhase)=1 := kernel (Subgroup.subset_closure (show (g,onPhase)∈signedBlocks _ _ from ⟨hb,rfl⟩))
    rw [cut] at hz
    have eq : F g=d⁻¹ := by
      calc F g = (F g*d)*d⁻¹ := by rw [mul_assoc,mul_inv_cancel,mul_one]
           _ = d⁻¹ := by rw [hz,one_mul]
    rw [sig gs hg]
    change decide (F g≠1)=_
    rw [eq]
  obtain ⟨const,zero⟩ := controls_have_no_constant_nonzero_character r m w clock lengthBound χ res _ killed
  have hd : d=1 := by
    by_contra h
    have hn : d⁻¹≠1 := by simpa using h
    simp [hn] at const
  have mono : ∀ g, F g=1 := by
    intro g
    obtain ⟨gs,hg,rfl⟩ := Rule30Control.asGroup_surjective w g
    have h := sig gs hg
    rw [zero gs hg] at h
    by_contra hn
    simp [hn] at h
  have base : ∀ g : legalGroup w, f (g,1)=1 := mono
  have endbit : ∀ b : PhaseBit, b=1 ∨ b=onPhase := by decide
  obtain ⟨⟨g,b⟩,hb⟩ := surj onPhase
  have no : onPhase≠1 := by decide
  rcases endbit b with rfl|rfl
  · exact no (hb.symm.trans (base g))
  · rw [cut,mono,hd,mul_one] at hb
    exact no hb.symm

#print axioms controlled_strip_clock_generation

end Rule30PhysicalMask
