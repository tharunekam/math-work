prelude
import PureGateCharacter
import BinaryStabilizerTower
import AffineControlDetection

namespace Rule30PhysicalMask

open Rule30Control (Gate All word legalPerm wordPerm wordPerm_apply wordPerm_legal)
open Rule30Idle (Bits)
open Rule30Character (Signal)
open Rule30PhysicalStrip (evolve)
open Rule30BinaryTower (BinaryGroup FiniteMap Phase Tower Closed Character kernel)
local infixl:65 " ⊻ " => Bool.xor

abbrev SignedMap (w : Nat) := FiniteMap (Bits w) × Phase
def signedLegal (w : Nat) (g : SignedMap w) : Prop := legalPerm w g.1

theorem signed_legal_closed (w : Nat) : Closed (signedLegal w) where
  unit := (Rule30Control.legalPerm_closed w).unit
  mul := fun hg hh => (Rule30Control.legalPerm_closed w).mul hg hh
  inv := fun hg => (Rule30Control.legalPerm_closed w).inv hg

theorem signed_legal_tower (w : Nat) : Tower (signedLegal w) := by
  apply Tower.cut (signedLegal w) (fun x => x.2.bit) (fun _ _ _ _ => rfl)
  apply Rule30BinaryTower.triangular_stabilizer_tower w _ (fun x : SignedMap w => x.1.forward)
    (fun x hx => Rule30Control.legalPerm_triangular w x.1 hx.1)
    (fun _ _ _ _ _ => rfl)
  apply Tower.terminal
  rintro ⟨g,⟨b⟩⟩ ⟨hk,hfix⟩
  have e : g=1 := FiniteMap.ext_map hfix
  have f : b=false := hk.2
  cases e
  cases f
  rfl

def physicalSigned (w T : Nat) (g : SignedMap w) : Prop :=
  g.2.bit=true ∧ ∃ p q : Signal, ∀ x, g.1.forward x=evolve p q w x T

/-- Any subgroup of the concrete signed strip permutations that contains
all physical programs of this block length contains the entire legal group. -/
theorem physical_signed_generates (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m))
    (H : SignedMap w → Prop) (closed : Closed H) (inc : ∀ g, H g → signedLegal w g)
    (blocks : ∀ g, signedLegal w g → physicalSigned w (2^r*m) g → H g) :
    ∀ g, signedLegal w g → H g := by
  intro missing legal
  apply Classical.byContradiction
  intro absent
  obtain ⟨f,hf,vanish,u,hu,nonzero⟩ := Rule30BinaryTower.detect_proper_in_tower
    (signed_legal_tower w) H (signed_legal_closed w) closed inc ⟨missing,legal,absent⟩
  let oneBit : Phase := ⟨true⟩
  let F := fun x : FiniteMap (Bits w) => f (x,1)
  have hF : Character (legalPerm w) F := fun x y hx hy =>
    hf (x,1) (y,1) hx hy
  let d := f (1,oneBit)
  have base := (Rule30Control.legalPerm_closed w).unit
  have split (x : FiniteMap (Bits w)) (hx : legalPerm w x) : f (x,oneBit)=F x ⊻ d := by
    have eq := hf (x,1) (1,oneBit) hx base
    change f (x*1,oneBit)=_ at eq
    rwa [BinaryGroup.one_right] at eq
  obtain ⟨χ,res,sig⟩ := Rule30Control.pure_gate_character w F hF
  have fixed : ∀ p q gs (hg : All (Gate.valid w) gs), word gs=drivenMap p q (2^r*m) w →
      Rule30Control.signature χ gs=d := by
    intro p q gs hg hz
    let x := wordPerm w gs hg
    have hx := wordPerm_legal w gs hg
    have hb : physicalSigned w (2^r*m) (x,oneBit) := by
      refine ⟨rfl,p,q,?_⟩
      intro z
      change (wordPerm w gs hg).forward z=_
      rw [wordPerm_apply,hz]
      change Rule30Control.pack w (drivenMap p q (2^r*m) w (Rule30Control.unpack w z))=_
      rw [driven_pack,Rule30Control.pack_unpack]
    have z := vanish (x,oneBit) (blocks _ hx hb)
    rw [split x hx] at z
    rw [sig _ hg]
    change F x=d
    cases a : F x <;> cases b : d <;> simp_all
  obtain ⟨hd,allZero⟩ := controls_have_no_constant_nonzero_character r m w clock len χ res d fixed
  have zero (x : FiniteMap (Bits w)) (hx : legalPerm w x) : F x=false := by
    obtain ⟨gs,hg,he⟩ := hx
    have same : x=wordPerm w gs hg := FiniteMap.ext_map (fun y => (he y).trans (wordPerm_apply w gs hg y).symm)
    exact (congrArg F same).trans ((sig gs hg).symm.trans (allZero gs hg))
  obtain ⟨x,⟨b⟩⟩ := u
  cases b with
  | false =>
    have z := zero x hu
    change F x=true at nonzero
    rw [z] at nonzero
    cases nonzero
  | true =>
    change f (x,oneBit)=true at nonzero
    rw [split x hu,zero x hu,hd] at nonzero
    cases nonzero

#print axioms signed_legal_tower
#print axioms physical_signed_generates

end Rule30PhysicalMask
