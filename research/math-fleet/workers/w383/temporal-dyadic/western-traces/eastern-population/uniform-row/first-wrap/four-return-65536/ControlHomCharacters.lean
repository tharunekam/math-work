import FiniteControlGroup
import CharacterPairing

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

private abbrev Two := Multiplicative (ZMod 2)
private def bit (x : Two) : Bool := decide (x≠1)

private theorem bit_mul (x y : Two) : bit (x*y)=bit x ⊻ bit y := by
  have all : ∀ a b : Two, bit (a*b)=bit a ⊻ bit b := by decide
  exact all x y

private theorem single_valid {w : Nat} {g : Gate} (hg : Gate.valid w g) :
    All (Gate.valid w) [g] := by
  intro u hu
  cases hu with
  | head => exact hg
  | tail _ h => cases h

private theorem asGroup_word_eq (w : Nat) (l r : List Gate)
    (hl : All (Gate.valid w) l) (hr : All (Gate.valid w) r) (h : word l=word r) :
    asGroup w l hl=asGroup w r hr := by
  apply Subtype.ext
  ext x
  rw [asGroup_apply,asGroup_apply,h]

private theorem asGroup_nil (w : Nat) (h : All (Gate.valid w) []) :
    asGroup w [] h=1 := by
  apply Subtype.ext
  ext x
  change (asGroup w [] h).val x = x
  rw [asGroup_apply]
  exact pack_unpack w x

private theorem asGroup_cons (w : Nat) (g : Gate) (gs : List Gate)
    (ha : All (Gate.valid w) (g::gs)) (hg : Gate.valid w g) (hl : All (Gate.valid w) gs) :
    asGroup w (g::gs) ha = asGroup w [g] (single_valid hg) * asGroup w gs hl := by
  apply Subtype.ext
  ext x
  change (asGroup w (g::gs) ha).val x =
    (asGroup w [g] (single_valid hg)).val ((asGroup w gs hl).val x)
  rw [asGroup_apply,asGroup_apply,asGroup_apply]
  change pack w (word (g::gs) (unpack w x)) =
    action w (word [g]) (pack w (word gs (unpack w x)))
  rw [pack_action w (word [g]) (normal_of_word w _ (single_valid hg))]
  rfl

private noncomputable def gateChar (w : Nat) (f : legalGroup w →* Two) (g : Gate) : Bool := by
  classical
  exact if hg : Gate.valid w g then bit (f (asGroup w [g] (single_valid hg))) else false

private theorem physical_character (w : Nat) (f : legalGroup w →* Two) :
    ∀ gs (h : All (Gate.valid w) gs), signature (gateChar w f) gs=bit (f (asGroup w gs h))
  | [],h => by rw [asGroup_nil,map_one]; rfl
  | g::gs,h => by
    have hg : Gate.valid w g := h g (.head _)
    have hl : All (Gate.valid w) gs := fun v hv => h v (.tail _ hv)
    rw [asGroup_cons w g gs h hg hl,map_mul,bit_mul]
    change gateChar w f g ⊻ signature (gateChar w f) gs = _
    rw [physical_character w f gs hl]
    simp [gateChar,hg]

private theorem gateChar_respects (w : Nat) (f : legalGroup w →* Two) :
    respects w (gateChar w f) := by
  intro l r hl hr he
  rw [physical_character w f l hl,physical_character w f r hr,
    asGroup_word_eq w l r hl hr he]

theorem hom_gate_character (w : Nat) (f : legalGroup w →* Multiplicative (ZMod 2)) :
    ∃ χ : Gate → Bool, respects w χ ∧ ∀ gs (h : All (Gate.valid w) gs),
        signature χ gs = decide (f (asGroup w gs h) ≠ 1) :=
  ⟨gateChar w f,gateChar_respects w f,physical_character w f⟩

/-- Every mod-two group character factors, on every valid finite word,
through its explicitly measured alternating coordinate vector. -/
theorem hom_factors_coordinates (w : Nat) (f : legalGroup w →* Multiplicative (ZMod 2)) :
    ∃ a : Nat → Bool, ∀ gs (h : All (Gate.valid w) gs),
      decide (f (asGroup w gs h)≠1) = dot w a (fun j => signature (coordinate j) gs) := by
  refine ⟨weights w (gateChar w f),?_⟩
  intro gs h
  exact (physical_character w f gs h).symm.trans
    (word_pairing w (gateChar w f) (gateChar_respects w f) gs h)

theorem asGroup_surjective (w : Nat) (e : legalGroup w) :
    ∃ gs (h : All (Gate.valid w) gs), asGroup w gs h=e := by
  obtain ⟨gs,h,he⟩ := e.property
  refine ⟨gs,h,?_⟩
  apply Subtype.ext
  ext x
  exact (asGroup_apply w gs h x).trans (he x).symm

#print axioms hom_gate_character
#print axioms hom_factors_coordinates
#print axioms asGroup_surjective

end Rule30Control
