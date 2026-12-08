prelude
import DrivenWordCoordinates
import PhysicalSpanning

namespace Rule30PhysicalMask

open Rule30Control (Gate All Input signature coordinate respects dot weights word)
open Rule30Character (Signal coefficient)
local infixl:65 " ⊻ " => Bool.xor

theorem dot_local : ∀ (w : Nat) (a x y : Nat → Bool),
    (∀ j, j<w → x j=y j) → dot w a x=dot w a y
  | 0,_,_,_,_ => rfl
  | w+1,a,x,y,h => by
    change dot w a x ⊻ (a w && x w)=dot w a y ⊻ (a w && y w)
    rw [dot_local w a x y (fun j hj => h j (by omega)),h w (by omega)]

/-- Every character of legal monomial gates is detected by real boundary
programs of this exact length, including the one- and two-cell strips. -/
theorem controls_detect_all_characters (r m w : Nat) (clock : w≤2*2^r)
    (lengthBound : w≤2*(2^r*m)) (χ : Gate → Bool) (res : respects w χ)
    (killed : ∀ (p q : Signal) (gs : List Gate), All (Gate.valid w) gs →
       word gs=drivenMap p q (2^r*m) w → signature χ gs=false) :
    ∀ gs : List Gate, All (Gate.valid w) gs → signature χ gs=false := by
  let F : (Nat → Bool) → Bool := fun v => dot w (weights w χ) (fun j => v (w-(j+1)))
  have flin : ∀ x y, F (fun j => x j ⊻ y j)=F x ⊻ F y :=
    fun x y => Rule30Control.dot_add w (weights w χ) (fun j => x (w-(j+1))) (fun j => y (w-(j+1)))
  have floc : ∀ x y, (∀ j, j<w → x j=y j) → F x=F y := by
    intro x y h
    exact dot_local w _ _ _ (fun j hj => h _ (by omega))
  have zero : ∀ p q : Signal, F (coefficient p q (2^r*m))=false := by
    intro p q
    obtain ⟨gs,hg,he⟩ := Rule30Control.represents_legal_normal w _
      (driven_is_normal r m p q w clock)
    have hp := Rule30Control.word_pairing w χ res gs hg
    rw [killed p q gs hg he] at hp
    have hd := dot_local w (weights w χ) (fun i => signature (coordinate i) gs)
      (fun i => coefficient p q (2^r*m) (w-(i+1))) (driven_word_coordinates p q _ w gs hg he)
    exact hd.symm.trans hp.symm
  have all := Rule30Pulse.physical_spanning w (2^r*m) lengthBound F flin floc zero
  intro gs hg
  rw [Rule30Control.word_pairing w χ res gs hg]
  let v := fun i => signature (coordinate (w-(i+1))) gs
  have hh : dot w (weights w χ) (fun i => signature (coordinate i) gs)=F v := by
    apply dot_local
    intro i hi
    change signature (coordinate i) gs = signature (coordinate (w-((w-(i+1))+1))) gs
    rw [show w-((w-(i+1))+1)=i by omega]
  exact hh.trans (all v)

#print axioms dot_local
#print axioms controls_detect_all_characters

end Rule30PhysicalMask
