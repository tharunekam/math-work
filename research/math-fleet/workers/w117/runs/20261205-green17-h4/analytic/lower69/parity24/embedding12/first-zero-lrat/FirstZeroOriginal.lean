import FirstZeroMeaning
import FirstZeroPS1
import H4Density

/-! Apply the 139-site pure even/odd bound to the exact original progression hypotheses. -/
namespace Green17FirstZero
open Green17Dyadic

def half (r : Fin 278 → Bool) (side i : Nat) : Bool := r (Fin.ofNat 278 (2*i+side))

private theorem red_half (r : Fin 278 → Bool) {side : Nat} (sb : side<2) (hr : RedFree r) :
    Free (half r side) 2 true := by
  intro a d hd fit mono
  apply hr ⟨2*a+side,by omega⟩ ⟨2*d,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  intro j
  change r (Fin.ofNat 278 (2*a+side+j.val*(2*d)))=true
  rw [show 2*a+side+j.val*(2*d)=2*(a+j.val*d)+side by ring]
  exact mono j

private theorem blue_half (r : Fin 278 → Bool) {side : Nat} (sb : side<2) (hb : BlueFree r) :
    Free (half r side) 16 false := by
  intro a d hd fit mono
  apply hb ⟨2*a+side,by omega⟩ ⟨2*d,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  intro j
  change r (Fin.ofNat 278 (2*a+side+j.val*(2*d)))=false
  rw [show 2*a+side+j.val*(2*d)=2*(a+j.val*d)+side by ring]
  exact mono j

theorem original_adjacent_parity (r : Fin 278 → Bool) (side : Fin 2)
    (red : RedFree r) (blue : BlueFree r)
    (a : r (Fin.ofNat 278 side.val)=true) (b : r (Fin.ofNat 278 (2+side.val))=true)
    (tail : r (Fin.ofNat 278 (276+side.val))=false) :
    13≤population (half r side.val) 139 := by
  exact adjacent_lower FirstZeroPS1.checked (red_half r side.isLt red)
    (blue_half r side.isLt blue) (by simpa [half] using a) (by simpa [half] using b)
    (by simpa [half] using tail)

#print axioms original_adjacent_parity
end Green17FirstZero
