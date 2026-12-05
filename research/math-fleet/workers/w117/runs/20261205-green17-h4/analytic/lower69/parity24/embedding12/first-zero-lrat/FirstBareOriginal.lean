import FirstBareMeaning
import FirstBareS1
import H4Density

namespace Green17FirstZero
open Green17Dyadic

def affine (r : Fin 278 → Bool) (a d j : Nat) := r (Fin.ofNat 278 (a+j*d))

theorem affine_red_floor (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r)
    (a d : Nat) (dp : 0<d) (fit : a+138*d<278)
    (first : r (Fin.ofNat 278 a)=true) (second : r (Fin.ofNat 278 (a+d))=true) :
    13≤population (affine r a d) 139 := by
  have gred : Free (affine r a d) 2 true := by
    intro x s sp room mono
    have localFit : x+2*s≤138 := by omega
    have bound := Nat.mul_le_mul_right d localFit
    have limit : a+x*d+2*(s*d)<278 := by
      rw [show a+x*d+2*(s*d)=a+(x+2*s)*d by ring];omega
    apply red ⟨a+x*d,by omega⟩ ⟨s*d,by omega⟩ (by simpa using Nat.mul_pos sp dp) (by exact limit)
    intro j
    change r (Fin.ofNat 278 (a+x*d+j.val*(s*d)))=true
    rw [show a+x*d+j.val*(s*d)=a+(x+j.val*s)*d by ring]
    exact mono j
  have gblue : Free (affine r a d) 16 false := by
    intro x s sp room mono
    have localFit : x+16*s≤138 := by omega
    have bound := Nat.mul_le_mul_right d localFit
    have limit : a+x*d+16*(s*d)<278 := by
      rw [show a+x*d+16*(s*d)=a+(x+16*s)*d by ring];omega
    apply blue ⟨a+x*d,by omega⟩ ⟨s*d,by omega⟩ (by simpa using Nat.mul_pos sp dp) (by exact limit)
    intro j
    change r (Fin.ofNat 278 (a+x*d+j.val*(s*d)))=false
    rw [show a+x*d+j.val*(s*d)=a+(x+j.val*s)*d by ring]
    exact mono j
  exact unrestricted_adjacent_lower FirstBareS1.checked gred gblue
    (by simpa [affine] using first) (by simpa [affine] using second)

#print axioms affine_red_floor
end Green17FirstZero
