import LowerLocal
import NoSparse
import Bands

/-! Eight red cells per 102-cell interval and twenty-one in the first 277 cells. -/

namespace Green17Lower102
open Green17Band85 Green17Local

theorem eight (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (inside : s+102 ≤ 278) : Packet r s 102 8 := by
  let f := fun j => r (Fin.ofNat 278 (s+j))
  have free (a d : Nat) (dp : 0<d) (lim : a+2*d<102)
      (ha : f a = true) (hm : f (a+d) = true) (hz : f (a+2*d) = true) : False := by
    apply hr ⟨s+a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change r (Fin.ofNat 278 (s+a+t.val*d)) = true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h,f] using ha
    · simpa [h,f,Nat.add_assoc] using hm
    · simpa [h,f,Nat.add_assoc] using hz
  have hit (a d : Nat) (dp : 0<d) (lim : a+16*d<102) :
      ∃ t : Nat, t<17 ∧ f (a+t*d) = true := by
    obtain ⟨t,h⟩ := band_hit r hb s a d dp (by omega)
    exact ⟨t.val,t.isLt,h⟩
  obtain ⟨xs,count,nd,good⟩ := eight_witnesses no_sparse f free hit
  refine ⟨xs.map (s+·),by simpa using count,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp (by intro a b ne eq; apply ne; exact Nat.add_left_cancel eq)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have q := good i hi
    exact ⟨by omega,by omega,q.2⟩

theorem twenty_one (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    Packet r 0 277 21 := by
  have both := concatenate r 0 102 102 8 8 (eight r hr hb 0 (by decide)) (eight r hr hb 102 (by decide))
  exact concatenate r 0 204 73 16 5 both (five r hr hb 204 (by decide))

#print axioms eight
#print axioms twenty_one
end Green17Lower102
