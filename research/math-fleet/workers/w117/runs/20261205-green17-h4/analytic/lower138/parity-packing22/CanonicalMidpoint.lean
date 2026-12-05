import OriginalFiveFibers
import WindowGapTransfer

/-! The certified thin-window borders make the points 68 and 70 incompatible. -/
namespace Green17FiveFiber
open Green17Prefix204 Green17Tight139

theorem middle_incompatible (f : Nat → Bool) (m : Original278 f) (s : Nat) (fit : s+139≤278)
    (cap : count f s 139≤10) : f (s+68)=true → f (s+70)=true → False := by
  intro rc rd
  let g := fun j => f (s+2*j)
  have sum := (split_five f m s fit cap).1
  have low (a : Nat) (inside : a+17≤68) : 1≤count g a 17 := by
    obtain ⟨j,hj,red⟩ := m.hit (s+2*a) 2 (by decide) (by omega)
    have h := positive (fun i => g (a+i)) j 17 hj (by
      change f _=true
      rw [show s+2*(a+j)=s+2*a+j*2 by omega]
      exact red)
    simpa only [translated_count,Nat.add_zero] using h
  have r34 : g 34=true := rc
  have r35 : g 35=true := rd
  have h := Green17WindowTransfer.middle_pair g (by change count (fun j => f (s+2*j)) 0 68≤5;omega)
    low r34 r35
  have holes := empty_half f m s fit cap
  have a : g 51=false := holes 102 (by simp [Borders]) 0 (by decide)
  have b : g 52=false := holes 102 (by simp [Borders]) 2 (by decide)
  rcases h with x|x <;> simp_all

theorem original_middle_incompatible (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (s : Nat) (fit : s+139≤278)
    (cap : count (Green17Dyadic.extend139 r) s 139≤10) :
    Green17Dyadic.extend139 r (s+68)=true → Green17Dyadic.extend139 r (s+70)=true → False :=
  middle_incompatible _ (Green17Dyadic.original139 r hr hb) s fit cap

#print axioms middle_incompatible
#print axioms original_middle_incompatible
end Green17FiveFiber
