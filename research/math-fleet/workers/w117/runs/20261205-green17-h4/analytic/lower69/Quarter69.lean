import Four69Extended
import Affine138

/-! Four overlapping 138-term progression bounds determine both possible 69-cell quarter distributions. -/

namespace Green17Quarter69
open Green17Four69 Green17Prefix204 Green17Tight139

def quarter (f : Nat → Bool) (s : Nat) := count (grid f s 2) 0 69

theorem affine_eleven (proof : ∀ f : Nat → Bool, Green17Prefix138.LocalModel f → False)
    (f : Nat → Bool) (m : Original278 f) (s d : Nat) (dp : 0<d) (fit : s+137*d<278) :
    11≤count (grid f s d) 0 138 := by
  apply Green17Affine138.eleven_if_refuted proof
  · intro a k kp lim x y z
    have lim' := Nat.mul_le_mul_right d (show a+2*k≤137 by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at lim'
    apply m.free (s+a*d) (k*d) (Nat.mul_pos kp dp) (by omega) x
    · simpa only [grid,Nat.add_mul,Nat.add_assoc] using y
    · simpa only [grid,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using z
  · intro a k kp lim
    have lim' := Nat.mul_le_mul_right d (show a+16*k≤137 by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at lim'
    obtain ⟨t,lt,red⟩ := m.hit (s+a*d) (k*d) (Nat.mul_pos kp dp) (by omega)
    exact ⟨t,lt,by simpa only [grid,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using red⟩

theorem split_interval (f : Nat → Bool) (s : Nat) :
    count f s 138 = quarter f s + quarter f (s+1) := by
  have h := parity_count (fun j => f (s+j)) 69
  rw [translated_count,Nat.add_zero] at h
  have a : (fun j => f (s+2*j))=grid f s 2 := by
    funext j
    simp only [grid,Nat.mul_comm]
  have b : (fun j => f (s+(2*j+1)))=grid f (s+1) 2 := by
    funext j
    dsimp only [grid]
    congr 1
    omega
  rw [a,b] at h
  exact h

theorem split_parity (f : Nat → Bool) (s : Nat) :
    count (grid f s 2) 0 138 = quarter f s + quarter f (s+138) := by
  have h := count_join (grid f s 2) 0 69 69
  have b : (fun j => grid f s 2 (69+j))=grid f (s+138) 2 := by
    funext j
    dsimp only [grid]
    congr 1
    omega
  have c : count (grid f s 2) 69 69=count (grid f (s+138) 2) 0 69 := by
    rw [← b,translated_count]
  rw [show 0+69=69 by decide,c] at h
  exact h

theorem distribution (proof : ∀ f : Nat → Bool, Green17Prefix138.LocalModel f → False)
    (f : Nat → Bool) (m : Original278 f) (cap : count f 0 278≤22)
    (ad : 5≤quarter f 0 ∨ 5≤quarter f 139) (bc : 5≤quarter f 1 ∨ 5≤quarter f 138) :
    (quarter f 0=5 ∧ quarter f 1=6 ∧ quarter f 138=6 ∧ quarter f 139=5) ∨
    (quarter f 0=6 ∧ quarter f 1=5 ∧ quarter f 138=5 ∧ quarter f 139=6) := by
  have h0 := affine_eleven proof f m 0 1 (by decide) (by decide)
  have h1 := affine_eleven proof f m 138 1 (by decide) (by decide)
  have stra (s : Nat) : count (grid f s 1) 0 138=count f s 138 := by
    have e : grid f s 1 = fun i => f (s+i) := by funext i; simp only [grid,Nat.mul_one]
    rw [e,translated_count,Nat.add_zero]
  rw [stra,split_interval] at h0 h1
  have h2 := affine_eleven proof f m 0 2 (by decide) (by decide)
  have h3 := affine_eleven proof f m 1 2 (by decide) (by decide)
  rw [split_parity] at h2 h3
  have half := count_join f 0 138 138
  have endp := count_join f 0 276 2
  change count f 0 276 = count f 0 138+count f 138 138 at half
  change count f 0 278 = count f 0 276+count f 276 2 at endp
  rw [split_interval,split_interval] at half
  change 11≤quarter f 0+quarter f 1 at h0
  change 11≤quarter f 138+quarter f 139 at h1
  change 11≤quarter f 0+quarter f 138 at h2
  change 11≤quarter f 1+quarter f 139 at h3
  change count f 0 276=quarter f 0+quarter f 1+(quarter f 138+quarter f 139) at half
  omega

#print axioms affine_eleven
#print axioms distribution
end Green17Quarter69
