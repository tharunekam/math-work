import Three62
import HalfDisjunction

/-! Apply the sharp 62-point bound to every affine progression of the actual H4 coloring. -/
namespace Green17Three62
open Green17Prefix204

theorem grid (f : Nat → Bool) (n o d : Nat) (free : Free f n) (hit : Hit f n)
    (dp : 0<d) (fit : o+61*d<n) : 4≤count (fun j => f (o+j*d)) 0 62 := by
  let g := fun j => f (o+j*d)
  have pos (u e : Nat) (i : Nat) : o+(u+i*e)*d=(o+u*d)+i*(e*d) := by
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  have bounded (j : Nat) (hj : j<62) : o+j*d<n := by
    have lim := Nat.mul_le_mul_right d (show j≤61 by omega)
    omega
  have rg : Free g 62 := by
    intro u e ep lim a b c
    apply free (o+u*d) (e*d) (Nat.mul_pos ep dp) (by rw [←pos u e 2]; exact bounded _ lim) a
    · simpa only [g,Nat.add_mul,Nat.add_assoc] using b
    · simpa only [g,pos] using c
  have bg : Hit g 62 := by
    intro u e ep lim
    obtain ⟨t,ht,red⟩ := hit (o+u*d) (e*d) (Nat.mul_pos ep dp)
      (by rw [←pos u e 16]; exact bounded _ lim)
    exact ⟨t,ht,by simpa only [g,pos] using red⟩
  exact four g rg bg

theorem original_278 (f : Nat → Bool) (m : Green17Tight139.Original278 f) (o d : Nat)
    (step : 0<d) (fit : o+61*d<278) : 4≤count (fun j => f (o+j*d)) 0 62 :=
  grid f 278 o d m.free m.hit step fit

#print axioms grid
#print axioms original_278
end Green17Three62
