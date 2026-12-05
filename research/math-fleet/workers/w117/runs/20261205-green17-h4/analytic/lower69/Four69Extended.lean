import Four69Base
import HalfDisjunction

/-! The pattern applies on every 69-term subprogression of the original coloring. Classify all widths through 72 by overlapping its two edge windows. -/

namespace Green17Four69
open Green17Prefix204 Green17Tight139

def grid (f : Nat → Bool) (s d i : Nat) := f (s+i*d)

theorem grid_geometry (f : Nat → Bool) (original : Original278 f) (s d : Nat)
    (dp : 0<d) (fit : s+68*d<278) : Free (grid f s d) ∧ Hit (grid f s d) := by
  constructor
  · intro a k kp lim x y z
    have lim' := Nat.mul_le_mul_right d (show a+2*k≤68 by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at lim'
    apply original.free (s+a*d) (k*d) (Nat.mul_pos kp dp) (by omega) x
    · simpa only [grid,Nat.add_mul,Nat.add_assoc] using y
    · simpa only [grid,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using z
  · intro a k kp lim
    have lim' := Nat.mul_le_mul_right d (show a+16*k≤68 by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at lim'
    obtain ⟨t,lt,bit⟩ := original.hit (s+a*d) (k*d) (Nat.mul_pos kp dp) (by omega)
    exact ⟨t,lt,by simpa only [grid,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using bit⟩

def ShapeAt (g : Nat → Bool) (s : Nat) : Prop := ∃ t : Nat, 13≤t ∧ t≤16 ∧
  ∀ i : Nat, i<69 → (g (s+i)=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39)

theorem overlap (g : Nat → Bool) (e : Nat) (bound : e≤4)
    (a : ShapeAt g 0) (b : ShapeAt g e) : ∃ t : Nat, 13+e≤t ∧ t≤16 ∧
    ∀ i : Nat,i<69+e → (g i=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39) := by
  obtain ⟨t,lo,hi,first⟩ := a
  obtain ⟨u,ulo,uhi,last⟩ := b
  simp only [Nat.zero_add] at first
  have one : g t=true := (first t (by omega)).mpr (Or.inl rfl)
  have here := last (t-e) (by omega)
  rw [show e+(t-e)=t by omega] at here
  have near := here.mp one
  have land : 13+e≤t := by omega
  refine ⟨t,land,hi,?_⟩
  intro i lim
  by_cases small : i<69
  · exact first i small
  · have h := last (i-e) (by omega)
    rw [show e+(i-e)=i by omega] at h
    constructor
    · intro red
      have later := h.mp red
      omega
    · intro impossible
      omega

theorem on_extended_grid (proof : Verified) (f : Nat → Bool) (m : Original278 f) (s d e : Nat)
    (dp : 0<d) (small : e≤4) (fits : s+(68+e)*d<278)
    (cap : count (grid f s d) 0 (69+e)≤4) :
    ∃ t : Nat, 13+e≤t ∧ t≤16 ∧ ∀ i : Nat, i<69+e →
      (grid f s d i=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39) := by
  let g := grid f s d
  have at_slot (o : Nat) (le : o≤e) (bound : count g o 69≤4) : ShapeAt g o := by
    have mul := Nat.mul_le_mul_right d le
    have ok : s+o*d+68*d<278 := by rw [Nat.add_mul] at fits; omega
    have pair := grid_geometry f m (s+o*d) d dp ok
    have ident : grid f (s+o*d) d = fun j => g (o+j) := by
      funext j
      simp only [g,grid,Nat.add_mul,Nat.add_assoc]
    rw [ident] at pair
    have cap' : count (fun j => g (o+j)) 0 69≤4 := by simpa only [translated_count,Nat.add_zero] using bound
    exact classify_of_verified proof _ pair.1 pair.2 cap'
  apply overlap g e small
  · have eqn := count_join g 0 69 e
    exact at_slot 0 (by omega) (by change count g 0 (69+e)≤4 at cap;omega)
  · have eqn := count_join g 0 e 69
    rw [Nat.add_comm e 69] at eqn
    simp only [Nat.zero_add] at eqn
    exact at_slot e (by omega) (by change count g 0 (69+e)≤4 at cap;omega)

#print axioms grid_geometry
#print axioms on_extended_grid
end Green17Four69
