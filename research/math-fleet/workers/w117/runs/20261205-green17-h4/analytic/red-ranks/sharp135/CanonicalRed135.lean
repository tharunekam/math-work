import Red135P0
import Red135P1
import Red135P2
import Red135P3
import Red135P4
import Red135Witness
import H4Boundary139

/-! All physical translations, reflections and legal affine strides of the five original red exclusions. -/
namespace Green17Red135
open Green17Long69 Green17Tight139

theorem no_model (k : Nat) (hk : k<5) (f : Nat → Bool) (m : Model k f) : False := by
  have domain : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases domain with h|h|h|h|h <;> subst k
  · exact P0.no_model f m
  · exact P1.no_model f m
  · exact P2.no_model f m
  · exact P3.no_model f m
  · exact P4.no_model f m

theorem exclusion (k : Nat) (hk : k<5) (f : Nat → Bool) (m : Coloring 135 f) :
    ∃ j∈sites k, f j=false := by
  by_contra no
  apply no_model k hk f
  refine ⟨m.free,m.hit,?_⟩
  intro i hi
  cases bit : f i
  · exact False.elim (no ⟨i,hi,bit⟩)
  · rfl

theorem reflect (f : Nat → Bool) (m : Coloring 135 f) : Coloring 135 (fun j => f (134-j)) where
  free a d pos inside x y z := by
    apply m.free (134-(a+2*d)) d pos (by omega) z
    · simpa only [show 134-(a+2*d)+d=134-(a+d) by omega] using y
    · simpa only [show 134-(a+2*d)+2*d=134-a by omega] using x
  hit a d pos inside := by
    obtain ⟨j,lt,red⟩ := m.hit (134-(a+16*d)) d pos (by omega)
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    have sub := Nat.sub_mul 16 j d
    refine ⟨16-j,by omega,?_⟩
    simpa only [show 134-(a+(16-j)*d)=134-(a+16*d)+j*d by omega] using red

theorem affine (f : Nat → Bool) (m : Original278 f) (s q : Nat) (pos : 0<q)
    (fit : s+134*q<278) : Coloring 135 (fun j => f (s+q*j)) where
  free a d dp lim x y z := by
    have b := Nat.mul_le_mul_left q (show a+2*d≤134 by omega)
    have lim' : s+q*a+2*(q*d)<278 := by
      rw [Nat.mul_add,show q*(2*d)=2*(q*d) by ac_rfl] at b
      rw [Nat.mul_comm 134 q] at fit
      omega
    apply m.free (s+q*a) (q*d) (Nat.mul_pos pos dp) lim' x
    · simpa only [Nat.mul_add,Nat.add_assoc] using y
    · simpa only [Nat.mul_add,Nat.mul_left_comm q 2 d,Nat.add_assoc] using z
  hit a d dp lim := by
    have b := Nat.mul_le_mul_left q (show a+16*d≤134 by omega)
    have lim' : s+q*a+16*(q*d)<278 := by
      rw [Nat.mul_add,show q*(16*d)=16*(q*d) by ac_rfl] at b
      rw [Nat.mul_comm 134 q] at fit
      omega
    obtain ⟨j,hj,red⟩ := m.hit (s+q*a) (q*d) (Nat.mul_pos pos dp) lim'
    refine ⟨j,hj,?_⟩
    simpa only [Nat.mul_add,Nat.mul_left_comm j q d,Nat.add_assoc] using red

theorem original_1540 (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (k s q : Nat) (index : k<5) (stride : 0<q)
    (fit : s+134*q<278) :
    (∃ j∈sites k, Green17Dyadic.extend139 r (s+q*j)=false) ∧
    (∃ j∈sites k, Green17Dyadic.extend139 r (s+q*(134-j))=false) := by
  let f := Green17Dyadic.extend139 r
  have geom := affine f (Green17Dyadic.original139 r hr hb) s q stride fit
  exact ⟨exclusion k index _ geom,exclusion k index _ (reflect _ geom)⟩

#print axioms no_model
#print axioms original_1540
end Green17Red135
