import Four69All
import Long69Rules
import HalfDisjunction

/-! Two directed exclusions and their reverses force five reds in every length-69 parity progression of a 231-cell interval. -/

namespace Green17Long69
open Green17Prefix204

structure Coloring (n : Nat) (f : Nat → Bool) : Prop where
  free : ∀ a d : Nat, 0<d → a+2*d<n → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d : Nat, 0<d → a+16*d<n → ∃ i : Nat, i<17 ∧ f (a+i*d)=true

def ParityShape (f : Nat → Bool) (s t : Nat) : Prop :=
  ∀ i : Nat, i<69 → (f (s+2*i)=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39)

theorem classify (f : Nat → Bool) (n s : Nat) (model : Coloring n f) (fit : s+136<n)
    (cap : count (fun j => f (s+2*j)) 0 69≤4) :
    ∃ t : Nat, 13≤t ∧ t≤16 ∧ ParityShape f s t := by
  apply Green17Four69.classify (fun j => f (s+2*j)) _ _ cap
  · intro a d dp lt x y z
    apply model.free (s+2*a) (2*d) (by omega) (by omega) x
    · simpa only [Nat.mul_add,Nat.add_assoc] using y
    · simpa only [Nat.mul_add,Nat.add_assoc] using z
  · intro a d dp lt
    obtain ⟨j,hj,red⟩ := model.hit (s+2*a) (2*d) (by omega) (by omega)
    refine ⟨j,hj,?_⟩
    simpa only [Nat.mul_add,Nat.mul_left_comm j 2 d,Nat.add_assoc] using red

theorem forward (f : Nat → Bool) (n s t w : Nat) (model : Coloring n f)
    (shape : ParityShape f s t) (fit : s+w≤n) : Model w t (fun i => f (s+i)) where
  free a d pos lim x y z := by
    apply model.free (s+a) d pos (by omega) x
    · simpa only [Nat.add_assoc] using y
    · simpa only [Nat.add_assoc] using z
  hit a d pos lim := by
    obtain ⟨i,hi,red⟩ := model.hit (s+a) d pos (by omega)
    exact ⟨i,hi,by simpa only [Nat.add_assoc] using red⟩
  fixed := shape

theorem backward (f : Nat → Bool) (n s t w : Nat) (model : Coloring n f)
    (shape : ParityShape f s t) (lo : 13≤t) (hi : t≤16)
    (endp : s+136<n) (fit : w≤s+137) : Model w (29-t) (fun i => f (s+136-i)) where
  free a d pos lim x y z := by
    have m := model.free (s+136-(a+2*d)) d pos (by omega) z
    apply m
    · simpa only [show s+136-(a+2*d)+d=s+136-(a+d) by omega] using y
    · simpa only [show s+136-(a+2*d)+2*d=s+136-a by omega] using x
  hit a d pos lim := by
    obtain ⟨j,lt,red⟩ := model.hit (s+136-(a+16*d)) d pos (by omega)
    have mul := Nat.mul_le_mul_right d (show j≤16 by omega)
    have sub := Nat.sub_mul 16 j d
    exact ⟨16-j,by omega,by simpa only [show s+136-(a+(16-j)*d)=s+136-(a+16*d)+j*d by omega] using red⟩
  fixed i lt := by
    have h := shape (68-i) (by omega)
    rw [show s+2*(68-i)=s+136-2*i by omega] at h
    change f (s+136-2*i)=true ↔ _
    rw [h]
    omega

def Excludes (w t : Nat) := ∀ f : Nat → Bool, Model w t f → False

theorem all_windows (c13 : Excludes 139 13) (c14 : Excludes 141 14)
    (c15 : Excludes 228 15) (c16 : Excludes 230 16)
    (n : Nat) (f : Nat → Bool) (m : Coloring n f) (wide : 231≤n)
    (s : Nat) (fits : s+136<n) : 5≤count (fun j => f (s+2*j)) 0 69 := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨t,lo,hi,h⟩ := classify f n s m fits (by omega)
  have domain : t=13 ∨ t=14 ∨ t=15 ∨ t=16 := by omega
  rcases domain with eq|eq|eq|eq <;> subst t
  · by_cases room : s+139≤n
    · exact c13 _ (forward f n s 13 139 m h room)
    · exact c16 _ (backward f n s 13 230 m h lo hi fits (by omega))
  · by_cases room : s+141≤n
    · exact c14 _ (forward f n s 14 141 m h room)
    · exact c15 _ (backward f n s 14 228 m h lo hi fits (by omega))
  · by_cases room : s+228≤n
    · exact c15 _ (forward f n s 15 228 m h room)
    · exact c14 _ (backward f n s 15 141 m h lo hi fits (by omega))
  · by_cases room : s+230≤n
    · exact c16 _ (forward f n s 16 230 m h room)
    · exact c13 _ (backward f n s 16 139 m h lo hi fits (by omega))

theorem original (c13 : Excludes 139 13) (c14 : Excludes 141 14)
    (c15 : Excludes 228 15) (c16 : Excludes 230 16)
    (f : Nat → Bool) (m : Green17Tight139.Original278 f) (s : Nat) (fit : s+136<278) :
    5≤count (fun j => f (s+2*j)) 0 69 :=
  all_windows c13 c14 c15 c16 278 f ⟨m.free,m.hit⟩ (by decide) s fit

#print axioms backward
#print axioms all_windows
#print axioms original
end Green17Long69
