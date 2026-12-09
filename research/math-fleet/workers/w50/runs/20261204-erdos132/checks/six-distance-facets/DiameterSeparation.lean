import OrderedDiameterFrame

namespace Erdos132.DiameterFrame
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos

theorem sq_swap (a b : ℂ) : chordNormSq (a-b)=chordNormSq (b-a) := by
  simp only [chordNormSq,Complex.sub_re,Complex.sub_im]
  ring

/-- In the frame of a diameter ab, a second diameter cd with no common
endpoint cannot have both endpoints strictly to the left of the line ab. -/
theorem no_two_left {α : Type*} (p : α → ℂ) (inj : Function.Injective p)
    (a b c d : α) (ab : a≠b) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b)
    (bound : ∀ i j, chordNormSq (p i-p j)≤chordNormSq (p b-p a)) (equal : chordNormSq (p d-p c)=chordNormSq (p b-p a))
    (left : 0<det (p b-p a) (p c-p a)) (right : 0<det (p b-p a) (p d-p a)) : False := by
  let v:=p b-p a
  let L:=chordNormSq v
  let z:=fun i=>coordinates (p a) v (p i)
  have pos : 0<L := chordNormSq_pos (sub_ne_zero.mpr (inj.ne ab.symm))
  have at0 : z a=0 := coordinates_origin (p a) v
  have at1 : z b=⟨L,0⟩ := coordinates_other (p a) (p b)
  have disk0 (i : α) : chordNormSq (z i)≤L^2 := by
    calc chordNormSq (z i) = chordNormSq (z i-z a) := by rw [at0,sub_zero]
         _ = L*chordNormSq (p i-p a) := coordinates_sq (p a) v (p i) (p a)
         _ ≤ L*L := mul_le_mul_of_nonneg_left (bound i a) pos.le
         _ = L^2 := by ring
  have disk1 (i : α) : chordNormSq (z i-(⟨L,0⟩:ℂ))≤L^2 := by
    calc chordNormSq (z i-(⟨L,0⟩:ℂ)) = chordNormSq (z i-z b) := by rw [at1]
         _ = L*chordNormSq (p i-p b) := coordinates_sq (p a) v (p i) (p b)
         _ ≤ L*L := mul_le_mul_of_nonneg_left (bound i b) pos.le
         _ = L^2 := by ring
  have cx : 0<(z c).re := horizontal_pos (inj.ne ca) (bound c b)
  have dx : 0<(z d).re := horizontal_pos (inj.ne da) (bound d b)
  have cx' : (z c).re<L := horizontal_lt (inj.ne cb) (bound c a)
  have dx' : (z d).re<L := horizontal_lt (inj.ne db) (bound d a)
  have short := same_half_shorter cx cx' dx dx' left right (disk0 c) (disk1 c) (disk0 d) (disk1 d)
  have actual : chordNormSq (z d-z c)=L^2 := by
    calc chordNormSq (z d-z c) = L*chordNormSq (p d-p c) := coordinates_sq (p a) v (p d) (p c)
         _ = L^2 := by rw [equal]; ring
  exact (lt_irrefl _) (actual ▸ short)

/-- In the cyclic order produced by the finite-frame theorem, the endpoints
of two diameter chords with no common vertex alternate. A formulation by
strict cyclic triples avoids any choice of index cut. -/
theorem no_same_arc {n : Nat} (p : Fin n → ℂ) (inj : Function.Injective p) (D : ℝ)
    (bound : ∀ i j, chordNormSq (p i-p j)≤D)
    (oriented : ∀ i j k,cyclic i j k → Endpoint p D i → Endpoint p D j → Endpoint p D k →
        0<det (p j-p i) (p k-p i))
    {a b c d : Fin n} (ab : a≠b) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b)
    (d1 : chordNormSq (p b-p a)=D) (d2 : chordNormSq (p d-p c)=D)
    (ac : cyclic a b c) (ad : cyclic a b d) : False := by
  have ea : Endpoint p D a := ⟨b,(sq_swap _ _).trans d1⟩
  have eb : Endpoint p D b := ⟨a,d1⟩
  have ec : Endpoint p D c := ⟨d,(sq_swap _ _).trans d2⟩
  have ed : Endpoint p D d := ⟨c,d2⟩
  exact no_two_left p inj a b c d ab ca cb da db (fun i j=>(bound i j).trans_eq d1.symm)
    (d2.trans d1.symm) (oriented a b c ac ea eb ec) (oriented a b d ad ea eb ed)

end Erdos132.DiameterFrame
#print axioms Erdos132.DiameterFrame.no_two_left
#print axioms Erdos132.DiameterFrame.no_same_arc
