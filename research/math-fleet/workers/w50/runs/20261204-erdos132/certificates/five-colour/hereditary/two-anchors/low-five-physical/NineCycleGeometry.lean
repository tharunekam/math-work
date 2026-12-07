import OddDiameterChords
import Mathlib.Tactic.FinCases

namespace Erdos132.NineCycleGeometry
open OddDiameterChords

private theorem through_negative {a b c : ℝ} (ab : a*b<0) (bc : b*c<0) : 0<a*c := by
  rcases mul_neg_iff.mp ab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases mul_neg_iff.mp bc with ⟨hb',hc⟩ | ⟨hb',hc⟩
  all_goals first | exact mul_pos ha hc | exact mul_pos_of_neg_of_neg ha hc | linarith

private theorem through_positive {a b c : ℝ} (ab : 0<a*b) (bc : b*c<0) : a*c<0 := by
  rcases mul_pos_iff.mp ab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases mul_neg_iff.mp bc with ⟨hb',hc⟩ | ⟨hb',hc⟩
  all_goals first | exact mul_neg_of_pos_of_neg ha hc | exact mul_neg_of_neg_of_pos ha hc | linarith

private theorem lowerA (u v w : Point) (bal : q u=q v)
    (a : det u v*det u w<0) (b : det u v*det v w<0) : sq w u<sq w v := by
  apply comparison v u w bal.symm
  have rev : det v u = -det u v := by unfold det; ring
  rw [rev]
  nlinarith only [a,b]

private theorem lowerB (u v w : Point) (bal : q u=q v)
    (a : 0<det u v*det u w) (b : 0<det u v*det v w) : sq w v<sq w u := by
  apply comparison u v w bal
  nlinarith only [a,b]

def Flips7 (a b c d e f g : ℝ) : Prop :=
  a*b<0 ∧ b*c<0 ∧ c*d<0 ∧ d*e<0 ∧ e*f<0 ∧ f*g<0

theorem bisectors (u v x₀ x₁ x₂ x₃ x₄ x₅ : Point) (bal : q u=q v)
    (back : Flips7 (det u v) (det u x₀) (det u x₁) (det u x₂) (det u x₃) (det u x₄) (det u x₅))
    (forth : Flips7 (det v x₀) (det v x₁) (det v x₂) (det v x₃) (det v x₄) (det v x₅) (det v u)) :
    sq x₀ u<sq x₀ v ∧ sq x₁ v<sq x₁ u ∧ sq x₂ u<sq x₂ v ∧ sq x₃ v<sq x₃ u ∧
    sq x₄ u<sq x₄ v ∧ sq x₅ v<sq x₅ u := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩ := back
  obtain ⟨b₀,b₁,b₂,b₃,b₄,b₅⟩ := forth
  have t₁ := through_negative a₀ a₁
  have t₂ := through_positive t₁ a₂
  have t₃ := through_negative t₂ a₃
  have t₄ := through_positive t₃ a₄
  have t₅ := through_negative t₄ a₅
  have rev : det v u = -det u v := by unfold det; ring
  rw [rev] at b₅
  have s₅ : 0<det u v*det v x₅ := by nlinarith only [b₅]
  have s₄ := through_positive s₅ (show det v x₅*det v x₄<0 by simpa only [mul_comm] using b₄)
  have s₃ := through_negative s₄ (show det v x₄*det v x₃<0 by simpa only [mul_comm] using b₃)
  have s₂ := through_positive s₃ (show det v x₃*det v x₂<0 by simpa only [mul_comm] using b₂)
  have s₁ := through_negative s₂ (show det v x₂*det v x₁<0 by simpa only [mul_comm] using b₁)
  have s₀ := through_positive s₁ (show det v x₁*det v x₀<0 by simpa only [mul_comm] using b₀)
  exact ⟨lowerA _ _ _ bal a₀ s₀,lowerB _ _ _ bal t₁ s₁,lowerA _ _ _ bal t₂ s₂,
    lowerB _ _ _ bal t₃ s₃,lowerA _ _ _ bal t₄ s₄,lowerB _ _ _ bal t₅ s₅⟩

def shift (i : Fin 9) (j : Nat) : Fin 9 := Fin.ofNat 9 (i.val+j)

def neighbour (a b : Fin 9) : Prop := b=shift a 1 ∨ a=shift b 1
instance (a b : Fin 9) : Decidable (neighbour a b) := inferInstanceAs (Decidable (_ ∨ _))

def legal (a b x y : Fin 9) : Prop :=
  neighbour a b ∧ neighbour x y ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y
instance (a b x y : Fin 9) : Decidable (legal a b x y) :=
  inferInstanceAs (Decidable (neighbour a b ∧ neighbour x y ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y))

def firstDigit (even : Bool) : Nat := if even then 8 else 1
def secondDigit (even : Bool) : Nat := if even then 1 else 8

def close (c k : Fin 9) : Fin 9 := shift c (firstDigit (k.val%2==0))
def far (c k : Fin 9) : Fin 9 := shift c (secondDigit (k.val%2==0))

set_option maxRecDepth 4000 in
theorem descent_indices : ∀ x y : Fin 9, x≠y → y≠shift x 2 → y≠shift x 7 →
    ∃ c k : Fin 9, 2≤k.val ∧ k.val≤7 ∧ x=shift c k.val ∧ y=far c k ∧ x≠close c k := by
  decide +kernel

theorem minimum_gap (d : Fin 9 → Fin 9 → ℝ)
    (steps : ∀ c k : Fin 9, 2≤k.val → k.val≤7 → d (shift c k.val) (close c k)<d (shift c k.val) (far c k))
    (x y : Fin 9) (ne : x≠y) (minim : ∀ a b : Fin 9, a≠b → d x y≤d a b) :
    y=shift x 2 ∨ y=shift x 7 := by
  by_contra! h
  obtain ⟨c,k,lo,hi,hx,hy,adj⟩ := descent_indices x y ne h.1 h.2
  have small := steps c k lo hi
  rw [← hx,← hy] at small
  exact (not_lt_of_ge (minim x (close c k) adj)) small

private theorem translated (x a c : Point) : sq (x-c) (a-c) = sq x a := by
  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem positions : ∀ c : Fin 9,
    neighbour c (shift c 8) ∧
    neighbour c (shift c 1) ∧
    legal c (shift c 8) (shift c 1) (shift c 2) ∧
    legal c (shift c 8) (shift c 2) (shift c 3) ∧
    legal c (shift c 8) (shift c 3) (shift c 4) ∧
    legal c (shift c 8) (shift c 4) (shift c 5) ∧
    legal c (shift c 8) (shift c 5) (shift c 6) ∧
    legal c (shift c 8) (shift c 6) (shift c 7) ∧
    legal c (shift c 1) (shift c 2) (shift c 3) ∧
    legal c (shift c 1) (shift c 3) (shift c 4) ∧
    legal c (shift c 1) (shift c 4) (shift c 5) ∧
    legal c (shift c 1) (shift c 5) (shift c 6) ∧
    legal c (shift c 1) (shift c 6) (shift c 7) ∧
    legal c (shift c 1) (shift c 7) (shift c 8) := by decide +kernel

private theorem offsets : ∀ k : Fin 9, 2≤k.val → k.val≤7 →
    k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by decide +kernel

/-- The only physical inputs are the common squared diameter on cycle edges
and strict opposite-side tests for pairs of disjoint diameter edges. -/
theorem physical_steps (p : Fin 9 → Point) (R : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0)
    (c k : Fin 9) (lo : 2≤k.val) (hi : k.val≤7) :
    sq (p (shift c k.val)) (p (close c k)) < sq (p (shift c k.val)) (p (far c k)) := by
  obtain ⟨ea,eb,a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5⟩ := positions c
  let z (j : Nat) := p (shift c j)-p c
  have balanced : q (z 8)=q (z 1) := (edge _ _ ea).trans (edge _ _ eb).symm
  have back : Flips7 (det (z 8) (z 1)) (det (z 8) (z 2)) (det (z 8) (z 3)) (det (z 8) (z 4)) (det (z 8) (z 5)) (det (z 8) (z 6)) (det (z 8) (z 7)) :=
    ⟨cross _ _ _ _ a0,cross _ _ _ _ a1,cross _ _ _ _ a2,cross _ _ _ _ a3,cross _ _ _ _ a4,cross _ _ _ _ a5⟩
  have front : Flips7 (det (z 1) (z 2)) (det (z 1) (z 3)) (det (z 1) (z 4)) (det (z 1) (z 5)) (det (z 1) (z 6)) (det (z 1) (z 7)) (det (z 1) (z 8)) :=
    ⟨cross _ _ _ _ b0,cross _ _ _ _ b1,cross _ _ _ _ b2,cross _ _ _ _ b3,cross _ _ _ _ b4,cross _ _ _ _ b5⟩
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := bisectors _ _ _ _ _ _ _ _ balanced back front
  rcases offsets k lo hi with rfl|rfl|rfl|rfl|rfl|rfl
  · change sq (p (shift c 2)) (p (shift c 8)) < sq (p (shift c 2)) (p (shift c 1))
    simpa only [z,translated] using h2
  · change sq (p (shift c 3)) (p (shift c 1)) < sq (p (shift c 3)) (p (shift c 8))
    simpa only [z,translated] using h3
  · change sq (p (shift c 4)) (p (shift c 8)) < sq (p (shift c 4)) (p (shift c 1))
    simpa only [z,translated] using h4
  · change sq (p (shift c 5)) (p (shift c 1)) < sq (p (shift c 5)) (p (shift c 8))
    simpa only [z,translated] using h5
  · change sq (p (shift c 6)) (p (shift c 8)) < sq (p (shift c 6)) (p (shift c 1))
    simpa only [z,translated] using h6
  · change sq (p (shift c 7)) (p (shift c 1)) < sq (p (shift c 7)) (p (shift c 8))
    simpa only [z,translated] using h7

theorem physical_minimum_gap (p : Fin 9 → Point) (R : ℝ)
    (edge : ∀ a b, neighbour a b → sq (p b) (p a)=R)
    (cross : ∀ a b x y, legal a b x y →
      orient (p a) (p b) (p x)*orient (p a) (p b) (p y)<0)
    (x y : Fin 9) (ne : x≠y) (minim : ∀ a b : Fin 9, a≠b → sq (p x) (p y)≤sq (p a) (p b)) :
    y=shift x 2 ∨ y=shift x 7 := minimum_gap _ (physical_steps p R edge cross) x y ne minim

end Erdos132.NineCycleGeometry
#print axioms Erdos132.NineCycleGeometry.bisectors
#print axioms Erdos132.NineCycleGeometry.descent_indices
#print axioms Erdos132.NineCycleGeometry.minimum_gap
#print axioms Erdos132.NineCycleGeometry.physical_steps
#print axioms Erdos132.NineCycleGeometry.physical_minimum_gap
