import Mathlib.Tactic

namespace Erdos132.F49NineteenRadon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Site := Fin 19
abbrev Quad := Nat × Nat × Nat × Nat

def sqDist (p q : Site → ℝ) (a b : Site) :=
  (p a - p b)^2 + (q a - q b)^2

private theorem excludes_collision (p q : Site → ℝ)
    (inj : Function.Injective (fun i => (p i,q i))) (zero : sqDist p q 1 0 = 0) : False := by
  unfold sqDist at zero
  have x : (p 1-p 0)*(p 1-p 0)=0 := by nlinarith only [zero,sq_nonneg (p 1-p 0),sq_nonneg (q 1-q 0)]
  have y : (q 1-q 0)*(q 1-q 0)=0 := by nlinarith only [zero,sq_nonneg (p 1-p 0),sq_nonneg (q 1-q 0)]
  have rx := (mul_eq_zero.mp x).elim id id
  have ry := (mul_eq_zero.mp y).elim id id
  have pair : (p 1,q 1)=(p 0,q 0) := Prod.ext (sub_eq_zero.mp rx) (sub_eq_zero.mp ry)
  exact (show (1:Site) ≠ 0 by decide) (inj pair)

def hx (s : List Nat) (i : Nat) := (s.getD i 0) % 7
def hy (s : List Nat) (i : Nat) := (s.getD i 0) / 7
def norm (s : List Nat) (a b : Nat) :=
  ((hx s a + 7 - hx s b)^2 + (hy s a + 7 - hy s b)^2) % 7
def equalHue (s : List Nat) : Quad → Bool
  | (a,b,c,d) => [1,3,4].contains (norm s a b) && norm s a b == norm s c d
def proper (s : List Nat) (a b c d : Nat) : Bool :=
  ((hx s a + hx s d) % 7 == (hx s b + hx s c) % 7) &&
  ((hy s a + hy s d) % 7 == (hy s b + hy s c) % 7) &&
  (((hx s b + 7 - hx s a) * (hy s c + 7 - hy s a)) % 7 !=
   ((hx s c + 7 - hx s a) * (hy s b + 7 - hy s a)) % 7)
def validQuad (s : List Nat) : Quad → Bool
  | (a,b,c,d) => equalHue s (a,b,c,d) && (equalHue s (a,c,b,d) && proper s a b c d)
def Independent (p q : Site → ℝ) (a b c d : Site) : Prop :=
  (p b - p c)*(q d - q a) - (q b - q c)*(p d - p a) ≠ 0

theorem oppositeSides (p q : Site → ℝ) (a b c d : Site)
    (first : sqDist p q a b = sqDist p q c d)
    (second : sqDist p q a c = sqDist p q b d)
    (indep : Independent p q a b c d) :
    p a + p d = p b + p c ∧ q a + q d = q b + q c := by
  unfold sqDist at first second
  unfold Independent at indep
  let X := p b + p c - p a - p d
  let Y := q b + q c - q a - q d
  have u : (p b-p c)*X + (q b-q c)*Y=0 := by
    dsimp [X,Y]
    linear_combination (first-second)/2
  have v : (p d-p a)*X + (q d-q a)*Y=0 := by
    dsimp [X,Y]
    linear_combination (first+second)/2
  have e : ((p b-p c)*(q d-q a)-(q b-q c)*(p d-p a))*X=0 := by
    linear_combination (q d-q a)*u-(q b-q c)*v
  have f : ((p b-p c)*(q d-q a)-(q b-q c)*(p d-p a))*Y=0 := by
    linear_combination (p b-p c)*v-(p d-p a)*u
  have zeroX := (mul_eq_zero.mp e).resolve_left indep
  have zeroY := (mul_eq_zero.mp f).resolve_left indep
  dsimp [X,Y] at zeroX zeroY
  constructor <;> linarith only [zeroX,zeroY]

def sites0 : List Nat := [6, 11, 13, 14, 18, 19, 21, 24, 26, 27, 29, 32, 33, 34, 35, 39, 41, 42, 47]

def rectangles0 : List Quad := [(0, 2, 8, 12), (0, 12, 16, 5), (1, 3, 4, 6), (1, 3, 10, 15), (1, 4, 9, 13), (1, 4, 14, 17), (1, 9, 12, 17), (2, 9, 12, 18), (3, 5, 6, 8), (3, 5, 16, 15), (3, 7, 15, 17), (4, 5, 11, 12), (4, 6, 11, 14), (6, 9, 14, 16), (7, 8, 13, 10), (8, 9, 12, 13), (8, 12, 14, 17), (11, 13, 15, 16), (11, 14, 15, 17)]

def equalityRows0 : List Quad := [(4, 0, 2, 0), (5, 3, 2, 1), (5, 4, 2, 0), (6, 0, 3, 1), (7, 0, 2, 1), (8, 0, 3, 1)]

private def model0 (i : Site) (o u v w : ℝ) : ℝ :=
  match i.val with
  | 0 => o
  | 1 => o + u + v - w
  | 2 => o + u
  | 3 => o - 4*u - v
  | 4 => o + 2*u + v - w
  | 5 => o + 3*u - w
  | 6 => o - 3*u - v
  | 7 => o - 9*u - 3*v + w
  | 8 => o + 4*u - w
  | 9 => o - 4*u
  | 10 => o + 10*u + 3*v - 2*w
  | 11 => o + 4*u + v - w
  | 12 => o + 5*u - w
  | 13 => o - 3*u
  | 14 => o - u - v
  | 15 => o + 5*u + v - w
  | 16 => o - 2*u
  | 17 => o - v
  | 18 => o - w
  | _ => o

private theorem chart0 (f : Site → ℝ) (par : ∀ (a b c d : Site),
    (a.val,b.val,c.val,d.val) ∈ rectangles0 → f a + f d = f b + f c) :
    ∃ o u v w : ℝ, ∀ i : Site, f i = model0 i o u v w := by
  have h0 := par 0 2 8 12 (by decide)
  have h1 := par 0 12 16 5 (by decide)
  have h2 := par 1 3 4 6 (by decide)
  have h3 := par 1 3 10 15 (by decide)
  have h4 := par 1 4 9 13 (by decide)
  have h5 := par 1 4 14 17 (by decide)
  have h6 := par 1 9 12 17 (by decide)
  have h7 := par 2 9 12 18 (by decide)
  have h8 := par 3 5 6 8 (by decide)
  have h9 := par 3 5 16 15 (by decide)
  have h10 := par 3 7 15 17 (by decide)
  have h11 := par 4 5 11 12 (by decide)
  have h12 := par 4 6 11 14 (by decide)
  have h13 := par 6 9 14 16 (by decide)
  have h14 := par 7 8 13 10 (by decide)
  have h15 := par 8 9 12 13 (by decide)
  have h16 := par 8 12 14 17 (by decide)
  have h17 := par 11 13 15 16 (by decide)
  have h18 := par 11 14 15 17 (by decide)
  refine ⟨f 0, (-1 / 2)*(f 16 - f 0), -1*(f 17 - f 0), -1*(f 18 - f 0), ?_⟩
  intro i
  fin_cases i <;> norm_num [model0] <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

theorem orbit0_excluded (p q : Site → ℝ)
    (inj : Function.Injective (fun i => (p i,q i)))
    (par : ∀ (a b c d : Site), (a.val,b.val,c.val,d.val) ∈ rectangles0 →
      p a + p d = p b + p c ∧ q a + q d = q b + q c)
    (eqs : ∀ (a b c d : Site), (a.val,b.val,c.val,d.val) ∈ equalityRows0 →
      sqDist p q a b = sqDist p q c d) : False := by
  obtain ⟨o,u,v,w,hp⟩ := chart0 p (fun a b c d h => (par a b c d h).1)
  obtain ⟨O,U,V,W,hq⟩ := chart0 q (fun a b c d h => (par a b c d h).2)
  have e0 := eqs 4 0 2 0 (by decide)
  have e1 := eqs 5 3 2 1 (by decide)
  have e2 := eqs 5 4 2 0 (by decide)
  have e3 := eqs 6 0 3 1 (by decide)
  have e4 := eqs 7 0 2 1 (by decide)
  have e5 := eqs 8 0 3 1 (by decide)
  have zero : sqDist p q 1 0 = 0 := by
    simp only [sqDist,hp,hq] at e0 e1 e2 e3 e4 e5 ⊢
    norm_num [model0] at e0 e1 e2 e3 e4 e5 ⊢
    linear_combination ((142 / 77)) * e0 + ((53 / 154)) * e1 + ((50 / 77)) * e2 + ((65 / 77)) * e3 + ((-25 / 154)) * e4 + ((-45 / 77)) * e5
  exact excludes_collision p q inj zero

#print axioms orbit0_excluded

theorem legalRows0 :
    (rectangles0.all (validQuad sites0) = true) ∧
    (equalityRows0.all (equalHue sites0) = true) := by decide +kernel

#print axioms legalRows0

def sites1 : List Nat := [2, 5, 6, 8, 11, 12, 14, 17, 18, 23, 26, 31, 34, 36, 39, 40, 42, 45, 46]

def rectangles1 : List Quad := [(0, 5, 14, 16), (0, 6, 12, 18), (0, 8, 14, 2), (0, 10, 11, 2), (1, 2, 7, 8), (1, 6, 9, 14), (1, 7, 12, 18), (2, 8, 17, 3), (2, 9, 13, 4), (3, 8, 14, 16), (4, 6, 13, 18), (4, 11, 18, 7), (4, 15, 18, 10), (5, 12, 17, 8), (5, 13, 14, 6), (5, 14, 17, 9), (6, 13, 17, 8), (7, 8, 14, 15)]

def equalityRows1 : List Quad := [(5, 1, 2, 1), (6, 0, 2, 1), (6, 1, 2, 1), (8, 0, 2, 1), (9, 2, 9, 1), (9, 4, 2, 1)]

private def model1 (i : Site) (o u v w : ℝ) : ℝ :=
  match i.val with
  | 0 => o
  | 1 => o - 2*u + v
  | 2 => o + u + v + w
  | 3 => o - u + v + w
  | 4 => o - 2*u
  | 5 => o + u + w
  | 6 => o - u + w
  | 7 => o - 3*u + v + w
  | 8 => o + v + 2*w
  | 9 => o + v - 2*w
  | 10 => o + 6*u + 4*w
  | 11 => o - 5*u + v - 3*w
  | 12 => o + u + 3*w
  | 13 => o - u + 3*w
  | 14 => o + u - w
  | 15 => o + 4*u
  | 16 => o + 2*u
  | 17 => o + v
  | 18 => o + 4*w
  | _ => o

private theorem chart1 (f : Site → ℝ) (par : ∀ (a b c d : Site),
    (a.val,b.val,c.val,d.val) ∈ rectangles1 → f a + f d = f b + f c) :
    ∃ o u v w : ℝ, ∀ i : Site, f i = model1 i o u v w := by
  have h0 := par 0 5 14 16 (by decide)
  have h1 := par 0 6 12 18 (by decide)
  have h2 := par 0 8 14 2 (by decide)
  have h3 := par 0 10 11 2 (by decide)
  have h4 := par 1 2 7 8 (by decide)
  have h5 := par 1 6 9 14 (by decide)
  have h6 := par 1 7 12 18 (by decide)
  have h7 := par 2 8 17 3 (by decide)
  have h8 := par 2 9 13 4 (by decide)
  have h9 := par 3 8 14 16 (by decide)
  have h10 := par 4 6 13 18 (by decide)
  have h11 := par 4 11 18 7 (by decide)
  have h12 := par 4 15 18 10 (by decide)
  have h13 := par 5 12 17 8 (by decide)
  have h14 := par 5 13 14 6 (by decide)
  have h15 := par 5 14 17 9 (by decide)
  have h16 := par 6 13 17 8 (by decide)
  have h17 := par 7 8 14 15 (by decide)
  refine ⟨f 0, (1 / 2)*(f 16 - f 0), 1*(f 17 - f 0), (1 / 4)*(f 18 - f 0), ?_⟩
  intro i
  fin_cases i <;> norm_num [model1] <;> linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem orbit1_excluded (p q : Site → ℝ)
    (inj : Function.Injective (fun i => (p i,q i)))
    (par : ∀ (a b c d : Site), (a.val,b.val,c.val,d.val) ∈ rectangles1 →
      p a + p d = p b + p c ∧ q a + q d = q b + q c)
    (eqs : ∀ (a b c d : Site), (a.val,b.val,c.val,d.val) ∈ equalityRows1 →
      sqDist p q a b = sqDist p q c d) : False := by
  obtain ⟨o,u,v,w,hp⟩ := chart1 p (fun a b c d h => (par a b c d h).1)
  obtain ⟨O,U,V,W,hq⟩ := chart1 q (fun a b c d h => (par a b c d h).2)
  have e0 := eqs 5 1 2 1 (by decide)
  have e1 := eqs 6 0 2 1 (by decide)
  have e2 := eqs 6 1 2 1 (by decide)
  have e3 := eqs 8 0 2 1 (by decide)
  have e4 := eqs 9 2 9 1 (by decide)
  have e5 := eqs 9 4 2 1 (by decide)
  have zero : sqDist p q 1 0 = 0 := by
    simp only [sqDist,hp,hq] at e0 e1 e2 e3 e4 e5 ⊢
    norm_num [model1] at e0 e1 e2 e3 e4 e5 ⊢
    linear_combination ((47 / 63)) * e0 + ((-29 / 42)) * e1 + ((-1 / 7)) * e2 + ((22 / 63)) * e3 + ((-5 / 21)) * e4 + ((1 / 21)) * e5
  exact excludes_collision p q inj zero

#print axioms orbit1_excluded

theorem legalRows1 :
    (rectangles1.all (validQuad sites1) = true) ∧
    (equalityRows1.all (equalHue sites1) = true) := by decide +kernel

#print axioms legalRows1

/-- The singleton-norm equalities and independent physical diagonals on this orbit are inconsistent. -/
theorem physical_orbit0 (p q : Site → ℝ) (inj : Function.Injective (fun j => (p j,q j)))
    (sides : ∀ a b c d : Site, equalHue sites0 (a.val,b.val,c.val,d.val) = true →
      sqDist p q a b = sqDist p q c d)
    (indep : ∀ a b c d : Site, proper sites0 a.val b.val c.val d.val = true →
      Independent p q a b c d) : False := by
  apply orbit0_excluded p q inj
  · intro a b c d h
    have good := (List.all_eq_true.mp legalRows0.1) (a.val,b.val,c.val,d.val) h
    simp only [validQuad, Bool.and_eq_true] at good
    exact oppositeSides p q a b c d (sides a b c d good.1)
      (sides a c b d good.2.1) (indep a b c d good.2.2)
  · intro a b c d h
    exact sides a b c d ((List.all_eq_true.mp legalRows0.2) (a.val,b.val,c.val,d.val) h)

#print axioms physical_orbit0

/-- The singleton-norm equalities and independent physical diagonals on this orbit are inconsistent. -/
theorem physical_orbit1 (p q : Site → ℝ) (inj : Function.Injective (fun j => (p j,q j)))
    (sides : ∀ a b c d : Site, equalHue sites1 (a.val,b.val,c.val,d.val) = true →
      sqDist p q a b = sqDist p q c d)
    (indep : ∀ a b c d : Site, proper sites1 a.val b.val c.val d.val = true →
      Independent p q a b c d) : False := by
  apply orbit1_excluded p q inj
  · intro a b c d h
    have good := (List.all_eq_true.mp legalRows1.1) (a.val,b.val,c.val,d.val) h
    simp only [validQuad, Bool.and_eq_true] at good
    exact oppositeSides p q a b c d (sides a b c d good.1)
      (sides a c b d good.2.1) (indep a b c d good.2.2)
  · intro a b c d h
    exact sides a b c d ((List.all_eq_true.mp legalRows1.2) (a.val,b.val,c.val,d.val) h)

#print axioms physical_orbit1

namespace Reconstruction
open scoped BigOperators
abbrev Digit := Fin 49
abbrev Direction := Fin 8
def normals : List Nat := [1,7,16,19,10,11,22,27]
def project (u : Direction) (z : Digit) : Nat :=
  let v := normals.getD u.val 0
  ((v % 7)*(z.val % 7) + (v / 7)*(z.val / 7)) % 7
def lineCount (S : Finset Digit) (u : Direction) (z : Digit) : ℕ :=
  ∑ x ∈ S, if project u x = project u z then 1 else 0

theorem common_line_count : ∀ x z : Digit,
    (∑ u : Direction, if project u x = project u z then (1:ℕ) else 0) =
      1 + (if x = z then 7 else 0) := by decide +kernel

/-- The eight integer line projections recover membership of every digit. -/
theorem inversion (S : Finset Digit) (z : Digit) :
    (∑ u : Direction, lineCount S u z) =
      S.card + (if z ∈ S then 7 else 0) := by
  classical
  calc
    _ = ∑ x ∈ S, ∑ u : Direction, if project u x = project u z then (1:ℕ) else 0 := by
      unfold lineCount
      exact Finset.sum_comm
    _ = ∑ x ∈ S, (1 + (if x = z then 7 else 0)) := by simp only [common_line_count]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

#print axioms common_line_count
#print axioms inversion
end Reconstruction

end Erdos132.F49NineteenRadon
