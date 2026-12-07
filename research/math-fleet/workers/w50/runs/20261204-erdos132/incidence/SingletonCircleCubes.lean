import Mathlib.Tactic

namespace Erdos132.CircleCubes

abbrev XY := ℝ × ℝ
def normSq (p : XY) : ℝ := p.1^2+p.2^2
def dSq (p q : XY) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def dot (p q : XY) : ℝ := p.1*q.1+p.2*q.2
def cube (p : XY) : XY := (p.1^3-3*p.1*p.2^2,3*p.1^2*p.2-p.2^3)
def upper (p : XY) : Prop := 0<p.1 ∨ p.1=0 ∧ 0<p.2

theorem norm_cube (p : XY) : normSq (cube p)=(normSq p)^3 := by
  simp only [normSq,cube]
  ring

private theorem sum_cubes (p q : XY) :
    ((cube p).1+(cube q).1)^2+((cube p).2+(cube q).2)^2 =
    (normSq p)^3+(normSq q)^3+2*(4*(dot p q)^3-3*normSq p*normSq q*dot p q) := by
  simp only [cube,normSq,dot]
  ring

theorem antipodal {p q : XY} {d : ℝ} (hp : normSq p=d) (hq : normSq q=d)
    (chord : dSq p q=d) : (cube p).1= -(cube q).1 ∧ (cube p).2= -(cube q).2 := by
  have pol : 2*dot p q=normSq p+normSq q-dSq p q := by
    simp only [dot,normSq,dSq]
    ring
  have hdot : dot p q=d/2 := by rw [hp,hq,chord] at pol; linarith
  have h := sum_cubes p q
  rw [hp,hq,hdot] at h
  have total : ((cube p).1+(cube q).1)^2+((cube p).2+(cube q).2)^2=0 := by
    rw [h]
    ring
  have xa : ((cube p).1+(cube q).1)^2=0 := by
    nlinarith [sq_nonneg ((cube p).1+(cube q).1),sq_nonneg ((cube p).2+(cube q).2)]
  have ya : ((cube p).2+(cube q).2)^2=0 := by linarith
  have a : (cube p).1+(cube q).1=0 := by simpa using xa
  have b : (cube p).2+(cube q).2=0 := by simpa using ya
  exact ⟨by linarith,by linarith⟩

private theorem upper_neg {p q : XY} (n : 0<normSq p)
    (opposite : p.1= -q.1 ∧ p.2= -q.2) : upper p ↔ ¬upper q := by
  obtain ⟨x,y⟩ := opposite
  have nonzero : p.1≠0 ∨ p.2≠0 := by
    by_contra h
    have xp : p.1=0 := by by_contra hn; exact h (Or.inl hn)
    have yp : p.2=0 := by by_contra hn; exact h (Or.inr hn)
    simp [normSq,xp,yp] at n
  unfold upper
  constructor
  · intro h k
    rcases h with h|⟨h,a⟩ <;> rcases k with k|⟨k,b⟩ <;> linarith
  · intro h
    by_cases pos : 0<p.1
    · exact Or.inl pos
    · right
      have qn : q.1≤0 := le_of_not_gt (fun k => h (Or.inl k))
      have pz : p.1=0 := by linarith
      have qz : q.1=0 := by linarith
      have q2 : q.2≤0 := le_of_not_gt (fun k => h (Or.inr ⟨qz,k⟩))
      have pn : p.2≠0 := nonzero.resolve_left (fun neq => neq pz)
      exact ⟨pz,lt_of_le_of_ne (by linarith) (Ne.symm pn)⟩

noncomputable def tint (p : XY) : Bool := by classical exact decide (upper (cube p))

theorem chord_changes_tint {p q : XY} {d : ℝ} (pos : 0<d) (hp : normSq p=d)
    (hq : normSq q=d) (h : dSq p q=d) : tint p≠tint q := by
  classical
  have positive : 0<normSq (cube p) := by rw [norm_cube,hp]; positivity
  have opp := upper_neg positive (antipodal hp hq h)
  intro eq
  by_cases a : upper (cube p) <;> by_cases b : upper (cube q) <;>
    simp_all [tint]

private theorem five : ∀ a b c d e : Bool,
    (a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=b ∧ a=e) ∨
    (a=c ∧ a=d) ∨ (a=c ∧ a=e) ∨ (a=d ∧ a=e) ∨
    (b=c ∧ b=d) ∨ (b=c ∧ b=e) ∨ (b=d ∧ b=e) ∨ (c=d ∧ c=e) := by decide

theorem five_neighbours {d : ℝ} (pos : 0<d) (p : Fin 5 → XY)
    (radius : ∀ i, normSq (p i)=d) :
    ∃ i j k : Fin 5, i≠j ∧ i≠k ∧ j≠k ∧
      dSq (p i) (p j)≠d ∧ dSq (p i) (p k)≠d ∧ dSq (p j) (p k)≠d := by
  have good (i j k : Fin 5) (h : tint (p i)=tint (p j) ∧ tint (p i)=tint (p k)) :
      dSq (p i) (p j)≠d ∧ dSq (p i) (p k)≠d ∧ dSq (p j) (p k)≠d :=
    ⟨fun e => chord_changes_tint pos (radius i) (radius j) e h.1,
     fun e => chord_changes_tint pos (radius i) (radius k) e h.2,
     fun e => chord_changes_tint pos (radius j) (radius k) e (h.1.symm.trans h.2)⟩
  rcases five (tint (p 0)) (tint (p 1)) (tint (p 2)) (tint (p 3)) (tint (p 4)) with
    h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,1,2,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨0,1,4,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨0,2,4,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨0,3,4,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨1,2,3,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨1,2,4,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨1,3,4,by decide,by decide,by decide,good _ _ _ h⟩
  · exact ⟨2,3,4,by decide,by decide,by decide,good _ _ _ h⟩

end Erdos132.CircleCubes
#print axioms Erdos132.CircleCubes.antipodal
#print axioms Erdos132.CircleCubes.chord_changes_tint
#print axioms Erdos132.CircleCubes.five_neighbours
