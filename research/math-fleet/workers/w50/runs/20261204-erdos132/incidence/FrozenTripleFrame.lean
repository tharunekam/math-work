import FrozenTripleAlgebra

namespace Erdos132.FrozenTripleFrame
open Erdos132.PlanarGram Erdos132.FrozenTripleAlgebra
open Erdos132.ReflectionStarRare (flip)

structure Aligned {ι : Type*} (X Y : ι→Plane) (a b c : ι) where
  U : ι→Plane
  V : ι→Plane
  r : ℝ
  positive : 0<r
  source : ∀i j,sqDist (U i) (U j)=sqDist (X i) (X j)
  target : ∀i j,sqDist (V i) (V j)=sqDist (Y i) (Y j)
  ua : U a=0
  va : V a=0
  ub : U b=horizontal r
  vb : V b=horizontal r
  third : V c=U c

theorem align {ι : Type*} (X Y : ι→Plane) (a b c : ι) (ab : X a≠X b)
    (ab' : sqDist (Y a) (Y b)=sqDist (X a) (X b))
    (ac : sqDist (Y a) (Y c)=sqDist (X a) (X c))
    (bc : sqDist (Y b) (Y c)=sqDist (X b) (X c)) :
    Nonempty (Aligned X Y a b c) := by
  have d : dist (Y a) (Y b)=dist (X a) (X b) := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt ab'
  have pos := dist_pos.mpr ab
  have ne := dist_pos.mp (d.symm ▸ pos)
  obtain ⟨F,fa,fb⟩ := ReflectionAnchorFrame.normalize ab
  obtain ⟨G,ga,gb⟩ := ReflectionAnchorFrame.normalize ne
  rw [d] at gb
  have fbg : F (X b)=G (Y b) := fb.trans gb.symm
  have fag : F (X a)=G (Y a) := fa.trans ga.symm
  have sm (T : Plane ≃ᵢ Plane) (p q : Plane) : sqDist (T p) (T q)=sqDist p q := by
    simp only [sqDist,T.dist_eq]
  have third := ReflectionAnchoredRare.same_or_flip (u:=F (X a)) (v:=F (X b))
    (x:=F (X c)) (y:=G (Y c)) (by rw [fa] <;> rfl) (by rw [fb] <;> rfl)
    (by rw [fa,fb]; change (0:ℝ)≠dist (X a) (X b); exact pos.ne)
    (by calc
        sqDist (F (X a)) (G (Y c))=sqDist (Y a) (Y c) := by rw [fag,sm]
        _=sqDist (X a) (X c) := ac
        _=sqDist (F (X a)) (F (X c)) := (sm F _ _).symm)
    (by calc
        sqDist (F (X b)) (G (Y c))=sqDist (Y b) (Y c) := by rw [fbg,sm]
        _=sqDist (X b) (X c) := bc
        _=sqDist (F (X b)) (F (X c)) := (sm F _ _).symm)
  rcases third with same|mirror
  · exact ⟨⟨fun i => F (X i),fun i => G (Y i),_,pos,fun i j => sm F _ _,
      fun i j => sm G _ _,fa,ga,fb,gb,same⟩⟩
  · refine ⟨⟨fun i => F (X i),fun i => flip (G (Y i)),_,pos,
      fun i j => sm F _ _,fun i j => (flip_sq _ _).trans (sm G _ _),fa,?_,fb,?_,?_⟩⟩
    · rw [ga,flip_zero]
    · rw [gb]
      exact flip_horizontal _
    · rw [mirror,flip_flip]

theorem Aligned.nonflat {ι : Type*} {X Y : ι→Plane} {a b c m : ι} (T : Aligned X Y a b c)
    (ac : X a≠X c) (bc : X b≠X c) {h : ℝ} (h1 : h≠1)
    (am : sqDist (Y a) (Y m)=h*sqDist (X a) (X m))
    (bm : sqDist (Y b) (Y m)=h*sqDist (X b) (X m))
    (cm : sqDist (Y c) (Y m)=h*sqDist (X c) (X m)) : T.U c 1≠0 := by
  intro flat
  have col : T.U c=horizontal (T.U c 0) := by
    ext i
    fin_cases i
    · rfl
    · exact flat
  have inject {i j : ι} (ne : X i≠X j) : T.U i≠T.U j := by
    intro e
    have eq := T.source i j
    rw [e] at eq
    exact (sqDist_pos ne).ne' (by simpa [sqDist] using eq.symm)
  have s0 : (T.U c) 0≠0 := by
    intro s
    apply inject ac
    rw [T.ua,col,s] <;> rfl
  have rs : T.r≠T.U c 0 := by
    intro e
    apply inject bc
    rw [T.ub,col,←e]
  have corrected (i : ι) (fixed : T.V i=T.U i)
      (eq : sqDist (Y i) (Y m)=h*sqDist (X i) (X m)) :
      sqDist (T.U i) (T.V m)=h*sqDist (T.U i) (T.U m) := by
    calc
      _ = sqDist (T.V i) (T.V m) := by rw [fixed]
      _ = sqDist (Y i) (Y m) := T.target _ _
      _ = h*sqDist (X i) (X m) := eq
      _ = _ := by rw [T.source]
  have za := corrected a (T.va.trans T.ua.symm) am
  have zb := corrected b (T.vb.trans T.ub.symm) bm
  have zc := corrected c T.third cm
  rw [T.ua] at za
  rw [T.ub] at zb
  rw [col] at zc
  exact h1 (line_scale (T.U m) (T.V m) T.positive.ne' s0 rs za zb zc)

end Erdos132.FrozenTripleFrame
#print axioms Erdos132.FrozenTripleFrame.align
#print axioms Erdos132.FrozenTripleFrame.Aligned.nonflat
