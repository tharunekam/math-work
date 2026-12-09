import OddClosedSites

namespace Erdos132.DiameterCycleOrbit

open Erdos132.CircleChordProgressions renaming sq → chordNormSq

def det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- The oriented sector at the common far endpoint determines which end of the
opposite side is nearer. Only equality of the two squared radii is needed. -/
theorem closer {u v w : ℂ} (equal : chordNormSq u = chordNormSq v) (side : 0 < det u v)
    (left : 0 < det w u) (right : 0 < det w v) : chordNormSq (u-w) < chordNormSq (v-w) := by
  have orth : dot (u-v) (u+v)=0 := by
    simp only [dot,chordNormSq,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at equal ⊢
    nlinarith only [equal]
  have a : det w (u+v)=det w u+det w v := by
    simp only [det,Complex.add_re,Complex.add_im]
    ring
  have b : det (u-v) (u+v)=2*det u v := by
    simp only [det,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have prod : 0 < det w (u+v)*det (u-v) (u+v) := by
    rw [a,b]
    exact mul_pos (add_pos left right) (mul_pos (by norm_num) side)
  have identity : det w (u+v)*det (u-v) (u+v) =
      chordNormSq (u+v)*dot w (u-v)-dot w (u+v)*dot (u-v) (u+v) := by
    simp only [det,dot,chordNormSq,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [identity,orth,mul_zero,sub_zero] at prod
  have nn : 0 ≤ chordNormSq (u+v) := by
    unfold chordNormSq
    positivity
  have signed : 0 < dot w (u-v) := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos nn bad)) prod
  have dif : chordNormSq (v-w)-chordNormSq (u-w)=chordNormSq v-chordNormSq u+2*dot w (u-v) := by
    simp only [chordNormSq,dot,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [equal,dif,signed]

def step (i : Fin 11) (k : Nat) : Fin 11 := ⟨(i.val+k)%11,Nat.mod_lt _ (by decide)⟩
def offset (a b : Fin 11) : Nat := (b.val+11-a.val)%11
def counterclockwise (a b c : Fin 11) : Prop := 0<offset a b ∧ offset a b<offset a c
def fullDiameter (a b : Fin 11) : Prop := offset a b=5 ∨ offset a b=6

private theorem local_order : ∀ i : Fin 11, ∀ k : Fin 4,
    let a:=step i (k.val+1); let b:=step i (k.val+2); let o:=step i (k.val+7)
    fullDiameter a o ∧ fullDiameter b o ∧ counterclockwise o a b ∧
      counterclockwise o i a ∧ counterclockwise o i b := by
  unfold counterclockwise fullDiameter
  decide

theorem increases (p : Fin 11 → ℂ)
    (orient : ∀ a b c, counterclockwise a b c → 0<det (p b-p a) (p c-p a))
    (D : ℝ) (diam : ∀ a b, fullDiameter a b → chordNormSq (p a-p b)=D)
    (i : Fin 11) (k : Fin 4) :
    chordNormSq (p (step i (k.val+1))-p i) < chordNormSq (p (step i (k.val+2))-p i) := by
  let a:=step i (k.val+1)
  let b:=step i (k.val+2)
  let o:=step i (k.val+7)
  obtain ⟨da,db,ab,ia,ib⟩ := local_order i k
  have h := closer ((diam a o da).trans (diam b o db).symm) (orient o a b ab)
    (orient o i a ia) (orient o i b ib)
  have left : (p a-p o)-(p i-p o)=p a-p i := by ring
  have right : (p b-p o)-(p i-p o)=p b-p i := by ring
  rw [left,right] at h
  exact h

private theorem five_ranks : ∀ a b c d e : Fin 5,
    a<b → b<c → c<d → d<e → a=0 ∧ b=1 ∧ c=2 ∧ d=3 ∧ e=4 := by decide

theorem uniform (p : Fin 11 → ℂ) (value : Fin 5 → ℝ) (ordered : StrictMono value)
    (palette : ∀ i : Fin 11, ∀ k : Fin 5, ∃ r, chordNormSq (p (step i (k.val+1))-p i)=value r)
    (chain : ∀ i : Fin 11, ∀ k : Fin 4,
      chordNormSq (p (step i (k.val+1))-p i)<chordNormSq (p (step i (k.val+2))-p i))
    (i : Fin 11) (k : Fin 5) : chordNormSq (p (step i (k.val+1))-p i)=value k := by
  choose rank seen using palette i
  have l0 : rank 0 < rank 1 := ordered.lt_iff_lt.mp
    (by simpa only [←seen 0,←seen 1] using chain i 0)
  have l1 : rank 1 < rank 2 := ordered.lt_iff_lt.mp
    (by simpa only [←seen 1,←seen 2] using chain i 1)
  have l2 : rank 2 < rank 3 := ordered.lt_iff_lt.mp
    (by simpa only [←seen 2,←seen 3] using chain i 2)
  have l3 : rank 3 < rank 4 := ordered.lt_iff_lt.mp
    (by simpa only [←seen 3,←seen 4] using chain i 3)
  obtain ⟨h0,h1,h2,h3,h4⟩ := five_ranks _ _ _ _ _ l0 l1 l2 l3
  apply (seen k).trans
  apply congrArg value
  fin_cases k <;> assumption

def index (i : Nat) : Fin 11 := ⟨i%11,Nat.mod_lt _ (by decide)⟩
private theorem step_index (i k : Nat) : step (index i) k=index (i+k) := by
  apply Fin.ext
  change (i%11+k)%11=(i+k)%11
  omega

theorem regular (p : Fin 11 → ℂ) (inj : Function.Injective p)
    (orient : ∀ a b c, counterclockwise a b c → 0<det (p b-p a) (p c-p a))
    (D : ℝ) (diam : ∀ a b, fullDiameter a b → chordNormSq (p a-p b)=D)
    (value : Fin 5 → ℝ) (ordered : StrictMono value)
    (palette : ∀ i : Fin 11, ∀ k : Fin 5, ∃ r, chordNormSq (p (step i (k.val+1))-p i)=value r) :
    ∃ C W q : ℂ, W≠0 ∧ q^11=1 ∧ q≠1 ∧ ∀ i, i≤11 → p (index i)=C+W*q^i := by
  have chord (i : Nat) (k : Fin 5) : chordNormSq (p (index (i+(k.val+1)))-p (index i))=value k := by
    rw [←step_index]
    exact uniform p value ordered palette (increases p orient D diam) (index i) k
  apply Erdos132.OddClosedWalk.from_positions (fun i=>p (index i)) (t:=5) (by decide)
    (L:=value 0) (H:=value 1) (J:=value 2) (inj.ne (by decide)) (by rfl)
  · intro i _
    exact chord i 0
  · intro i _
    exact chord i 1
  · intro i _
    exact chord i 2

end Erdos132.DiameterCycleOrbit
#print axioms Erdos132.DiameterCycleOrbit.closer
#print axioms Erdos132.DiameterCycleOrbit.increases
#print axioms Erdos132.DiameterCycleOrbit.uniform
#print axioms Erdos132.DiameterCycleOrbit.regular
