import ThreeSpokeEnumeration

namespace Erdos132.ThreeSpokeQuadratic
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokeScreen

structure Q3 where
  rat : ℚ
  surd : ℚ
  deriving DecidableEq, Repr

def num (n : ℤ) : Q3 := ⟨(n:ℚ),0⟩
def rat (x : ℚ) : Q3 := ⟨x,0⟩
def add (x y : Q3) : Q3 := ⟨x.rat+y.rat,x.surd+y.surd⟩
def neg (x : Q3) : Q3 := ⟨-x.rat,-x.surd⟩
def sub (x y : Q3) : Q3 := add x (neg y)
def mul (x y : Q3) : Q3 := ⟨x.rat*y.rat+3*x.surd*y.surd,x.rat*y.surd+x.surd*y.rat⟩
def sq (x : Q3) : Q3 := mul x x
noncomputable def embed (x : Q3) : ℝ := (x.rat:ℝ)+(x.surd:ℝ)*Real.sqrt 3

@[simp] theorem embed_num (n : ℤ) : embed (num n)=(n:ℝ) := by simp [embed,num]
@[simp] theorem embed_rat (x : ℚ) : embed (rat x)=(x:ℝ) := by simp [embed,rat]
@[simp] theorem embed_add (x y : Q3) : embed (add x y)=embed x+embed y := by
  simp [embed,add] <;> ring
@[simp] theorem embed_neg (x : Q3) : embed (neg x)= -embed x := by
  simp [embed,neg] <;> ring
@[simp] theorem embed_sub (x y : Q3) : embed (sub x y)=embed x-embed y := by
  simp [sub,sub_eq_add_neg]
@[simp] theorem embed_mul (x y : Q3) : embed (mul x y)=embed x*embed y := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  simp only [embed,mul,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  linear_combination -(x.surd:ℝ)*(y.surd:ℝ)*rt
@[simp] theorem embed_sq (x : Q3) : embed (sq x)=(embed x)^2 := by simp [sq,pow_two]

def evalQ (t : Q3) : E→Q3
  | .indet => t
  | .num n => num n
  | .sum a b => add (evalQ t a) (evalQ t b)
  | .diff a b => sub (evalQ t a) (evalQ t b)
  | .prod a b => mul (evalQ t a) (evalQ t b)

theorem embed_eval (t : Q3) (p : E) : embed (evalQ t p)=p.atReal (embed t) := by
  induction p <;> simp [evalQ,E.atReal,*]

def geZero (p : Q3) : Bool :=
  if 0≤p.rat then
    if 0≤p.surd then true else decide (3*p.surd^2≤p.rat^2)
  else
    if 0≤p.surd then decide (p.rat^2≤3*p.surd^2) else false

private theorem mixed_nonneg {x y : ℝ} (hx : 0≤x) (hy : y≤0) :
    y^2≤x^2 ↔ 0≤x+y := by
  have h := sq_le_sq₀ (neg_nonneg.mpr hy) hx
  rw [neg_sq] at h
  constructor
  · intro e
    have := h.mp e
    linarith
  · intro e
    apply h.mpr
    linarith

theorem geZero_iff (p : Q3) : geZero p=true ↔ 0≤embed p := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have root := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have sqv : ((p.surd:ℝ)*Real.sqrt 3)^2=3*(p.surd:ℝ)^2 := by rw [mul_pow,rt]; ring
  by_cases hp : 0≤p.rat
  · have px : (0:ℝ)≤p.rat := by exact_mod_cast hp
    by_cases hq : 0≤p.surd
    · have py : (0:ℝ)≤p.surd := by exact_mod_cast hq
      simp [geZero,hp,hq,embed,add_nonneg px (mul_nonneg py root.le)]
    · have py : (p.surd:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hq)
      rw [geZero,if_pos hp,if_neg hq,decide_eq_true_eq]
      have cv : 3*p.surd^2≤p.rat^2 ↔ (3:ℝ)*(p.surd:ℝ)^2≤(p.rat:ℝ)^2 := by norm_cast
      have mix := mixed_nonneg px (mul_nonpos_of_nonpos_of_nonneg py root.le)
      rw [sqv] at mix
      exact cv.trans mix
  · have px : (p.rat:ℝ)<0 := by exact_mod_cast (lt_of_not_ge hp)
    by_cases hq : 0≤p.surd
    · have py : (0:ℝ)≤p.surd := by exact_mod_cast hq
      rw [geZero,if_neg hp,if_pos hq,decide_eq_true_eq]
      have cv : p.rat^2≤3*p.surd^2 ↔ (p.rat:ℝ)^2≤(3:ℝ)*(p.surd:ℝ)^2 := by norm_cast
      have h := mixed_nonneg (mul_nonneg py root.le) px.le
      rw [sqv,add_comm] at h
      exact cv.trans h
    · have py : (p.surd:ℝ)<0 := by exact_mod_cast (lt_of_not_ge hq)
      have negv := add_neg px (mul_neg_of_neg_of_pos py root)
      simp [geZero,hp,hq,embed,not_le.mpr negv]

def zero (p : Q3) : Bool := geZero p && geZero (neg p)

theorem zero_iff (p : Q3) : zero p=true ↔ embed p=0 := by
  simp only [zero,Bool.and_eq_true,geZero_iff,embed_neg,neg_nonneg]
  exact ⟨fun h=>le_antisymm h.2 h.1,fun h=>⟨h.ge,h.le⟩⟩

/-- Over B>0 and E B²=w, this exact test retains the sign discarded by
the necessary norm polynomial. It uses no division or algebraic extension. -/
def mixedZero (E w c d : Q3) : Bool :=
  zero (sub (mul E (sq c)) (mul w (sq d))) && geZero (neg (mul c d))

theorem mixedZero_iff (E w c d : Q3) {B : ℝ} (pos : 0<B) (nz : embed E≠0)
    (base : B^2*embed E=embed w) :
    mixedZero E w c d=true ↔ embed c+B*embed d=0 := by
  simp only [mixedZero,Bool.and_eq_true,zero_iff,geZero_iff,embed_sub,embed_mul,embed_sq,
    embed_neg,neg_nonneg]
  constructor
  · rintro ⟨eq,sign⟩
    have factor : embed E*((embed c)^2-B^2*(embed d)^2)=0 := by
      rw [←base] at eq
      linear_combination eq
    have eqsq := (mul_eq_zero.mp factor).resolve_left nz
    have h : (embed c-B*embed d)*(embed c+B*embed d)=0 := by linear_combination eqsq
    rcases mul_eq_zero.mp h with a|a
    · have ca : embed c=B*embed d := sub_eq_zero.mp a
      rw [ca] at sign
      have zz : embed d=0 := by
        by_contra dz
        have dp : 0<(embed d)^2 := sq_pos_of_ne_zero dz
        nlinarith [mul_pos pos dp]
      simp [ca,zz]
    · exact a
  · intro eq
    have cval : embed c= -B*embed d := by linarith
    rw [cval,←base]
    constructor
    · ring
    · nlinarith [mul_nonneg pos.le (sq_nonneg (embed d))]

#print axioms embed_eval
#print axioms geZero_iff
#print axioms mixedZero_iff
end Erdos132.ThreeSpokeQuadratic
