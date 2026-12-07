import Mathlib

namespace Erdos132.DodecagonSpokeSharpness
open scoped ComplexConjugate

abbrev Q := ℤ×ℤ
abbrev Site := Q×Q

def add (x y : Q) : Q := (x.1+y.1,x.2+y.2)
def sub (x y : Q) : Q := (x.1-y.1,x.2-y.2)
def mul (x y : Q) : Q := (x.1*y.1+3*x.2*y.2,x.1*y.2+x.2*y.1)
def scale (n : ℤ) (x : Q) : Q := (n*x.1,n*x.2)
def locs : Array Site := #[
 ((2,0),(0,0)),((0,1),(1,0)),((1,0),(0,1)),((0,0),(2,0)),
 ((-1,0),(0,1)),((0,-1),(1,0)),((-2,0),(0,0)),((0,-1),(-1,0)),
 ((-1,0),(0,-1)),((0,0),(-2,0)),((1,0),(0,-1)),((0,1),(-1,0))]
def point (j : Fin 12) : Site := locs[j.val]!
def pin : Site := ((1,1),(-1,1))
def square (p q : Site) : Q :=
  let a:=sub p.1 q.1
  let b:=sub p.2 q.2
  add (mul a a) (mul b b)
def labels : Array Q := #[(2,-1),(2,-1),(1,0),(4,-1),(2,1),(5,0),(4,1),(4,1),(5,0),(2,1),(4,-1),(1,0)]
def label (j : Fin 12) : Q := labels[j.val]!

theorem table : ∀j : Fin 12,square pin (point j)=scale 4 (label j) ∧
    scale 2 (point (j+1)).1=sub (mul (0,1) (point j).1) (point j).2 ∧
    scale 2 (point (j+1)).2=add (point j).1 (mul (0,1) (point j).2) := by decide +kernel

def trace : ℕ→Q
  | 0=>(2,0)
  | 1=>(-2,1)
  | n+2=>sub (mul (-2,1) (trace (n+1))) (trace n)

theorem phase_integer : trace 24=(3809341209602,-2199324172800) ∧
    (3809341209600:ℤ)^2-3*2199324172800^2= -30421647360000 := by decide +kernel

noncomputable def rad : ℝ:=Real.sqrt 3
noncomputable def val (a : Q) : ℝ:=(a.1:ℝ)+(a.2:ℝ)*rad
noncomputable def loc (a : Site) : ℂ:=⟨val a.1/2,val a.2/2⟩
noncomputable def root : ℂ:=⟨rad/2,1/2⟩
noncomputable def obs : ℂ:=loc pin

private theorem sqrad : rad^2=3 := Real.sq_sqrt (by norm_num)
@[simp] theorem val_add (a b : Q) : val (add a b)=val a+val b := by simp [add,val];ring
@[simp] theorem val_sub (a b : Q) : val (sub a b)=val a-val b := by simp [sub,val];ring
@[simp] theorem val_scale (n : ℤ) (a : Q) : val (scale n a)=(n:ℝ)*val a := by simp [scale,val];ring
@[simp] theorem val_mul (a b : Q) : val (mul a b)=val a*val b := by
  simp only [mul,val,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -((a.2:ℝ)*(b.2:ℝ))*sqrad

private theorem advance (j : Fin 12) : loc (point (j+1))=loc (point j)*root := by
  have x:=congrArg val (table j).2.1
  have y:=congrArg val (table j).2.2
  simp [show val (0,1)=rad by simp [val]] at x y
  apply Complex.ext
  · simp only [loc,root,Complex.mul_re]
    linarith
  · simp only [loc,root,Complex.mul_im]
    linarith

theorem power (n : ℕ) : loc (point (n:Fin 12))=root^n := by
  induction n with
  | zero => apply Complex.ext <;> norm_num [loc,point,locs,val]
  | succ n ih => simpa only [Nat.cast_add,Nat.cast_one,pow_succ,ih] using advance (n:Fin 12)

theorem primitive : IsPrimitiveRoot root 12 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · rw [←power 12]
    apply Complex.ext <;> norm_num [loc,point,locs,val]
  · intro n pos small eq
    have r:=congrArg Complex.re ((power n).trans eq)
    have i:=congrArg Complex.im ((power n).trans eq)
    have bound : 0<rad := Real.sqrt_pos.2 (by norm_num)
    interval_cases n <;> norm_num [point,locs,loc,val] at * <;> nlinarith [sqrad]

theorem squared (j : Fin 12) : (dist obs (root^j.val))^2=val (label j) := by
  have h:=congrArg val (table j).1
  rw [←power j.val,Complex.dist_eq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [square,val_add,val_mul,val_sub,val_scale,Int.cast_ofNat] at h
  change (val pin.1/2-val (point j).1/2)*(val pin.1/2-val (point j).1/2)+
    (val pin.2/2-val (point j).2/2)*(val pin.2/2-val (point j).2/2)=val (label j)
  nlinarith

noncomputable def phase : ℂ :=
  let u:=(rad-2)/2
  ⟨u,Real.sqrt (1-u^2)⟩

theorem phase_unit : ‖phase‖=1 := by
  have nonneg : 0≤rad := Real.sqrt_nonneg _
  have b : 1<rad := by nlinarith [sqrad]
  have c : rad<2 := by nlinarith [sqrad]
  have ok : 0≤1-((rad-2)/2)^2 := by nlinarith [sqrad]
  have eq:=Real.sq_sqrt ok
  have norm:=Complex.normSq_eq_norm_sq phase
  rw [Complex.normSq_apply] at norm
  change (rad-2)/2*((rad-2)/2)+Real.sqrt (1-((rad-2)/2)^2)*Real.sqrt (1-((rad-2)/2)^2)=‖phase‖^2 at norm
  nlinarith [norm_nonneg phase]

private theorem phase_pair : phase*conj phase=1 := by rw [Complex.mul_conj',phase_unit];norm_num

theorem trace_formula (n : ℕ) : (val (trace n):ℂ)=phase^n+(conj phase)^n := by
  have start : (val (-2,1):ℂ)=phase+conj phase := by apply Complex.ext <;> simp [phase,val] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace,val]
  | one => simpa [trace] using start
  | more n a b =>
    simp only [trace,val_sub,val_mul,Complex.ofReal_sub,Complex.ofReal_mul,start,a,b,pow_succ]
    linear_combination (phase^n+(conj phase)^n)*phase_pair

theorem phase_off : phase^24≠1 := by
  intro bad
  have c : (conj phase)^24=1 := by simpa using congrArg conj bad
  have e:=trace_formula 24
  rw [bad,c,phase_integer.1] at e
  have r:=congrArg Complex.re e
  norm_num [val] at r
  have lin : (3809341209600:ℝ)=2199324172800*rad := by linarith
  have square:=congrArg (fun x:ℝ=>x^2) lin
  nlinarith [sqrad]

private theorem chord_square {z : ℂ} (h : ‖z‖=1) : (dist 1 z)^2=2-2*z.re := by
  have hv:=Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,h] at hv
  rw [Complex.dist_eq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
  nlinarith

theorem noncentral_off : obs≠0 ∧ ‖obs‖≠1 := by
  have h : 0<rad := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro zero
    have e:=congrArg Complex.re zero
    norm_num [obs,loc,pin,val] at e
    linarith
  · intro eq
    have norm:=Complex.normSq_eq_norm_sq obs
    rw [Complex.normSq_apply,eq] at norm
    norm_num [obs,loc,pin,val] at norm
    nlinarith [sqrad]

private theorem old_root (k : ℕ) :
    (dist 1 (root^k))^2=2-2*(loc (point (k:Fin 12))).re := by
  rw [power,chord_square (by rw [norm_pow,primitive.norm'_eq_one (by decide),one_pow])]

theorem only_two_new (j : Fin 12) :
    (dist obs (root^j.val))^2=5 ∨ (dist obs (root^j.val))^2=4+rad ∨
    (dist obs (root^j.val))^2=(dist 1 phase)^2 ∨
    ∃k : Fin 12,k≠0 ∧ (dist obs (root^j.val))^2=(dist 1 (root^k.val))^2 := by
  have alternatives : ∀j:Fin 12,label j=(5,0) ∨ label j=(4,1) ∨ label j=(4,-1) ∨
      label j=(1,0) ∨ label j=(2,-1) ∨ label j=(2,1) := by decide +kernel
  rw [squared]
  rcases alternatives j with a|a|a|a|a|a
  · exact Or.inl (by simp [a,val])
  · exact Or.inr (Or.inl (by simp [a,val]))
  · exact Or.inr (Or.inr (Or.inl (by rw [chord_square phase_unit,a];simp [phase,val];ring)))
  · refine Or.inr (Or.inr (Or.inr ⟨2,by decide,?_⟩))
    rw [old_root,a]
    norm_num [loc,point,locs,val]
  · refine Or.inr (Or.inr (Or.inr ⟨1,by decide,?_⟩))
    rw [old_root,a]
    norm_num [loc,point,locs,val] <;> ring
  · refine Or.inr (Or.inr (Or.inr ⟨5,by decide,?_⟩))
    rw [old_root,a]
    norm_num [loc,point,locs,val] <;> ring

theorem both_attained : (dist obs (root^5))^2=5 ∧ (dist obs (root^6))^2=4+rad ∧ 5<4+rad := by
  have a:=squared (5:Fin 12)
  have b:=squared (6:Fin 12)
  have h : 0≤rad := Real.sqrt_nonneg _
  constructor
  · simpa [label,labels,val] using a
  · constructor
    · simpa [label,labels,val] using b
    · nlinarith [sqrad]

end Erdos132.DodecagonSpokeSharpness
#print axioms Erdos132.DodecagonSpokeSharpness.table
#print axioms Erdos132.DodecagonSpokeSharpness.phase_integer
#print axioms Erdos132.DodecagonSpokeSharpness.primitive
#print axioms Erdos132.DodecagonSpokeSharpness.squared
#print axioms Erdos132.DodecagonSpokeSharpness.phase_off
#print axioms Erdos132.DodecagonSpokeSharpness.noncentral_off
#print axioms Erdos132.DodecagonSpokeSharpness.only_two_new
#print axioms Erdos132.DodecagonSpokeSharpness.both_attained
