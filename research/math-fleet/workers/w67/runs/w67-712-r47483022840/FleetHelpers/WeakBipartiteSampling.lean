import FleetHelpers.WeakBipartiteSix
import FleetHelpers.WeakBipartiteScalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace FleetHelpers.WeakBipartiteSampling
open Finset WeakBipartiteSix
variable {I J : Type*} [Fintype I] [Fintype J]

structure Law (I : Type*) [Fintype I] where
  weight : I→ℝ
  nonnegative : ∀ i,0≤weight i
  normalized : ∑ i,weight i=1

def av (P : Law I) (f : I→ℝ) := ∑ i,P.weight i*f i
theorem monotone (P : Law I) {f g : I→ℝ} (h : ∀ i,f i≤g i) : av P f≤av P g :=
  sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (P.nonnegative i)
theorem const_av (P : Law I) (c : ℝ) : (av P fun _=>c)=c := by
  simp only [av,← sum_mul,P.normalized,one_mul]
theorem add_av (P : Law I) (f g : I→ℝ) : (av P fun i=>f i+g i)=av P f+av P g := by
  simp only [av,mul_add,sum_add_distrib]
theorem mul_av (P : Law I) (c : ℝ) (f : I→ℝ) : (av P fun i=>c*f i)=c*av P f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun _ _=>by ring

def at3 {T : Type*} (i j k : T) (u : Fin 3) := if u=0 then i else if u=1 then j else k
def first (p : Fin 3) : Fin 3 := if p=0 then 1 else 0
def last (p : Fin 3) : Fin 3 := if p=2 then 1 else 2
theorem first_last : ∀ p : Fin 3,first p≠p ∧ last p≠p := by decide

def XF (A : I→I→J→Bool) (u : Fin 3→I) (v : Fin 3→J) (p j : Fin 3) :=
  A (u (first p)) (u (last p)) (v j)
def YF (B : I→J→J→Bool) (u : Fin 3→I) (v : Fin 3→J) (i q : Fin 3) :=
  B (u i) (v (first q)) (v (last q))

def squareFree (A : I→I→J→Bool) (B : I→J→J→Bool) : Prop :=
  ∀ i k j l,¬(A i k j=true ∧ A i k l=true ∧ B i j l=true ∧ B k j l=true)

theorem sampled (A : I→I→J→Bool) (B : I→J→J→Bool) (h : squareFree A B)
    (u : Fin 3→I) (v : Fin 3→J) : noTetra (XF A u v) (YF B u v) := by
  intro p q fail
  exact h _ _ _ _ ⟨fail.1 (first q) (first_last q).1,fail.1 (last q) (first_last q).2,
    fail.2 (first p) (first_last p).1,fail.2 (last p) (first_last p).2⟩

def sample (P : Law I) (Q : Law J) (F : (Fin 3→I)→(Fin 3→J)→ℝ) :=
  av P fun a=>av P fun b=>av P fun c=>
    av Q fun d=>av Q fun e=>av Q fun f=>F (at3 a b c) (at3 d e f)
def meanA (P : Law I) (Q : Law J) (A : I→I→J→Bool) :=
  av P fun i=>av P fun k=>av Q fun j=>((A i k j).toNat:ℝ)
def meanB (P : Law I) (Q : Law J) (B : I→J→J→Bool) :=
  av P fun i=>av Q fun j=>av Q fun l=>((B i j l).toNat:ℝ)

theorem sample_mono (P : Law I) (Q : Law J) {F G : (Fin 3→I)→(Fin 3→J)→ℝ}
    (h : ∀ u v,F u v≤G u v) : sample P Q F≤sample P Q G :=
  monotone P fun _=>monotone P fun _=>monotone P fun _=>
    monotone Q fun _=>monotone Q fun _=>monotone Q fun _=>h _ _

theorem projectA (P : Law I) (Q : Law J) (A : I→I→J→Bool) :
    (sample P Q fun u v=>((columnSum (XF A u v)):ℝ))=9*meanA P Q A := by
  simp [sample,columnSum,three,XF,first,last,at3,meanA,add_av,const_av]
  <;> ring

theorem projectB (P : Law I) (Q : Law J) (B : I→J→J→Bool) :
    (sample P Q fun u v=>((columnSum (YF B u v)):ℝ))=9*meanB P Q B := by
  simp [sample,columnSum,three,YF,first,last,at3,meanB,add_av,const_av]
  <;> ring

theorem constraints (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (tetra : squareFree A B) :
    9*(meanA P Q A+meanB P Q B)≤13 ∧ 9*(2*meanA P Q A+meanB P Q B)≤21 := by
  let X := fun u v=>(columnSum (XF A u v):ℝ)
  let Y := fun u v=>(columnSum (YF B u v):ℝ)
  have h (u : Fin 3→I) (v : Fin 3→J) : X u v+Y u v≤13 ∧ 2*X u v+Y u v≤21 := by
    have e := six _ _ (sampled A B tetra u v)
    dsimp only [X,Y]
    exact ⟨by exact_mod_cast e.1,by exact_mod_cast e.2⟩
  have u := sample_mono P Q (fun s t=>(h s t).1)
  have v := sample_mono P Q (fun s t=>(h s t).2)
  have one : sample P Q (fun s t=>X s t+Y s t)=sample P Q X+sample P Q Y := by
    simp only [sample,add_av]
  have two : sample P Q (fun s t=>2*X s t+Y s t)=2*sample P Q X+sample P Q Y := by
    simp only [sample,add_av,mul_av]
  rw [one] at u
  rw [two] at v
  have c (n : ℝ) : (sample P Q fun _ _=>n)=n := by simp only [sample,const_av]
  rw [c] at u v
  change sample P Q (fun s t=>(columnSum (XF A s t):ℝ))+
      sample P Q (fun s t=>(columnSum (YF B s t):ℝ))≤13 at u
  change 2*sample P Q (fun s t=>(columnSum (XF A s t):ℝ))+
      sample P Q (fun s t=>(columnSum (YF B s t):ℝ))≤21 at v
  rw [projectA,projectB] at u v
  constructor <;> linarith only [u,v]

theorem upper (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (tetra : squareFree A B) (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a)
    (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤400/729 := by
  have point (i k : I) (j : J) : ((A i k j).toNat:ℝ)≤1 := by cases A i k j <;> norm_num
  have max : meanA P Q A≤1 := by
    have q (i k : I) := monotone Q (g:=fun _=>1) (point i k)
    simp only [const_av] at q
    have p (i : I) := monotone P (g:=fun _=>1) (q i)
    simp only [const_av] at p
    simpa only [const_av] using (monotone P (g:=fun _=>1) p)
  obtain ⟨one,two⟩ := constraints P Q A B tetra
  exact WeakBipartiteScalar.bound a b _ _ an bn ba unit max one two

end FleetHelpers.WeakBipartiteSampling
