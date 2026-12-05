import FleetHelpers.CopositiveFaces
import FleetHelpers.WeakBipartiteFourGraph
import FleetHelpers.WeakBipartiteTradeoff
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace FleetHelpers.WeakBipartiteFour
open Finset WeakBipartiteSampling WeakBipartiteSeventeen WeakBipartiteFourGraph CopositiveFaces

def matrix (i j : Fin 63) : ℝ := coeff i j

def weight (p : Fin 64→ℝ) := ∑ g,p g*(sixSize g:ℝ)
def cost (p : Fin 64→ℝ) := ∑ g,∑ h,p g*p h*(cut (meet g h):ℝ)

private theorem remove_zero {n : ℕ} (f : Fin (n+1)→Fin (n+1)→ℝ)
    (a : ∀ i,f 0 i=0) (b : ∀ i,f i 0=0) :
    (∑ i,∑ j,f i j)=∑ i : Fin n,∑ j : Fin n,f i.succ j.succ := by
  have row (i : Fin (n+1)) : (∑ j,f i j)=∑ j : Fin n,f i j.succ := by
    rw [Fin.sum_univ_succ,b,zero_add]
  rw [Fin.sum_univ_succ]
  simp only [a,sum_const_zero,zero_add]
  exact sum_congr rfl fun i _=>row _

theorem consequence (ground : nonnegative matrix univ) (p : Fin 64→ℝ)
    (pn : ∀ g,0≤p g) : (weight p)^2≤14*cost p := by
  let term := fun g h=>p g*p h*(excess g h:ℝ)
  have drop := remove_zero term
    (fun i=>by simp [term,(zero_row i).1]) (fun i=>by simp [term,(zero_row i).2])
  have clean : (∑ g,∑ h,term g h)=pair matrix (fun i=>p i.succ) (fun i=>p i.succ) := by
    rw [drop]
    unfold pair row
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [term,matrix,coeff]
    ring
  have mass : (weight p)^2=∑ g,∑ h,(p g*(sixSize g:ℝ))*(p h*(sixSize h:ℝ)) := by
    unfold weight
    rw [pow_two,sum_mul]
    exact sum_congr rfl fun i _=>mul_sum _ _ _
  have expr : (∑ g,∑ h,term g h)=14*cost p-(weight p)^2 := by
    rw [mass]
    unfold cost
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [term,excess,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have good := ground (fun i=>p i.succ) (fun i=>pn _) (by intro i hi; exact (hi (mem_univ _)).elim)
  linarith only [good,clean,expr]

variable {I J : Type*} [Fintype I] [Fintype J]

def push (P : Law I) (g : I→Fin 64) (u : Fin 64) := av P fun i=>if g i=u then 1 else 0

theorem push_sum (P : Law I) (g : I→Fin 64) (f : Fin 64→ℝ) :
    (av P fun i=>f (g i))=∑ u,push P g u*f u := by
  classical
  unfold push av
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,ite_mul]

theorem push_nonnegative (P : Law I) (g : I→Fin 64) (u : Fin 64) : 0≤push P g u := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (P.nonnegative i) (by split <;> norm_num)

theorem push_cost (P : Law I) (g : I→Fin 64) :
    (av P fun i=>av P fun j=>(cut (meet (g i) (g j)):ℝ))=cost (push P g) := by
  have inner (u : Fin 64) := push_sum P g (fun v=>(cut (meet u v):ℝ))
  rw [push_sum P g (fun u=>av P fun k=>(cut (meet u (g k)):ℝ))]
  apply sum_congr rfl
  intro u _
  rw [inner,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

def graph (B : I→J→J→Bool) (v : Fin 4→J) (i : I) :=
  sixOf fun e=>B i (v (ends e).1) (v (ends e).2)
def selected (A : I→I→J→Bool) (v : Fin 4→J) (i k : I) := fourOf fun t=>A i k (v t)

theorem independent_set (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B)
    (v : Fin 4→J) (i k : I) :
    independent (meet (graph B v i) (graph B v k)) (selected A v i k) := by
  intro e common sel
  simp only [meet_bits,graph,six_test,Bool.and_eq_true] at common
  simp only [selected,four_test] at sel
  exact free i k _ _ ⟨sel.1,sel.2,common.1,common.2⟩

def X (P : Law I) (A : I→I→J→Bool) (v : Fin 4→J) :=
  av P fun i=>av P fun k=>(fourSize (selected A v i k):ℝ)
def Y (P : Law I) (B : I→J→J→Bool) (v : Fin 4→J) :=
  av P fun i=>(sixSize (graph B v i):ℝ)

theorem conditional (ground : nonnegative matrix univ)
    (P : Law I) (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B)
    (v : Fin 4→J) : (Y P B v)^2≤14*(4-X P A v) := by
  let g := graph B v
  have total : (av P fun i=>av P fun k=>(fourSize (selected A v i k):ℝ)+(cut (meet (g i) (g k)):ℝ))≤4 := by
    calc
      _ ≤ av P fun _=>av P (fun _=>4) := monotone P fun i=>monotone P fun k=>by
        exact_mod_cast cover_bound _ _ (independent_set A B free v i k)
      _ = 4 := by simp only [const_av]
  simp only [add_av,push_cost] at total
  change X P A v+cost (push P g)≤4 at total
  have sy : Y P B v=weight (push P g) := push_sum _ _ _
  rw [sy]
  have h := consequence ground _ (push_nonnegative P g)
  linarith only [h,total]

end FleetHelpers.WeakBipartiteFour
