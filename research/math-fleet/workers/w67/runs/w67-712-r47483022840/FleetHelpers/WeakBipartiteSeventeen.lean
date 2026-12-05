import FleetHelpers.WeakBipartiteMasks

noncomputable section
namespace FleetHelpers.WeakBipartiteSeventeen
open Finset WeakBipartiteSix WeakBipartiteSampling WeakBipartiteMasks
variable {I J : Type*} [Fintype I] [Fintype J]

def maskedColumn (B : I→J→J→Bool) (v : Fin 3→J) (i : I) :=
  maskOf fun s=>B i (v (first s)) (v (last s))
def present (A : I→I→J→Bool) (v : Fin 3→J) (i k : I) :=
  maskOf fun s=>A i k (v s)

theorem independent (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B)
    (v : Fin 3→J) (i k : I) :
    size (present A v i k)≤capacity (maskedColumn B v i) (maskedColumn B v k) := by
  apply independent_card
  intro p h1 h2 all
  simp only [maskedColumn,present,bit_maskOf] at h1 h2 all
  exact free _ _ _ _ ⟨all (first p) (first_last p).1,all (last p) (first_last p).2,h1,h2⟩

def xCount (P : Law I) (A : I→I→J→Bool) (v : Fin 3→J) :=
  av P fun i=>av P fun k=>(size (present A v i k):ℝ)
def yCount (P : Law I) (B : I→J→J→Bool) (v : Fin 3→J) :=
  av P fun i=>(size (maskedColumn B v i):ℝ)

theorem preliminary (P : Law I) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) (v : Fin 3→J) :
    4*a*(a*xCount P A v+b*yCount P B v)≤12*a^2+5*b^2 := by
  let g := maskedColumn B v
  have h : xCount P A v≤weightedCapacity (distribution P g) := by
    rw [← expected_cap]
    exact monotone P fun i=>monotone P fun k=>by exact_mod_cast independent A B free v i k
  have sy : yCount P B v=weightedSize (distribution P g) := expected_size _ _
  rw [sy]
  have r := cap _ (dist_nonneg P g) (dist_normal P g) a b
  have dif := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)
  linarith only [r,dif]

def sample3 (Q : Law J) (f : (Fin 3→J)→ℝ) :=
  av Q fun j=>av Q fun k=>av Q fun l=>f (at3 j k l)

theorem swap (P : Law I) (Q : Law J) (f : I→J→ℝ) :
    (av P fun i=>av Q (f i))=av Q fun j=>av P fun i=>f i j := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem exchange (P : Law I) (Q : Law J) (f : I→(Fin 3→J)→ℝ) :
    (sample3 Q fun s=>av P fun i=>f i s)=av P fun i=>sample3 Q (f i) := by
  have h1 (j k : J) : (av Q fun l=>av P fun i=>f i (at3 j k l))=
      av P fun i=>av Q fun l=>f i (at3 j k l) := swap _ _ _
  have h2 (j : J) : (av Q fun k=>av P fun i=>av Q fun l=>f i (at3 j k l))=
      av P fun i=>av Q fun k=>av Q fun l=>f i (at3 j k l) := swap _ _ _
  unfold sample3
  simp only [h1,h2]
  exact swap _ _ _

theorem projectionX (P : Law I) (Q : Law J) (A : I→I→J→Bool) :
    sample3 Q (xCount P A)=3*meanA P Q A := by
  unfold xCount
  rw [exchange]
  simp_rw [exchange]
  simp [sample3,size,present,bit_maskOf,three,at3,meanA,add_av,const_av]
  <;> ring

theorem projectionY (P : Law I) (Q : Law J) (B : I→J→J→Bool) :
    sample3 Q (yCount P B)=3*meanB P Q B := by
  unfold yCount
  rw [exchange]
  simp [sample3,size,maskedColumn,bit_maskOf,three,first,last,at3,meanB,add_av,const_av]
  <;> ring

/-- The ordered density of any tetrahedron-free weakly bipartite three-graph
under arbitrary finite probability weights is at most 17/32. -/
theorem upper (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤17/32 := by
  have h : (sample3 Q fun s=>4*a*(a*xCount P A s+b*yCount P B s))≤
      sample3 Q (fun _=>12*a^2+5*b^2) :=
    monotone Q fun _=>monotone Q fun _=>monotone Q fun _=>preliminary P A B free a b an _
  have eq : (sample3 Q fun s=>4*a*(a*xCount P A s+b*yCount P B s))=
      4*a*(a*sample3 Q (xCount P A)+b*sample3 Q (yCount P B)) := by
    simp only [sample3,mul_av,add_av]
  have z : (sample3 Q fun _=>12*a^2+5*b^2)=12*a^2+5*b^2 := by simp only [sample3,const_av]
  rw [eq,z,projectionX,projectionY] at h
  have c := mul_le_mul_of_nonneg_left h bn
  have bound := WeakBipartiteQuadratic.mass a b ba unit
  linarith only [c,bound]

end FleetHelpers.WeakBipartiteSeventeen
