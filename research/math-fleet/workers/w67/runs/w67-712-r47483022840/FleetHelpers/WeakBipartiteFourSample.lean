import FleetHelpers.WeakBipartiteFour

noncomputable section
namespace FleetHelpers.WeakBipartiteFourSample
open Finset CopositiveFaces WeakBipartiteSampling WeakBipartiteSeventeen WeakBipartiteFourGraph WeakBipartiteFour
variable {I J : Type*} [Fintype I] [Fintype J]

def at4 {T : Type*} (a b c d : T) (i : Fin 4) := if i=0 then a else if i=1 then b else if i=2 then c else d
def sample4 (P : Law J) (f : (Fin 4→J)→ℝ) :=
  av P fun i=>av P fun j=>av P fun k=>av P fun l=>f (at4 i j k l)

theorem exchange4 (P : Law I) (Q : Law J) (f : I→(Fin 4→J)→ℝ) :
    (sample4 Q fun s=>av P fun i=>f i s)=av P fun i=>sample4 Q (f i) := by
  have h1 (j k l : J) : (av Q fun z=>av P fun i=>f i (at4 j k l z))=
      av P fun i=>av Q fun z=>f i (at4 j k l z) := swap _ _ _
  have h2 (j k : J) : (av Q fun l=>av P fun i=>av Q fun z=>f i (at4 j k l z))=
      av P fun i=>av Q fun l=>av Q fun z=>f i (at4 j k l z) := swap _ _ _
  have h3 (j : J) : (av Q fun k=>av P fun i=>av Q fun l=>av Q fun z=>f i (at4 j k l z))=
      av P fun i=>av Q fun k=>av Q fun l=>av Q fun z=>f i (at4 j k l z) := swap _ _ _
  unfold sample4
  simp only [h1,h2,h3]
  exact swap _ _ _

theorem project_x (P : Law I) (Q : Law J) (A : I→I→J→Bool) :
    sample4 Q (X P A)=4*meanA P Q A := by
  unfold X
  rw [exchange4]
  simp_rw [exchange4]
  simp [sample4,selected,four_size,at4,meanA,add_av,const_av]
  <;> ring

theorem project_y (P : Law I) (Q : Law J) (B : I→J→J→Bool) :
    sample4 Q (Y P B)=6*meanB P Q B := by
  unfold Y
  rw [exchange4]
  simp [sample4,graph,six_size,ends,at4,meanB,add_av,const_av]
  <;> ring

theorem one_side (ground : nonnegative matrix univ) (P : Law I) (Q : Law J)
    (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B) :
    14*meanA P Q A+9*(meanB P Q B)^2≤14 := by
  let t := 6*meanB P Q B
  have fixed (s : Fin 4→J) : 14*X P A s+2*t*Y P B s≤56+t^2 := by
    have c := conditional ground P A B free s
    nlinarith only [c,sq_nonneg (Y P B s-t)]
  have h : (sample4 Q fun s=>14*X P A s+2*t*Y P B s)≤sample4 Q (fun _=>56+t^2) :=
    monotone Q fun _=>monotone Q fun _=>monotone Q fun _=>monotone Q fun _=>fixed _
  have eq : (sample4 Q fun s=>14*X P A s+2*t*Y P B s)=
      14*sample4 Q (X P A)+2*t*sample4 Q (Y P B) := by simp only [sample4,add_av,mul_av]
  have cn : (sample4 Q fun _=>56+t^2)=56+t^2 := by simp only [sample4,const_av]
  rw [eq,cn,project_x,project_y] at h
  dsimp only [t] at h
  linarith only [h]

theorem tradeoff (ground : nonnegative matrix univ) (P : Law I) (Q : Law J)
    (A : I→I→J→Bool) (B : I→J→J→Bool) (free : squareFree A B) :
    14*meanA P Q A+9*(meanB P Q B)^2≤14 ∧ 14*meanB P Q B+9*(meanA P Q A)^2≤14 := by
  let C := fun j l i=>B i j l
  let D := fun j i k=>A i k j
  have fl : squareFree C D := by
    intro j l i k h
    exact free i k j l ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  have hc : meanA Q P C=meanB P Q B := WeakBipartiteTradeoff.rotate P Q _
  have hd : meanB Q P D=meanA P Q A := (WeakBipartiteTradeoff.rotate Q P _).symm
  have right := one_side ground Q P C D fl
  rw [hc,hd] at right
  exact ⟨one_side ground P Q A B free,right⟩

end FleetHelpers.WeakBipartiteFourSample
