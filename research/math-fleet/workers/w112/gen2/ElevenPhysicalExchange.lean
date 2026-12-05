import ElevenPhysicalWitness

/-! Exact signed replacement determinants for every five-set on the genuine
eight-vertex support and every extra singleton incidence direction. -/
namespace W112.ElevenPhysicalExchange

open OMA.S_mo_364725 W112.ElevenPhysicalWitness

set_option maxRecDepth 250000
set_option maxHeartbeats 8000000

def numerator : Square := ![![-1,1,-1,-1,2,2,2,-2,-2,1,-1],![-2,2,-2,-2,-1,-1,-1,1,1,-3,3],![2,-2,2,2,1,1,1,-1,-1,-2,-3],![-2,2,-2,-2,-1,-1,-1,1,1,-3,-2],![-4,-1,1,1,-2,-2,-2,2,2,-1,1],![2,3,2,2,1,1,1,-1,-1,-2,-3],![2,-2,-3,2,1,1,1,-1,-1,3,2],![-1,1,-1,-1,2,-3,2,-2,-2,1,-1],![1,-1,1,1,3,-2,-2,-3,-3,-1,-4],![1,-1,1,1,-2,-2,-2,-3,2,-1,1],![1,-1,1,1,3,3,3,2,2,4,1]]

def actualColumn (t : Finset (Fin 8)) : Index → ℤ :=
  fun i => bd (fun s => if s=t then 1 else 0) (rows i)

def Classified (v : Index → ℤ) : Prop :=
  (∀ j,(5 : ℤ) ∣ v j) ∨ ∃ j,v j=1 ∨ v j= -1

private theorem checks :
    numerator*physical=(5 : ℤ) • (1 : Square) ∧ physical*numerator=(5 : ℤ) • (1 : Square) := by
  exact ⟨Matrix.ext (by decide),Matrix.ext (by decide)⟩

private theorem kernel_injective : Function.Injective physical.mulVec := by
  intro x y same
  have both := congrArg numerator.mulVec same
  simp only [Matrix.mulVec_mulVec,checks.1,Matrix.smul_mulVec,Matrix.one_mulVec] at both
  funext j
  have h : (5:ℤ)*x j=5*y j := congrFun both j
  omega

private theorem cramer_sign (b : Index → ℤ) :
    physical.cramer b=numerator.mulVec b ∨ physical.cramer b= -(numerator.mulVec b) := by
  have times : physical.mulVec (numerator.mulVec b)=(5:ℤ) • b := by
    rw [Matrix.mulVec_mulVec,checks.2,Matrix.smul_mulVec,Matrix.one_mulVec]
  rcases physical_determinant_five with plus | minus
  · left
    apply kernel_injective
    rw [Matrix.mulVec_cramer,plus,times]
  · right
    apply kernel_injective
    rw [Matrix.mulVec_cramer,minus,Matrix.mulVec_neg,times,neg_smul]

private theorem sign_transfer (b : Index → ℤ) (ok : Classified (numerator.mulVec b)) :
    Classified (fun j => (physical.updateCol j b).det) := by
  change Classified (physical.cramer b)
  rcases cramer_sign b with plus | minus
  · rwa [plus]
  · rw [minus]
    rcases ok with all | ⟨i,h⟩
    · left
      intro j
      exact dvd_neg.mpr (all j)
    · right
      refine ⟨i,?_⟩
      change -((numerator.mulVec b) i)=1 ∨ -((numerator.mulVec b) i)= -1
      omega

private theorem old_checked :
    ∀ t : Finset (Fin 8),t.card=5 → Classified (numerator.mulVec (actualColumn t)) := by
  unfold Classified
  decide

private theorem singleton_checked :
    ∀ i : Index,Classified (numerator.mulVec (fun j => if i=j then 1 else 0)) := by
  unfold Classified
  decide

theorem physical_replacements (t : Finset (Fin 8)) (ht : t.card=5) :
    Classified (fun j => (physical.updateCol j (actualColumn t)).det) :=
  sign_transfer _ (old_checked t ht)

theorem singleton_replacements (i : Index) :
    Classified (fun j => (physical.updateCol j (fun r => if i=r then 1 else 0)).det) :=
  sign_transfer _ (singleton_checked i)

end W112.ElevenPhysicalExchange
