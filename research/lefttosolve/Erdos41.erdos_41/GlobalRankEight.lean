module
prelude
public import GlobalCubicRigidity
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalRankEight
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 16384
set_option Elab.async false

def row : List Nat := [0,2,9,15,42,65,110,174]

theorem attained : GlobalCubicCertificate.Attains row 8 87 256 7 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

private theorem path : FrontierUniquePath.Check 174 (fun i => 87*i^3/256) 1 [0] [2,9,15,42,65,110,174] :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,trivial⟩

/-- The only eight-term row under the attained score 87/256. -/
theorem unique (f : Fin 8 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,256*f i≤87*(i.val+1)^3) : List.ofFn f=row := by
  have first : 256*f 0≤87 := bounds 0
  have limits (i : Fin 8) : f i≤87*(i.val+1)^3/256 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<256)).mpr
    simpa only [Nat.mul_comm 256] using bounds i
  exact FrontierUniquePath.indexed 174 (fun i => 87*i^3/256) 7 _ rfl path
    (by decide) f (by omega) strict valid limits

theorem sharp :
    (∀ f : Fin 8 → Nat, (∀i j,i<j → f i<f j) →
      PrefixTransplant.B3 (fun a => ∃i,f i=a) → ∃i,87*(i.val+1)^3≤256*f i) ∧
    GlobalCubicCertificate.Attains row 8 87 256 7 :=
  ⟨GlobalCubicRigidity.lower_of_unique attained unique,attained⟩

theorem optimizer : FrontierMinimax.numerator 256 8=87 :=
  GlobalCubicRigidity.exact_of_unique (by decide) attained unique

end Erdos41.GlobalRankEight
#print axioms Erdos41.GlobalRankEight.unique
#print axioms Erdos41.GlobalRankEight.sharp
#print axioms Erdos41.GlobalRankEight.optimizer
