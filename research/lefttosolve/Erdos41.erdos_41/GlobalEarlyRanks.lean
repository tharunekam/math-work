module
prelude
public import GlobalCubicValue
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalEarlyRanks
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 16384
set_option Elab.async false

def row6 : List Nat := [0,1,4,14,33,54]

theorem attained6 : GlobalCubicCertificate.Attains row6 6 33 125 4 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem sharp6 :
    (∀ f : Fin 6 → Nat, (∀i j,i<j → f i<f j) →
      PrefixTransplant.B3 (fun a => ∃i,f i=a) → ∃i,33*(i.val+1)^3≤125*f i) ∧
    GlobalCubicCertificate.Attains row6 6 33 125 4 :=
  ⟨GlobalCubicCertificate.lower 33 125 5 57 (by decide) (by decide +kernel),attained6⟩

theorem optimizer6 : FrontierMinimax.numerator 125 6=33 :=
  GlobalCubicValue.exact (by decide) sharp6

private theorem path6 : FrontierUniquePath.Check 57 (fun i => 33*i^3/125) 1 [0] [1,4,14,33,54] :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,trivial⟩

theorem unique6 (f : Fin 6 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,125*f i≤33*(i.val+1)^3) : List.ofFn f=row6 := by
  have first : 125*f 0≤33 := bounds 0
  have limits (i : Fin 6) : f i≤33*(i.val+1)^3/125 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<125)).mpr
    simpa only [Nat.mul_comm 125] using bounds i
  exact FrontierUniquePath.indexed 57 (fun i => 33*i^3/125) 5 _ rfl path6
    (by decide) f (by omega) strict valid limits

def row7 : List Nat := [0,2,5,18,35,59,104]

theorem attained7 : GlobalCubicCertificate.Attains row7 7 104 343 6 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem sharp7 :
    (∀ f : Fin 7 → Nat, (∀i j,i<j → f i<f j) →
      PrefixTransplant.B3 (fun a => ∃i,f i=a) → ∃i,104*(i.val+1)^3≤343*f i) ∧
    GlobalCubicCertificate.Attains row7 7 104 343 6 :=
  ⟨GlobalCubicCertificate.lower 104 343 6 103 (by decide) (by decide +kernel),attained7⟩

theorem optimizer7 : FrontierMinimax.numerator 343 7=104 :=
  GlobalCubicValue.exact (by decide) sharp7

private theorem path7 : FrontierUniquePath.Check 104 (fun i => 104*i^3/343) 1 [0] [2,5,18,35,59,104] :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,trivial⟩

theorem unique7 (f : Fin 7 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,343*f i≤104*(i.val+1)^3) : List.ofFn f=row7 := by
  have first : 343*f 0≤104 := bounds 0
  have limits (i : Fin 7) : f i≤104*(i.val+1)^3/343 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<343)).mpr
    simpa only [Nat.mul_comm 343] using bounds i
  exact FrontierUniquePath.indexed 104 (fun i => 104*i^3/343) 6 _ rfl path7
    (by decide) f (by omega) strict valid limits

end Erdos41.GlobalEarlyRanks
#print axioms Erdos41.GlobalEarlyRanks.sharp6
#print axioms Erdos41.GlobalEarlyRanks.optimizer6
#print axioms Erdos41.GlobalEarlyRanks.unique6
#print axioms Erdos41.GlobalEarlyRanks.sharp7
#print axioms Erdos41.GlobalEarlyRanks.optimizer7
#print axioms Erdos41.GlobalEarlyRanks.unique7
