import FrontierSeams
namespace PentominoOrdinaryFrontier

theorem actual_partner (d state b0 b1 r0 r1 : Nat)
    (near0 : state/2^(d+2)=b0) (near1 : state%2^(d+2)=b1)
    (bands0 : r0/2^d<4) (bands1 : r1/2^d<4)
    (apart0 : b1 &&& r0=0) (apart1 : b0 &&& r1=0)
    (covered0 : (b1 ||| r0) &&& (2^d-1)=2^d-1)
    (covered1 : (b0 ||| r1) &&& (2^d-1)=2^d-1) :
    2^(d+2)*r0+r1∈farCandidates d state := by
  have shape0 := partner_shape d b1 r0 apart0 covered0
  have shape1 := partner_shape d b0 r1 apart1 covered1
  simp only [farCandidates,near0,near1,List.mem_flatMap]
  refine ⟨r0/2^d,List.mem_range.mpr bands0,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨r1/2^d,List.mem_range.mpr bands1,?_⟩
  rw [←shape0,←shape1]
  simp [apart0,apart1]

/-- A checked post-fixed dictionary contains the concrete frontier after
arbitrarily many columns, even though only 84 phase bits are supplied. -/
theorem contains_path {d modulus p : Nat} (buckets : Buckets) (front : Nat→Nat)
    (pos : 0<modulus) (hp : p<4)
    (cert : ∀ b<modulus, (buckets b).all (validEntry d modulus buckets)=true)
    (origin : (labels buckets modulus (front 0)).testBit (phase p 0)=true)
    (step : ∀ k, front (k+1)∈PentominoRowScan.successors d (front k) (holes (phase p k))) :
    ∀ k, (labels buckets modulus (front k)).testBit (phase p k)=true := by
  intro k
  induction k with
  | zero => exact origin
  | succ k ih =>
    rw [←step_phase p k]
    exact closed_step buckets pos (phase_lt hp k) cert ih (step k)

theorem periodic_phase {k p : Nat} (large : 15≤k) :
    phase p k=21*p+15+k%6 := by
  have late : ¬k<15 := by omega
  simp [phase,stage,late,Nat.add_assoc]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.actual_partner
#print axioms PentominoOrdinaryFrontier.contains_path
