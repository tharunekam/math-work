module

prelude
public import GeometricDilation
public import FiniteUnitCubicHorizon

@[expose] public section
namespace Erdos41.MovingCubicPriceShell
open RankIntervals CubicGeometricCertificate GeometricBinPowers GeometricBinLedger
open FiniteUnitCubicHorizon

def p : Nat := 1089
def q : Nat := 1000
def rankScale (t : Nat) := q*t
def valueScale (t : Nat) := p*q^2*t^3

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

/-- The direct scalar certificate allows a moving cubic cap of 1089/1000. -/
theorem numerical : p*(GeometricDilation.naturalNoise H (K 0) Q maxFourth*testCost)<
    q*(H*lowSignal)^2 := by decide +kernel

private theorem scales (t : Nat) : q*valueScale t=p*(rankScale t)^3 := by
  unfold rankScale valueScale
  grind

theorem strict (t : Nat) (positive : 0<t) :
    noise (valueScale t*H) (rankScale t*K 0)
      (CubicGeometricCertificate.quartic J (GeometricDilation.scale (rankScale t) K) W) maxFourth *
      testNorm (valueScale t*H) J (GeometricDilation.scale (valueScale t) T) G <
    ((valueScale t*H:Int)*signal J (GeometricDilation.scale (rankScale t) K) W G selection)^2 := by
  let a := rankScale t
  let b := valueScale t
  have apos : 0<a := Nat.mul_pos (by decide : 0<q) positive
  have bpos : 0<b := Nat.mul_pos (by decide : 0<p*q^2) (Nat.pow_pos positive)
  have evaluated := GeometricDilation.numeric H (K 0) Q maxFourth testCost lowSignal a b p q
    apos bpos (by decide) (by decide) (Nat.le_of_eq (scales t)) numerical
  have lift : (GeometricDilation.naturalNoise (b*H) (a*K 0) (a*Q) maxFourth*(b*testCost):Int)<
      (((b*H)*(a^2*lowSignal))^2:Int) := by
    have h : ((GeometricDilation.naturalNoise (b*H) (a*K 0) (a*Q) maxFourth*(b*testCost):Nat):Int)<
        ((((b*H)*(a^2*lowSignal))^2:Nat):Int) := Int.ofNat_lt.mpr evaluated
    simpa only [cast_pow,cast_mul] using h
  have qeq : CubicGeometricCertificate.quartic J K W=(Q:Int) := quartic_eq _ _ _
  have neq : testNorm H J T G=(testCost:Int) := norm_eq _ _ _
  have lower := signal_lower UnitGeometricScalar.A UnitGeometricScalar.B J UnitGeometricScalar.maxOffset
    UnitGeometricScalar.power UnitGeometricScalar.shift (by decide)
    (fun d hd => ⟨(UnitGeometricScalar.safe_of_le d hd).2.1,(UnitGeometricScalar.safe_of_le d hd).2.2.1⟩)
  change (lowSignal:Int)≤signal J K W G selection at lower
  have scaled := Int.mul_le_mul_of_nonneg_left lower (Int.sq_nonneg (a:Int))
  have upper := Int.mul_le_mul_of_nonneg_left scaled
    (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg H))
  have final := Int.lt_of_lt_of_le lift (square_mono _ _
    (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg H))
      (Int.mul_nonneg (Int.sq_nonneg (a:Int)) (Int.natCast_nonneg lowSignal))) upper)
  rw [GeometricDilation.quartic,qeq,GeometricDilation.norm,neq,GeometricDilation.signal]
  rw [GeometricDilation.cast_noise] at final
  simpa only [cast_mul] using final

/-- Every integer dilate of the explicit rank shell contains a violation
of the cubic cap 1089/1000, independently of all ranks outside the shell. -/
theorem violation (t : Nat) (positive : 0<t) (image : Nat → Nat)
    (inj : ∀i j,rankScale t*K J<i → i≤rankScale t*K 0 → rankScale t*K J<j → j≤rankScale t*K 0 →
      image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,rankScale t*K J<i ∧ i≤rankScale t*K 0 ∧ image i=x)) :
    ∃i,rankScale t*K J<i ∧ i≤rankScale t*K 0 ∧ p*i^3<q*image i := by
  let a := rankScale t
  let b := valueScale t
  let R := GeometricDilation.scale a K
  let V := GeometricDilation.scale b T
  have downR (j k : Nat) (jk : j≤k) (kj : k≤J) : R k≤R j :=
    Nat.mul_le_mul_left a (K_down j k jk kj)
  have cover (j : Nat) (hj : j<J) (k : Nat) (hk : k<J) : V j+V k≤b*top := by
    change b*T j+b*T k≤b*top
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b (fits j hj k hk)
  have grid (j : Nat) (hj : j<J) (k : Nat) (hk : k<J) (u : Nat) (h : selection j k=some u) :
      u≤J ∧ V j+V k≤V u := by
    have w := level_admissible UnitGeometricScalar.A UnitGeometricScalar.B J UnitGeometricScalar.maxOffset
      UnitGeometricScalar.shift (fun d hd => (UnitGeometricScalar.safe_of_le d hd).1) j k hj hk u h
    refine ⟨w.1,?_⟩
    change b*T j+b*T k≤b*T u
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b w.2
  have limits (i j : Nat) (hj : j<J) (hi : i∈members R j) : R J<i ∧ i≤R 0 := by
    obtain ⟨l,r⟩ := (RankIntervals.mem R j i).mp hi
    have floor := downR (j+1) J (by omega) (Nat.le_refl _)
    have ceiling := downR 0 j (Nat.zero_le _) (by omega)
    omega
  have whole (i : Nat) (hi : i∈ranks R J) : R J<i ∧ i≤R 0 := by
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    exact limits i j (List.mem_range.mp hj) mem
  have site (x : Nat) (hx : x∈(ranks R J).map image) : ∃i,R J<i ∧ i≤R 0 ∧ image i=x := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    exact ⟨i,(whole i hi).1,(whole i hi).2,eq⟩
  have U : ListTripleBridge.Unique (fun x => x∈(ranks R J).map image) := by
    intro left right hl hr n m eq
    exact unique left right (fun x h => site x (hl x h)) (fun x h => site x (hr x h)) n m eq
  have forbidden := CubicGeometricCertificate.excludes (b*H) J (b*top) maxFourth R W V V G selection
    downR G_up maximum cover grid (strict t positive) image
    (fun i hi k hk => inj i k (whole i hi).1 (whole i hi).2 (whole k hk).1 (whole k hk).2) U
  apply Classical.byContradiction
  intro no
  apply forbidden
  intro j hj i hi
  obtain ⟨left,right⟩ := limits i j hj hi
  have cap : q*image i≤p*i^3 := by
    by_cases w : q*image i≤p*i^3
    · exact w
    · exact False.elim (no ⟨i,left,right,by omega⟩)
  have rank := (RankIntervals.mem R j i).mp hi
  have toCube := Nat.mul_le_mul_left p (Nat.pow_le_pow_left rank.2 3)
  have eq : p*(R j)^3=q*V j := by
    change p*(a*K j)^3=q*(b*T j)
    have base := scales t
    change q*b=p*a^3 at base
    rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.mul_assoc,base]
    rw [show (K j)^3=T j from cube _ _ _ _]
  rw [eq] at toCube
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans cap toCube) (by decide : 0<q)

end Erdos41.MovingCubicPriceShell
#print axioms Erdos41.MovingCubicPriceShell.numerical
#print axioms Erdos41.MovingCubicPriceShell.strict
#print axioms Erdos41.MovingCubicPriceShell.violation
