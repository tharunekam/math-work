module

prelude
public import GeometricBinLedger
public import UnitGeometricScalar

@[expose] public section
namespace Erdos41.FiniteUnitCubicHorizon
open UnitGeometricScalar (A B bins maxOffset shift)
open GeometricBinPowers GeometricBinLedger CubicGeometricCertificate RankIntervals

abbrev J := bins
def K := down A B J 4
def T := down A B J 12
def W := up A B J 1
def G := up A B J 6
def H := T J
def top := 2*T 0
def maxFourth := (W J)^4
def selection := geometricLevel J shift maxOffset
def Q := J*((A^4-B^4)*monomial A B (4*(J-1)) (4*J))
def testCost := J*((A^12-B^12)*monomial A B (12*(J-1)) (12*J))+
  2*monomial A B (12*J) (12*J)
def lowSignal := ((A^4-B^4)^2*monomial A B (8*J-8-UnitGeometricScalar.power) (8*J))*
  UnitGeometricScalar.numerator

set_option exponentiation.threshold 1000000
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

/-- This direct integer comparison is between two 688880-bit integers;
it uses only 161 small-offset terms and closed bin sums. -/
theorem numeric : noise H (K 0) Q maxFourth*(testCost:Int)<((H:Int)*(lowSignal:Int))^2 := by
  decide +kernel

theorem square_mono (x y : Int) (pos : 0≤x) (le : x≤y) : x^2≤y^2 := by
  have b : 0≤y := by omega
  have first := Int.mul_le_mul_of_nonneg_right le pos
  have second := Int.mul_le_mul_of_nonneg_left le b
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using (Int.le_trans first second)

theorem K_down (a b : Nat) (h : a≤b) (l : b≤J) : K b≤K a :=
  decreasing A B J 4 (by decide) a b h l

theorem G_up (a b : Nat) (h : a≤b) (l : b≤J) : G a≤G b :=
  increasing A B J 6 (by decide) a b h l

theorem maximum (j : Nat) (hj : j<J) : (W j:Int)^4≤maxFourth := by
  have u := increasing A B J 1 (by decide) j J (by omega) (Nat.le_refl _)
  have h := Nat.pow_le_pow_left u 4
  rw [←cast_pow]
  change ((W j^4:Nat):Int)≤((W J^4:Nat):Int)
  exact Int.ofNat_le.mpr h

theorem fits (j : Nat) (hj : j<J) (k : Nat) (hk : k<J) : T j+T k≤top := by
  have a := decreasing A B J 12 (by decide) 0 j (by omega) (by omega)
  have b := decreasing A B J 12 (by decide) 0 k (by omega) (by omega)
  have bound (x y z : Nat) (hx : x≤z) (hy : y≤z) : x+y≤2*z := by omega
  exact bound _ _ _ a b

private theorem strict :
    noise H (K 0) (CubicGeometricCertificate.quartic J K W) maxFourth*
    testNorm H J T G < ((H:Int)*signal J K W G selection)^2 := by
  have qeq : CubicGeometricCertificate.quartic J K W=(Q:Int) := quartic_eq A B J
  have neq : testNorm H J T G=(testCost:Int) := norm_eq A B J
  rw [qeq,neq]
  have signal := signal_lower A B J maxOffset UnitGeometricScalar.power shift (by decide)
    (fun d hd => ⟨(UnitGeometricScalar.safe_of_le d hd).2.1,(UnitGeometricScalar.safe_of_le d hd).2.2.1⟩)
  change (lowSignal:Int)≤CubicGeometricCertificate.signal J K W G selection at signal
  have scaled := Int.mul_le_mul_of_nonneg_left signal (Int.natCast_nonneg H)
  exact Int.lt_of_lt_of_le numeric (square_mono _ _
    (Int.mul_nonneg (Int.natCast_nonneg H) (Int.natCast_nonneg lowSignal)) scaled)

/-- An unrestricted injective B₃ row cannot satisfy the unit cubic
deadline on all ranks from 64^8192+1 through 65^8192. No values or
numerical assumptions about the earlier ranks are needed. -/
theorem violation (image : Nat → Nat)
    (inj : ∀i j, K J<i → i≤K 0 → K J<j → j≤K 0 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,K J<i ∧ i≤K 0 ∧ image i=x)) :
    ∃i,K J<i ∧ i≤K 0 ∧ i^3<image i := by
  have limits (i j : Nat) (hj : j<J) (member : i∈members K j) : K J<i ∧ i≤K 0 := by
    obtain ⟨left,right⟩ := (RankIntervals.mem K j i).mp member
    have inside := K_down (j+1) J (by omega) (Nat.le_refl _)
    have outside := K_down 0 j (Nat.zero_le _) (by omega)
    omega
  have whole (i : Nat) (hi : i∈ranks K J) : K J<i ∧ i≤K 0 := by
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    exact limits i j (List.mem_range.mp hj) mem
  have isSite (x : Nat) (hx : x∈(ranks K J).map image) : ∃i,K J<i ∧ i≤K 0 ∧ image i=x := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    exact ⟨i,(whole i hi).1,(whole i hi).2,eq⟩
  have siteUnique : ListTripleBridge.Unique (fun x => x∈(ranks K J).map image) := by
    intro left right i j n m eq
    exact unique left right (fun x h => isSite x (i x h)) (fun x h => isSite x (j x h)) n m eq
  have forbidden := CubicGeometricCertificate.excludes H J top maxFourth K W T T G selection
    K_down G_up maximum fits
    (fun j hj k hk u hs => level_admissible A B J maxOffset shift
      (fun d hd => (UnitGeometricScalar.safe_of_le d hd).1) j k hj hk u hs)
    strict image (fun i hi j hj => inj i j (whole i hi).1 (whole i hi).2
      (whole j hj).1 (whole j hj).2) siteUnique
  apply Classical.byContradiction
  intro no
  apply forbidden
  intro j hj i hi
  obtain ⟨left,right⟩ := limits i j hj hi
  have cap : image i≤i^3 := by
    by_cases yes : image i≤i^3
    · exact yes
    · exact False.elim (no ⟨i,left,right,by omega⟩)
  have rank := (RankIntervals.mem K j i).mp hi
  have cubeCap := Nat.pow_le_pow_left rank.2 3
  change image i≤down A B J 12 j
  rw [←cube]
  exact Nat.le_trans cap cubeCap

/-- Explicit ordinary integer endpoints for the global unit deadline. -/
theorem endpoints : K J=64^8192 ∧ K 0=65^8192 := by decide +kernel

theorem explicit (image : Nat → Nat)
    (inj : ∀i j,64^8192<i → i≤65^8192 → 64^8192<j → j≤65^8192 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,64^8192<i ∧ i≤65^8192 ∧ image i=x)) :
    ∃i,64^8192<i ∧ i≤65^8192 ∧ i^3<image i := by
  simpa only [endpoints.1,endpoints.2] using violation image
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)

end Erdos41.FiniteUnitCubicHorizon
#print axioms Erdos41.FiniteUnitCubicHorizon.numeric
#print axioms Erdos41.FiniteUnitCubicHorizon.violation
#print axioms Erdos41.FiniteUnitCubicHorizon.explicit
