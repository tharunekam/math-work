module

prelude
public import FiniteOffsetDiagonals
public import GeometricBinPowers

@[expose] public section
namespace Erdos41.GeometricBinLedger
open IntegerHistogram FiniteWindowDuality WindowOverlapCapacity WindowEnergyExpansion
open FiniteRankWeightTest FiniteTestHistogram RankIntervals CubicGeometricCertificate
open GeometricBinPowers

theorem cast_mul (x y : Nat) : ((x*y:Nat):Int)=(x:Int)*(y:Int) := rfl

theorem cast_add (x y : Nat) : ((x+y:Nat):Int)=(x:Int)+(y:Int) := rfl

theorem cast_pow (x n : Nat) : ((x^n:Nat):Int)=(x:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Int.pow_succ,cast_mul,ih]

theorem cast_total {α : Type} (xs : List α) (f : α → Nat) :
    total (fun x => (f x:Int)) xs = (((xs.map f).sum:Nat):Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,cast_add,ih]

private theorem append {α : Type} (xs ys : List α) (f : α → Int) :
    total f (xs++ys)=total f xs+total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,ih]; omega

/-- The complete rank quartic sum is a scalar times the number of bins. -/
theorem quartic_eq (A B J : Nat) :
    CubicGeometricCertificate.quartic J (down A B J 4) (up A B J 1) =
      ((J*((A^4-B^4)*monomial A B (4*(J-1)) (4*J)):Nat):Int) := by
  unfold CubicGeometricCertificate.quartic
  have each (j : Nat) (hj : j∈List.range J) :
      binWidth (down A B J 4) j*(up A B J 1 j:Int)^4 =
      (((A^4-B^4)*monomial A B (4*(J-1)) (4*J):Nat):Int) := by
    unfold binWidth
    rw [←cast_pow,←cast_mul,GeometricBinPowers.quartic A B J j (List.mem_range.mp hj)]
  rw [total_congr _ _ _ each,const_total,List.length_range]
  simp only [cast_mul]

/-- The exact squared histogram cost, including the lowest interval of
width twice the smoothing length. -/
theorem norm_eq (A B J : Nat) :
    testNorm (down A B J 12 J) J (down A B J 12) (up A B J 6) =
    ((J*((A^12-B^12)*monomial A B (12*(J-1)) (12*J))+
      2*monomial A B (12*J) (12*J):Nat):Int) := by
  let T := down A B J 12
  let G := up A B J 6
  let H := T J
  let F (j : Nat) : Int := (width (cell T G H J j):Int)*(G j:Int)^2
  have low (j : Nat) (hj : j<J) : width (cell T G H J j)=T j-T (j+1) := by
    unfold FiniteTestHistogram.width cell
    simp only [if_neg (by omega : j≠J)]
    omega
  have floorWidth : width (cell T G H J J)=2*T J := by
    unfold FiniteTestHistogram.width cell H
    simp only [if_true]
    omega
  have each (j : Nat) (hj : j∈List.range J) : F j =
      (((A^12-B^12)*monomial A B (12*(J-1)) (12*J):Nat):Int) := by
    unfold F
    rw [low j (List.mem_range.mp hj),←cast_pow,←cast_mul]
    exact congrArg Int.ofNat (testSquare A B J j (List.mem_range.mp hj))
  have last : F J=((2*monomial A B (12*J) (12*J):Nat):Int) := by
    unfold F
    rw [floorWidth,←cast_pow,←cast_mul]
    exact congrArg Int.ofNat (plateau A B J)
  unfold testNorm cells
  rw [total_map]
  change total F (List.range (J+1))=_
  rw [List.range_succ,append,total_congr _ _ _ each,const_total,List.length_range]
  simp only [total,Int.add_zero,last,cast_add,cast_mul]

def diagonalTerm (A B J E : Nat) (s : Nat → Nat) (d : Nat) : Nat :=
  let x := 4*d+6*s d
  let y := 2*d+6*s d
  FiniteOffsetDiagonals.orientations d*(J-d-s d)*(B^x*A^(E-x)+B^y*A^(E-y))

def diagonalSum (A B J M E : Nat) (s : Nat → Nat) : Nat :=
  ((List.range (M+1)).map (diagonalTerm A B J E s)).sum

/-- Evaluate every retained ordered bin pair, then sum the diagonal counts
without expanding the J-by-J table. -/
theorem signal_lower (A B J M E : Nat) (s : Nat → Nat) (budget : E≤8*J-8)
    (terms : ∀d≤M,4*d+6*s d≤E ∧ 2*d+6*s d≤E) :
    ((((A^4-B^4)^2*monomial A B (8*J-8-E) (8*J))*diagonalSum A B J M E s:Nat):Int) ≤
    signal J (down A B J 4) (up A B J 1) (up A B J 6) (geometricLevel J s M) := by
  let K := down A B J 4
  let W := up A B J 1
  let G := up A B J 6
  let levelAt := geometricLevel J s M
  let unit := (A^4-B^4)^2*monomial A B (8*J-8-E) (8*J)
  let part (d : Nat) := B^(4*d+6*s d)*A^(E-(4*d+6*s d))+
    B^(2*d+6*s d)*A^(E-(2*d+6*s d))
  let F (p : Nat × Nat) := binWidth K p.1*binWidth K p.2*
    (((W p.1:Int)^2+(W p.2:Int)^2)*(entry G levelAt p.1 p.2:Int))
  have positive (p : Nat × Nat) : 0≤F p := by
    apply Int.mul_nonneg
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · exact Int.mul_nonneg (Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)) (Int.natCast_nonneg _)
  have value (d j : Nat) (dm : d≤M) (left : s d≤j) (right : j+d<J) :
      F (j,j+d)=((unit*part d:Nat):Int) ∧ F (j+d,j)=((unit*part d:Nat):Int) := by
    have fw : entry G levelAt j (j+d)=G (j-s d) := by
      change (match geometricLevel J s M j (j+d) with | none => 0 | some u => G u)=G (j-s d)
      rw [level_forward J M j d s dm left]
    have bw : entry G levelAt (j+d) j=G (j-s d) := by
      change (match geometricLevel J s M (j+d) j with | none => 0 | some u => G u)=G (j-s d)
      rw [level_backward J M j d s dm left]
    have id := diagonal A B J j d (s d) left right
    obtain ⟨x,y⟩ := terms d dm
    rw [scaled A B J E _ x budget,scaled A B J E _ y budget,←Nat.mul_add] at id
    have natural :
        ((K j-K (j+1))*(K (j+d)-K (j+d+1))*((W j^2+W (j+d)^2)*G (j-s d)))=unit*part d := by
      unfold unit part
      simpa only [Nat.mul_assoc] using id
    have common : F (j,j+d)=((unit*part d:Nat):Int) := by
      change binWidth K j*binWidth K (j+d)*
        (((W j:Int)^2+(W (j+d):Int)^2)*(entry G levelAt j (j+d):Int))=_
      rw [fw]
      unfold binWidth
      have casted := congrArg (fun x : Nat => (x:Int)) natural
      simpa only [cast_pow,cast_add,cast_mul] using casted
    refine ⟨common,?_⟩
    rw [←common]
    change binWidth K (j+d)*binWidth K j*
      (((W (j+d):Int)^2+(W j:Int)^2)*(entry G levelAt (j+d) j:Int)) =
      binWidth K j*binWidth K (j+d)*
      (((W j:Int)^2+(W (j+d):Int)^2)*(entry G levelAt j (j+d):Int))
    rw [bw,fw]
    ac_rfl
  have h := FiniteOffsetDiagonals.lower J M s F (fun d => ((unit*part d:Nat):Int))
    (fun p _ => positive p) (by
      intro v hv
      obtain ⟨d,r,z⟩ := v
      obtain ⟨dm,_,hz⟩ := (FiniteOffsetDiagonals.in_indices J M s (d,r,z)).mp hv
      change z<J-d-s d at hz
      change d≤M at dm
      have w := value d (s d+z) dm (by omega) (by omega)
      by_cases direction : r=0
      · simpa only [FiniteOffsetDiagonals.atPair,direction,if_true,w.1] using Int.le_refl ((unit*part d:Nat):Int)
      · simpa only [FiniteOffsetDiagonals.atPair,direction,if_false,w.2] using Int.le_refl ((unit*part d:Nat):Int))
  have eq (d : Nat) :
      ((FiniteOffsetDiagonals.orientations d*(J-d-s d):Nat):Int)*((unit*part d:Nat):Int) =
      (unit:Int)*(diagonalTerm A B J E s d:Int) := by
    unfold diagonalTerm part
    simp only [cast_mul]
    ac_rfl
  simp only [eq] at h
  rw [FiniteWindowDuality.total_left,cast_total] at h
  change ((unit*diagonalSum A B J M E s:Nat):Int)≤total F _
  rw [cast_mul]
  exact h

end Erdos41.GeometricBinLedger
#print axioms Erdos41.GeometricBinLedger.quartic_eq
#print axioms Erdos41.GeometricBinLedger.norm_eq
#print axioms Erdos41.GeometricBinLedger.signal_lower
