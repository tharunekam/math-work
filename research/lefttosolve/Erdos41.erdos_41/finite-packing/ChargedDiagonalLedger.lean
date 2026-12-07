module

prelude
public import GeometricPairCoefficients

@[expose] public section
namespace Erdos41.ChargedDiagonalLedger
open IntegerHistogram FiniteWindowDuality WindowEnergyExpansion GeometricBinPowers GeometricBinLedger
open CubicGeometricCertificate (binWidth entry)
open GeometricPairCoefficients (Coefficients pair symmetric forward)

private theorem same {A B i j k l : Nat} (u : i=k) (v : j=l) :
    monomial A B i j=monomial A B k l := by cases u; cases v; rfl

theorem diagonal (A B J j d s X Y : Nat) (safe : s≤j) (inside : j+d<J) :
    (down A B J 4 j-down A B J 4 (j+1))*
      (down A B J 4 (j+d)-down A B J 4 (j+d+1))*
      ((X*(up A B J 1 j)^2+Y*(up A B J 1 (j+d))^2)*up A B J 6 (j-s)) =
    (A^4-B^4)^2*
      (X*monomial A B (8*J-8-(4*d+6*s)) (8*J+(4*d+6*s))+
        Y*monomial A B (8*J-8-(2*d+6*s)) (8*J+(2*d+6*s))) := by
  rw [width A B J 4 j (by omega),width A B J 4 (j+d) inside]
  let x := monomial A B (4*(J-(j+1))) (4*j)
  let y := monomial A B (4*(J-(j+d+1))) (4*(j+d))
  let v := up A B J 1 j
  let w := up A B J 1 (j+d)
  let g := up A B J 6 (j-s)
  have first : x*y*v^2*g = monomial A B (8*J-8-(4*d+6*s)) (8*J+(4*d+6*s)) := by
    unfold x y v g up
    rw [power,product,product,product]
    apply same <;> omega
  have second : x*y*w^2*g = monomial A B (8*J-8-(2*d+6*s)) (8*J+(2*d+6*s)) := by
    unfold x y w g up
    rw [power,product,product,product]
    apply same <;> omega
  rw [←first,←second]
  change ((A^4-B^4)*x)*((A^4-B^4)*y)*((X*v^2+Y*w^2)*g)=_
  grind

def diagonalTerm (A B J E : Nat) (s : Nat → Nat) (c : Coefficients) (d : Nat) : Nat :=
  let x := 4*d+6*s d
  let y := 2*d+6*s d
  FiniteOffsetDiagonals.orientations d*(J-d-s d)*((c d).1*(B^x*A^(E-x))+(c d).2*(B^y*A^(E-y)))

def diagonalSum (A B J M E : Nat) (s : Nat → Nat) (c : Coefficients) : Nat :=
  ((List.range (M+1)).map (diagonalTerm A B J E s c)).sum

/-- Evaluate every retained ordered bin pair, then sum the diagonal counts
without expanding the J-by-J table. -/
theorem signal_lower (A B J M E : Nat) (s : Nat → Nat) (c : Coefficients) (budget : E≤8*J-8)
    (terms : ∀d≤M,4*d+6*s d≤E ∧ 2*d+6*s d≤E) :
    ((((A^4-B^4)^2*monomial A B (8*J-8-E) (8*J))*diagonalSum A B J M E s c:Nat):Int) ≤
    ChargedGeometricCertificate.signal J (down A B J 4) (pair M (up A B J 1) c) (up A B J 6) (geometricLevel J s M) := by
  let K := down A B J 4
  let W := up A B J 1
  let G := up A B J 6
  let levelAt := geometricLevel J s M
  let unit := (A^4-B^4)^2*monomial A B (8*J-8-E) (8*J)
  let part (d : Nat) := (c d).1*(B^(4*d+6*s d)*A^(E-(4*d+6*s d)))+
    (c d).2*(B^(2*d+6*s d)*A^(E-(2*d+6*s d)))
  let F (p : Nat × Nat) := binWidth K p.1*binWidth K p.2*
    ((pair M W c p.1 p.2:Int)*(entry G levelAt p.1 p.2:Int))
  have positive (p : Nat × Nat) : 0≤F p := by
    apply Int.mul_nonneg
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have value (d j : Nat) (dm : d≤M) (left : s d≤j) (right : j+d<J) :
      F (j,j+d)=((unit*part d:Nat):Int) ∧ F (j+d,j)=((unit*part d:Nat):Int) := by
    have fw : entry G levelAt j (j+d)=G (j-s d) := by
      change (match geometricLevel J s M j (j+d) with | none => 0 | some u => G u)=G (j-s d)
      rw [level_forward J M j d s dm left]
    have bw : entry G levelAt (j+d) j=G (j-s d) := by
      change (match geometricLevel J s M (j+d) j with | none => 0 | some u => G u)=G (j-s d)
      rw [level_backward J M j d s dm left]
    have id := diagonal A B J j d (s d) (c d).1 (c d).2 left right
    obtain ⟨x,y⟩ := terms d dm
    rw [scaled A B J E _ x budget,scaled A B J E _ y budget] at id
    have natural :
        ((K j-K (j+1))*(K (j+d)-K (j+d+1))*(((c d).1*W j^2+(c d).2*W (j+d)^2)*G (j-s d)))=unit*part d := by
      unfold unit part
      calc
        _ = _ := id
        _ = _ := by grind
    have common : F (j,j+d)=((unit*part d:Nat):Int) := by
      change binWidth K j*binWidth K (j+d)*
        ((pair M W c j (j+d):Int)*(entry G levelAt j (j+d):Int))=_
      rw [fw,forward M W c j d dm]
      unfold binWidth
      simpa only [cast_pow,cast_add,cast_mul] using congrArg (fun z : Nat => (z : Int)) natural
    refine ⟨common,?_⟩
    rw [←common]
    change binWidth K (j+d)*binWidth K j*
      ((pair M W c (j+d) j:Int)*(entry G levelAt (j+d) j:Int)) =
      binWidth K j*binWidth K (j+d)*
      ((pair M W c j (j+d):Int)*(entry G levelAt j (j+d):Int))
    rw [bw,fw,symmetric M W c (j+d) j]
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
      (unit:Int)*(diagonalTerm A B J E s c d:Int) := by
    unfold diagonalTerm part
    simp only [cast_mul]
    ac_rfl
  simp only [eq] at h
  rw [FiniteWindowDuality.total_left,cast_total] at h
  change ((unit*diagonalSum A B J M E s c:Nat):Int)≤total F _
  rw [cast_mul]
  exact h

end Erdos41.ChargedDiagonalLedger
#print axioms Erdos41.ChargedDiagonalLedger.diagonal
#print axioms Erdos41.ChargedDiagonalLedger.signal_lower
