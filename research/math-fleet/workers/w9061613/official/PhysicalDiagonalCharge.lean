import DiagonalHoleList
import OfficialBalance
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

private theorem col_period (u : Nat) (p : Cell) :
    col u (pointResidues p)=A214294.Signed.col u p := by
  obtain ⟨x,y⟩ := p
  simp only [pointResidues,col,sign,A214294.Signed.col,A214294.Signed.sign]
  have a : x%6%2=x%2 := by omega
  have b : y%6%3=y%3 := by omega
  rw [a,b]

private theorem row_period (u : Nat) (p : Cell) :
    rowCharge u (pointResidues p)=A214294.Signed.row u p := by
  obtain ⟨x,y⟩ := p
  simp only [pointResidues,rowCharge,sign,A214294.Signed.row,A214294.Signed.sign]
  have a : x%6%3=x%3 := by omega
  have b : y%6%2=y%2 := by omega
  rw [a,b]

/-- This identity applies to any enumeration of all physical holes. In particular,
even sides have zero signed differences and odd sides have the usual four board differences. -/
def physicalBoard (r : Nat) :=
  if r%2=1 then board r else ((0:Int),0,0,0)

theorem signature_of_holes {n : Nat} {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (L : List Cell) (unique : L.Nodup) (allHoles : L.toFinset=BoardHoles n F) :
    signature (L.map pointResidues)=physicalBoard (n%6) := by
  have column (u : Nat) : weight (col u) (L.map pointResidues)=(BoardHoles n F).sum (A214294.Signed.col u) := by
    rw [←allHoles,List.sum_toFinset _ unique]
    simp [weight,List.map_map,Function.comp_def,col_period]
  have line (u : Nat) : weight (rowCharge u) (L.map pointResidues)=(BoardHoles n F).sum (A214294.Signed.row u) := by
    rw [←allHoles,List.sum_toFinset _ unique]
    simp [weight,List.map_map,Function.comp_def,row_period]
  have h₁ := A214294.Signed.official_hole_balance pack 0 1 (by decide) (by decide)
  have h₂ := A214294.Signed.official_hole_balance pack 0 2 (by decide) (by decide)
  change (BoardHoles n F).sum _ - (BoardHoles n F).sum _ = _ ∧
    (BoardHoles n F).sum _ - (BoardHoles n F).sum _ = _ at h₁ h₂
  have parity : n%6%2=n%2 := by omega
  have phase : n%6%3=n%3 := by omega
  by_cases odd : n%2=1
  · have e (k : Nat) : A214294.Signed.excess n k=(if k<(n%6)%3 then (1:Int) else 0) := by
      simp [A214294.Signed.excess,odd,phase]
    unfold signature physicalBoard
    simp only [parity,odd,if_true,board,column,line,←e]
    exact Prod.ext h₁.1 (Prod.ext h₂.1 (Prod.ext h₁.2 h₂.2))
  · have e (k : Nat) : A214294.Signed.excess n k=0 := by simp [A214294.Signed.excess,odd]
    simp only [e,sub_self] at h₁ h₂
    simp only [signature,physicalBoard,parity,odd,if_false,column,line]
    exact Prod.ext h₁.1 (Prod.ext h₂.1 (Prod.ext h₁.2 h₂.2))

theorem physical_signature {n a b c t : Nat} (large : 30≤n) (odd : n%2=1)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (av : a<576) (bv : b<4) (cv : c<4) (tv : t<576)
    (nodup : (physicalFour n a b c t).Nodup)
    (allHoles : (physicalFour n a b c t).toFinset=BoardHoles n F) :
    signature (four (n%6) a b c t)=board (n%6) := by
  have h := signature_of_holes pack (physicalFour n a b c t) nodup allHoles
  rw [reduce_four large av bv cv tv] at h
  have phase : n%6%2=1 := by omega
  simpa [physicalBoard,phase] using h

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.signature_of_holes
#print axioms PentominoPhysicalZones.physical_signature
