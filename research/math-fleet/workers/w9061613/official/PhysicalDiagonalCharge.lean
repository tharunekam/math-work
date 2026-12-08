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

theorem physical_signature {n a b c t : Nat} (large : 30≤n) (odd : n%2=1)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (av : a<576) (bv : b<4) (cv : c<4) (tv : t<576)
    (nodup : (physicalFour n a b c t).Nodup)
    (allHoles : (physicalFour n a b c t).toFinset=BoardHoles n F) :
    signature (four (n%6) a b c t)=board (n%6) := by
  let L := physicalFour n a b c t
  have reduction : L.map pointResidues=four (n%6) a b c t := reduce_four large av bv cv tv
  have column (u : Nat) : weight (col u) (four (n%6) a b c t)=(BoardHoles n F).sum (A214294.Signed.col u) := by
    rw [←reduction,←allHoles,List.sum_toFinset _ nodup]
    simp [weight,List.map_map,Function.comp_def,col_period,L]
  have line (u : Nat) : weight (rowCharge u) (four (n%6) a b c t)=(BoardHoles n F).sum (A214294.Signed.row u) := by
    rw [←reduction,←allHoles,List.sum_toFinset _ nodup]
    simp [weight,List.map_map,Function.comp_def,row_period,L]
  have ec (k : Nat) : A214294.Signed.excess n k = (if k<(n%6)%3 then (1:Int) else 0) := by
    have m : n%6%3=n%3 := by omega
    simp [A214294.Signed.excess,odd,m]
  have h₁ := A214294.Signed.official_hole_balance pack 0 1 (by decide) (by decide)
  have h₂ := A214294.Signed.official_hole_balance pack 0 2 (by decide) (by decide)
  change (BoardHoles n F).sum _ - (BoardHoles n F).sum _ = _ ∧
    (BoardHoles n F).sum _ - (BoardHoles n F).sum _ = _ at h₁ h₂
  unfold signature board
  simp only [column,line,←ec]
  exact Prod.ext h₁.1 (Prod.ext h₂.1 (Prod.ext h₁.2 h₂.2))

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.physical_signature
