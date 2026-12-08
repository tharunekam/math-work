import SpentAll
import ZeroPhysicalEdge
import MixedFourEdge
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)
open PentominoSpent (mark accepts depths)

theorem ordinary_mark {n p q i j : Nat} (large : 30≤n) (zero : n%6=0)
    (pv : p<4) (qv : q<4) (lo : 15≤i) (hi : i<n-15) (jb : j<15)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : ∀ x<15,∀ y<15,defect (n:=n) F (x,y) ↔ pattern p x y)
    (B : ∀ x<15,∀ y<15,defect (n:=n) F (n-1-x,y) ↔ pattern q x y)
    (only : ∀ x,15≤x→x<n-15→∀ y<15,defect (n:=n) F (x,y) ↔ x=i ∧ y=j) :
    accepts p q (i%6) j=true := by
  let d := depths p q
  have db : d≤15 := by dsimp [d,depths]; split <;> decide
  have real (t x y : Nat) (tb : t<4) : pattern t x y ↔ (x,y)∈PentominoZeroEdge.catalogue (576+t) := by
    have no : ¬576+t<576 := by omega
    have sub : 576+t-576=t := by omega
    simpa only [PentominoZeroEdge.catalogue,no,if_false,sub] using (pair_pattern tb x y).symm
  let changeRow := fun k=>if k=i then mark d j else PentominoZeroEdge.row d (576+p) k
  have seam (x : Nat) (eq : x=i+1 ∨ x=i+2) (y : Nat) (hy : y<d) : ¬defect (n:=n) F (x,y) := by
    by_cases middle : x<n-15
    · intro h
      have loc := (only x (by rcases eq with h|h <;> omega) middle y (by omega)).mp h
      rcases eq with h|h <;> omega
    · have farPos : n-1-x<15 ∧ 4≤n-1-x ∧ n-1-(n-1-x)=x := by rcases eq with h|h <;> omega
      have h := B (n-1-x) farPos.1 y (by omega)
      rw [farPos.2.2] at h
      exact fun hit=>pattern_outside farPos.2.1 (h.mp hit)
  obtain ⟨L,R,lz,rz,walk,back,join⟩ := paired_physical_walks (d:=d) (k:=i+1) (f:=n-i-3)
    (by omega) (by omega) pack changeRow (PentominoZeroEdge.row d (576+q)) (by
      intro x hx
      by_cases same : x=i
      · subst x
        simp only [changeRow,if_pos rfl]
        apply mask_of_pattern _ (by
          unfold mark
          split
          · exact Nat.pow_lt_pow_right (by decide) (by assumption)
          · exact Nat.two_pow_pos _)
        intro y hy
        rw [only i lo hi y (by omega)]
        by_cases inside : j<d
        · simp [mark,inside,Nat.testBit_two_pow,eq_comm]
        · have ne : y≠j := by omega
          simp [mark,inside,ne]
      · simp only [changeRow,if_neg same]
        apply PentominoZeroEdge.same_mask
        intro y hy
        by_cases near : x<15
        · simpa [near] using (A x near y (by omega)).trans (real p x y pv)
        · have clear : ¬defect (n:=n) F (x,y) := fun h=>same ((only x (by omega) (by omega) y (by omega)).mp h).1
          simp [near,clear]) (by
      intro x hx
      apply PentominoZeroEdge.same_mask
      intro y hy
      by_cases endEarly : x<15
      · simpa only [endEarly,true_and] using (B x endEarly y (by omega)).trans (real q x y qv)
      · have limits : 15≤n-1-x ∧ n-1-x<n-15 ∧ n-1-x≠i := by omega
        have clear : ¬defect (n:=n) F (n-1-x,y) :=
          fun h=>limits.2.2 ((only _ limits.1 limits.2.1 y (by omega)).mp h).1
        change defect (n:=n) F (n-1-x,y) ↔ x<15 ∧ _
        simp [clear,endEarly]) (by
      intro x which y hy
      exact seam x (by rcases which with eq|eq <;> omega) y hy)
  apply PentominoSpent.tag_of_walks zero lo hi jb (PentominoSpent.cycles pv qv)
    (accepts p q) (PentominoSpent.checked ⟨p,pv⟩ ⟨q,qv⟩) L R lz rz _ _ back join
  · intro k hk
    simpa [changeRow,show k≠i by omega] using walk k (by omega)
  · simpa [changeRow] using walk i (by omega)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.ordinary_mark
