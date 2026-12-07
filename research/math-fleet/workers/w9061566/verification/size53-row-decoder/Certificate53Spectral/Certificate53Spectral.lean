import ConcreteSpectralCut
import ScalarGram00
import ScalarGram01
import ScalarGram02
import ScalarGram03
import ScalarGram04
import ScalarGram05
import ScalarGram06
import ScalarGram07
import ScalarGram08
import ScalarGram09
import ScalarGram10
import ScalarGram11
import ScalarGram12
import ScalarGram13
import ScalarGram14
import ScalarGram15
import ScalarGram16
import ScalarGram17
import ScalarGram18
import ScalarGram19
import ScalarGram20
import ScalarGram21
import ScalarGram22
import ScalarGram23

open Finset AdditiveCombinatorics

namespace Erdos28.SpectralTable.Certificate53

inductive TableIndex where
  | table0 | table1 | table2 | table3 | table4 | table5 | table6 | table7 | table8 | table9 | table10 | table11 | table12 | table13 | table14 | table15 | table16 | table17 | table18 | table19 | table20 | table21 | table22 | table23
  deriving DecidableEq

def table : TableIndex → Data
  | .table0 => ScalarGram00.data
  | .table1 => ScalarGram01.data
  | .table2 => ScalarGram02.data
  | .table3 => ScalarGram03.data
  | .table4 => ScalarGram04.data
  | .table5 => ScalarGram05.data
  | .table6 => ScalarGram06.data
  | .table7 => ScalarGram07.data
  | .table8 => ScalarGram08.data
  | .table9 => ScalarGram09.data
  | .table10 => ScalarGram10.data
  | .table11 => ScalarGram11.data
  | .table12 => ScalarGram12.data
  | .table13 => ScalarGram13.data
  | .table14 => ScalarGram14.data
  | .table15 => ScalarGram15.data
  | .table16 => ScalarGram16.data
  | .table17 => ScalarGram17.data
  | .table18 => ScalarGram18.data
  | .table19 => ScalarGram19.data
  | .table20 => ScalarGram20.data
  | .table21 => ScalarGram21.data
  | .table22 => ScalarGram22.data
  | .table23 => ScalarGram23.data

def center : TableIndex → ℤ
  | .table0 => 12830304
  | .table1 => -2968749
  | .table2 => 12679831
  | .table3 => 17552880
  | .table4 => -13027676
  | .table5 => 11368528
  | .table6 => -28781829
  | .table7 => 6917905
  | .table8 => -15606437
  | .table9 => 17186931
  | .table10 => 7189760
  | .table11 => 7899401
  | .table12 => -17582999
  | .table13 => 15198327
  | .table14 => -7511127
  | .table15 => -14100459
  | .table16 => 16377498
  | .table17 => -21060319
  | .table18 => -3262409
  | .table19 => 10077242
  | .table20 => 5785075
  | .table21 => -14230047
  | .table22 => 20021166
  | .table23 => -13275453

private theorem triangle (k : TableIndex) (a b : ℕ) (ha : a < 329) (hb : b ≤ a) :
    2*(table k).feature a*(table k).feature b ≤
      (table k).sumWeight (a+b) + (table k).diffWeight (a-b) + (table k).slack := by
  cases k with
  | table0 => exact ScalarGram00.pairs a b ha hb
  | table1 => exact ScalarGram01.pairs a b ha hb
  | table2 => exact ScalarGram02.pairs a b ha hb
  | table3 => exact ScalarGram03.pairs a b ha hb
  | table4 => exact ScalarGram04.pairs a b ha hb
  | table5 => exact ScalarGram05.pairs a b ha hb
  | table6 => exact ScalarGram06.pairs a b ha hb
  | table7 => exact ScalarGram07.pairs a b ha hb
  | table8 => exact ScalarGram08.pairs a b ha hb
  | table9 => exact ScalarGram09.pairs a b ha hb
  | table10 => exact ScalarGram10.pairs a b ha hb
  | table11 => exact ScalarGram11.pairs a b ha hb
  | table12 => exact ScalarGram12.pairs a b ha hb
  | table13 => exact ScalarGram13.pairs a b ha hb
  | table14 => exact ScalarGram14.pairs a b ha hb
  | table15 => exact ScalarGram15.pairs a b ha hb
  | table16 => exact ScalarGram16.pairs a b ha hb
  | table17 => exact ScalarGram17.pairs a b ha hb
  | table18 => exact ScalarGram18.pairs a b ha hb
  | table19 => exact ScalarGram19.pairs a b ha hb
  | table20 => exact ScalarGram20.pairs a b ha hb
  | table21 => exact ScalarGram21.pairs a b ha hb
  | table22 => exact ScalarGram22.pairs a b ha hb
  | table23 => exact ScalarGram23.pairs a b ha hb

/-- Every one of the 24 spectral rows in the size-53 certificate holds for
the actual representation histograms, with its audited integer center. -/
theorem spectral_rows (k : TableIndex) (T : Finset ℕ) (bounded : ∀ a ∈ T, a ≤ 328) :
    -(∑ s ∈ Finset.Iic 656, (table k).sumWeight s*(sumRep (T : Set ℕ) s:ℤ)) -
      2*(∑ h ∈ Finset.Icc 1 328, (table k).diffWeight h*
        (Erdos28.FinsetCollision.differenceRep T (h:ℤ):ℤ)) +
      4*(center k)*(∑ a ∈ T, (table k).feature a) ≤
      (table k).diffWeight 0*(T.card:ℤ)+2*(center k)^2+(table k).slack*(T.card:ℤ)^2 :=
  (table k).cut (triangle k) T bounded (center k)

end Erdos28.SpectralTable.Certificate53

#print axioms Erdos28.SpectralTable.Certificate53.spectral_rows
