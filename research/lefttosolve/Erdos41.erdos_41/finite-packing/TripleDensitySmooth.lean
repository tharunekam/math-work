module
prelude
public import Init

@[expose] public section
namespace Erdos41.TripleDensitySmooth

/-- Per-interval ordinate lower bounds, in thousandths, for the area
of x³+y³≤1 on the positive unit square. -/
def ordinates : List Nat := [999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,999,998,998,998,998,998,998,998,998,998,998,997,997,997,997,997,997,997,996,996,996,996,996,995,995,995,995,995,994,994,994,993,993,993,993,992,992,992,991,991,991,990,990,990,989,989,988,988,988,987,987,986,986,985,985,984,984,983,983,982,982,981,980,980,979,979,978,977,977,976,975,975,974,973,972,972,971,970,969,968,967,967,966,965,964,963,962,961,960,959,958,957,956,955,954,953,952,950,949,948,947,946,944,943,942,940,939,938,936,935,933,932,930,929,927,926,924,923,921,919,918,916,914,912,910,909,907,905,903,901,899,897,895,893,890,888,886,884,881,879,877,874,872,869,867,864,862,859,856,853,851,848,845,842,839,836,833,829,826,823,819,816,812,809,805,802,798,794,790,786,782,778,773,769,765,760,755,751,746,741,736,731,725,720,714,709,703,697,691,684,678,671,664,657,650,642,634,626,618,609,600,591,581,571,560,549,537,525,511,497,482,466,449,430,409,385,358,326,285,226,0]
def areaCheck : Bool := (List.range 256).all fun j =>
  let y:=ordinates[j]?.getD 0
  decide (256^3*y^3+1000^3*(j+1)^3≤256^3*1000^3)

theorem area : ordinates.length=256 ∧ areaCheck=true ∧
    22*256*1000<25*ordinates.sum := by decide +kernel

/-- Lower Riemann-series terms for the integral of 3t/(1−t³) up to
the cube root of 72/77. The basis 191/200 bounds the square of this endpoint. -/
def term (k : Nat) : Nat := 1000000*573*72^k/(200*77^k*(3*k+2))

theorem integral : 191^3*77^2<200^3*72^2 ∧
    ((List.range 128).map term).sum=3448743 ∧
    86*1000000<25*3448743 := by decide +kernel

/-- The certified excess in signed mass yields a deficit larger than
one over 110000 in the final distinct triple-sum density. -/
theorem final_margin :
    (110000*7*22*(2*22*86*7-4*9*25^2)) >
      2*25*9*33*114*9*25^2*7 := by decide +kernel

end Erdos41.TripleDensitySmooth
#print axioms Erdos41.TripleDensitySmooth.area
#print axioms Erdos41.TripleDensitySmooth.integral
#print axioms Erdos41.TripleDensitySmooth.final_margin
