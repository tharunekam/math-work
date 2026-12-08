import ThreeSpokeLongCheck
namespace Erdos132.ThreeSpokeLongExclusion
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem row0 : longRow 0=true := by decide
#print axioms row0
theorem row1 : longRow 1=true := by decide
#print axioms row1
theorem row2 : longRow 2=true := by decide
#print axioms row2
theorem row3 : longRow 3=true := by decide
#print axioms row3
theorem row4 : longRow 4=true := by decide
#print axioms row4
theorem row5 : longRow 5=true := by decide
#print axioms row5
theorem row6 : longRow 6=true := by decide
#print axioms row6
theorem row7 : longRow 7=true := by decide
#print axioms row7
theorem row8 : longRow 8=true := by decide
#print axioms row8
theorem row9 : longRow 9=true := by decide
#print axioms row9
theorem row10 : longRow 10=true := by decide
#print axioms row10
theorem row11 : longRow 11=true := by decide
#print axioms row11
theorem row12 : longRow 12=true := by decide
#print axioms row12
theorem row13 : longRow 13=true := by decide
#print axioms row13
theorem row14 : longRow 14=true := by decide
#print axioms row14
theorem row15 : longRow 15=true := by decide
#print axioms row15
theorem row16 : longRow 16=true := by decide
#print axioms row16
theorem row17 : longRow 17=true := by decide
#print axioms row17
theorem row18 : longRow 18=true := by decide
#print axioms row18
theorem row19 : longRow 19=true := by decide
#print axioms row19
theorem row20 : longRow 20=true := by decide
#print axioms row20
theorem row21 : longRow 21=true := by decide
#print axioms row21
theorem row22 : longRow 22=true := by decide
#print axioms row22
theorem row23 : longRow 23=true := by decide
#print axioms row23
theorem row24 : longRow 24=true := by decide
#print axioms row24
theorem row25 : longRow 25=true := by decide
#print axioms row25
theorem row26 : longRow 26=true := by decide
#print axioms row26

theorem certified {i : ℕ} (hi : i<27) : longRow i=true := by
  interval_cases i <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11 | exact row12 | exact row13 | exact row14 | exact row15 | exact row16 | exact row17 | exact row18 | exact row19 | exact row20 | exact row21 | exact row22 | exact row23 | exact row24 | exact row25 | exact row26
#print axioms certified
end Erdos132.ThreeSpokeLongExclusion
