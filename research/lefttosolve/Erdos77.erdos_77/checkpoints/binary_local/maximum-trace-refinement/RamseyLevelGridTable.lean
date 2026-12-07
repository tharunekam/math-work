prelude
import RamseyLevelGridCore

namespace Erdos77LevelGrid

set_option exponentiation.threshold 4096
set_option maxRecDepth 30000

theorem param_3 : Certificate 3 18 5 265 := by
  constructor <;> decide

theorem param_4 : Certificate 4 25 8 88 := by
  constructor <;> decide

theorem param_5 : Certificate 5 11 4 98 := by
  constructor <;> decide

theorem param_6 : Certificate 6 5 2 52 := by
  constructor <;> decide

theorem param_7 : Certificate 7 7 3 20 := by
  constructor <;> decide

theorem param_8 : Certificate 8 13 6 26 := by
  constructor <;> decide

theorem param_9 : Certificate 9 41 20 21 := by
  constructor <;> decide

theorem param_10 : Certificate 10 2 1 7 := by
  constructor <;> decide

theorem param_12 : Certificate 12 9 5 23 := by
  constructor <;> decide

theorem param_16 : Certificate 16 13 8 12 := by
  constructor <;> decide

theorem param_20 : Certificate 20 3 2 23 := by
  constructor <;> decide

theorem param_24 : Certificate 24 10 7 14 := by
  constructor <;> decide

end Erdos77LevelGrid

#print axioms Erdos77LevelGrid.param_3
#print axioms Erdos77LevelGrid.param_4
#print axioms Erdos77LevelGrid.param_5
#print axioms Erdos77LevelGrid.param_6
#print axioms Erdos77LevelGrid.param_7
#print axioms Erdos77LevelGrid.param_8
#print axioms Erdos77LevelGrid.param_9
#print axioms Erdos77LevelGrid.param_10
#print axioms Erdos77LevelGrid.param_12
#print axioms Erdos77LevelGrid.param_16
#print axioms Erdos77LevelGrid.param_20
#print axioms Erdos77LevelGrid.param_24
