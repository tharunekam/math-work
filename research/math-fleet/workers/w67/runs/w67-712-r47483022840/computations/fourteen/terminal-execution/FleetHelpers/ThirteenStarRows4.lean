import FleetHelpers.DegreeStarTable

namespace FleetHelpers.DegreeStarTable.Thirteen

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem row12 : entry 13 12 = ([11,22,32,41,49,56,62,67,71,74,76,77],[10,20,29,37,44,50,55,59,62,64,65,75,84,92,99,105,110,114,117,119,120,129,137,144,150,155,159,162,164,165,173,180,186,191,195,198,200,201,208,214,219,223,226,228,229,235,240,244,247,249,250,255,259,262,264,265,269,272,274,275,278,280,281,283,284,285]) := by decide +kernel

end FleetHelpers.DegreeStarTable.Thirteen
