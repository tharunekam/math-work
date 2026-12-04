import W19FiveCutIndex
import W19FiveCutBatch2
namespace W19FiveCutPart2
open W19PhysicalRecordTable W19SmallTableLookup W19ExactWord
open W19FiveCutIndex W19TableEnumeration
def rows : List Table := [[[2],[3]],[[2],[2,1]],[[2],[2],[1]],[[2],[1,2]],[[2],[1,1,1]],[[2],[1,1],[1]],[[2],[1],[2]],[[2],[1],[1,1]],[[2],[1],[1],[1]]]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row0 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[3]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row1 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[2,1]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row2 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[2],[1]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row3 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1,2]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row4 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1,1,1]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row5 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1,1],[1]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row6 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1],[2]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row7 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1],[1,1]])=true := rfl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
private theorem row8 : (tables 4).all (test W19FiveCutBatch2.entries [[2],[1],[1],[1]])=true := rfl
theorem coverage (l : Table) (mem : l∈rows) : (tables 4).all (test W19FiveCutBatch2.entries l)=true := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
end W19FiveCutPart2
