import CompactPropagation

namespace W402.EdgeMinimal.CompactExamples

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : compactOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(10,2),(11,1),(11,9),(12,4),(12,10),(13,7),(14,3),(15,12),(15,14),(16,14),(17,8),(18,5),(18,17),(19,17),(20,15)]
    [(16,6)] (.shortage 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : compactOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(10,2),(11,1),(12,3),(12,4),(13,11),(14,11),(15,9),(16,5),(17,10),(17,12),(18,6),(19,16),(20,17)]
    [] (.shortage 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : compactOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(11,1),(12,4),(12,10),(13,7),(13,11),(14,10),(15,2),(16,11),(17,9),(18,5),(18,6),(19,18),(20,14)]
    [(20,3),(20,4)] (.shortage 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : compactOK 21 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,7),(9,8),(10,9),(11,10),(12,8),(13,10),(13,12),(14,11),(14,12),(15,11),(16,14),(17,16),(18,16),(19,15),(20,15)]
    [(13,5)] (.deleteVertices 31 96) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : compactOK 21 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,8),(10,9),(11,9),(11,10),(12,7),(12,11),(13,12),(14,13),(15,13),(16,7),(16,10),(17,8),(18,17),(19,17),(20,16)]
    [(3,5),(14,5)] (.deleteVertices 71 24) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : compactOK 20 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,8),(10,9),(11,9),(11,10),(12,7),(12,11),(13,11),(13,12),(14,13),(15,14),(16,14),(17,8),(18,10),(19,17)]
    [(15,16),(18,7),(19,5)] (.deleteVertices 71 24) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : compactOK 21 21 [(2,0),(2,1),(3,0),(4,3),(5,2),(5,4),(6,4),(7,1),(7,6),(8,7),(9,3),(10,8),(11,8),(11,10),(12,9),(13,9),(14,10),(14,13),(15,6),(16,11),(17,14),(18,15),(19,15),(20,16)]
    [(5,12),(12,13),(16,13),(17,10)] (.shortage 17) = true := by
  decide +kernel

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms checked6

end W402.EdgeMinimal.CompactExamples
