import ForcedPropagation

namespace W402.EdgeMinimal.CapacityExamples

private def why0_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .ring [16,14,15,12,10,0,2,3]
  | 4 => .ring [16,14,3,4]
  | 5 => .ring [16,14,3,2,10,12,4,5]
  | 7 => .ring [16,14,15,12,4,5,6,7]
  | 8 => .ring [16,14,3,4,5,6,7,8]
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .ring [16,14,15,12,10,0,2,3,4,5,6,7,8,9,1,11]
  | 12 => .ring [16,14,15,12]
  | 13 => .ring [16,14,3,4,5,6,7,13]
  | 15 => .ring [16,14,3,2,0,10,12,15]
  | 16 => .loop
  | 17 => .ring [16,14,15,12,4,5,18,17]
  | 19 => .ring [16,14,3,4,5,18,17,19]
  | 20 => .ring [16,14,15,20]
  | _ => .possible

private def why0_1 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 2 => .saturated
  | 3 => .ring [11,9,8,7,6,5,4,3]
  | 4 => .ring [11,1,9,8,7,6,5,4]
  | 5 => .ring [11,1,9,8,7,6,16,14,15,12,10,0,2,3,4,5]
  | 6 => .ring [11,1,9,8,17,18,5,6]
  | 7 => .ring [11,9,8,7]
  | 8 => .ring [11,1,9,8]
  | 10 => .saturated
  | 11 => .loop
  | 12 => .ring [11,9,8,7,6,5,4,12]
  | 13 => .ring [11,9,8,17,18,5,4,12,10,2,3,14,16,6,7,13]
  | 14 => .ring [11,1,9,8,7,6,16,14]
  | 15 => .ring [11,9,8,7,6,16,14,15]
  | 16 => .ring [11,9,8,17,18,5,6,16]
  | 17 => .ring [11,9,8,17]
  | 18 => .ring [11,1,9,8,7,6,5,18]
  | 19 => .ring [11,9,8,7,6,16,14,3,2,10,12,4,5,18,17,19]
  | 20 => .ring [11,1,9,8,7,6,5,4,12,10,0,2,3,14,15,20]
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : propagationOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(10,2),(11,1),(11,9),(12,4),(12,10),(13,7),(14,3),(15,12),(15,14),(16,14),(17,8),(18,5),(18,17),(19,17),(20,15)]
    [⟨⟨16,by decide⟩,⟨6,by decide⟩,why0_0⟩] (.shortage ⟨11,by decide⟩ why0_1) = true := by
  decide +kernel

private def why1_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .ring [20,17,12,3]
  | 4 => .ring [20,17,12,4]
  | 5 => .ring [20,17,10,0,2,3,4,5]
  | 6 => .ring [20,17,10,2,3,4,5,6]
  | 7 => .ring [20,17,12,3,4,5,6,7]
  | 8 => .ring [20,17,12,4,5,6,7,8]
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .saturated
  | 12 => .ring [20,17,10,0,2,3,4,12]
  | 13 => .ring [20,17,10,0,2,3,12,4,5,6,7,8,9,1,11,13]
  | 14 => .ring [20,17,10,0,2,3,12,4,5,6,7,8,9,1,11,14]
  | 16 => .ring [20,17,10,2,3,4,5,16]
  | 18 => .ring [20,17,12,3,4,5,6,18]
  | 19 => .ring [20,17,12,3,4,5,16,19]
  | 20 => .loop
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : propagationOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(10,2),(11,1),(12,3),(12,4),(13,11),(14,11),(15,9),(16,5),(17,10),(17,12),(18,6),(19,16),(20,17)]
    [] (.shortage ⟨20,by decide⟩ why1_0) = true := by
  decide +kernel

private def why2_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 5 => .ring [20,14,10,0,2,3,4,5]
  | 6 => .ring [20,14,10,12,4,5,18,6]
  | 7 => .ring [20,14,10,12,4,5,6,7]
  | 8 => .ring [20,14,10,0,2,3,4,5,18,6,7,13,11,1,9,8]
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .saturated
  | 12 => .ring [20,14,10,12]
  | 13 => .ring [20,14,10,0,2,3,4,5,18,6,7,8,9,1,11,13]
  | 15 => .ring [20,14,10,12,4,3,2,15]
  | 16 => .ring [20,14,10,0,2,3,4,5,18,6,7,8,9,1,11,16]
  | 17 => .ring [20,14,10,0,2,3,4,5,18,6,7,13,11,1,9,17]
  | 18 => .ring [20,14,10,12,4,5,6,18]
  | 19 => .ring [20,14,10,12,4,5,18,19]
  | 20 => .loop
  | _ => .possible

private def why2_1 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 5 => .ring [20,3,4,5]
  | 6 => .ring [20,14,10,12,4,5,18,6]
  | 7 => .ring [20,14,10,12,4,5,6,7]
  | 8 => .ring [20,3,4,5,18,6,7,8]
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .saturated
  | 12 => .ring [20,3,4,12]
  | 13 => .ring [20,3,4,5,18,6,7,13]
  | 15 => .ring [20,3,2,15]
  | 16 => .ring [20,3,2,0,10,12,4,5,18,6,7,8,9,1,11,16]
  | 17 => .ring [20,3,2,0,10,12,4,5,18,6,7,13,11,1,9,17]
  | 18 => .ring [20,14,10,12,4,5,6,18]
  | 19 => .ring [20,14,10,12,4,5,18,19]
  | 20 => .loop
  | _ => .possible

private def why2_2 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 5 => .saturated
  | 6 => .ring [12,4,5,6]
  | 7 => .ring [12,10,14,20,4,5,6,7]
  | 8 => .ring [12,10,0,2,3,20,4,5,18,6,7,13,11,1,9,8]
  | 9 => .saturated
  | 11 => .saturated
  | 12 => .loop
  | 13 => .ring [12,10,0,2,3,20,4,5,18,6,7,8,9,1,11,13]
  | 14 => .ring [12,4,20,14]
  | 15 => .ring [12,4,20,14,10,0,2,15]
  | 16 => .ring [12,4,5,6,7,13,11,16]
  | 17 => .ring [12,4,5,6,7,8,9,17]
  | 18 => .ring [12,4,5,18]
  | 19 => .ring [12,10,14,20,4,5,18,19]
  | 20 => .saturated
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : propagationOK 21 21 [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,1),(9,8),(10,0),(11,1),(12,4),(12,10),(13,7),(13,11),(14,10),(15,2),(16,11),(17,9),(18,5),(18,6),(19,18),(20,14)]
    [⟨⟨20,by decide⟩,⟨3,by decide⟩,why2_0⟩,⟨⟨20,by decide⟩,⟨4,by decide⟩,why2_1⟩] (.shortage ⟨12,by decide⟩ why2_2) = true := by
  decide +kernel

private def why3_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .saturated
  | 6 => .ring [13,10,11,14,12,8,7,6]
  | 7 => .ring [13,10,9,7]
  | 8 => .ring [13,10,9,8]
  | 9 => .ring [13,12,8,9]
  | 11 => .ring [13,12,14,11]
  | 13 => .loop
  | 14 => .ring [13,10,11,14]
  | 15 => .ring [13,10,11,15]
  | 16 => .ring [13,12,14,16]
  | 17 => .ring [13,10,9,8,12,14,16,17]
  | 18 => .ring [13,10,9,8,12,14,16,18]
  | 19 => .ring [13,12,8,9,10,11,15,19]
  | 20 => .ring [13,12,8,9,10,11,15,20]
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : propagationOK 21 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,7),(9,8),(10,9),(11,10),(12,8),(13,10),(13,12),(14,11),(14,12),(15,11),(16,14),(17,16),(18,16),(19,15),(20,15)]
    [⟨⟨13,by decide⟩,⟨5,by decide⟩,why3_0⟩] (.deletion 31 96) = true := by
  decide +kernel

private def why4_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .loop
  | 6 => .saturated
  | 7 => .ring [3,0,2,1,4,5,6,7]
  | 8 => .saturated
  | 9 => .ring [3,0,2,6,7,12,11,9]
  | 10 => .ring [3,0,2,6,7,8,9,10]
  | 11 => .ring [3,0,2,6,7,8,9,11]
  | 12 => .saturated
  | 13 => .ring [3,4,1,2,6,7,12,13]
  | 14 => .ring [3,0,2,6,7,12,13,14]
  | 15 => .ring [3,0,2,6,7,12,13,15]
  | 16 => .saturated
  | 17 => .ring [3,4,1,2,6,7,8,17]
  | 18 => .ring [3,0,2,6,7,8,17,18]
  | 19 => .ring [3,0,2,6,7,8,17,19]
  | 20 => .ring [3,4,1,2,6,7,16,20]
  | _ => .possible

private def why4_1 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .saturated
  | 6 => .saturated
  | 7 => .ring [14,13,12,7]
  | 8 => .saturated
  | 9 => .ring [14,13,12,7,16,10,11,9]
  | 10 => .ring [14,13,12,7,8,9,11,10]
  | 11 => .ring [14,13,12,11]
  | 12 => .saturated
  | 14 => .loop
  | 16 => .saturated
  | 17 => .ring [14,13,12,11,10,9,8,17]
  | 18 => .ring [14,13,12,11,9,8,17,18]
  | 19 => .ring [14,13,12,11,9,8,17,19]
  | 20 => .ring [14,13,12,11,9,10,16,20]
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : propagationOK 21 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,8),(10,9),(11,9),(11,10),(12,7),(12,11),(13,12),(14,13),(15,13),(16,7),(16,10),(17,8),(18,17),(19,17),(20,16)]
    [⟨⟨3,by decide⟩,⟨5,by decide⟩,why4_0⟩,⟨⟨14,by decide⟩,⟨5,by decide⟩,why4_1⟩] (.deletion 71 24) = true := by
  decide +kernel

private def why5_0 (y : Fin 20) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .saturated
  | 5 => .ring [15,14,13,11,12,7,6,5]
  | 6 => .ring [15,14,13,11,9,8,7,6]
  | 7 => .ring [15,14,13,11,10,9,8,7]
  | 8 => .ring [15,14,13,12,11,10,9,8]
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .ring [15,14,13,11]
  | 12 => .saturated
  | 13 => .saturated
  | 15 => .loop
  | 17 => .ring [15,14,13,11,10,9,8,17]
  | 18 => .ring [15,14,13,12,11,9,10,18]
  | 19 => .ring [15,14,13,11,9,8,17,19]
  | _ => .possible

private def why5_1 (y : Fin 20) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .saturated
  | 5 => .ring [18,10,9,11,12,7,6,5]
  | 6 => .ring [18,10,9,11,13,12,7,6]
  | 8 => .ring [18,10,9,8]
  | 9 => .saturated
  | 11 => .ring [18,10,9,11]
  | 12 => .saturated
  | 13 => .saturated
  | 14 => .ring [18,10,9,8,7,12,13,14]
  | 15 => .ring [18,10,9,11,12,13,14,15]
  | 16 => .ring [18,10,9,11,12,13,14,16]
  | 17 => .ring [18,10,9,11,12,7,8,17]
  | 18 => .loop
  | 19 => .ring [18,10,11,12,7,8,17,19]
  | _ => .possible

private def why5_2 (y : Fin 20) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .saturated
  | 6 => .saturated
  | 7 => .ring [19,17,8,7]
  | 8 => .saturated
  | 9 => .saturated
  | 10 => .saturated
  | 11 => .ring [19,17,8,7,18,10,9,11]
  | 12 => .saturated
  | 13 => .saturated
  | 14 => .ring [19,17,8,7,12,11,13,14]
  | 15 => .ring [19,17,8,7,12,13,14,15]
  | 16 => .ring [19,17,8,7,12,13,14,16]
  | 18 => .ring [19,17,8,7,12,11,10,18]
  | 19 => .loop
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : propagationOK 20 21 [(2,0),(2,1),(3,0),(4,1),(4,3),(5,3),(5,4),(6,2),(6,5),(7,6),(8,7),(9,8),(10,9),(11,9),(11,10),(12,7),(12,11),(13,11),(13,12),(14,13),(15,14),(16,14),(17,8),(18,10),(19,17)]
    [⟨⟨15,by decide⟩,⟨16,by decide⟩,why5_0⟩,⟨⟨18,by decide⟩,⟨7,by decide⟩,why5_1⟩,⟨⟨19,by decide⟩,⟨5,by decide⟩,why5_2⟩] (.deletion 71 24) = true := by
  decide +kernel

private def why6_0 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 3 => .saturated
  | 5 => .loop
  | 6 => .ring [5,4,3,0,2,1,7,6]
  | 7 => .saturated
  | 8 => .ring [5,2,0,3,4,6,7,8]
  | 9 => .ring [5,4,3,9]
  | 10 => .ring [5,2,0,3,9,13,14,10]
  | 11 => .ring [5,4,3,9,13,14,10,11]
  | 13 => .ring [5,2,1,7,8,10,14,13]
  | 14 => .ring [5,2,1,7,8,11,10,14]
  | 15 => .ring [5,4,6,15]
  | 16 => .ring [5,2,1,7,8,10,11,16]
  | 17 => .ring [5,2,0,3,9,13,14,17]
  | 18 => .ring [5,2,0,3,4,6,15,18]
  | 19 => .ring [5,2,0,3,4,6,15,19]
  | 20 => .ring [5,2,1,7,8,11,16,20]
  | _ => .possible

private def why6_1 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .ring [12,9,3,4]
  | 6 => .ring [12,5,4,6]
  | 7 => .saturated
  | 8 => .ring [12,9,3,0,2,1,7,8]
  | 10 => .ring [12,5,2,1,7,8,11,10]
  | 11 => .ring [12,5,2,1,7,8,10,11]
  | 12 => .loop
  | 14 => .ring [12,9,13,14]
  | 15 => .ring [12,5,2,0,3,4,6,15]
  | 16 => .ring [12,5,2,1,7,8,11,16]
  | 17 => .ring [12,5,4,3,9,13,14,17]
  | 18 => .ring [12,5,2,1,7,6,15,18]
  | 19 => .ring [12,5,2,1,7,6,15,19]
  | 20 => .ring [12,9,13,14,10,11,16,20]
  | _ => .possible

private def why6_2 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .ring [16,11,8,7,1,2,5,4]
  | 5 => .ring [16,11,8,10,14,13,12,5]
  | 6 => .ring [16,11,8,10,14,13,9,12,5,4,3,0,2,1,7,6]
  | 7 => .saturated
  | 8 => .ring [16,11,10,8]
  | 9 => .ring [16,11,8,7,6,4,3,9]
  | 10 => .ring [16,11,8,10]
  | 12 => .ring [16,11,8,7,1,2,5,12]
  | 14 => .ring [16,11,10,14]
  | 15 => .ring [16,11,8,10,14,13,12,5,4,3,0,2,1,7,6,15]
  | 16 => .loop
  | 17 => .ring [16,11,10,8,7,1,2,0,3,4,5,12,9,13,14,17]
  | 18 => .ring [16,11,10,8,7,6,15,18]
  | 19 => .ring [16,11,10,8,7,6,15,19]
  | _ => .possible

private def why6_3 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .ring [17,14,10,11,8,7,6,4]
  | 5 => .ring [17,14,10,8,7,1,2,5]
  | 6 => .ring [17,14,13,9,12,5,4,6]
  | 7 => .saturated
  | 8 => .ring [17,14,10,8]
  | 9 => .saturated
  | 11 => .ring [17,14,10,11]
  | 12 => .saturated
  | 15 => .ring [17,14,10,11,8,7,6,15]
  | 16 => .saturated
  | 17 => .loop
  | 18 => .ring [17,14,10,8,7,6,15,18]
  | 19 => .ring [17,14,10,8,7,6,15,19]
  | 20 => .ring [17,14,10,8,7,1,2,0,3,4,5,12,9,13,16,20]
  | _ => .possible

private def why6_4 (y : Fin 21) : Exclusion :=
  match y.val with
  | 0 => .saturated
  | 1 => .saturated
  | 2 => .saturated
  | 3 => .saturated
  | 4 => .ring [17,10,8,7,1,2,5,4]
  | 5 => .ring [17,10,8,11,16,13,12,5]
  | 6 => .ring [17,10,14,13,9,3,4,6]
  | 7 => .saturated
  | 8 => .saturated
  | 9 => .saturated
  | 11 => .saturated
  | 12 => .saturated
  | 13 => .ring [17,10,14,13]
  | 15 => .ring [17,14,10,11,8,7,6,15]
  | 16 => .saturated
  | 17 => .loop
  | 18 => .ring [17,10,11,8,7,6,15,18]
  | 19 => .ring [17,10,11,8,7,6,15,19]
  | 20 => .ring [17,10,11,8,7,1,2,0,3,4,5,12,9,13,16,20]
  | _ => .possible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : propagationOK 21 21 [(2,0),(2,1),(3,0),(4,3),(5,2),(5,4),(6,4),(7,1),(7,6),(8,7),(9,3),(10,8),(11,8),(11,10),(12,9),(13,9),(14,10),(14,13),(15,6),(16,11),(17,14),(18,15),(19,15),(20,16)]
    [⟨⟨5,by decide⟩,⟨12,by decide⟩,why6_0⟩,⟨⟨12,by decide⟩,⟨13,by decide⟩,why6_1⟩,⟨⟨16,by decide⟩,⟨13,by decide⟩,why6_2⟩,⟨⟨17,by decide⟩,⟨10,by decide⟩,why6_3⟩] (.shortage ⟨17,by decide⟩ why6_4) = true := by
  decide +kernel

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms checked6

end W402.EdgeMinimal.CapacityExamples
