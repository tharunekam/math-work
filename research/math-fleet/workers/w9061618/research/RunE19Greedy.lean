import E19PackedRanks
import E19Greedy
open E19Packed
def batches : List (String × List (List Nat × Nat)) := [
  ("sixSeven",sixSeven),
  ("rank8part0",rank8part0),
  ("rank8part1",rank8part1),
  ("rank8part2",rank8part2),
  ("rank8part3",rank8part3),
  ("rank8part4",rank8part4),
  ("rank8part5",rank8part5),
  ("rank8part6",rank8part6),
  ("rank8part7",rank8part7),
  ("rank8part8",rank8part8),
  ("rank8part9",rank8part9),
  ("rank8part10",rank8part10),
  ("rank8part11",rank8part11),
  ("rank9part0",rank9part0),
  ("rank9part1",rank9part1),
  ("rank9part2",rank9part2),
  ("rank9part3",rank9part3),
  ("rank9part4",rank9part4),
  ("rank9part5",rank9part5),
  ("rank9part6",rank9part6),
  ("rank9part7",rank9part7),
  ("rank9part8",rank9part8),
  ("rank9part9",rank9part9),
  ("rank9part10",rank9part10),
  ("rank9part11",rank9part11),
  ("rank9part12",rank9part12),
  ("rank9part13",rank9part13),
  ("rank9part14",rank9part14),
  ("rank9part15",rank9part15),
  ("rank9part16",rank9part16),
  ("rank9part17",rank9part17),
  ("rank9part18",rank9part18),
  ("rank9part19",rank9part19)]
def main : IO Unit := do
  let mut failures := 0
  for (name,batch) in batches do
    let succ := batch.filter (fun row => Greedy.checked row.1)
    IO.println s!"{name} {succ.length}/{batch.length}"
    failures := failures + batch.length - succ.length
  if failures != 0 then throw (IO.userError s!"{failures} missing colorings")
