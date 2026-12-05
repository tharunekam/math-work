import TubeScheduleMeaning

namespace VegaCycleTubes
noncomputable section

/-- The four one-piece supports and the ten three-piece supports. The other
induced pentagons have the two-piece profile. -/
def profileKind (m : Nat) : Nat :=
  if [118,790,1264,1936].contains m then 1
  else if [31,55,94,279,542,3248,3728,5328,5520,7312].contains m then 3
  else 2

def profileTarget (m cut : Nat) : Nat :=
  match profileKind m with
  | 1 => 2
  | 3 => if cut≤2 then 3 else if cut≤3 then 4 else 1
  | _ => if cut≤3 then 0 else 1

/-- Check each of the five parameter cuts on each actual witness schedule. -/
theorem schedule_profile_table : ∀ (k : Fin 66) (q : Fin 5),
    selectedTarget (fun j : Nat => j) q.val (schedule k).2 = profileTarget (schedule k).1 q.val := by
  decide +kernel

end
end VegaCycleTubes
#print axioms VegaCycleTubes.schedule_profile_table
