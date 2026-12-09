import WitegTransportInputs
import StreamRelabel324f

namespace StreamTable324f
open StreamRelabel324f

/-- Both input formats give this cutoff, with the archived tags widened to six slabs. -/
def Entry (cell : Nat) (stream : String) : Prop :=
  ∃ code, WitegPrintableRows.unpack stream = some (cell % 128, code) ∧
    Rel code (WitegNumericInstructions.expand (cell >>> 7))

theorem entry_of_normalize (cell : Nat) (stream : String) (n : Nat)
    (decoded : (WitegPrintableRows.unpack stream).map (fun (cut,code) =>
      (cut,normalizeAux n code,code / 9^n)) =
      some (cell % 128, WitegNumericInstructions.expand (cell >>> 7), 0)) :
    Entry cell stream := by
  cases h : WitegPrintableRows.unpack stream with
  | none => simp [h] at decoded
  | some p =>
    rcases p with ⟨cut,code⟩
    simp [h] at decoded
    obtain ⟨hc,hn,hbound⟩ := decoded
    exact ⟨code,hc ▸ h,hn ▸ rel_of_normalize n code (Nat.div_eq_of_lt hbound)⟩

/-- Three lists advance in lockstep, which requires equal lengths. -/
inductive Rows : List Nat → List Nat → List String → Prop
  | nil : Rows [] [] []
  | cons {w c s ws cs ss} : Entry c s → Rows ws cs ss → Rows (w::ws) (c::cs) (s::ss)

theorem Rows.append {w c s w' c' s'} (a : Rows w c s) (b : Rows w' c' s') :
    Rows (w++w') (c++c') (s++s') := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head ih

theorem Rows.lengths {ws cs ss} (h : Rows ws cs ss) :
    ws.length = cs.length ∧ ws.length = ss.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

end StreamTable324f
