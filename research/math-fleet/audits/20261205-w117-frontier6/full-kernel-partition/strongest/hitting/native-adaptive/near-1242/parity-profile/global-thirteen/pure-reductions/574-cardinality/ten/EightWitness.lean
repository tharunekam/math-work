import GeometryCapacity
import PureCore243
namespace Green17Marked243
namespace EightWitness

def colour (x : Nat) : Bool :=
  if x < 243 then (0x400022040008210500008261003000800044080010020a001104420060200 : Nat).testBit x else false

set_option maxHeartbeats 180000000
set_option maxRecDepth 200000

private theorem red_table :
    ∀ a : Fin 243, ∀ d : Fin 122,
      0 < d.val → a.val + 2*d.val < 243 →
      colour a.val = true → colour (a.val+d.val) = true →
      colour (a.val+2*d.val) = true → False := by decide +kernel

private theorem blue_table :
    ∀ a : Fin 243, ∀ d : Fin 16,
      0 < d.val → a.val + 16*d.val < 243 →
      ∃ j : Fin 17, colour (a.val+j.val*d.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
theorem red_free : GreenAP243.NoTriple colour := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 243 := by
    by_contra h
    simp [colour, h] at h2
  exact red_table ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlim h0 h1 h2

theorem hits : GreenAP243.HasEdges colour := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := blue_table ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlim
  exact ⟨a+j.val*d,
    List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, hj⟩

theorem attained : (marks.filter (fun x => colour x = true)).card = 8 := by decide +kernel

theorem pure_eight :
    ∃ f : Nat → Bool, GreenAP243.NoTriple f ∧ GreenAP243.HasEdges f ∧
      (marks.filter (fun x => f x = true)).card = 8 :=
  ⟨colour, red_free, hits, attained⟩

end EightWitness
end Green17Marked243
#print axioms Green17Marked243.EightWitness.pure_eight
