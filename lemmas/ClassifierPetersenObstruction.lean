import ClassifierPetersenGauge

/-!
# The cover splits

For seven specific adjacent pairs of base edges, at least one of the
edges must be allowed a mate of another rank. Each such possibility
forces four explicit length-three transports to agree. Testing those
seven necessary disjunctions on the six residual bits leaves zero.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev sameFour (a b c d : Sheet) : Prop := a = b ∧ a = c ∧ a = d

abbrev open0 (w : EdgeBits) : Prop :=
  sameFour (route w 0 1 4 0) (route w 0 2 3 0) (route w 0 3 2 0) (route w 0 4 1 0) ∨
  sameFour (route w 0 1 3 0) (route w 0 2 4 0) (route w 0 3 1 0) (route w 0 4 2 0)

local instance decOpen0 (w : EdgeBits) : Decidable (open0 w) := by
  unfold open0 sameFour
  infer_instance

theorem blocked0 (w : EdgeBits) (hn : ¬ open0 w) : ForcedTwin w 0 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 1 3 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 3 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 3 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open3 (w : EdgeBits) : Prop :=
  sameFour (route w 1 0 3 0) (route w 1 2 4 0) (route w 1 3 0 0) (route w 1 4 2 0) ∨
  sameFour (route w 1 0 4 0) (route w 1 2 3 0) (route w 1 3 2 0) (route w 1 4 0 0)

local instance decOpen3 (w : EdgeBits) : Decidable (open3 w) := by
  unfold open3 sameFour
  infer_instance

theorem blocked3 (w : EdgeBits) (hn : ¬ open3 w) : ForcedTwin w 1 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 3 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open7 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 4 1) (route w 2 1 3 1) (route w 2 3 1 1) (route w 2 4 0 1) ∨
  sameFour (route w 2 0 1 1) (route w 2 1 0 1) (route w 2 3 4 1) (route w 2 4 3 1)

local instance decOpen7 (w : EdgeBits) : Decidable (open7 w) := by
  unfold open7 sameFour
  infer_instance

theorem blocked7 (w : EdgeBits) (hn : ¬ open7 w) : ForcedTwin w 2 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open11 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 4 2) (route w 3 1 2 2) (route w 3 2 1 2) (route w 3 4 0 2) ∨
  sameFour (route w 3 0 1 2) (route w 3 1 0 2) (route w 3 2 4 2) (route w 3 4 2 2)

local instance decOpen11 (w : EdgeBits) : Decidable (open11 w) := by
  unfold open11 sameFour
  infer_instance

theorem blocked11 (w : EdgeBits) (hn : ¬ open11 w) : ForcedTwin w 3 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 4 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open8 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 3 2) (route w 2 1 4 2) (route w 2 3 0 2) (route w 2 4 1 2) ∨
  sameFour (route w 2 0 1 2) (route w 2 1 0 2) (route w 2 3 4 2) (route w 2 4 3 2)

local instance decOpen8 (w : EdgeBits) : Decidable (open8 w) := by
  unfold open8 sameFour
  infer_instance

theorem blocked8 (w : EdgeBits) (hn : ¬ open8 w) : ForcedTwin w 2 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open10 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 2 1) (route w 3 1 4 1) (route w 3 2 0 1) (route w 3 4 1 1) ∨
  sameFour (route w 3 0 1 1) (route w 3 1 0 1) (route w 3 2 4 1) (route w 3 4 2 1)

local instance decOpen10 (w : EdgeBits) : Decidable (open10 w) := by
  unfold open10 sameFour
  infer_instance

theorem blocked10 (w : EdgeBits) (hn : ¬ open10 w) : ForcedTwin w 3 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 4 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open1 (w : EdgeBits) : Prop :=
  sameFour (route w 0 1 4 1) (route w 0 2 3 1) (route w 0 3 2 1) (route w 0 4 1 1) ∨
  sameFour (route w 0 1 2 1) (route w 0 2 1 1) (route w 0 3 4 1) (route w 0 4 3 1)

local instance decOpen1 (w : EdgeBits) : Decidable (open1 w) := by
  unfold open1 sameFour
  infer_instance

theorem blocked1 (w : EdgeBits) (hn : ¬ open1 w) : ForcedTwin w 0 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 1 4 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 3 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 4 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 1 2 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 2 3 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 1 2 4 3 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open9 (w : EdgeBits) : Prop :=
  sameFour (route w 3 0 2 0) (route w 3 1 4 0) (route w 3 2 0 0) (route w 3 4 1 0) ∨
  sameFour (route w 3 0 4 0) (route w 3 1 2 0) (route w 3 2 1 0) (route w 3 4 0 0)

local instance decOpen9 (w : EdgeBits) : Decidable (open9 w) := by
  unfold open9 sameFour
  infer_instance

theorem blocked9 (w : EdgeBits) (hn : ¬ open9 w) : ForcedTwin w 3 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 2 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 4 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open13 (w : EdgeBits) : Prop :=
  sameFour (route w 4 0 3 1) (route w 4 1 2 1) (route w 4 2 1 1) (route w 4 3 0 1) ∨
  sameFour (route w 4 0 1 1) (route w 4 1 0 1) (route w 4 2 3 1) (route w 4 3 2 1)

local instance decOpen13 (w : EdgeBits) : Decidable (open13 w) := by
  unfold open13 sameFour
  infer_instance

theorem blocked13 (w : EdgeBits) (hn : ¬ open13 w) : ForcedTwin w 4 1 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 3 1 2 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 2 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev open14 (w : EdgeBits) : Prop :=
  sameFour (route w 4 0 2 2) (route w 4 1 3 2) (route w 4 2 0 2) (route w 4 3 1 2) ∨
  sameFour (route w 4 0 1 2) (route w 4 1 0 2) (route w 4 2 3 2) (route w 4 3 2 2)

local instance decOpen14 (w : EdgeBits) : Decidable (open14 w) := by
  unfold open14 sameFour
  infer_instance

theorem blocked14 (w : EdgeBits) (hn : ¬ open14 w) : ForcedTwin w 4 2 := by
  intro s ne hc
  fin_cases s
  · apply hn
    left
    exact ⟨hc 0 2 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 2 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 2 3 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 1 1 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 2 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 1 3 2 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · exact ne rfl

abbrev open6 (w : EdgeBits) : Prop :=
  sameFour (route w 2 0 4 0) (route w 2 1 3 0) (route w 2 3 1 0) (route w 2 4 0 0) ∨
  sameFour (route w 2 0 3 0) (route w 2 1 4 0) (route w 2 3 0 0) (route w 2 4 1 0)

local instance decOpen6 (w : EdgeBits) : Decidable (open6 w) := by
  unfold open6 sameFour
  infer_instance

theorem blocked6 (w : EdgeBits) (hn : ¬ open6 w) : ForcedTwin w 2 0 := by
  intro s ne hc
  fin_cases s
  · exact ne rfl
  · apply hn
    left
    exact ⟨hc 0 4 1 3 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 3 1 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 4 4 0 (by unfold Landing; decide) (by unfold Landing; decide)⟩
  · apply hn
    right
    exact ⟨hc 0 3 1 4 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 3 0 (by unfold Landing; decide) (by unfold Landing; decide),
      hc 0 3 4 1 (by unfold Landing; decide) (by unfold Landing; decide)⟩

abbrev tests (w : EdgeBits) : Prop :=
  (open0 w ∨ open3 w) ∧
  (open7 w ∨ open11 w) ∧
  (open8 w ∨ open10 w) ∧
  (open1 w ∨ open9 w) ∧
  (open8 w ∨ open13 w) ∧
  (open7 w ∨ open14 w) ∧
  (open6 w ∨ open9 w)

local instance decTests (w : EdgeBits) : Decidable (tests w) := by
  unfold tests
  infer_instance

def signature (a b c d e f : Sheet) : EdgeBits :=
  ![![0,0,0], ![0,0,0], ![0,a,b], ![0,c,d], ![0,e,f]]

theorem six_bits : ∀ a b c d e f : Sheet, tests (signature a b c d e f) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  decide +kernel

theorem zero_of_tests (w : EdgeBits) (hz : TreeZero w) (ht : tests w) :
    ∀ a r, w a r = 0 := by
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z9, z12⟩ := hz
  have eq : w = signature (w 2 1) (w 2 2) (w 3 1) (w 3 2) (w 4 1) (w 4 2) := by
    funext a r
    fin_cases a <;> fin_cases r
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
    · rfl
    · rfl
    · exact z9
    · rfl
    · rfl
    · exact z12
    · rfl
    · rfl
  rw [eq] at ht
  obtain ⟨z7, z8, z10, z11, z13, z14⟩ := six_bits _ _ _ _ _ _ ht
  intro a r
  fin_cases a <;> fin_cases r
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {p : LiftMap}

theorem cover_tests (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l) (hp : Coordinates R c l v p) :
    tests (chartBits c v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 0) (b := 1) (r := 0) h hs hc hl hp (by decide)
      (blocked0 _ he.1) (blocked3 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 1) h hs hc hl hp (by decide)
      (blocked7 _ he.1) (blocked11 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 2) h hs hc hl hp (by decide)
      (blocked8 _ he.1) (blocked10 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 0) (b := 3) (r := 1) h hs hc hl hp (by decide)
      (blocked1 _ he.1) (blocked9 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 4) (r := 2) h hs hc hl hp (by decide)
      (blocked8 _ he.1) (blocked13 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 4) (r := 1) h hs hc hl hp (by decide)
      (blocked7 _ he.1) (blocked14 _ he.2)
  · by_contra hn
    have he := not_or.mp hn
    exact no_adjacent_forced (a := 2) (b := 3) (r := 0) h hs hc hl hp (by decide)
      (blocked6 _ he.1) (blocked9 _ he.2)

theorem split_cover (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) :
    ∃ l v p, Sections R S l ∧ Coordinates R c l v p ∧ SplitAt c v := by
  obtain ⟨l, hl⟩ := choose_sections h hs
  obtain ⟨v, hv⟩ := choose_voltages h hs hl
  obtain ⟨m, u, hm, hu, hz⟩ := normalized_sections c hl hv
  obtain ⟨p, hp⟩ := choose_coordinates h hc hu
  exact ⟨m, u, p, hm, hp, zero_of_tests _ hz (cover_tests h hs hc hm hp)⟩

end Cage70.Petersen

#print axioms Cage70.Petersen.six_bits
#print axioms Cage70.Petersen.zero_of_tests
#print axioms Cage70.Petersen.cover_tests
#print axioms Cage70.Petersen.split_cover
