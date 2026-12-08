import OppositeTriples
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions
open PentominoNineHoles (Zone)

/-- On a side with no clear edge between two double corners, eleven holes
force at least one triple corner. If a prescribed corner is quadruple,
its opposite corner must be triple and every side strip is clear. If it
is the only triple, each of the two far strips has one hole. -/
theorem eleven_profiles {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (total : (BoardHoles n F).card=11) (zero : n%6≠0) (four : n%6≠4) :
    let c := fun z => (zoneHoles n (BoardHoles n F) z).card
    (3≤c .nw ∨ 3≤c .ne ∨ 3≤c .se ∨ 3≤c .sw) ∧
    (∀ s t, c (cornerZone s t)=4 →
      c (cornerZone (!s) (!t))=3 ∧ c (cornerZone (!s) t)=2 ∧ c (cornerZone s (!t))=2 ∧
      c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0) ∧
    (∀ s t, c (cornerZone s t)=3 → c (cornerZone (!s) (!t))=2 →
      c (cornerZone (!s) t)=2 → c (cornerZone s (!t))=2 →
      c (sideStrip t)=0 ∧ c (topStrip s)=0 ∧ c (sideStrip (!t))=1 ∧ c (topStrip (!s))=1) := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have low (u v : Bool) : 2≤c (cornerZone u v) := by
    have sub := Finset.card_le_card (zone_contains_registered large H u v)
    rw [actualCorner_card (by omega)] at sub
    exact Nat.le_trans (each u v) sub
  have nw : 2≤c .nw := low false false
  have ne : 2≤c .ne := low false true
  have sw : 2≤c .sw := low true false
  have se : 2≤c .se := low true true
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card :=
    actual_perimeter n H
  have n' : c .nw=2 → c .ne=2 → 1≤c .north :=
    fun h => (separated_doubles large pack each zero four false false h).2
  have w' : c .nw=2 → c .sw=2 → 1≤c .west :=
    fun h => (separated_doubles large pack each zero four false false h).1
  have e' : c .ne=2 → c .se=2 → 1≤c .east :=
    fun h => (separated_doubles large pack each zero four false true h).1
  have s' : c .sw=2 → c .se=2 → 1≤c .south :=
    fun h => (separated_doubles large pack each zero four true false h).2
  change H.card=11 at total
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change 3≤c .nw ∨ 3≤c .ne ∨ 3≤c .se ∨ 3≤c .sw
    omega
  · intro s t
    cases s <;> cases t
    · change c .nw=4 → c .se=3 ∧ c .sw=2 ∧ c .ne=2 ∧ c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0
      omega
    · change c .ne=4 → c .sw=3 ∧ c .se=2 ∧ c .nw=2 ∧ c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0
      omega
    · change c .sw=4 → c .ne=3 ∧ c .nw=2 ∧ c .se=2 ∧ c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0
      omega
    · change c .se=4 → c .nw=3 ∧ c .ne=2 ∧ c .sw=2 ∧ c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0
      omega
  · intro s t
    cases s <;> cases t
    · change c .nw=3 → c .se=2 → c .sw=2 → c .ne=2 → c .west=0 ∧ c .north=0 ∧ c .east=1 ∧ c .south=1
      omega
    · change c .ne=3 → c .sw=2 → c .se=2 → c .nw=2 → c .east=0 ∧ c .north=0 ∧ c .west=1 ∧ c .south=1
      omega
    · change c .sw=3 → c .ne=2 → c .nw=2 → c .se=2 → c .west=0 ∧ c .south=0 ∧ c .east=1 ∧ c .north=1
      omega
    · change c .se=3 → c .nw=2 → c .ne=2 → c .sw=2 → c .east=0 ∧ c .south=0 ∧ c .west=1 ∧ c .north=1
      omega

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.eleven_profiles
