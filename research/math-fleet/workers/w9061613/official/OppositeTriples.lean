import SevenOutside
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoOrdinaryFrontier
open PentominoNineHoles (Zone)

private theorem transposed_bound {p : Nat} (hp : p<4) : transposeType p<4 := by
  unfold transposeType
  split <;> omega

/-- Away from side residues zero and four, two double 15-corners cannot be
joined by any clear edge. Both orientations use the single verified relation. -/
theorem separated_doubles {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (zero : n%6≠0) (four : n%6≠4) (s t : Bool)
    (near : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=2) :
    ((zoneHoles n (BoardHoles n F) (cornerZone (!s) t)).card=2 →
       1≤(zoneHoles n (BoardHoles n F) (sideStrip t)).card) ∧
    ((zoneHoles n (BoardHoles n F) (cornerZone s (!t))).card=2 →
       1≤(zoneHoles n (BoardHoles n F) (topStrip s)).card) := by
  obtain ⟨p,hp,NW⟩ := classified_corner large pack s t (each s t) near
  obtain ⟨cert,seams⟩ := dictionary_certificates all_certificates
  let G := mapPacking (frame n s t) F
  have direct (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G (x,y) ↔ pattern p x y :=
    (framed_defect s t F (x,y)).trans (NW x hx y hy)
  constructor
  · intro opposite
    obtain ⟨q,hq,SW⟩ := classified_corner large pack (!s) t (each (!s) t) opposite
    by_contra! no
    have missing : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0 := by omega
    have relation := side_relation large hp hq (framed_packing s t pack)
      bucket (by decide) cert seams (fun _ h => origin h) direct (by
        intro x hx y hy
        have eq : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
          simp [frame,coord_flip (n:=n) s (by omega : x<n)]
        rw [framed_defect,eq]
        exact SW x hx y hy) (by
        intro x lo hi y hy h
        exact zone_zero missing (clean_side_location large s t lo hi hy).1 ((framed_defect s t F _).mp h))
    simp [allowed,zero,four] at relation
  · intro adjacent
    obtain ⟨q,hq,NE⟩ := classified_corner large pack s (!t) (each s (!t)) adjacent
    by_contra! no
    have missing : (zoneHoles n (BoardHoles n F) (topStrip s)).card=0 := by omega
    have relation := side_relation large (transposed_bound hp) (transposed_bound hq)
      (transpose_packing (framed_packing s t pack)) bucket (by decide) cert seams
      (fun _ h => origin h) (by
        intro x hx y hy
        exact (transposed_defect G x y).trans ((direct y hy x hx).trans (transposed_pattern hp x y))) (by
        intro x hx y hy
        have eq : frame n s t (y,n-1-x)=frame n s (!t) (y,x) := by
          simp [frame,coord_flip (n:=n) t (by omega : x<n)]
        rw [transposed_defect,framed_defect,eq]
        exact (NE y hy x hx).trans (transposed_pattern hq x y)) (by
        intro x lo hi y hy h
        have used := (framed_defect s t F (y,x)).mp ((transposed_defect G x y).mp h)
        exact zone_zero missing (clean_side_location large s t lo hi hy).2 used)
    simp [allowed,zero,four] at relation

/-- For ten holes and one of the four side residues with empty ordinary-edge
relation, only two opposite triple corners and two opposite doubles remain.
The four edge regions and the central square have zero holes. -/
theorem opposite_triples {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (total : (BoardHoles n F).card=10) (zero : n%6≠0) (four : n%6≠4) :
    let c := fun z => (zoneHoles n (BoardHoles n F) z).card
    ((c .nw=3 ∧ c .ne=2 ∧ c .se=3 ∧ c .sw=2) ∨
      (c .nw=2 ∧ c .ne=3 ∧ c .se=2 ∧ c .sw=3)) ∧
      c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0 := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have bounds (s t : Bool) : 2≤c (cornerZone s t) ∧ c (cornerZone s t)≤3 := by
    have low := Finset.card_le_card (zone_contains_registered large H s t)
    rw [actualCorner_card (by omega)] at low
    exact ⟨Nat.le_trans (each s t) low,ten_corner_bound large pack each total s t⟩
  have a : 2≤c .nw ∧ c .nw≤3 := bounds false false
  have b : 2≤c .ne ∧ c .ne≤3 := bounds false true
  have u : 2≤c .sw ∧ c .sw≤3 := bounds true false
  have v : 2≤c .se ∧ c .se≤3 := bounds true true
  have n' : c .nw=2 → c .ne=2 → 1≤c .north :=
    fun h => (separated_doubles large pack each zero four false false h).2
  have w' : c .nw=2 → c .sw=2 → 1≤c .west :=
    fun h => (separated_doubles large pack each zero four false false h).1
  have e' : c .ne=2 → c .se=2 → 1≤c .east :=
    fun h => (separated_doubles large pack each zero four false true h).1
  have s' : c .sw=2 → c .se=2 → 1≤c .south :=
    fun h => (separated_doubles large pack each zero four true false h).2
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤10 := by
    simpa only [total] using actual_perimeter n (BoardHoles n F)
  change ((c .nw=3 ∧ c .ne=2 ∧ c .se=3 ∧ c .sw=2) ∨
      (c .nw=2 ∧ c .ne=3 ∧ c .se=2 ∧ c .sw=3)) ∧
      c .north=0 ∧ c .east=0 ∧ c .south=0 ∧ c .west=0
  omega

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.separated_doubles
#print axioms PentominoPhysicalZones.opposite_triples
