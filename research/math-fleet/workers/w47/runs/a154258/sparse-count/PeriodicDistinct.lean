module

public import PeriodRectangle
public import CollisionCount

public section

namespace A154258.PeriodCount

/-- Index boxes for the Fibonacci-plus-square sum, with the exact upstream
lower bound 2 on each index and the finite periodic table R. -/
def trimmed (d X Y : ℕ) (R : Finset (ℕ × ℕ × ℕ)) :=
  (rectangle d X Y R).filter fun z => 1 < z.2.1 ∧ 1 < z.2.2

/-- Removing indices zero and one costs at most two rows and two columns per tag. -/
theorem trim_loss (d X Y P : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hP : ∀ r ∈ R, r.1 ≤ P) :
    (rectangle d X Y R).card ≤ (trimmed d X Y R).card + (P+1)*(2*X+2*Y) := by
  let L := Finset.range (P+1) ×ˢ (Finset.range 2 ×ˢ Finset.range Y)
  let T := Finset.range (P+1) ×ˢ (Finset.range X ×ˢ Finset.range 2)
  have hh : rectangle d X Y R ⊆ trimmed d X Y R ∪ (L ∪ T) := by
    rintro ⟨p,s,t⟩ hz
    obtain ⟨hs,ht,hr⟩ := mem_rectangle.mp hz
    have hp : p ≤ P := hP _ hr
    by_cases hi : 1 < s
    · by_cases hj : 1 < t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hi,hj⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        simpa [T] using And.intro (show p < P+1 by omega) (And.intro hs (show t < 2 by omega))
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      simpa [L] using And.intro (show p < P+1 by omega) (And.intro (show s < 2 by omega) ht)
  have hsum : (L ∪ T).card ≤ (P+1)*(2*X+2*Y) := calc
    _ ≤ L.card + T.card := Finset.card_union_le _ _
    _ = _ := by simp [L,T]; ring
  calc
    _ ≤ (trimmed d X Y R ∪ (L ∪ T)).card := Finset.card_le_card hh
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hsum _)

/-- At the natural 2:1 index aspect ratio, 2*|R|*k² is the sharp leading term
for distinct sums. The explicit loss is linear in k and includes the deletion
of both initial indices and every collision between distinct triples. -/
theorem aligned_distinct (d k P : ℕ) (R : Finset (ℕ × ℕ × ℕ)) (hd : 0 < d)
    (hR : ∀ r ∈ R, r.2.1 < d ∧ r.2.2 < d) (hP : ∀ r ∈ R, r.1 ≤ P) :
    let S := (trimmed d (d*(2*k)) (d*k) R).image Gap.total
    S.card ≤ 2*R.card*k^2 ∧
    2*R.card*k^2 ≤ S.card + (P+1)*(d*k)*(32*P+64) := by
  let X := d*(2*k)
  let Y := d*k
  let A := trimmed d X Y R
  have hwhole : (rectangle d X Y R).card = 2*R.card*k^2 := by
    rw [card_aligned d (2*k) k R hd hR]
    ring
  have hsub : A ⊆ rectangle d X Y R := Finset.filter_subset _ _
  have htrim := trim_loss d X Y P R hP
  have hXY : Y ≤ X := by
    dsimp [X,Y]
    exact Nat.mul_le_mul_left d (by omega)
  have hdup := Gap.excess_linear A P X (by
    rintro ⟨p,s,t⟩ ha
    obtain ⟨hs,ht,hr⟩ := mem_rectangle.mp (hsub ha)
    exact ⟨hP (p,s%d,t%d) hr,hs,ht.trans_le hXY⟩)
  have herr : (P+1)*(2*X+2*Y) + (P+1)*X*(16*P+29) =
      (P+1)*(d*k)*(32*P+64) := by dsimp [X,Y]; ring
  change (A.image Gap.total).card ≤ _ ∧ _ ≤ (A.image Gap.total).card + _
  constructor
  · exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans_eq hwhole)
  · change (rectangle d X Y R).card ≤ A.card + _ at htrim
    omega

end A154258.PeriodCount

#print axioms A154258.PeriodCount.trim_loss
#print axioms A154258.PeriodCount.aligned_distinct
