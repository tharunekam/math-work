import PackingSymmetries
namespace PentominoPhysical
open PentominoOrdinaryFrontier (Buckets labels validEntry validSeams phase pattern transposeType allowed
  no_perpendicular)
open OMA.S_oeis_a214294

theorem pattern_outside {p x y : Nat} (large : 4≤x) : ¬pattern p x y := by
  unfold pattern
  omega

theorem transposed_pattern {p : Nat} (kind : p<4) (x y : Nat) :
    pattern p y x ↔ pattern (transposeType p) x y := by
  have t : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases t with h|h|h|h <;> subst p <;> simp [pattern,transposeType] <;> omega

theorem side_relation {n p q m : Nat} (large : 30≤n) (hp : p<4) (hq : q<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (buckets : Buckets) (pos : 0<m)
    (cert : ∀ b<m,(buckets b).all (validEntry 15 m buckets)=true)
    (seams : ∀ b<m,(buckets b).all (validSeams 15 m buckets)=true)
    (origin : ∀ t<4,(labels buckets m 0).testBit (phase t 0)=true)
    (NW : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ pattern p x y)
    (SW : ∀ x<15, ∀ y<15, defect (n:=n) F (n-1-x,y) ↔ pattern q x y)
    (clear : ∀ x, 15≤x → x<n-15 → ∀ y<15, ¬defect (n:=n) F (x,y)) :
    allowed (n%6) p q=true := by
  apply ordinary_edge large hp hq pack buckets pos cert seams origin
  · intro x hx y hy
    by_cases top : x<15
    · exact NW x top y hy
    · exact iff_of_false (clear x (by omega) hx y hy) (pattern_outside (by omega))
  · intro x hx y hy
    exact SW x (by omega) y hy
  · intro x positions y hy hole
    have localIndex : n-1-x<15 ∧ 4≤n-1-x := by rcases positions with h|h <;> omega
    have refl : n-1-(n-1-x)=x := by rcases positions with h|h <;> omega
    have pair := (SW (n-1-x) localIndex.1 y hy).mp (by simpa only [refl] using hole)
    exact pattern_outside localIndex.2 pair

theorem transposed_defect {n : Nat} (F : Finset (Finset (Nat × Nat))) (x y : Nat) :
    defect (n:=n) (mapPacking swapPoint F) (x,y) ↔ defect (n:=n) F (y,x) := by
  have inv : Function.Involutive swapPoint := by rintro ⟨a,b⟩; rfl
  exact mapped_defect swapPoint inv.injective F (y,x) (by
    simp [swapPoint,Finset.mem_product,and_comm])

/-- Any actual packing with a common ordinary double corner at the top left,
ordinary neighboring corners, and two adjacent hole-free rectangular strips
would force two incompatible entries in the verified side-residue relation. -/
theorem impossible_NW {n p q t m : Nat} (large : 30≤n) (hp : p<4) (hq : q<4) (ht : t<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (buckets : Buckets) (pos : 0<m)
    (cert : ∀ b<m,(buckets b).all (validEntry 15 m buckets)=true)
    (seams : ∀ b<m,(buckets b).all (validSeams 15 m buckets)=true)
    (origin : ∀ u<4,(labels buckets m 0).testBit (phase u 0)=true)
    (NW : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ pattern p x y)
    (SW : ∀ x<15, ∀ y<15, defect (n:=n) F (n-1-x,y) ↔ pattern q x y)
    (NE : ∀ x<15, ∀ y<15, defect (n:=n) F (y,n-1-x) ↔ pattern t x y)
    (west : ∀ x, 15≤x → x<n-15 → ∀ y<15, ¬defect (n:=n) F (x,y))
    (north : ∀ x, 15≤x → x<n-15 → ∀ y<15, ¬defect (n:=n) F (y,x)) : False := by
  have first := side_relation large hp hq pack buckets pos cert seams origin NW SW west
  have typeBound : transposeType p<4 := by unfold transposeType; split <;> omega
  have second := side_relation large typeBound ht (transpose_packing pack) buckets pos cert seams origin
    (fun x hx y hy => (transposed_defect F x y).trans
      ((NW y hy x hx).trans (transposed_pattern hp x y)))
    (fun x hx y hy => (transposed_defect F (n-1-x) y).trans (NE x hx y hy))
    (fun x lo hi y hy h => north x lo hi y hy ((transposed_defect F x y).mp h))
  exact no_perpendicular hp first second

end PentominoPhysical
#print axioms PentominoPhysical.side_relation
#print axioms PentominoPhysical.impossible_NW
