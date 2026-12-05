import TwoFieldLoci
import TwoFieldRadii

namespace Erdos132.TwoFieldBound

open Erdos132.PlanarGram Erdos132.TwoFieldLoci Erdos132.TwoFieldRadii Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem field_chord (K : Subfield ℝ) (x y : Plane) (hx : ∀ i, x i ∈ K)
    (hy : ∀ i, y i ∈ K) : sqDist x y ∈ K := by
  rw [sqDist_coords]
  exact K.add_mem (K.pow_mem (K.sub_mem (hx 0) (hy 0)) 2)
    (K.pow_mem (K.sub_mem (hx 1) (hy 1)) 2)

/-- A configuration supported on two similar copies of K², in coordinates
normalizing the first copy. The second copy enters only through its internal
squared distances. A point belonging to both copies can be put in either part. -/
theorem two_copy_bound (K : Subfield ℝ) (A B : Finset Plane) (sub : B ⊆ A)
    (coords : ∀ x ∈ B, ∀ i, x i ∈ K) (p : Plane) (hp : p ∈ A)
    (hout : ∃ i, p i ∉ K) (s : ℝ) (hs : s ≠ 0)
    (secondary : ∀ x ∈ A, x ∉ B → ∀ y ∈ A, y ∉ B → Scaled K s (sqDist x y))
    (lines circles : ℕ)
    (line_cap : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      (B.filter (fun x => a*x 0 + b*x 1 = c)).card ≤ lines)
    (circle_cap : ∀ a b c : ℝ,
      (B.filter (fun x => (x 0-a)^2 + (x 1-b)^2 = c)).card ≤ circles) :
    B.card ≤ lines + (if s ∈ K then 0 else circles) + 2*(rareDistances A).card := by
  classical
  let P := B.filter (fun z => sqDist p z ∈ K)
  let C := B.filter (fun z => sqDist p z ∉ K ∧ Scaled K s (sqDist p z))
  let G := B \ (P ∪ C)
  have gout {z} (hz : z ∈ G) : sqDist p z ∉ K ∧ ¬Scaled K s (sqDist p z) := by
    obtain ⟨zb,zn⟩ := mem_sdiff.mp hz
    have np : z ∉ P := fun h => zn (mem_union_left _ h)
    have nc : z ∉ C := fun h => zn (mem_union_right _ h)
    have zk : sqDist p z ∉ K := fun h => np (mem_filter.mpr ⟨zb,h⟩)
    exact ⟨zk,fun h => nc (mem_filter.mpr ⟨zb,zk,h⟩)⟩
  have pcap : P.card ≤ lines := by
    obtain ⟨a,b,c,hn,line⟩ := line_locus K p hout
    refine (card_le_card (t := B.filter (fun x => a*x 0 + b*x 1 = c)) ?_).trans
      (line_cap a b c hn)
    intro x hx
    obtain ⟨xb,xk⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xb,line x (coords x xb) xk⟩
  have ccap : C.card ≤ if s ∈ K then 0 else circles := by
    by_cases sk : s ∈ K
    · rw [if_pos sk]
      have ce : C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨_,xk,k,hk,he⟩ := mem_filter.mp hx
        exact xk (he.symm ▸ K.mul_mem sk hk)
      simp [ce]
    · rw [if_neg sk]
      obtain ⟨a,b,c,circle⟩ := circle_locus K sk p
      refine (card_le_card (t := B.filter (fun x => (x 0-a)^2 + (x 1-b)^2 = c)) ?_).trans
        (circle_cap a b c)
      intro x hx
      obtain ⟨xb,_,hxs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xb,circle x (coords x xb) hxs⟩
  have internal (x) (hx : x ∈ B) (y) (hy : y ∈ B) := field_chord K x y (coords x hx) (coords y hy)
  let tag := fun x : Plane => if x ∈ B then false else true
  let scale := fun t : Bool => if t then s else 1
  have chords (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ht : tag x = tag y) :
      Scaled K (scale (tag x)) (sqDist x y) := by
    by_cases xb : x ∈ B <;> by_cases yb : y ∈ B
    · refine ⟨_,internal x xb y yb,?_⟩
      simp [scale,tag,xb]
    · simp [tag,xb,yb] at ht
    · simp [tag,xb,yb] at ht
    · simpa [scale,tag,xb] using secondary x hx xb y hy yb
  have gcap : G.card ≤ 2*(rareDistances A).card := by
    have pout : p ∉ B := by
      intro pb
      obtain ⟨i,hi⟩ := hout
      exact hi (coords p pb i)
    have nonzero (t) : scale t ≠ 0 := by cases t <;> simp [scale,hs]
    apply good_pin_card K A B G p hp pout sub (fun _ hz => (mem_sdiff.mp hz).1)
      (fun _ hz => (gout hz).1) internal tag scale nonzero chords
    intro z hz t
    cases t with
    | false =>
      rintro ⟨k,hk,he⟩
      have ee : sqDist p z = k := by simpa [scale] using he
      exact (gout hz).1 (ee.symm ▸ hk)
    | true => simpa [scale] using (gout hz).2
  have cover : B ⊆ (P ∪ C) ∪ G := by
    intro x hx
    by_cases h : x ∈ P ∪ C
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  calc
    B.card ≤ ((P ∪ C) ∪ G).card := card_le_card cover
    _ ≤ (P ∪ C).card + G.card := card_union_le _ _
    _ ≤ (P.card + C.card) + G.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add pcap ccap) gcap

/-- A second coordinate plane may be specified as the image of K² under a
map multiplying squared distances by s. -/
theorem secondary_chords_of_similarity (K : Subfield ℝ) (A B : Finset Plane)
    (s : ℝ) (f : Plane → Plane) (similar : ∀ x y, sqDist (f x) (f y) = s*sqDist x y)
    (covered : ∀ x ∈ A, x ∉ B → ∃ u : Plane, (∀ i, u i ∈ K) ∧ x = f u) :
    ∀ x ∈ A, x ∉ B → ∀ y ∈ A, y ∉ B → Scaled K s (sqDist x y) := by
  intro x hx xb y hy yb
  obtain ⟨u,hu,rfl⟩ := covered x hx xb
  obtain ⟨v,hv,rfl⟩ := covered y hy yb
  exact ⟨_,field_chord K u v hu hv,similar u v⟩

end Erdos132.TwoFieldBound

#print axioms Erdos132.TwoFieldBound.two_copy_bound
#print axioms Erdos132.TwoFieldBound.secondary_chords_of_similarity
