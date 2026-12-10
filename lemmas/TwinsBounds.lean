import TwinsMatching

/-! # Matching sizes and the extra obstruction at the central edge
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
variable {b : Bool} {R : Inc} {s : Bool} {i j : Fin 12}

theorem Meet.short_edge (h : ValidInc 35 R) (t : Trees true R)
    (m : Meet true R s i j) (hi : i.val / 2 = 1) (hj : j.val / 2 = 1) : False := by
  have rev (x y : V) (e : side R s x y = true) : Adj R (s,x) (!s,y) :=
    ⟨show s ≠ !s by cases s <;> decide,e⟩
  have rev' (x y : V) (e : side R (!s) x y = true) : Adj R (!s,x) (s,y) :=
    ⟨show (!s) ≠ s by cases s <;> decide,e⟩
  have a := t.last s i
  have d := t.last (!s) j
  unfold parent at a d
  rw [hi] at a
  rw [hj] at d
  have r : side R s 1 5 = true := by
    have w := t.two (!s) 1
    rw [Bool.not_not] at w
    exact w
  have w : side R s 1 4 = true := by
    have q := t.two (!s) 0
    rw [Bool.not_not] at q
    exact q
  have ng (k : Fin 12) (e : k.val / 2 = 1) : leaf true k ≠ 5 ∧ leaf true k ≠ 1 :=
    (show ∀ u : Fin 12, u.val / 2 = 1 → leaf true u ≠ 5 ∧ leaf true u ≠ 1 by decide) k e
  apply eight_leg h (rev 5 _ a) (adj_symm (rev _ _ m.2.2)) (adj_symm (rev' 5 _ d))
    (adj_symm (rev 1 5 r)) (rev 1 4 w) (adj_symm (rev 4 4 (t.last s 0)))
    (adj_symm (rev' 1 4 (t.two s 0))) (rev' 1 5 (t.two s 1))
  · exact fun e => (ng j hj).1 (congrArg Prod.snd e).symm
  · exact fun e => (ng i hi).1 (congrArg Prod.snd e)
  · exact fun e => (ng j hj).2 (congrArg Prod.snd e)
  · exact fun e => (by decide : (5 : V) ≠ 4) (congrArg Prod.snd e)
  · exact fun e => (by decide : (1 : V) ≠ 4) (congrArg Prod.snd e)
  · exact fun e => (by decide : (4 : V) ≠ 1) (congrArg Prod.snd e)
  · exact fun e => (by decide : (4 : V) ≠ 5) (congrArg Prod.snd e)

def marked (b : Bool) (R : Inc) (s : Bool) : Finset (Fin 12) :=
  univ.filter (fun j => ∃ i, Meet b R s i j)

def fourth (b : Bool) (R : Inc) (s : Bool) : Finset V :=
  (univ.filter (branch b)).biUnion (fun i => univ.filter (Down b R s i))

lemma fourth_card (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (fourth b R s).card = (univ.filter (branch b)).card * 2 := by
  unfold fourth
  rw [card_biUnion]
  · simp [down_two h t]
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d =>
      ne ((mem_filter.mp a).2.unique h t (mem_filter.mp d).2)

lemma fourth_cover (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    fourth b R s ⊆ (univ.filter (fresh b)) ∪ (marked b R s).image (leaf b) := by
  intro y a
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp a
  rcases (mem_filter.mp hy).2.cases h t (mem_filter.mp hi).2 with f|⟨j,e,e'⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,f⟩)
  · exact mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,i,e⟩,e'.symm⟩)

theorem marked_bounds (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (if b then 8 else 11) ≤ (marked b R s).card ∧
    (marked b R s).card ≤ (if b then 10 else 12) := by
  have lo := (card_le_card (fourth_cover h t s)).trans (card_union_le _ _)
  rw [fourth_card h t,card_image_of_injective _ (leaf_inj b)] at lo
  have sub : marked b R s ⊆ univ.filter (active b) := by
    intro j hj
    obtain ⟨i,m⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,m.2.1⟩
  have up := card_le_card sub
  have na : (univ.filter (active b)).card = if b then 10 else 12 := by cases b <;> decide
  have nb : (univ.filter (branch b)).card = if b then 11 else 12 := by cases b <;> decide
  have nf : (univ.filter (fresh b)).card = if b then 14 else 13 := by cases b <;> decide
  rw [na] at up
  rw [nb,nf] at lo
  exact ⟨by split_ifs at * <;> omega,up⟩

end Cage70.Twins
#print axioms Cage70.Twins.Meet.short_edge
#print axioms Cage70.Twins.marked_bounds
