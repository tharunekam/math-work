import FrozenTripleFrame

namespace Erdos132.FrozenTripleLaws
open Erdos132.PlanarGram Erdos132.FrozenTripleAlgebra Erdos132.FrozenTripleFrame
open scoped Classical

theorem pair_scale {ι : Type*} {X Y : ι→Plane} {a b c : ι} (T : Aligned X Y a b c)
    (nonflat : T.U c 1≠0) (p q : ι) (s : ℝ)
    (rule : ∀i, i=a ∨ i=b ∨ i=c → ∀j, j=p ∨ j=q →
      sqDist (Y i) (Y j)=s*sqDist (X i) (X j)) :
    sqDist (Y p) (Y q)=s^2*sqDist (X p) (X q) := by
  have same (i : ι) (which : i=a ∨ i=b ∨ i=c) : T.V i=T.U i := by
    rcases which with rfl|rfl|rfl
    · exact T.va.trans T.ua.symm
    · exact T.vb.trans T.ub.symm
    · exact T.third
  have arm (i : ι) (hi : i=a ∨ i=b ∨ i=c) (j : ι) (hj : j=p ∨ j=q) :
      sqDist (T.U i) (T.V j)=s*sqDist (T.U i) (T.U j) := by
    calc
      _ = sqDist (T.V i) (T.V j) := by rw [same i hi]
      _ = sqDist (Y i) (Y j) := T.target i j
      _ = s*sqDist (X i) (X j) := rule i hi j hj
      _ = _ := by rw [T.source]
  have p₀ := arm a (Or.inl rfl) p (Or.inl rfl)
  have q₀ := arm a (Or.inl rfl) q (Or.inr rfl)
  have p₁ := arm b (Or.inr (Or.inl rfl)) p (Or.inl rfl)
  have q₁ := arm b (Or.inr (Or.inl rfl)) q (Or.inr rfl)
  have p₂ := arm c (Or.inr (Or.inr rfl)) p (Or.inl rfl)
  have q₂ := arm c (Or.inr (Or.inr rfl)) q (Or.inr rfl)
  rw [T.ua] at p₀ q₀
  rw [T.ub] at p₁ q₁
  rw [←T.target,←T.source]
  exact compare (T.U p) (T.U q) (T.V p) (T.V q) (T.U c) T.positive.ne' nonflat p₀ q₀ p₁ q₁ p₂ q₂

/-- A frozen triangle cannot have all six of its ranges to two distinct sites
scaled by one nontrivial positive h. The mutual distance of those two sites
would be scaled by h², while it must be frozen or scaled by h. -/
theorem two_centres {ι : Type*} (X Y : ι→Plane) (a b c p q : ι) (h : ℝ)
    (ab : X a≠X b) (ac : X a≠X c) (bc : X b≠X c) (pq : X p≠X q)
    (positive : 0<h) (nontrivial : h≠1)
    (ab' : sqDist (Y a) (Y b)=sqDist (X a) (X b))
    (ac' : sqDist (Y a) (Y c)=sqDist (X a) (X c))
    (bc' : sqDist (Y b) (Y c)=sqDist (X b) (X c))
    (arms : ∀i, i=a ∨ i=b ∨ i=c → ∀j, j=p ∨ j=q →
      sqDist (Y i) (Y j)=h*sqDist (X i) (X j))
    (edge : sqDist (Y p) (Y q)=sqDist (X p) (X q) ∨
      sqDist (Y p) (Y q)=h*sqDist (X p) (X q)) : False := by
  obtain ⟨T⟩ := align X Y a b c ab ab' ac' bc'
  have nonflat := T.nonflat ac bc nontrivial
    (arms a (Or.inl rfl) p (Or.inl rfl)) (arms b (Or.inr (Or.inl rfl)) p (Or.inl rfl))
    (arms c (Or.inr (Or.inr rfl)) p (Or.inl rfl))
  have result := pair_scale T nonflat p q h arms
  have pn := (sqDist_pos pq).ne'
  rcases edge with fixed|scaled
  · have product : ((h-1)*(h+1))*sqDist (X p) (X q)=0 := by linear_combination fixed-result
    have one := (mul_eq_zero.mp product).resolve_right pn
    exact nontrivial (sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_right (by linarith)))
  · have product : (h*(h-1))*sqDist (X p) (X q)=0 := by linear_combination scaled-result
    have one := (mul_eq_zero.mp product).resolve_right pn
    exact nontrivial (sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left positive.ne'))

/-- Three pendant leaves with the same hub force the entire measured graph to
be a star. All other sites freeze to all three leaf anchors, so every pair
among those other sites has unchanged square. -/
theorem pendant {ι : Type*} (X Y : ι→Plane) (E : ι→ι→Prop) [DecidableRel E]
    (a b c hub : ι) (h : ℝ) (nontrivial : h≠1)
    (ab : X a≠X b) (ac : X a≠X c) (bc : X b≠X c) (bh : b≠hub) (ch : c≠hub)
    (actual_edge : ∀i j,E i j → X i≠X j)
    (rule : ∀i j,sqDist (Y i) (Y j)=if E i j then h*sqDist (X i) (X j) else sqDist (X i) (X j))
    (a_leaf : ∀j,E a j ↔ j=hub) (b_leaf : ∀j,E b j ↔ j=hub)
    (c_leaf : ∀j,E c j ↔ j=hub) : ∀p q,E p q → p=hub ∨ q=hub := by
  have freeze (i j : ι) (no : ¬E i j) : sqDist (Y i) (Y j)=sqDist (X i) (X j) := by
    simpa only [if_neg no] using rule i j
  have moved (i : ι) (yes : E i hub) : sqDist (Y i) (Y hub)=h*sqDist (X i) (X hub) := by
    simpa only [if_pos yes] using rule i hub
  obtain ⟨T⟩ := align X Y a b c ab (freeze a b (fun yes => bh ((a_leaf b).mp yes)))
    (freeze a c (fun yes => ch ((a_leaf c).mp yes)))
    (freeze b c (fun yes => ch ((b_leaf c).mp yes)))
  have nonflat := T.nonflat ac bc nontrivial
    (moved a ((a_leaf hub).mpr rfl)) (moved b ((b_leaf hub).mpr rfl)) (moved c ((c_leaf hub).mpr rfl))
  intro p q pq
  by_contra! none
  have same := pair_scale T nonflat p q 1 (by
    intro i hi j hj
    have jh : j≠hub := by rcases hj with rfl|rfl <;> first | exact none.1 | exact none.2
    have no : ¬E i j := by
      rcases hi with rfl|rfl|rfl
      · exact fun yes => jh ((a_leaf j).mp yes)
      · exact fun yes => jh ((b_leaf j).mp yes)
      · exact fun yes => jh ((c_leaf j).mp yes)
    simpa only [one_mul] using freeze i j no)
  have changed := rule p q
  rw [if_pos pq] at changed
  have bad : (h-1)*sqDist (X p) (X q)=0 := by linear_combination same-changed
  exact nontrivial (sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right (sqDist_pos (actual_edge p q pq)).ne'))

end Erdos132.FrozenTripleLaws
#print axioms Erdos132.FrozenTripleLaws.pair_scale
#print axioms Erdos132.FrozenTripleLaws.two_centres
#print axioms Erdos132.FrozenTripleLaws.pendant
