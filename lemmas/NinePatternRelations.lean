import lemmas.NinePatternChecks0
import lemmas.NinePatternChecks1
import lemmas.NinePatternChecks2
import lemmas.NinePatternChecks3
import lemmas.NinePatternChecks4
import lemmas.NinePatternChecks5
import lemmas.NinePatternChecks6

namespace SquareAdditiveSearch.NinePatterns

open ProjectiveMasks

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

private theorem allChunks (j : Nat) (h : j < 100) : chunk j = true := by
  have b : j/16=0 ∨ j/16=1 ∨ j/16=2 ∨ j/16=3 ∨ j/16=4 ∨ j/16=5 ∨ j/16=6 := by omega
  have x : j%16 < 16 := by omega
  have eq : j = (j/16)*16 + j%16 := by omega
  rcases b with hj | hj | hj | hj | hj | hj | hj
  · have r := band0 (j%16) x
    rwa [show 0+j%16=j by omega] at r
  · have r := band1 (j%16) x
    rwa [show 16+j%16=j by omega] at r
  · have r := band2 (j%16) x
    rwa [show 32+j%16=j by omega] at r
  · have r := band3 (j%16) x
    rwa [show 48+j%16=j by omega] at r
  · have r := band4 (j%16) x
    rwa [show 64+j%16=j by omega] at r
  · have r := band5 (j%16) x
    rwa [show 80+j%16=j by omega] at r
  · have r := band6 (j%16) x
    rwa [show 96+j%16=j by omega] at r

private theorem allChecks {i : Nat} (hi : i < 400) :
    ruleSound (ruleAt i) = true ∧
      (i < 256 → countAt i = true ∧ blankAt i = true ∧ cover i = full) := by
  have z := List.all_eq_true.mp (allChunks (i/4) (by omega)) (i%4) (List.mem_range.mpr (by omega))
  have eq : 4*(i/4)+i%4=i := by omega
  rw [eq] at z
  have no : ¬ 400 ≤ i := by omega
  simp only [no,decide_false,Bool.false_or,Bool.and_eq_true] at z
  refine ⟨z.1,?_⟩
  intro hi
  have no2 : ¬ 256 ≤ i := by omega
  have sub := z.2
  simp [no2,Bool.and_eq_true] at sub
  exact ⟨sub.1.1,sub.1.2,sub.2⟩

private theorem ruleChecked (i : Nat) : ruleSound (ruleAt i) = true := by
  have hi := (allChecks (i := i%400) (by omega)).1
  simpa [ruleAt] using hi

private theorem orWitness (xs : List Nat) (z hi lo : Nat)
    (yes : (xs.foldr (fun i acc => avoidCode hi i ||| acc) z).testBit lo = true) :
    z.testBit lo = true ∨ ∃ i ∈ xs, (avoidCode hi i).testBit lo = true := by
  induction xs with
  | nil => exact Or.inl yes
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at yes
    rcases yes with head | tail
    · exact Or.inr ⟨x, by simp, head⟩
    · rcases ih tail with base | ⟨i,hi',h⟩
      · exact Or.inl base
      · exact Or.inr ⟨i, by simp [hi'], h⟩

private theorem absentSound {hi lo p : Nat} (hl : lo < 256)
    (ok : (absent hi p).testBit lo = true) : occupied lo hi p = false := by
  by_cases hp : p < 8
  · have blankOk := ((allChecks (i := lo) (by omega)).2 hl).2.1
    have tab := List.all_eq_true.mp blankOk p (List.mem_range.mpr hp)
    have eq := beq_iff_eq.mp tab
    simp only [absent, if_pos hp] at ok
    simp [occupied, hp, ok] at eq ⊢
    simpa using eq
  · simp only [absent, if_neg hp] at ok
    cases h : hi.testBit (p-8) with
    | false => simp [occupied, hp, h]
    | true => simp [h] at ok

private theorem absentEvery (xs : List Nat) {hi lo : Nat} (hl : lo < 256)
    (yes : (xs.foldr (fun p acc => absent hi p &&& acc) full).testBit lo = true) :
    ∀ p ∈ xs, occupied lo hi p = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true] at yes
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact absentSound hl yes.1
    · exact ih yes.2 p hp

def Missing (lo hi : Nat) : Prop :=
  ∃ e : Matching, e.valid = true ∧ ∃ j < 4,
    ∀ p < 16, occupied lo hi p = true → projection e p ≠ j

/-- Two disjoint simple edge sets with three or five edges apiece, and one
fixed switch of vertex signs which works for every pattern in the support. -/
def ShortRelation (lo hi : Nat) : Prop :=
  ∃ r : Relation, r.valid = true ∧ ∃ switches < 16,
    ∀ p < 16, occupied lo hi p = true →
      sideSum r.pos (p ^^^ switches) = sideSum r.neg (p ^^^ switches)

private theorem ninePatterns {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (weight : (support lo hi).length = 9) : Missing lo hi ∨ ShortRelation lo hi := by
  have cov := ((allChecks (i := hi) (by omega)).2 hh).2.2
  have hit : (cover hi).testBit lo = true := by
    rw [cov,full,Nat.testBit_two_pow_sub_one]
    simp [hl]
  rcases orWitness selected[hi]! otherSize[(byteSupport hi).length]! hi lo hit with other | ⟨i,_,good⟩
  · have wt : (byteSupport hi).length ≤ 8 := by
      simpa [byteSupport] using List.length_filter_le (fun p => hi.testBit p) (List.range 8)
    have count := ((allChecks (i := lo) (by omega)).2 hl).1
    have tab := List.all_eq_true.mp count (byteSupport hi).length (List.mem_range.mpr (by omega))
    rw [other] at tab
    simp [support] at weight
    simp [weight] at tab
  · have avoid := absentEvery (forbidden i) hl good
    by_cases hc : i < 60
    · apply Or.inl
      have mem : cellAt i ∈ cells := List.getElem_mem _
      have geom := List.all_eq_true.mp geometry _ mem
      simp only [Bool.and_eq_true,decide_eq_true_eq] at geom
      refine ⟨(cellAt i).edges, geom.1.1, (cellAt i).quadrant, geom.1.2, ?_⟩
      intro p hp occ eq
      have g := List.all_eq_true.mp geom.2 p (List.mem_range.mpr hp)
      have member : p ∈ forbidden i := by simpa [forbidden,hc,eq] using g
      have no := avoid p member
      simp [occ] at no
    · apply Or.inr
      let r := ruleAt (i-60)
      have sound := ruleChecked (i-60)
      change ruleSound r = true at sound
      simp only [ruleSound,Bool.and_eq_true,decide_eq_true_eq] at sound
      refine ⟨relOf r,sound.1.2,r.switches,sound.1.1,?_⟩
      intro p hp occ
      have on : r.equalPatterns.testBit p = true := by
        cases eq : r.equalPatterns.testBit p with
        | true => rfl
        | false =>
          have hp' : p ∈ forbidden i := by simpa [forbidden,hc,← show ruleAt (i-60) = r from rfl, r] using
            (show p ∈ (List.range 16).filter (fun t => !r.equalPatterns.testBit t) from by simp [hp,eq])
          have no := avoid p hp'
          simp [occ] at no
      have z := List.all_eq_true.mp sound.2 p (List.mem_range.mpr hp)
      simpa [on] using z

/-- Every support on at most nine projective patterns admits either a
missing quadrant, hence a switched four-cycle, or a three-against-three or five-against-five
equal-count relation after fixed vertex switches. No normalization
of the support or assumption that the all-positive pattern occurs is needed. -/
theorem atMostNine {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (size : (support lo hi).length ≤ 9) : Missing lo hi ∨ ShortRelation lo hi := by
  by_cases h : (support lo hi).length ≤ 8
  · exact Or.inl (missingQuadrant hl hh h)
  · exact ninePatterns hl hh (by omega)

end SquareAdditiveSearch.NinePatterns

#print axioms SquareAdditiveSearch.NinePatterns.atMostNine
