import ClassifierHallFiveCycles

/-!
# Recovering reciprocity from the canonical 4396 classification

The two explicit inputs to this reduction are the W878 catalogue (the
signature of TailCatalogue.covers) and the single classification 4396.
This file does not itself certify either exhaustive computation.

Session sess-20261210-0059-a615.
-/

namespace Cage70.Geometry.FiveCycles
open Finset Erdos64Cage35 RootDistance GlobalRoot Cage70.MaxRoot

abbrev Pattern := Fin 4 → Fin 4 → Bool
def patternOf (m : ℕ) : Pattern := fun i j => m.testBit (4 * i.val + j.val)
def labels : Vector ℕ 22 :=
  #v[4382,4396,4397,4398,4412,4414,4458,4459,4668,4669,4680,4681,4683,4697,
     4698,4699,4700,4702,4732,4954,4970,4972]

def Catalogue : Prop :=
  ∀ {M : Pattern}, TailLaws M →
    ∃ p q : Equiv.Perm (Fin 4), ∃ k : Fin 22,
      ∀ i j, M (p i) (q j) = patternOf (labels.get k) i j

set_option maxHeartbeats 0 in
theorem five_patterns : ∀ k : Fin 22,
    (univ.filter (fun ij : Fin 4 × Fin 4 => patternOf (labels.get k) ij.1 ij.2 = true)).card = 5 →
    labels.get k = 4396 ∨ labels.get k = 4681 := by
  decide +kernel

variable {R : Inc} {x l : V}

theorem normalize_heavy (catalogue : Catalogue) (h : ValidInc 35 R) (e : Heavy R x l) :
    ∃ p q : Equiv.Perm V, p 20 = x ∧ q 26 = l ∧ HasTree 35 (relabel R p q) ∧
      (tailBlock (relabel R p q) = patternOf 4396 ∨
       tailBlock (relabel R p q) = patternOf 4681) := by
  obtain ⟨s,t,hs,ht,tree⟩ := normalized_at h x l e.1
  obtain ⟨a,d,k,matchEq⟩ := catalogue (tailLaws (h.perm s t) tree)
  let p := (liftTail4 a).trans s
  let q := (liftTail4 d).trans t
  have hp : p 20 = x := (congrArg s (liftTail4_lt a 20 (by decide))).trans hs
  have hq : q 26 = l := (congrArg t (liftTail4_lt d 26 (by decide))).trans ht
  have ht' : HasTree 35 (relabel R p q) := hasTree_liftTail4 tree a d
  have hm : tailBlock (relabel R p q) = patternOf (labels.get k) := by
    funext i j
    exact (tailBlock_relabel (relabel R s t) a d i j).trans (matchEq i j)
  have score := root_eq_tail (h.perm p q) ht'
  change rootEdges (relabel R p q) 20 26 =
    (univ.filter (fun ij : Fin 4 × Fin 4 => tailBlock (relabel R p q) ij.1 ij.2 = true)).card at score
  rw [rootEdges_relabel, hp, hq, e.2, hm] at score
  refine ⟨p, q, hp, hq, ht', ?_⟩
  rcases five_patterns k score.symm with vk | vk
  · exact Or.inl (hm.trans (congrArg patternOf vk))
  · exact Or.inr (hm.trans (congrArg patternOf vk))

theorem pattern_pairs (h : ValidInc 35 R) (tree : HasTree 35 R)
    (hm : tailBlock R = patternOf 4681) :
    Pair R 20 (excessIndex 0) ∧ Pair (flip R) 26 (excessIndex 0) := by
  constructor
  · unfold Pair pointCount
    rw [← filter_filter, point_tails h tree, tails, card_filter, sum_map]
    change (∑ i : Fin 4, if tailBlock R i 0 = true then 1 else 0) = 2
    rw [hm]
    decide +kernel
  · unfold Pair pointCount flip
    rw [← filter_filter, line_tails h tree, tails, card_filter, sum_map]
    change (∑ i : Fin 4, if tailBlock R 0 i = true then 1 else 0) = 2
    rw [hm]
    decide +kernel

/-- Under the standard catalogue and the closed 4396 case, any counterexample
with global score at most five is reciprocal at every active root. -/
theorem crossed_of_4396 {b c : Fin 3 → Vector V 35}
    (catalogue : Catalogue)
    (classified : ∀ S : Inc, ValidInc 35 S → HasTree 35 S →
      tailBlock S = patternOf 4396 → Supports b c S)
    (h : ValidInc 35 R) (bound : Bounded R) (bad : ¬ Supports b c R) : Crossed R := by
  intro x z y l arc
  obtain ⟨p, q, hp, hq, ht, hm⟩ := normalize_heavy catalogue h arc.2.2
  rcases hm with unpaired | paired
  · exact (bad (supports_of_relabel p q
      (classified (relabel R p q) (h.perm p q) ht unpaired))).elim
  obtain ⟨col, row⟩ := pattern_pairs (h.perm p q) ht paired
  change pointCount (relabel R p q) 20 (excessIndex 0) = 2 at col
  change pointCount (relabel (flip R) q p) 26 (excessIndex 0) = 2 at row
  rw [pointCount_relabel, hp] at col
  rw [pointCount_relabel, hq] at row
  have zEq := pair_unique h bound arc.1 (show Pair R x (q (excessIndex 0)) from col)
  have yEq := pair_injective h bound arc.2.1 (pair_flip h.transpose
    (show Pair (flip R) l (p (excessIndex 0)) from row))
  rw [yEq,zEq]
  change tailBlock (relabel R p q) 0 0 = true
  rw [paired]
  decide +kernel

theorem reciprocal_of_4396 {b c : Fin 3 → Vector V 35}
    (catalogue : Catalogue)
    (classified : ∀ S : Inc, ValidInc 35 S → HasTree 35 S →
      tailBlock S = patternOf 4396 → Supports b c S)
    (h : ValidInc 35 R) (bound : Bounded R) (bad : ¬ Supports b c R)
    {z y : V} (arc : Arc R x z y l) : Arc R y l x z :=
  (reciprocal_iff h bound).mp (crossed_of_4396 catalogue classified h bound bad) x z y l arc

end Cage70.Geometry.FiveCycles
#print axioms Cage70.Geometry.FiveCycles.five_patterns
#print axioms Cage70.Geometry.FiveCycles.normalize_heavy
#print axioms Cage70.Geometry.FiveCycles.pattern_pairs
#print axioms Cage70.Geometry.FiveCycles.crossed_of_4396
#print axioms Cage70.Geometry.FiveCycles.reciprocal_of_4396
