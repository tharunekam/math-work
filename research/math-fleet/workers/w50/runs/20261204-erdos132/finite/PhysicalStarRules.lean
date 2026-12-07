import StarRuleGeometry
import SparseCircleRestriction

namespace Erdos132.PhysicalStarRules
open Erdos132.StarTrie Erdos132.StarRuleGeometry Erdos132.PatternRestriction

def recode {k : Nat} (u : Fin k ↪ Fin 5) (c : Nat) : Nat :=
  if h : c < k then (u ⟨c,h⟩).val else 0

def Agrees {n : Nat} (g : Colouring n 5) (base : Base) (last : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j : Fin n, i ≠ j → (label g i j).val = edge base last f i.val j.val

/-- A leaf that exhibits a forbidden subconfiguration excludes every physical
realization of every completion of its spokes. -/
theorem reject_forbidden {m n k : Nat} (small : Colouring m k) (g : Colouring n 5)
    (base : Base) (last : Nat) (r : Rule) (f : Nat → Nat)
    (agree : ∀ l ∈ r, f l.1 = l.2) (large : Agrees g base last f)
    (v : Fin m ↪ Fin n) (u : Fin k ↪ Fin 5)
    (check : fits base last r (fun a b => (small a b).val)
      (fun a => (v a).val) (recode u)) (bad : ¬ Realizable small) : ¬ Realizable g := by
  apply forbidden_subpattern (h := bad)
  refine ⟨v,u,?_⟩
  intro a b ne
  have forward (x y : Fin m) (lt : x < y) : label g (v x) (v y) = u (small x y) := by
    apply Fin.ext
    rw [large _ _ (v.injective.ne lt.ne)]
    have h := fits_edges base last r f agree _ _ _ check x y lt
    simpa only [recode,dif_pos (small x y).isLt] using h
  rcases lt_or_gt_of_ne ne with lt | gt
  · simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using forward a b lt
  · have h := forward b a gt
    rw [show label g (v a) (v b) = label g (v b) (v a) by
      simp only [label,min_comm (v a) (v b),max_comm (v a) (v b)]]
    simpa only [label,min_eq_right gt.le,max_eq_left gt.le] using h

/-- At a circle leaf the two poles and the three common sites are explicit. -/
theorem reject_circles {n : Nat} (g : Colouring n 5) (base : Base)
    (last : Nat) (r : Rule) (f : Nat → Nat) (agree : ∀ l ∈ r, f l.1 = l.2)
    (large : Agrees g base last f) (v : Fin 5 ↪ Fin n) (p q : Nat)
    (check : circles base last r (fun a => (v a).val) p q) : ¬ Realizable g := by
  have radii (k : Fin 3) :
      (label g (v 0) (v ⟨k.val+2,by omega⟩)).val = p ∧
      (label g (v 1) (v ⟨k.val+2,by omega⟩)).val = q := by
    have zero : (0 : Fin 5) ≠ ⟨k.val+2,by omega⟩ := by intro h; have e := congrArg Fin.val h; change 0 = k.val+2 at e; omega
    have one : (1 : Fin 5) ≠ ⟨k.val+2,by omega⟩ := by intro h; have e := congrArg Fin.val h; change 1 = k.val+2 at e; omega
    rw [large _ _ (v.injective.ne zero),large _ _ (v.injective.ne one)]
    exact circle_edges base last r f agree _ p q check k
  apply Erdos132.SparseCircleRestriction.no_column g v
  · exact Fin.ext ((radii 0).1.trans (radii 1).1.symm)
  · exact Fin.ext ((radii 0).1.trans (radii 2).1.symm)
  · exact Fin.ext ((radii 0).2.trans (radii 1).2.symm)
  · exact Fin.ext ((radii 0).2.trans (radii 2).2.symm)

end Erdos132.PhysicalStarRules
#print axioms Erdos132.PhysicalStarRules.reject_forbidden
#print axioms Erdos132.PhysicalStarRules.reject_circles
