import ExtensionAnchors
import Mathlib.Tactic

namespace Erdos132.SingletonClassUniqueness
open Finset
open Erdos132.PlanarGram (Plane sqDist)

theorem two_common {ι : Type*} [DecidableEq ι] (sites l m : Finset ι)
    (ls : l⊆sites) (ms : m⊆sites) (large : 8≤sites.card)
    (ld : sites.card≤l.card+3) (md : sites.card≤m.card+3) :
    ∃ x∈l∩m, ∃ y∈l∩m, x≠y := by
  have u : (l∪m).card≤sites.card := card_le_card (union_subset ls ms)
  have sum := card_union_add_card_inter l m
  apply one_lt_card.mp
  omega

theorem aligned_trilateration {ι : Type*} (p q : ι → Plane) (a b c : ι)
    (fa : q a=p a) (fb : q b=p b) (fc : q c=p c)
    (noncol : ExtensionAnchors.det (p a) (p b) (p c)≠0)
    (ranges : ∀ i, sqDist (p i) (p a)=sqDist (q i) (q a) ∧
      sqDist (p i) (p b)=sqDist (q i) (q b) ∧ sqDist (p i) (p c)=sqDist (q i) (q c)) :
    p=q := by
  funext i
  obtain ⟨ha,hb,hc⟩ := ranges i
  rw [fa] at ha
  rw [fb] at hb
  rw [fc] at hc
  calc
    p i = _ := ExtensionAnchors.reconstruct_actual _ _ _ _ noncol
    _ = ExtensionAnchors.reconstruct (p a) (p b) (p c)
        (sqDist (q i) (p a)) (sqDist (q i) (p b)) (sqDist (q i) (p c)) := by rw [ha,hb,hc]
    _ = q i := (ExtensionAnchors.reconstruct_actual _ _ _ _ noncol).symm

theorem forbidden_other_change {ι : Type*} (p q : ι → Plane) (a b c i j : ι)
    (fa : q a=p a) (fb : q b=p b) (fc : q c=p c)
    (noncol : ExtensionAnchors.det (p a) (p b) (p c)≠0)
    (ranges : ∀ v, sqDist (p v) (p a)=sqDist (q v) (q a) ∧
      sqDist (p v) (p b)=sqDist (q v) (q b) ∧ sqDist (p v) (p c)=sqDist (q v) (q c))
    (changed : sqDist (p i) (p j)≠sqDist (q i) (q j)) : False := by
  have eq := aligned_trilateration p q a b c fa fb fc noncol ranges
  subst q
  exact changed rfl

end Erdos132.SingletonClassUniqueness

#print axioms Erdos132.SingletonClassUniqueness.two_common
#print axioms Erdos132.SingletonClassUniqueness.aligned_trilateration
#print axioms Erdos132.SingletonClassUniqueness.forbidden_other_change
