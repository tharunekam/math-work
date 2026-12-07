import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace W868.EarlierNeighbour
open SimpleGraph
variable {V : Type*} [LinearOrder V]

/-- A common neighbour strictly earlier than both ends. -/
def Witness (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ w : V, w < x ∧ w < y ∧ G.Adj w x ∧ G.Adj w y

theorem witness_comm (G : SimpleGraph V) (x y : V) : Witness G x y ↔ Witness G y x := by
  constructor <;> rintro ⟨w,a,b,c,d⟩ <;> exact ⟨w,b,a,d,c⟩

def red (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Witness G x y
  symm := ⟨fun x y h => ⟨h.1.symm,fun w => h.2 ((witness_comm G x y).2 w)⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

def blue (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Witness G x y
  symm := ⟨fun x y h => ⟨h.1.symm,(witness_comm G x y).1 h.2⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

theorem split (G : SimpleGraph V) : red G ⊔ blue G = G := by
  ext x y
  change ((G.Adj x y ∧ ¬ Witness G x y) ∨ (G.Adj x y ∧ Witness G x y)) ↔ G.Adj x y
  tauto

theorem red_free (G : SimpleGraph V) : (red G).CliqueFree 3 := by
  intro s hs
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp hs
  have small (a b c : V) (ab : a < b) (ac : a < c)
      (e : (red G).Adj a b) (f : (red G).Adj a c) (g : (red G).Adj b c) : False :=
    g.2 ⟨a,ab,ac,e.1,f.1⟩
  rcases lt_or_gt_of_ne xy.ne with a | a
  · rcases lt_or_gt_of_ne xz.ne with b | b
    · exact small x y z a b xy xz yz
    · exact small z x y b (b.trans a) xz.symm yz.symm xy
  · rcases lt_or_gt_of_ne yz.ne with b | b
    · exact small y x z a b xy.symm yz xz
    · exact small z x y (b.trans a) b xz.symm yz.symm xy

private theorem noFour (G : SimpleGraph V) (free : G.CliqueFree 4) (a b c d : V)
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  classical
  have one : G.IsNClique 1 {d} := by simp
  have two : G.IsNClique 2 {c,d} := one.insert (by simpa using cd)
  have three : G.IsNClique 3 {b,c,d} := two.insert (by simp [bc,bd])
  exact (three.insert (a := a) (by simp [ab,ac,ad])).not_cliqueFree free

/-- Every blue neighbourhood is properly coloured by its centre's strict initial
segment, even retaining all original edges between its vertices. -/
theorem colour_blue_neighbourhood (G : SimpleGraph V) (free : G.CliqueFree 4) (x : V) :
    ∃ paint : {y : V // (blue G).Adj x y} → Set.Iio x,
      ∀ u v, G.Adj u.val v.val → paint u ≠ paint v := by
  classical
  let T := {y : V // (blue G).Adj x y}
  have existsW (u : T) : ∃ w : V, w < x ∧ w < u.val ∧ G.Adj w x ∧ G.Adj w u.val :=
    u.property.2
  choose w ltX _ toX toU using existsW
  refine ⟨fun u => ⟨w u,ltX u⟩, ?_⟩
  intro u v uv eq
  have same : w u = w v := congrArg Subtype.val eq
  have wv : G.Adj (w u) v.val := by rw [same]; exact toU v
  exact noFour G free (w u) x u.val v.val (toX u) (toU u) wv
    u.property.1 v.property.1 uv

/-- On the usual enumeration of a countable graph, the palette at x is Fin x. -/
theorem finite_blue_neighbourhood (G : SimpleGraph ℕ) (free : G.CliqueFree 4) (x : ℕ) :
    ∃ paint : {y : ℕ // (blue G).Adj x y} → Fin x,
      ∀ u v, G.Adj u.val v.val → paint u ≠ paint v := by
  obtain ⟨f,hf⟩ := colour_blue_neighbourhood G free x
  refine ⟨fun u => ⟨(f u).val,(f u).property⟩, ?_⟩
  intro u v uv eq
  apply hf u v uv
  exact Subtype.ext (congrArg Fin.val eq)

end W868.EarlierNeighbour

#print axioms W868.EarlierNeighbour.split
#print axioms W868.EarlierNeighbour.red_free
#print axioms W868.EarlierNeighbour.colour_blue_neighbourhood
#print axioms W868.EarlierNeighbour.finite_blue_neighbourhood
