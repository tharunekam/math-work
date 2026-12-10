import ClassifierHall

/-!
# A single row union for each geometric obstruction

No graph assumptions enter the equalities. On any numeric row table, a
test for membership in the union of neighbor rows is equivalent to the
earlier existential search over intermediate vertices. Session
sess-20261210-0059-a615.
-/

namespace Cage70.PartialHall
open Finset

private theorem hits_or (a b c : ℕ) :
    (a ||| b) &&& c ≠ 0 ↔ a &&& c ≠ 0 ∨ b &&& c ≠ 0 := by
  rw [Nat.and_or_distrib_right]
  by_cases h : a &&& c = 0
  · simp [h]
  · simp [Nat.or_eq_zero_iff, h]

def gatherRows {n : ℕ} (rows : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | y :: ys => rows y ||| gatherRows rows ys

theorem gatherRows_hit {n : ℕ} (rows : Fin n → ℕ) (ys : List (Fin n)) (z : Fin n) :
    gatherRows rows ys &&& rows z ≠ 0 ↔ ∃ y ∈ ys, rowNear rows y z := by
  induction ys with
  | nil => simp [gatherRows]
  | cons y ys ih =>
    rw [gatherRows, hits_or, ih]
    simp [rowNear]

def nearRows {n : ℕ} (rows : Fin n → ℕ) (x : Fin n) : ℕ :=
  rows x ||| gatherRows rows ((List.finRange n).filter (fun y => decide (rowNear rows x y)))

theorem nearRows_hit {n : ℕ} (rows : Fin n → ℕ) (x z : Fin n) :
    nearRows rows x &&& rows z ≠ 0 ↔
      rowNear rows x z ∨ ∃ y, rowNear rows x y ∧ rowNear rows y z := by
  rw [nearRows, hits_or, gatherRows_hit]
  simp [rowNear]

def fastBall {n : ℕ} (rows : Fin n → ℕ) (x : Fin n) : Finset (Fin n) :=
  let near := nearRows rows x
  univ.filter (fun z => z = x ∨ near &&& rows z ≠ 0)

theorem fastBall_eq {n : ℕ} (rows : Fin n → ℕ) (x : Fin n) :
    fastBall rows x = rowFourBall rows x := by
  ext z
  simp only [fastBall, rowFourBall, mem_filter, nearRows_hit]

def fastFront {n : ℕ} (rows : Fin n → ℕ) (x : Fin n)
    (K T : Finset (Fin n)) : Finset (Fin n) :=
  let near := gatherRows rows ((List.finRange n).filter (fun y => decide (y ∈ T)))
  univ.filter (fun z => (z ∈ T ∨ near &&& rows z ≠ 0) ∧ z ≠ x ∧ z ∉ K)

theorem fastFront_eq {n : ℕ} (rows : Fin n → ℕ) (x : Fin n)
    (K T : Finset (Fin n)) :
    fastFront rows x K T = T.biUnion (rowFront rows x K) := by
  ext z
  simp only [fastFront, mem_filter, mem_univ, true_and, gatherRows_hit,
    List.mem_filter, List.mem_finRange, decide_eq_true_eq, mem_biUnion, rowFront]
  constructor
  · rintro ⟨hz, hx, hk⟩
    rcases hz with ht | ⟨y, hy, hyz⟩
    · exact ⟨z, ht, Or.inl rfl, hx, hk⟩
    · exact ⟨y, hy, Or.inr hyz, hx, hk⟩
  · rintro ⟨y, hy, hyz, hx, hk⟩
    refine ⟨?_, hx, hk⟩
    rcases hyz with rfl | hz
    · exact Or.inl hy
    · exact Or.inr ⟨y, hy, hz⟩

end Cage70.PartialHall

namespace Cage70.Checker
open Cage70.PartialHall

def fastRadiusSide (ap al fp : ℕ) (x : Lab) : Bool :=
  let rows := upperRowTable ap al fp
  decide ((fastBall (upperRowAt rows) x).card < 31)

theorem fastRadiusSide_eq (ap al fp : ℕ) (x : Lab) :
    fastRadiusSide ap al fp x = checkRadiusSide ap al fp x := by
  simp only [fastRadiusSide, checkRadiusSide, fastBall_eq]

def fastHallSide (ap al fp : ℕ) (x : Lab) (choice : ℕ) : Bool :=
  let rows := upperRowTable ap al fp
  let K := hallLayer ap x
  let T := hallSelection ap x choice
  decide (T ⊆ K ∧ (fastFront (upperRowAt rows) x K T).card < 4 * T.card)

theorem fastHallSide_eq (ap al fp : ℕ) (x : Lab) (choice : ℕ) :
    fastHallSide ap al fp x choice = checkHallSide ap al fp x choice := by
  simp only [fastHallSide, checkHallSide, fastFront_eq]

open private setBit2 checkSym applyForbOrbit checkDeadSide addEdgeList treeEdgesList
  from ClassifierSym

def checkHallFast (b c : Models) : HallCert → ℕ → ℕ → ℕ → ℕ → Bool
  | .hallPoint x choice, ap, al, fp, _ => fastHallSide ap al fp x choice
  | .hallLine x choice, ap, al, _, fl => fastHallSide al ap fl x choice
  | .radiusPoint x, ap, al, fp, _ => fastRadiusSide ap al fp x
  | .radiusLine x, ap, al, _, fl => fastRadiusSide al ap fl x
  | .deadPoint x, ap, al, fp, _ => checkDeadSide 35 ap al fp x.val
  | .deadLine x, ap, al, _, fl => checkDeadSide 35 al ap fl x.val
  | .model w, ap, _, _, _ =>
      decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL)
  | .split p l yes no, ap, al, fp, fl =>
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkHallFast b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHallFast b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)
  | .symSplit p l s yes no, ap, al, fp, fl =>
      let f := applyForbOrbit 35 fp fl p l s
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkSym 35 ap al fp fl p l s &&
      checkHallFast b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHallFast b c no ap al f.1 f.2

theorem checkHallFast_eq (b c : Models) (cert : HallCert) (ap al fp fl : ℕ) :
    checkHallFast b c cert ap al fp fl = checkHall b c cert ap al fp fl := by
  induction cert generalizing ap al fp fl with
  | deadPoint _ => rfl
  | deadLine _ => rfl
  | model _ => rfl
  | hallPoint x choice => exact fastHallSide_eq ap al fp x choice
  | hallLine x choice => exact fastHallSide_eq al ap fl x choice
  | radiusPoint x => exact fastRadiusSide_eq ap al fp x
  | radiusLine x => exact fastRadiusSide_eq al ap fl x
  | split p l yes no iy ino => simp only [checkHallFast, checkHall, iy, ino]
  | symSplit p l s yes no iy ino => simp only [checkHallFast, checkHall, iy, ino]

def checkFromHallFast (b c : Models) (cert : HallCert) (edges absent : List (ℕ × ℕ)) : Bool :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  checkHallFast b c cert a.1 a.2 f.1 f.2

theorem checkFromHallFast_eq (b c : Models) (cert : HallCert) (edges absent : List (ℕ × ℕ)) :
    checkFromHallFast b c cert edges absent = checkFromHall b c cert edges absent := by
  unfold checkFromHallFast checkFromHall
  exact checkHallFast_eq _ _ _ _ _ _ _

end Cage70.Checker
#print axioms Cage70.PartialHall.fastBall_eq
#print axioms Cage70.PartialHall.fastFront_eq
#print axioms Cage70.Checker.fastRadiusSide_eq
#print axioms Cage70.Checker.fastHallSide_eq
#print axioms Cage70.Checker.checkHallFast_eq
#print axioms Cage70.Checker.checkFromHallFast_eq
