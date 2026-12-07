import Mathlib
import W868Draft.JohnsonEightLocal
import W868Draft.RowSensitivity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.BareDictionaries
open SimpleGraph W868.JohnsonEight W868.OnlineHistories

variable {I V : Type*} [LinearOrder I]

/-- These reports contain a root and its earlier-neighbour set, but none of
the edges between members of that set. -/
abbrev Row (I : Type*) := I × Set I

def row (G : SimpleGraph I) (x : I) : Row I := (x,{y | y < x ∧ G.Adj y x})
def full (x : I) : Row I := (x,Set.Iio x)

/-- A state dictionary can identify different edges. It must send each
actually appearing edge to an edge and each actually appearing triangle
to its three incidence vectors, in the oriented order of presentation. -/
structure Dictionary (I V : Type*) [LinearOrder I] (K : SimpleGraph V) where
  code : Row I → Row I → V → Bool
  edge : ∀ (G : SimpleGraph I), G.CliqueFree 4 → ∀ x y, x < y → G.Adj x y →
    EdgeVec K (code (row G x) (row G y))
  face : ∀ (G : SimpleGraph I), G.CliqueFree 4 → ∀ x y z, x < y → y < z →
    G.Adj x y → G.Adj x z → G.Adj y z →
    add (code (row G x) (row G y)) (code (row G x) (row G z)) =
      code (row G y) (row G z)

private theorem centre (a b x : I) (hx : x = a ∨ x = b) :
    row (twoCentres a b) x = full x := by
  apply Prod.ext
  · rfl
  ext u
  exact ⟨fun h => h.1, fun lt => ⟨lt,Or.inl ⟨lt,hx⟩⟩⟩

private theorem first (G : SimpleGraph (Fin 5)) : row G 0 = full 0 := by
  apply Prod.ext
  · rfl
  ext u
  exact ⟨fun h => h.1, fun lt => (Fin.not_lt_zero u lt).elim⟩

/-- All six required faces are witnessed by separate real plays on the same
five ordered indices, with identical reports at every reused endpoint. -/
theorem faces_are_plays (i j : Fin 5) (hi : 0 < i) (hij : i < j) :
    ∃ G : SimpleGraph (Fin 5), G.CliqueFree 4 ∧
      row G 0 = full 0 ∧ row G i = full i ∧ row G j = full j ∧
      G.Adj 0 i ∧ G.Adj 0 j ∧ G.Adj i j := by
  refine ⟨twoCentres i j,twoCentres_free i j,first _,centre i j i (Or.inl rfl),
    centre i j j (Or.inr rfl),Or.inl ⟨hi,Or.inl rfl⟩,
    Or.inl ⟨hi.trans hij,Or.inr rfl⟩,Or.inl ⟨hij,Or.inr rfl⟩⟩

private theorem cancel_row {A B C : V → Bool} (h : add A B = add A C) : B = C := by
  funext z
  have hz := congrFun h z
  change xor (A z) (B z) = xor (A z) (C z) at hz
  cases ha : A z <;> cases hb : B z <;> cases hc : C z <;> simp_all

/-- Five ordered roots already forbid such a dictionary for every K4-free
target, without any requirement that unrelated report states map injectively. -/
theorem no_dictionary_five (K : SimpleGraph V) (free : K.CliqueFree 4) :
    IsEmpty (Dictionary (Fin 5) V K) := by
  refine ⟨fun D => ?_⟩
  let a (i : Fin 4) := D.code (full (0 : Fin 5)) (full i.succ)
  have spoke (i : Fin 4) : EdgeVec K (a i) := by
    let G := twoCentres i.succ i.succ
    have hi : 0 < i.succ := Fin.succ_pos i
    have positive : G.Adj 0 i.succ := Or.inl ⟨hi,Or.inl rfl⟩
    have rowi : row G i.succ = full i.succ := centre _ _ _ (Or.inl rfl)
    simpa only [a,first G,rowi] using D.edge G (twoCentres_free _ _) 0 i.succ hi positive
  have paired (i j : Fin 4) (lt : i < j) : EdgeVec K (add (a i) (a j)) := by
    have hi := Fin.succ_pos i
    have ij : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr lt
    obtain ⟨G,hG,h0,h1,h2,e1,e2,e12⟩ := faces_are_plays _ _ hi ij
    have face := D.face G hG 0 _ _ hi ij e1 e2 e12
    have e := D.edge G hG _ _ ij e12
    rw [h0,h1,h2] at face
    rw [h1,h2] at e
    change EdgeVec K (add (D.code (full 0) (full i.succ)) (D.code (full 0) (full j.succ)))
    rw [face]
    exact e
  have s0 := spoke 0
  have s1 := spoke 1
  have s2 := spoke 2
  have s3 := spoke 3
  have s01 := paired 0 1 (by decide)
  have s02 := paired 0 2 (by decide)
  have s03 := paired 0 3 (by decide)
  have s12 := paired 1 2 (by decide)
  have s13 := paired 1 3 (by decide)
  have s23 := paired 2 3 (by decide)
  have t2 : add (add (a 0) (a 1)) (a 2) = fun _ => false := by
    apply star_collapse (G := K) <;> assumption
  have t3 : add (add (a 0) (a 1)) (a 3) = fun _ => false := by
    apply star_collapse (G := K) <;> assumption
  have same := cancel_row (t2.trans t3.symm)
  have zero : add (a 2) (a 3) = fun _ => false := by
    rw [same]
    funext z
    cases h : a 3 z <;> simp [add,h]
  rw [zero] at s23
  obtain ⟨x,y,xy,empty⟩ := s23
  have impossible := congrFun empty x
  simp [edgePair,add,atom,xy.ne] at impossible

/-- Four points of the even-parity binary plane. Their six nonzero
differences are precisely the three edges of a triangle, each used twice. -/
private def word (x : Fin 4) (t : Fin 3) : Bool :=
  match x.val,t.val with
  | 1,0 | 1,1 | 2,0 | 2,2 | 3,1 | 3,2 => true
  | _,_ => false

private def delta (x y : Fin 4) : Fin 3 → Bool := add (word x) (word y)

private theorem delta_face (x y z : Fin 4) :
    add (delta x y) (delta x z) = delta y z := by
  funext t
  cases hx : word x t <;> cases hy : word y t <;> cases hz : word z t <;>
    simp [delta,add,hx,hy,hz]

private theorem delta_edge (x y : Fin 4) (lt : x < y) :
    EdgeVec (completeGraph (Fin 3)) (delta x y) := by
  have table : ∀ i j : Fin 4, i < j → ∃ p q : Fin 3, p ≠ q ∧
      ∀ t, delta i j t = xor (decide (t = p)) (decide (t = q)) := by decide
  obtain ⟨p,q,pq,h⟩ := table x y lt
  refine ⟨p,q,pq,?_⟩
  funext t
  by_cases a : t = p <;> by_cases b : t = q <;>
    simpa [edgePair,add,atom,a,b] using h t

/-- In fact the entire four-index game, not just its three apex spokes,
has one triangle-preserving dictionary. It ignores the reports' second
coordinates. No four-index colouring counterexample follows from this. -/
theorem dictionary_four :
    (completeGraph (Fin 3)).CliqueFree 4 ∧
      Nonempty (Dictionary (Fin 4) (Fin 3) (completeGraph (Fin 3))) := by
  constructor
  · by_contra b
    obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp b
    have lim := Fintype.card_le_of_injective f f.injective
    norm_num at lim
  · exact ⟨{
      code := fun p q => delta p.1 q.1
      edge := fun _ _ x y h _ => delta_edge x y h
      face := fun _ _ x y z _ _ _ _ _ => delta_face x y z
    }⟩

end W868.BareDictionaries

#print axioms W868.BareDictionaries.faces_are_plays
#print axioms W868.BareDictionaries.no_dictionary_five
#print axioms W868.BareDictionaries.dictionary_four
