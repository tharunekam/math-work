import LinkRankTransport

/-! Equal-increment rectangles in a labelled quotient lift to genuine cube squares. -/

open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos86_erdos_86_R2 (flip_comm flip_invol no_square_of_c4_free)

noncomputable section

namespace MathFleet.W58.TranslationQuotient

open LinkRankTransport

variable {W : Type*} [AddCommGroup W] {n : ℕ}

/-- The additive label of a vertex. An even-shore quotient can include the parity
coordinate in this label, keeping the two shore cosets separate. -/
def syndrome (a : Fin n → W) (x : Cube n) : W := ∑ i, if x i then a i else 0

theorem syndrome_flip (a : Fin n → W) (ha : ∀ i, a i + a i = 0)
    (x : Cube n) (i : Fin n) :
    syndrome a (flip x i) = syndrome a x + a i := by
  classical
  let s := (univ : Finset (Fin n)).erase i
  have hother : (∑ j ∈ s, if (flip x i) j then a j else 0) =
      ∑ j ∈ s, if x j then a j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [LinkRankTransport.flip, Function.update_of_ne hji]
  have h1 := Finset.sum_erase_add (univ : Finset (Fin n))
    (fun j => if (flip x i) j then a j else 0) (mem_univ i)
  have h2 := Finset.sum_erase_add (univ : Finset (Fin n))
    (fun j => if x j then a j else 0) (mem_univ i)
  change (∑ j ∈ s, if (flip x i) j then a j else 0) +
    (if (flip x i) i then a i else 0) = syndrome a (flip x i) at h1
  change (∑ j ∈ s, if x j then a j else 0) +
    (if x i then a i else 0) = syndrome a x at h2
  rw [← h1, ← h2, hother]
  have hbit : (flip x i) i = !(x i) := by simp [LinkRankTransport.flip]
  rw [hbit]
  cases x i with
  | false => simp
  | true => simp [add_assoc, ha i]

/-- Retained flags of a fixed direction agree at vertices of equal label. -/
def Determined (G : SimpleGraph (Cube n)) (a : Fin n → W) : Prop :=
  ∀ (x y : Cube n), syndrome a x = syndrome a y → ∀ i,
    G.Adj x (flip x i) ↔ G.Adj y (flip y i)

/-- A quotient cell is occupied by the chosen representative direction for its
displacement. Displacements without host labels may be assigned `none`. -/
def cell (G : SimpleGraph (Cube n)) (a : Fin n → W)
    (rep : W → Option (Fin n)) (u v : W) : Prop :=
  ∃ i, rep (u+v) = some i ∧ a i = u+v ∧
    ∃ x, syndrome a x = u ∧ G.Adj x (flip x i)

/-- This is the finite geometric implication used by the density argument. -/
theorem no_equal_increment_square (G : SimpleGraph (Cube n))
    (hG : ¬ cycleGraph 4 ⊑ G) (a : Fin n → W) (det : Determined G a)
    (two : ∀ w : W, w + w = 0) (rep : W → Option (Fin n)) (u v d : W) (hd : d ≠ 0) :
    ¬ (cell G a rep u v ∧ cell G a rep u (v+d) ∧
       cell G a rep (u+d) v ∧ cell G a rep (u+d) (v+d)) := by
  rintro ⟨⟨i, hi, ai, x, hx, ex⟩, ⟨j, hj, aj, y, hy, ey⟩,
    ⟨j', hj', _, y', hy', ey'⟩, ⟨i', hi', _, x', hx', ex'⟩⟩
  have cross : (u+d)+v = u+(v+d) := by abel
  have diag : (u+d)+(v+d) = u+v := by
    calc
      _ = (u+v)+(d+d) := by abel
      _ = _ := by rw [two d, add_zero]
  rw [cross, hj] at hj'
  rw [diag, hi] at hi'
  have ej : j = j' := Option.some.inj hj'
  have ei : i = i' := Option.some.inj hi'
  subst j'
  subst i'
  have hij : i ≠ j := by
    intro e
    have hsum : (u+v)+d = (u+v)+0 := by
      calc
        _ = u+(v+d) := add_assoc _ _ _
        _ = a j := aj.symm
        _ = a i := congrArg a e.symm
        _ = u+v := ai
        _ = _ := (add_zero _).symm
    exact hd (add_left_cancel hsum)
  let z := flip (flip x i) j
  have hz : syndrome a z = u+d := by
    dsimp only [z]
    rw [syndrome_flip a (fun k => two (a k)), syndrome_flip a (fun k => two (a k)),
      hx, ai, aj]
    calc
      _ = (u+d)+((u+v)+(u+v)) := by abel
      _ = _ := by rw [two, add_zero]
  have xj : G.Adj x (flip x j) := (det y x (hy.trans hx.symm) j).mp ey
  have zi : G.Adj z (flip z i) := (det x' z (hx'.trans hz.symm) i).mp ex'
  have zj : G.Adj z (flip z j) := (det y' z (hy'.trans hz.symm) j).mp ey'
  have end_i : flip z i = flip x j := by
    change flip (flip (flip x i) j) i = flip x j
    calc
      _ = flip (flip (flip x j) i) i :=
        congrArg (fun y : Cube n => flip y i) (flip_comm x hij)
      _ = _ := flip_invol (flip x j) i
  have end_j : flip z j = flip x i := flip_invol (flip x i) j
  rw [end_i] at zi
  rw [end_j] at zj
  exact no_square_of_c4_free G hG x hij ⟨ex, zj.symm, zi, xj.symm⟩

#print axioms syndrome_flip
#print axioms no_equal_increment_square

end MathFleet.W58.TranslationQuotient
