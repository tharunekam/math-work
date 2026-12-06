import RamseyConferenceBorder
import RamseyConferenceTwoSquares
import RamseyFourSquareCancel

namespace Erdos77RowBalls

open Erdos77Bounds Erdos77Conference Erdos77RationalFrames
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At exact conference order in a real Ramsey avoider, the order is a
sum of two rational squares. This uses the bordered integral Gram table
and the explicit rational four-dimensional cancellation. -/
theorem conference_order_two_rational_squares (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1) :
    ∃u v : ℚ,u^2+v^2=Fintype.card V := by
  classical
  have m:=borderedConference_gram G hk bp cap red blue order
  let C:=borderedConference G
  have gram (i j : Option V) : (∑x,C i x*C j x)=if i=j then (Fintype.card V:ℤ) else 0 := by
    have z:=congrArg (fun A : Matrix (Option V) (Option V) ℤ=>A i j) m
    change (∑x,C i x*C j x)=(Fintype.card V:ℤ)*(1:Matrix (Option V) (Option V) ℤ) i j at z
    by_cases e : i=j <;> simpa only [Matrix.one_apply,e,if_true,if_false,mul_one,mul_zero] using z
  have frame : ScaledFrame (Fintype.card V) (Option V) := by
    refine ⟨fun i j=>(C i j:ℚ),?_⟩
    intro i j
    dsimp only [dot]
    by_cases e : i=j
    · rw [if_pos e]
      have z:=gram i j
      rw [if_pos e] at z
      exact_mod_cast z
    · rw [if_neg e]
      have z:=gram i j
      rw [if_neg e] at z
      exact_mod_cast z
  let equiv : Option V ≃ Fin (4*B+2) := Fintype.equivOfCardEq
    (by rw [Fintype.card_option,Fintype.card_fin,order];omega)
  exact rational_two_squares_of_frame (by omega) B (reindex_frame equiv frame)

/-- The classical sum-of-two-squares conference-graph obstruction,
specialized to every graph attaining the finite Ramsey order bound. -/
theorem conference_order_two_natural_squares (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1) :
    ∃u v : ℕ,Fintype.card V=u^2+v^2 := by
  obtain ⟨a,b,h⟩:=conference_order_two_rational_squares G hk bp cap red blue order
  exact integral_two_squares_of_rational h

/-- Even an upper bound on the off-diagonal threshold is enough for this
one-unit improvement. If it is strict, the earlier conference inequality
already suffices. At equality, the rational two-square exception applies. -/
theorem diagonalRamsey_bound_of_two_square_obstruction (k B : ℕ) (hk : 3≤k) (bp : 0<B)
    (upper : SimpleGraph.classicalRamsey (k-2) k≤B)
    (obstruction : ¬∃u v : ℚ,u^2+v^2=((4*B+1:ℕ):ℚ)) :
    SimpleGraph.diagonalRamsey k≤4*B+1 := by
  classical
  by_contra! bad
  have global:=diagonalRamsey_le_four_offdiag_add_two k hk
  have cap : B=SimpleGraph.classicalRamsey (k-2) k:=by omega
  obtain ⟨G,r,b⟩:=exists_ramseyFree_of_lt (k:=k) (l:=k) bad
  obtain ⟨u,v,h⟩:=conference_order_two_rational_squares G (by omega) bp cap r b
    (Fintype.card_fin (4*B+1))
  exact obstruction ⟨u,v,by simpa only [Fintype.card_fin] using h⟩

/-- Three direct arithmetic applications, allowing any independent proof
of the displayed off-diagonal upper inputs. -/
theorem numerical_two_square_improvements :
    (SimpleGraph.classicalRamsey 3 5≤14 → SimpleGraph.diagonalRamsey 5≤57) ∧
    (SimpleGraph.classicalRamsey 6 8≤590 → SimpleGraph.diagonalRamsey 8≤2361) ∧
    (SimpleGraph.classicalRamsey 8 10≤7699 → SimpleGraph.diagonalRamsey 10≤30797) := by
  obtain ⟨p,q,r⟩:=excludes_conference_orders
  exact ⟨fun h=>diagonalRamsey_bound_of_two_square_obstruction 5 14 (by decide) (by decide) h p,
    fun h=>diagonalRamsey_bound_of_two_square_obstruction 8 590 (by decide) (by decide) h q,
    fun h=>diagonalRamsey_bound_of_two_square_obstruction 10 7699 (by decide) (by decide) h r⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.conference_order_two_rational_squares
#print axioms Erdos77RowBalls.conference_order_two_natural_squares
#print axioms Erdos77RowBalls.diagonalRamsey_bound_of_two_square_obstruction
#print axioms Erdos77RowBalls.numerical_two_square_improvements
