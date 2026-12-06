import PhaseRectangle65521Checks00
import PhaseRectangle65521Checks01
import PhaseRectangle65521Checks02
import PhaseRectangle65521Checks03
import PhaseRectangle65521Checks04
import PhaseRectangle65521Checks05
import PhaseRectangle65521Checks06
import PhaseRectangle65521Checks07

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

private def chunks : List (ℕ × State F) := ((((((g0 ++ g1) ++ (g2 ++ g3)) ++ ((g4 ++ g5) ++ (g6 ++ g7))) ++ (((g8 ++ g9) ++ (g10 ++ g11)) ++ ((g12 ++ g13) ++ (g14 ++ g15)))) ++ ((((g16 ++ g17) ++ (g18 ++ g19)) ++ ((g20 ++ g21) ++ (g22 ++ g23))) ++ (((g24 ++ g25) ++ (g26 ++ g27)) ++ ((g28 ++ g29) ++ (g30 ++ g31))))) ++ (((((g32 ++ g33) ++ (g34 ++ g35)) ++ ((g36 ++ g37) ++ (g38 ++ g39))) ++ (((g40 ++ g41) ++ (g42 ++ g43)) ++ ((g44 ++ g45) ++ (g46 ++ g47)))) ++ ((((g48 ++ g49) ++ (g50 ++ g51)) ++ ((g52 ++ g53) ++ (g54 ++ g55))) ++ (((g56 ++ g57) ++ (g58 ++ g59)) ++ ((g60 ++ g61) ++ (g62 ++ g63))))))

theorem window : ∀ i : Fin 131045,
    (W91.BosePhaseWindow.states (20617 : F) 47816 43549 51612 i.val).1 ≠ 1 := by
  have ht : piecesOK 256 (47816 : F) c (16083,30927) chunks (43549,51612) = true :=
    (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join h0 h1) (piecesOK_join h2 h3)) (piecesOK_join (piecesOK_join h4 h5) (piecesOK_join h6 h7))) (piecesOK_join (piecesOK_join (piecesOK_join h8 h9) (piecesOK_join h10 h11)) (piecesOK_join (piecesOK_join h12 h13) (piecesOK_join h14 h15)))) (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join h16 h17) (piecesOK_join h18 h19)) (piecesOK_join (piecesOK_join h20 h21) (piecesOK_join h22 h23))) (piecesOK_join (piecesOK_join (piecesOK_join h24 h25) (piecesOK_join h26 h27)) (piecesOK_join (piecesOK_join h28 h29) (piecesOK_join h30 h31))))) (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join h32 h33) (piecesOK_join h34 h35)) (piecesOK_join (piecesOK_join h36 h37) (piecesOK_join h38 h39))) (piecesOK_join (piecesOK_join (piecesOK_join h40 h41) (piecesOK_join h42 h43)) (piecesOK_join (piecesOK_join h44 h45) (piecesOK_join h46 h47)))) (piecesOK_join (piecesOK_join (piecesOK_join (piecesOK_join h48 h49) (piecesOK_join h50 h51)) (piecesOK_join (piecesOK_join h52 h53) (piecesOK_join h54 h55))) (piecesOK_join (piecesOK_join (piecesOK_join h56 h57) (piecesOK_join h58 h59)) (piecesOK_join (piecesOK_join h60 h61) (piecesOK_join h62 h63))))))
  have he : ((16083,30927) : State F) = scale (47816 : F) (43549,51612) := by decide
  rw [he] at ht
  exact avoid_of_rectangles 20617 47816 47816 (43549,51612) 65522 256 c chunks
    (by decide) (by decide) (by decide) ht (by decide)

theorem interval : 65521 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (4292870395 : ℕ)) := by
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 4293001440 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 65521 (by decide) (ZMod.card 65521)
    20617 47816 43549 51612 hc (by decide) 131045 (by decide) window

end W91.PhaseRectangle65521
