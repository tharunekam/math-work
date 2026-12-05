import BosePhaseRectangles
import CertifiedPhasePrimeRows

namespace W91.PhaseRectangle211

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 211) := ⟨by decide⟩
private abbrev F := ZMod 211
private abbrev Q := QuadraticAlgebra F (-130) 87
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def baby : Array (State F) := #[(1,0),(0,1),(81,87),(84,54),(154,140),(157,96),(180,69),(103,64),(120,185),(4,179),(151,174),(168,97),(50,167),(23,20),(143,75),(167,127),(159,33)]
private def c (i : ℕ) : State F := (baby[i]?).getD (0,0)

private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 81 87),(true,pt 157 96),(false,pt 151 174),(true,pt 97 28),(true,pt 81 205),(false,pt 193 50),(true,pt 56 35),(true,pt 108 142),(true,pt 197 102),(true,pt 105 205),(false,pt 15 184),(true,pt 57 138),(false,pt 27 174),(false,pt 210 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 81 87),(true,pt 157 96),(false,pt 151 174),(true,pt 97 28),(true,pt 81 205),(false,pt 193 50),(true,pt 56 35),(true,pt 108 142),(true,pt 197 102),(true,pt 105 205),(false,pt 15 184),(true,pt 57 138),(false,pt 27 174),(false,pt 210 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 84 54),(true,pt 103 64),(false,pt 143 75),(false,pt 58 205),(true,pt 31 38),(true,pt 63 114),(true,pt 191 84),(true,pt 35 62),(true,pt 80 12),(true,pt 82 178),(false,pt 194 78),(false,pt 197 0),(false,pt 196 0)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 81 87),(false,pt 154 140),(false,pt 120 185),(true,pt 141 76),(false,pt 116 31),(true,pt 103 29),(true,pt 30 153),(false,pt 139 118),(false,pt 169 136),(true,pt 173 119),(false,pt 12 7),(false,pt 104 0),(false,pt 55 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(true,pt 84 54),(false,pt 180 69),(false,pt 50 167),(false,pt 11 85),(true,pt 36 141),(true,pt 195 14),(false,pt 96 146),(true,pt 19 37),(true,pt 158 168),(false,pt 25 208),(false,pt 88 0),(false,pt 148 0)]⟩,
  ⟨53,1,[(true,pt 0 1),(true,pt 84 54),(false,pt 180 69),(true,pt 23 20),(false,pt 13 61),(false,pt 51 162),(true,pt 39 3),(false,pt 140 173),(false,pt 47 204),(false,pt 59 18)]⟩]

private def g0 : List (ℕ × State F) := [(15,178,23),(15,153,154),(15,166,80),(15,113,127)]
private theorem h0 : piecesOK 15 (130 : F) c (113,127) g0 (199,180) = true := by decide

private def g1 : List (ℕ × State F) := [(15,185,3),(15,48,185),(15,72,22),(15,48,147)]
private theorem h1 : piecesOK 15 (130 : F) c (48,147) g1 (113,127) = true := by decide

private def g2 : List (ℕ × State F) := [(15,99,34),(15,173,194),(15,146,149),(15,50,68)]
private theorem h2 : piecesOK 15 (130 : F) c (50,68) g2 (48,147) = true := by decide

private def g3 : List (ℕ × State F) := [(15,106,66),(15,131,42),(2,128,190)]
private theorem h3 : piecesOK 15 (130 : F) c (128,190) g3 (50,68) = true := by decide

private def chunks : List (ℕ × State F) := ((g0 ++ g1) ++ (g2 ++ g3))

theorem window : ∀ i : Fin 425,
    (W91.BosePhaseWindow.states (87 : F) 130 199 180 i.val).1 ≠ 1 := by
  have ht : piecesOK 15 (130 : F) c (128,190) chunks (199,180) = true :=
    (piecesOK_join (piecesOK_join h0 h1) (piecesOK_join h2 h3))
  have he : ((128,190) : State F) = scale (130 : F) (199,180) := by decide
  rw [he] at ht
  exact avoid_of_rectangles 87 130 130 (199,180) 212 15 c chunks
    (by decide) (by decide) (by decide) ht (by decide)

theorem interval : 211 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (44095 : ℕ)) := by
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 44520 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 211 (by decide) (ZMod.card 211)
    87 130 199 180 hc (by decide) 425 (by decide) window

end W91.PhaseRectangle211
