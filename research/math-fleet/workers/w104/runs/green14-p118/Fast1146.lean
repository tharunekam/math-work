import ResData
import StripeCover
namespace Green14Packed.Sweep.Iteration.Residual1146
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def uniformStart := pinWidth 112 pins ⟨0,0, Green14Packed.lowMask (1*112)⟩

theorem stripe_coverage : fastCover 112 reds blues tree uniformStart = true := by decide +kernel

theorem sweep_closed : killed 112 (fun _ => Green14Packed.lowMask (218*112)) 6
    (packedStart 112 reds blues) = true := by decide +kernel

theorem no_coloring_stripe {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (assignments : agrees c pins) : False := by
  have real := pinWidth_sound 112 pins _ assignments (uniform_seed 112 c)
  obtain ⟨l, hl, live⟩ := fastCover_sound tree uniformStart stripe_coverage real
  exact killed_sound hl nr nb _ _ _ sweep_closed live

#print axioms no_coloring_stripe
end Green14Packed.Sweep.Iteration.Residual1146
