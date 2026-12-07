import GhostMixed
import AdaptiveRace

noncomputable section
open Set
open scoped Classical
namespace WastlundGhostFixedRace

open WastlundGhostStatistic WastlundGhostDeletion WastlundAdaptiveRace
variable {R C : Type*} [Fintype R] [Fintype C]

def raw (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ) (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    WastlundGhostMixed.fullValue H (fun r j => (v j).2 r) (fun j => (v j).1) z else 0

def increment (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ)
    (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    recorded H (fun r j => (v j).2 r) (fun j => (v j).1) z ((ghostColumns p).card+1) else 0

end WastlundGhostFixedRace
