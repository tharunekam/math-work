import EightDistances
import LocalDistance2
import LocalDistance3
import LocalDistance4
import LocalDistance5
import LocalDistance6
import LocalDistance7
import LocalDistance8
import LocalDistance9

namespace W402

open SimpleGraph

theorem bounded_two_defects (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : Dyadic G :=
  suffice_eight_distances
    (fun _ _ H _ _ _ => LocalDistance2.complete H)
    (fun _ _ H _ _ _ => LocalDistance3.complete H)
    (fun _ _ H _ _ _ => LocalDistance4.complete H)
    (fun _ _ H _ _ _ => LocalDistance5.complete H)
    (fun _ _ H _ _ _ => LocalDistance6.complete H)
    (fun _ _ H _ _ _ => LocalDistance7.complete H)
    (fun _ _ H _ _ _ => LocalDistance8.complete H)
    (fun _ _ H _ _ _ => LocalDistance9.complete H)
    V G M many cap few floor ordinary

end W402
