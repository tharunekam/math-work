prelude
import WitegDispatchElimination
import WitegSixHoleTerminals

namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch

/-- A kernel-closed finite six-hole traversal excludes the genuine root in
the registered residue class. The cutoff, child, upper and lower cases are
all discharged inside the generic dispatcher theorem. -/
theorem sixHoles {w e z a f g : Nat} {stripped : Nat → Nat}
    (closed : (searchMode w e .sixHoles).unresolved = 0)
    (hz : 2^e ≤ z) (residue : z % 3 = 2)
    (ha : 128 ≤ a) (hf : 32 ≤ f) (hg : 2 ≤ g) :
    ¬ ∃ ps, Live (makeConfig w e .sixHoles) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .sixHoles closed hz ha hf hg (fun _ => residue)
    (fun ok strict live => WitegSixHoleTerminals.endpoints ok hz residue strict live)

#print axioms sixHoles
end WitegDispatchElimination
