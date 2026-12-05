module
public import CoverageCubes
public section
namespace Erdos132.Coverage.Cubes

/-- Join four independently checked decision subtrees without re-evaluating their leaves. -/
theorem joinChecked {n k : Nat} {hk : 0 < k} {sites codes : Fin k → Nat}
    {eligible : Fin k → Bool} {parent : Nat} {known : Partial n} {i : Fin n}
    {a b c d : Tree n}
    (ha : verify hk sites codes eligible parent a (assign known i 0) = true)
    (hb : verify hk sites codes eligible parent b (assign known i 1) = true)
    (hc : verify hk sites codes eligible parent c (assign known i 2) = true)
    (hd : verify hk sites codes eligible parent d (assign known i 3) = true) :
    verify hk sites codes eligible parent (.branch i a b c d) known = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,hb⟩, Bool.and_eq_true_iff.mpr ⟨hc,hd⟩⟩

end Erdos132.Coverage.Cubes

#print axioms Erdos132.Coverage.Cubes.joinChecked
