import Std.Tactic
namespace SeventeenDoubleFour
theorem common (g : Int) (hg : g=2 ∨ g=0 ∨ g= -1)
    (h : 781-644-644-644+524+524+524-g ≤ 420) : g=2 := by omega
theorem private_vertex (g : Int) (hg : g=2 ∨ g=0 ∨ g= -1)
    (h : 781-644-644-643+524+524+524-g ≤ 420) : g=2 := by omega
theorem no_tetrahedron (t a b c : Int)
    (ht : t=2) (ha : a=2) (hb : b=2) (hc : c=2)
    (free : ¬(t=2 ∧ a=2 ∧ b=2 ∧ c=2)) : False := free ⟨ht,ha,hb,hc⟩
end SeventeenDoubleFour
