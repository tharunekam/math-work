"""Split the universal matching proof by its first two ordered edges."""
import argparse
from pathlib import Path

def generate(out):
    out.mkdir(parents=True,exist_ok=True)
    fixed={(0,1),(2,3),(4,5),(6,7)}
    edges=sorted((1<<a)|(1<<b) for a in range(13) for b in range(a+1,13) if (a,b) not in fixed)
    names=[]
    for i,a in enumerate(edges):
        module=f"MatchingFirst{i:02d}"
        names.append(module)
        bs=[b for b in edges if a<b and not (a&b)]
        lines=["import ThirteenMatchingsCore", "", "namespace Erdos132.ThirteenMatchings",
               "set_option maxHeartbeats 8000000", "set_option maxRecDepth 18000", ""]
        for b in bs:
            lines.append(f"private theorem pair_{a}_{b} : checkThird {a} {b} = true := by decide")
        names_b=[f"pair_{a}_{b}" for b in bs]
        proof="rfl"
        for entry in reversed(names_b):
            proof=f"packCons {entry} ({proof})"
        lines.extend(["",f"theorem first_{a} : checkSecond {a} = true := by","  apply combine",
            f"  rw [show partners {a} = {bs} from by decide] <;> exact {proof}", "",
            "end Erdos132.ThirteenMatchings",f"#print axioms Erdos132.ThirteenMatchings.first_{a}", ""])
        (out/(module+".lean")).write_text("\n".join(lines))
    lines=["import "+module for module in names]
    proof="rfl"
    for a in reversed(edges):
        proof=f"packCons first_{a} ({proof})"
    lines.extend(["","namespace Erdos132.ThirteenMatchings","set_option maxRecDepth 18000","",
       "theorem all_matchings {a b c d : Nat} (ha : a ∈ edges) (hb : b ∈ edges)",
       "    (hc : c ∈ edges) (hd : d ∈ edges) (ab : a < b) (bc : b < c) (cd : c < d)",
       "    (pab : disjoint a b = true) (pac : disjoint a c = true) (pad : disjoint a d = true)",
       "    (pbc : disjoint b c = true) (pbd : disjoint b d = true) (pcd : disjoint c d = true) :",
       "    ∃ v ∈ transversals, countAfter v a b c d = 1 ∨ countAfter v a b c d = 2 := by",
       "  have proof : edges.all checkSecond = true := by",f"    exact {proof}",
       "  exact extract (List.all_eq_true.mp proof a ha) hb hc hd ab bc cd pab pac pad pbc pbd pcd",
       "","end Erdos132.ThirteenMatchings","#print axioms Erdos132.ThirteenMatchings.all_matchings",""])
    (out/"ThirteenMatchingsAll.lean").write_text("\n".join(lines))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    generate(parser.parse_args().out)
