"""Assemble ordinary upstream-format arithmetic-distance reduction and closed long-distance step."""
import argparse
from pathlib import Path
import re

PARENT="Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1"
TARGET=PARENT+".H1"
REDUCTION=TARGET+".R1"


def qualified(rid):
    return "R_"+rid.replace(".","_")


def dyadic(g):
    return "(∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ "+g+")"


def root_reduction(source):
    modules=["DegreeGrowth","DisconnectedReduction","AdjacentLow","BoundaryReduction","PendantTriangle",
             "LowClassification","SingleDefect","NoDefects","NearDefect","MinimalTwo"]
    body=[]
    for name in modules:
        text=(source/(name+".lean")).read_text()
        text=text.split("open SimpleGraph\n",1)[1].split("\nend W402")[0]
        if name=="DegreeGrowth":
            text=text.split("/-- One edge suffices",1)[0]
        text=re.sub(r"\bDyadic ([A-Z])\b",lambda m:dyadic(m[1]),text)
        assert "Dyadic" not in text
        body.append(text.strip())
    imports=["Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected","Mathlib.Combinatorics.SimpleGraph.Copy",
             "Mathlib.Combinatorics.SimpleGraph.CycleGraph","Mathlib.Combinatorics.SimpleGraph.DeleteEdges",
             "Mathlib.Combinatorics.SimpleGraph.Finite","Mathlib.Combinatorics.SimpleGraph.Metric",
             "Mathlib.Data.Finset.Card","Mathlib.Data.List.Nodup","Mathlib.Tactic.Push"]
    ns="OMA."+qualified(REDUCTION)
    out=["import OMAReductions."+qualified(PARENT),*["import "+i for i in imports],"",
         "namespace "+ns,"","open SimpleGraph",""]
    for index,(lo,hi) in enumerate([(2,3),(4,5),(6,9),(10,None)],1):
        label=f"from {lo} through {hi}" if hi is not None else "at least ten"
        out += [f"/-- Connected graphs in which the exceptional vertices have distance {label}. -/",
                f"def H{index} : Prop :=",
                "  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),",
                "    G.Connected → "+f"{lo} ≤ G.dist a b → "+(f"G.dist a b ≤ {hi} → " if hi is not None else "")+"Fintype.card V ≤ 21 →",
                "    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →"]
        if hi is not None:
            out += ["    G.degree a ≤ 2 → G.degree b ≤ 2 →",
                    "    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →"]
        out+=["    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G",""]
    out.extend(["\n\n".join(body),"",f"theorem main : H1 → H2 → H3 → H4 → OMA.{qualified(PARENT)}.H1 := by",
                "  intro short middle far long V _ G _ M many cap few floor ordinary",
                "  apply suffice_two_nonadjacent _ V G M many cap few floor ordinary",
                "  intro X _ H _ a b conn diff apart atA atB _ hi rest near",
                "  have minimum (v : X) : 2 ≤ H.degree v := by",
                "    by_cases va : v = a","    · subst v","      exact atA.ge","    by_cases vb : v = b","    · subst v","      exact atB.ge",
                "    exact (by decide : 2 ≤ 3).trans (rest v va vb)",
                "  have lower : 2 ≤ H.dist a b := (conn a b).one_lt_dist_of_ne_of_not_adj diff apart",
                "  by_cases close : H.dist a b ≤ 3","  · exact short X H a b conn lower close hi minimum rest atA.le atB.le near",
                "  by_cases moderate : H.dist a b ≤ 5","  · exact middle X H a b conn (by omega) moderate hi minimum rest atA.le atB.le near",
                "  by_cases separated : H.dist a b ≤ 9","  · exact far X H a b conn (by omega) separated hi minimum rest atA.le atB.le near",
                "  exact long X H a b conn (by omega) hi minimum rest","",f"end {ns}",""])
    return "\n".join(out)


def bundle(source,roots,first_import,finish):
    done=[]
    imports=set()
    def add(name):
        if name in done:return
        s=(source/(name+".lean")).read_text()
        for x in re.findall(r"^import (\S+)$",s,re.M):
            if (source/(x+".lean")).exists():add(x)
            elif x.startswith("Mathlib."):imports.add(x)
            elif not x.startswith("Init."):raise ValueError(f"Unsupported import {x}")
        done.append(name)
    for r in roots:add(r)
    parts=[first_import,*["import "+x for x in sorted(imports)],""]
    for name in done:
        src=(source/(name+".lean")).read_text()
        src=re.sub(r"^import \S+\n","",src,flags=re.M)
        src=src.replace("W402","Erdos64BoundedCycles").strip()
        parts += [src,""]
    parts.extend([finish,""])
    return "\n".join(parts)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("checkout",type=Path)
    args=p.parse_args()
    project=args.checkout
    (project/"reductions").mkdir(parents=True,exist_ok=True)
    (project/"proofs").mkdir(parents=True,exist_ok=True)
    relevant={f"reductions/{REDUCTION}.lean":root_reduction(args.source),
              f"proofs/{REDUCTION}.H4.lean":bundle(args.source,["LongDistance"],"import OMAReductions."+qualified(REDUCTION),
               f"theorem OMA.solution : OMA.{qualified(REDUCTION)}.H4 := by\n  intro V _ G _ a b conn far cap floor ordinary\n  exact Erdos64BoundedCycles.long_mark_distance G conn far cap floor ordinary")}
    for path,src in relevant.items():
        (project/path).write_text(src)
        print(path,len(src.encode()))


if __name__=="__main__":
    main()
