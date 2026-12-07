"""Specialize the degree-three/four/five one-point proof to a fixed number of active variables."""
import argparse
import json
import re
from itertools import combinations_with_replacement
from pathlib import Path

def generate(source,dest,prefix,system):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*",prefix):
        raise ValueError("prefix must be a Lean identifier")
    padded={d:tuple(system[str(d)]) for d in (3,4,5)}
    m=len(padded[3])-1
    assert 2<=m<=7
    w={d:xs[1:] for d,xs in padded.items()}
    for d,xs in padded.items():
        assert len(xs)==m+1 and xs[0]==0 and sorted(set(xs))==list(xs)
        indices=[sum(t) for t in combinations_with_replacement(xs,d)]
        assert len(set(indices))==len(indices)
    names=["a","b","c","e","f","g","h"][:m]
    vns=["u","v","z","q","r","s","t"][:m]
    def tuple_(xs):return "("+",".join(xs)+")"
    def field(x,i):return x+".2"*i+(".1" if i<m-1 else "")
    def src(name):return (source/(name+".lean")).read_text(encoding="utf-8")
    def between(txt,a,b,replacement):
        i=txt.index(a);j=txt.index(b,i)
        return txt[:i]+replacement+"\n\n"+txt[j:]
    namespace="Erdos132."+prefix+"Packing"
    def common(txt):
        return txt.replace("Erdos132.FiveColourPacking",namespace).replace("Four","Powers")
    def save(suffix,txt): (dest/(prefix+suffix+".lean")).write_text(txt,encoding="utf-8",newline="\n")
    dest.mkdir(parents=True,exist_ok=True)
    text=common(src("PackedIndices"))
    i=text.index("abbrev Powers");j=text.index("def keys")
    section=["abbrev Powers := "+" × ".join(["Nat"]*m),"",
             "def index (w u : Powers) : Nat :=", "  "+" + ".join(field("w",i)+"*"+field("u",i) for i in range(m)),"",
             "def exponents (d : Nat) : List Powers :="]
    for k,a in enumerate(names):
        bound="d"+"".join("-"+v for v in names[:k])+"+1"
        suffix="flatMap fun "+a+" =>" if k<m-1 else "map fun "+a+" => "+tuple_(names)
        section.append("  "*(k+1)+"(List.range ("+bound+"))."+suffix)
    section.extend(["","theorem mem_exponents {"+" ".join(names)+" d : Nat} (h : "+"+".join(names)+" ≤ d) :",
                    "    "+tuple_(names)+" ∈ exponents d := by","  unfold exponents"])
    for a in names[:-1]:
        section.extend(["  apply List.mem_flatMap.mpr","  refine ⟨"+a+",List.mem_range.mpr (by omega),?_⟩"])
    section.append("  exact List.mem_map.mpr ⟨"+names[-1]+",List.mem_range.mpr (by omega),rfl⟩")
    text=text[:i]+"\n".join(section)+"\n\n"+text[j:]
    old={3:"(1,15,18,23)",4:"(1,24,37,41)",5:"(1,16,66,72)"}
    for d in (3,4,5):text=text.replace(old[d],tuple_(map(str,w[d])))
    save("Indices",text)
    text=common(src("PackedEvaluationCore")).replace("import PackedIndices","import "+prefix+"Indices")
    slot="def slot (w : Powers) : Nat → Nat\n"+"\n".join(
        "  | "+(str(i) if i<m-1 else "_")+" => "+field("w",i) for i in range(m))
    text=between(text,"def slot ","def ceiling",slot).replace("f.width≤4",f"f.width≤{m}")
    for d in (3,4,5):text=text.replace(old[d],tuple_(map(str,w[d])))
    save("EvaluationCore",text)
    text=common(src("PackedExpansion")).replace("import PackedIndices","import "+prefix+"Indices")
    plus="def plus (a b : Powers) : Powers :=\n  "+tuple_(field("a",i)+"+"+field("b",i) for i in range(m))
    total="def total (a : Powers) : Nat := "+"+".join(field("a",i) for i in range(m))
    one="def unitPower : Nat → Powers\n"+"\n".join(
        "  | "+(str(i) if i<m-1 else "_")+" => "+tuple_(str(int(i==j)) for j in range(m)) for i in range(m))
    text=between(text,"def plus ","def negative",plus+"\n\n"+total+"\n\n"+one)
    text=text.replace("((0,0,0,0),c)","("+tuple_("0" for _ in range(m))+",c)")
    unit="theorem total_unit (i : Nat) : total (unitPower i)=1 := by\n"+("  rcases i with _ | i\n  · rfl\n"*(m-1))+"  rfl"
    text=between(text,"theorem total_unit ","theorem degree_bound",unit)
    mon="def monomial (x : Nat → R) (u : Powers) : R :=\n  "+" * ".join("x "+str(i)+" ^ "+field("u",i) for i in range(m))
    text=between(text,"def monomial ","def polynomial",mon)
    text=text.replace("f.width ≤ 4",f"f.width ≤ {m}").replace("i < 4",f"i < {m}")
    save("Expansion",text)
    text=common(src("PackedSound")).replace("its four active variables","its active variables").replace("import PackedEvaluationCore","import "+prefix+"EvaluationCore").replace("import PackedExpansion","import "+prefix+"Expansion")
    text=text.replace("open Erdos132.IntegerHitting","open Erdos132.IntegerHitting\nopen Erdos132.FiveColourPacking (Term packed evaluate budget all_evaluations_zero)")
    text=text.replace("f.width≤4",f"f.width≤{m}").replace("⟨⟨a,b,c,e⟩,v⟩","⟨⟨"+",".join(names)+"⟩,v⟩")
    save("Sound",text)
    text=common(src("PackedCaseCore")).replace("import PackedEvaluationCore","import "+prefix+"EvaluationCore")
    save("CaseCore",text)
    text=common(src("PackedPhysical")).replace("import PackedSound","import "+prefix+"Sound").replace("import PackedCaseCore","import "+prefix+"CaseCore")
    text=text.replace("packedReal",prefix[0].lower()+prefix[1:]+"PackedReal")
    save("Physical",text)
    return {str(d):{"active_variables":m,"distinct_indices":len(list(combinations_with_replacement(padded[d],d))),"maximum_index":max(w[d])*d} for d in (3,4,5)}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("source",type=Path);p.add_argument("dest",type=Path)
    p.add_argument("prefix");p.add_argument("weights",type=Path);a=p.parse_args()
    print(json.dumps(generate(a.source,a.dest,a.prefix,json.loads(a.weights.read_bytes())),indent=2))
