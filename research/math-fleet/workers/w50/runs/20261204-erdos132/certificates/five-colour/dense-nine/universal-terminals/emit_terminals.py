"""Emit physical Lean exclusions for every balanced nine-site terminal.
Each proof checks a concrete geometric embedding or a two-circle incidence.
The candidate transcript provides witnesses; Lean checks their full content.
"""
import hashlib
import json
import sys
from pathlib import Path

src=Path(__file__).resolve().parent
out=Path(sys.argv[1])
out.mkdir(exist_ok=True,parents=True)
raw=(src/"ten-patterns.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="85937c95d5c5161e95a5b8e26cfceaf2df54b71a2a24e368b61773e39afde7b0"
data=json.loads(raw)
terms=data["terminals"]
assert len(terms)==145 and len({r["word"] for r in terms})==145
seen={}
for t in terms:
    v=t["witness"]
    if v["kind"]=="forbidden-catalogue":
        value=(v["n"],sum(int(c)*4**i for i,c in enumerate(v["pattern"])))
        assert seen.setdefault(v["id"],value)==value
assert sorted(seen)==[0,67,87,95,99,158,173,181,226,1374]
ns="Erdos132.UniversalNineTerminals"
def persist(module,lines):
    (out/(module+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
texts=["import UniversalNineTerminalGeometry","namespace "+ns,
       "open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue",
       "set_option maxRecDepth 10000","set_option maxHeartbeats 0"]
for i,(n,code) in sorted(seen.items()):
    texts.append(f"theorem source{i} : ¬Realizable (packed {n} {code}) := by")
    if n==6:
        texts.append(f"  have no := SixForbidden.all_impossible ({i} : Id) (by decide) (by decide)")
    else:
        texts.append(f"  have no := AlgebraicCatalogue.excluded_unrealizable ({i} : Id) (by decide +kernel)")
        texts.append(f"  have size : sites ({i} : Id)={n} := by decide +kernel")
        texts.append("  rw [size] at no")
    texts += [f"  have hash : codes ({i} : Id)={code} := by decide +kernel",
              "  rw [hash] at no","  exact no"]
texts+=["end "+ns]+["#print axioms "+ns+".source"+str(i) for i in sorted(seen)]
persist("UniversalNineTerminalPatterns",texts)
def matrix(xs):
    return "!["+",".join(map(str,xs))+"]"
groups=[]
for g,start in enumerate(range(0,len(terms),10)):
    lines=["import UniversalNineTerminalPatterns","namespace "+ns,
           "open Erdos132.PatternRestriction","set_option maxRecDepth 20000",
           "set_option maxHeartbeats 0"]
    words=[]
    for i,t in enumerate(terms[start:start+10],start):
        w=sum(int(c)*5**j for j,c in enumerate(t["word"]))
        v=t["witness"]
        words.append(w)
        lines+=[f"/-- Exact lexical edge word `{t['word']}`. -/",
                f"theorem terminal{i} : ¬Realizable (board {w}) := by"]
        if v["kind"]=="circles":
            labels=v["centres"]+v["sites"]+v["colours"]
            lines+=["  apply exclude_circle _ ⟨"+",".join(map(str,labels))+"⟩",
                    "  decide +kernel"]
        else:
            lines += ["  apply exclude_pattern _ "+matrix(v["sites"])+" "+matrix(v["colours"])+
                      " source"+str(v["id"]),"  decide +kernel"]
    name="words"+str(g)
    lines+=["def "+name+" : List Nat := ["+",".join(map(str,words))+"]",
            f"theorem group{g} (w : Nat) (mem : w∈{name}) : ¬Realizable (board w) := by",
            f"  simp only [{name},List.mem_cons,List.not_mem_nil,or_false] at mem",
            "  rcases mem with "+"|".join("rfl" for _ in words)]
    lines += [f"  · exact terminal{i}" for i in range(start,start+len(words))]
    lines+=["end "+ns,"#print axioms "+ns+".group"+str(g)]
    module="UniversalNineTerminalGroup"+str(g)
    groups.append(module)
    persist(module,lines)
lines=["import "+g for g in groups]+["namespace "+ns,"open Erdos132.PatternRestriction",
       "def terminalWords : List Nat := "+" ++ ".join("words"+str(i) for i in range(len(groups))),
       "theorem count : terminalWords.length=145 := by decide +kernel",
       "theorem all_impossible (w : Nat) (mem : w∈terminalWords) : ¬Realizable (board w) := by",
       "  simp only [terminalWords,List.mem_append] at mem",
       "  rcases mem with "+"|".join("h" for g in groups)]
lines += [f"  · exact group{i} w h" for i in range(len(groups))]
lines += ["end "+ns,"#print axioms "+ns+".count","#print axioms "+ns+".all_impossible"]
persist("UniversalNineTerminals",lines)
