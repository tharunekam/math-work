"""Render all nine-site signed obstructions, with a stock-only option for low-memory local grading."""
from pathlib import Path
import json,sys
packet=Path(__file__).resolve().parent
work=Path(sys.argv[1]).resolve()
native=len(sys.argv)>2 and sys.argv[2]=="--compact-init"
work.mkdir(exist_ok=True,parents=True)
boards=json.loads((packet/"compact-nine-observer-graphs.json").read_text())
rows=(packet/"compact-nine-observer-blockers.pack").read_text().splitlines()
assert len(rows)==722
def word(r,s,t,h):
    incoming=[s,t]
    def hue(i,j):
        if j<7:return int(boards[r]["base"][i*(13-i)//2+j-i-1])
        if i<7:return incoming[j-7]//5**i%5
        return h
    return sum(hue(i,j)*8**k for k,(i,j) in enumerate((i,j) for i in range(9) for j in range(i+1,9)))
def header():
    if native:return ["module","prelude","public import TwelveAuditGramCore","public import Init.Tactics","@[expose] public section","noncomputable section"]
    return ["import ReflectedGramCore"]
schedule=[]
page=2 if native else 8
for start in range(0,len(rows),page):
    name=(f"CompactNineNative{start:03}" if native else f"CompactNineGram{start:03}")
    schedule.append(name)
    buf=header()+["set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace Erdos132.CompactNine","open Erdos132.ReflectedPattern"]
    for i,line in enumerate(rows[start:start+page],start):
        rr,aa,bb,hh,ss,ff,cc=line.split("/")
        r,a,b,h,scale=[int(x,36) for x in [rr,aa,bb,hh,ss]]
        factors="["+",".join(f"({ff[k]},{ff[k+1]})" for k in range(0,6,2))+"]"
        terms=[tuple(int(p,36) for p in z.split(".")) for z in cc.split(",")]
        ws=",\n   ".join(f"({p},[(1,{z})])" for p,z in terms)
        buf+=[f"def c{i} : Certificate := ⟨{word(r,a,b,h)},{scale},{factors},[{ws}]⟩",
              f"theorem ok{i} : checked 9 5 c{i}=true := by decide",
              f"#print axioms Erdos132.CompactNine.ok{i}"]
    buf+=["end Erdos132.CompactNine"]
    if native:buf+=["end"]
    (work/(name+".lean")).write_text("\n".join(buf)+"\n",encoding="utf8", newline="\n")
(work/"CompactNineGramSchedule.txt").write_text("\n".join(schedule)+"\n")
print(json.dumps({"pages":len(schedule),"certificates":len(rows)}))
