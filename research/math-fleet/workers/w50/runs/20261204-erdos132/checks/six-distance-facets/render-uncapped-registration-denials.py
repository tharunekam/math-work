"""Attach signed Gram contradictions to every negative observer-index key."""
from pathlib import Path
import importlib.util
import json
import sys

packet, report_path, destination = map(Path, sys.argv[1:])
spec = importlib.util.spec_from_file_location("cylinders", packet / "render-uncapped-heavy-links.py")
cylinders = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cylinders)
source, provider = cylinders.providers(packet)
source_id = {word:i for i,word in enumerate(source)}
bank = json.loads((packet / "seven-anchor-word-banks.json").read_text())
report = json.loads(report_path.read_text())
registry = [[[] for _ in range(3)] for root in report["roots"]]
schedule = []
def edge(n,i,j):
    if j < i:
        i,j = j,i
    return i*(2*n-i-1)//2+j-i-1
def pack(values,radix):
    return sum(int(v)*radix**j for j,v in enumerate(values))
def key(s,c):
    if len(s)==1: return s[0]
    if len(s)==2: return (s[0]*131072+s[1])*5+c[0]
    a,b,d=s;x,y,z=c
    return ((a*131072+b)*131072+d)*125+x*25+y*5+z

for row,(r,ss,cs,(obstacle,sites)) in enumerate(report["proof"]["obstructions"]):
    root=bank["seven"][r]["word"];inner=bank["auxiliary_obstructions"][obstacle]
    cs=list(map(int,cs));n=7+len(ss);k=1+max(map(int,inner))
    outer=[int(root[edge(7,i,j)]) if j<7 else ss[j-7]//5**i%5 if i<7 else cs[edge(len(ss),i-7,j-7)]
           for i in range(n) for j in range(i+1,n)]
    colors=[None]*k
    for i in range(6):
        for j in range(i+1,6):
            a=int(inner[edge(6,i,j)]);b=outer[edge(n,sites[i],sites[j])]
            assert colors[a] is None or colors[a]==b
            colors[a]=b
    assert len(set(colors))==k and None not in colors and len(set(sites))==6
    registry[r][len(ss)-1].append([key(ss,cs),row,source_id[inner],k,pack(outer,8),pack(inner,8),pack(sites,16),pack(colors,16)])
assert sum(len(rows) for root in registry for rows in root)==4174

def emit(name,imports,ns,body):
    s=["import "+i for i in dict.fromkeys(imports)]
    s += ["set_option maxHeartbeats 0","set_option maxRecDepth 100000","namespace "+ns,
          "open Erdos132.UncappedObserverRegistration","open Erdos132.PackedSubword (Realizes accepts rejects_larger)",
          *body,"end "+ns,""]
    (destination/(name+".lean")).write_text("\n".join(s),encoding="utf8", newline="\n")
    schedule.append(name)

for r,types in enumerate(registry):
    stem=f"UncappedRegistrationR{r:02}";ns=f"Erdos132.UncappedObserverRegistration.R{r}"
    packed=cylinders.pack(bank["seven"][r]["word"])
    for j,rows in enumerate(types):
        n=8+j;rows.sort();parts=[]
        for start in range(0,len(rows),16):
            name=f"{stem}Gram{j}W{start:04}";parts.append(name)
            imports=[stem+"Data","UncappedMeasuredDenials"];body=[]
            for num,row,original,k,large,small,sites,colors in rows[start:start+16]:
                base=(row//32)*32;slot=row-base;namespace="Erdos132.UncappedGramInclusions.Records"
                imports.extend([f"UncappedGramMap{base:04}",provider[original]])
                group=f"{namespace}.group{base}";cert=f"{namespace}.verified{base}"
                body.append(f"""theorem negative{row} : ¬Realizes {n} 5 (deniedWord {n} {packed} {num}) := by
  let i : Fin {group}.length:=⟨{slot},by decide⟩
  have yes : accepts {n} 5 6 {k} {large} {small} {sites} {colors}=true :=
    Erdos132.UncappedGramInclusions.observed_subword {cert} ({group}.get i) (List.get_mem {group} i)
  have forbidden : ¬Realizes 6 {k} {small} := Erdos132.SixPinExcluded.deny{original}
  have packed : deniedWord {n} {packed} {num}={large} := by decide
  rw [packed]
  exact rejects_larger yes forbidden""")
            emit(name,imports,ns,body)
        join=[]
        def proof(lo,hi):
            if lo>=hi:return "True.intro"
            mid=(lo+hi)//2;left,right=proof(lo,mid),proof(mid+1,hi);row=rows[mid][1]
            t=f"⟨negative{row},{left},{right}⟩"
            if hi-lo>=12:
                node=f"forbidden{j}T{mid}"
                join.append(f"theorem {node} : checkedDenials {n} {packed} gram{j}{mid} := {t}")
                return node
            return t
        all_proof=proof(0,len(rows))
        join.append(f"theorem forbidden{j} : checkedDenials {n} {packed} gram{j} := {all_proof}")
        join.append(f"#print axioms forbidden{j}")
        emit(f"{stem}Gram{j}All",parts or [stem+"Data","UncappedMeasuredDenials"],ns,join)

(destination/"UncappedOriginalDenialSchedule.txt").write_text("\n".join(schedule)+"\n",encoding="utf8")
print(json.dumps({"modules":len(schedule),"denial_uses":4174,"signed_source_words":len({row[2] for root in registry for stage in root for row in stage})}))
