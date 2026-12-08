"""Emit ordinary Lean proofs from pruned unit implications and registered Laws."""
from pathlib import Path
from argparse import ArgumentParser
import hashlib
import json

HERE = Path(__file__).resolve().parent
args = ArgumentParser(description=__doc__)
args.add_argument("--source", type=Path)
args.add_argument("--out", type=Path, default=HERE.parent / "partition-prime")
args.add_argument("--trace",type=Path,default=HERE / "results" / "semantic-trace.txt")
opts=args.parse_args()
work=opts.out
work.mkdir(exist_ok=True,parents=True)
source = (opts.source or next((HERE / "proofs").glob("*.lean"))).read_bytes()
assert hashlib.sha256(source).hexdigest() == "6db022f48550741c16b145526c2b0fbfd37cc6edebc65a6498e50d41c7457f84"
src = source.decode().splitlines()
words = json.loads(src[2276].split("#", 1)[1])
traces = {}
for line in opts.trace.read_text().splitlines():
    if line.startswith("case "):
        _, i, w = line.split()
        i,w = int(i), int(w)
        assert words[i] == w and i not in traces
        trace = traces[i] = []
    else:
        row = list(map(int,line.split()))
        assert len(row) == 13
        trace.append((row[0],row[1:9],[v for v in row[9:] if v]))

def triple(literal):
    x=abs(literal)-1
    return x//256,x//16%16,x%16

def variable(points):
    a,b,c = points
    return 1+256*a+16*b+c

def term(literal):
    return "v " + " ".join(map(str,triple(literal))) + " = " + ("true" if literal>0 else "false")

def adjacent_index(literal):
    a,b,c=triple(literal)
    assert b==a+1 and c==b+1
    return a

central={variable((6,7,8)):"L.central.1",variable((6,7,9)):"L.central.2.1",
         -variable((6,8,9)):"L.central.2.2.1",-variable((7,8,9)):"L.central.2.2.2"}

def entering(trace):
    seen=set()
    assumptions=set()
    for conclusion,_,clause in trace:
        for literal in clause:
            if literal != conclusion and -literal not in seen and -literal not in central:
                adjacent_index(literal)
                assumptions.add(-literal)
        assert not conclusion or conclusion not in seen
        if conclusion: seen.add(conclusion)
    return sorted(assumptions,key=abs)

def matches(w,lits):
    return all(bool(w>>adjacent_index(l)&1)==(l>0) for l in lits)

# The smaller implication templates apply to many words without reproving them.
uncovered=set(traces)
chosen=[]
while uncovered:
    def priority(i):
        req=entering(traces[i])
        covered={j for j in uncovered if matches(words[j],req)}
        return (len(covered),-len(traces[i]),-len(req),-i)
    i=max(traces,key=priority)
    req=entering(traces[i])
    covered={j for j in uncovered if matches(words[j],req)}
    assert covered and not any(matches(w,req) and j not in traces for j,w in enumerate(words))
    chosen.append((i,req,sorted(covered)))
    uncovered-=covered

def impossible(label,facts):
    typ,a,b,c,d,e,f,_=label
    checks="(by decide)"
    def witness(points,n,given):
        return "⟨"+",".join([*(str(x) for x in points),*[checks]*n,*given])+"⟩"
    if typ==0:
        return f"L.noPos (a:={a}) (d:={d}) (e:={e}) "+witness([b,c],4,facts)
    if typ==1:
        return f"L.noNeg (a:={a}) (e:={e}) (f:={f}) "+witness([b,c,d],5,facts)
    if typ==2:
        return f"L.apart35 (a:={a}) (b:={f}) (d:={d}) (z:={e}) {checks} {checks} {facts[0]} "+witness([b,c],4,facts[1:])
    if typ==3:
        return f"packet{e}{'p' if f>0 else 'm'} (L.packet (a:={a}) (b:={b}) (c:={c}) (d:={d}) {checks} {checks} {checks}) "+" ".join(facts)
    assert typ==4
    return f"L.apart44 (a:={a}) (c:={c}) (d:={f}) (z:={d}) "+witness([b],3,facts[:2])+" "+witness([e],3,facts[2:])

header=["import Init","","namespace OMA.E107ReachBridge",src[8],src[10],"",*src[14:16],"",
        *src[35:53],"",'''def WordFits (v : Table) (w : Nat) : Prop :=
  ∀ i : Fin 14, v (Fin.ofNat 16 i.val) (Fin.ofNat 16 (i.val+1))
    (Fin.ofNat 16 (i.val+2)) = w.testBit i.val

def WordExcluded (w : Nat) : Prop := ∀ v : Table, Laws v → WordFits v w → False
''']
for omit in range(4):
    pts=[p for k,p in enumerate("abcd") if k!=omit]
    for pm,sign in (("p",1),("m",-1)):
        constraints=[f"({name} : {pt} = {'false' if sign*(-1)**k>0 else 'true'})"
                     for k,(name,pt) in enumerate(zip(["p","q","r"],pts))]
        header+=["private theorem packet"+str(omit)+pm+" {a b c d : Bool} (H : Packet a b c d)",
                 "    "+" ".join(constraints)+" : False := by",
                 "  rcases H with H | H | H <;> simp_all",""]

def emit(plan):
    result=[*header]
    claimed=[]
    for j,(i,req,covered) in enumerate(plan):
        names={**central,**{l:"s"+str(k) for k,l in enumerate(req)}}
        result+=[f"private theorem obstruction{j} {{v : Table}} (L : Laws v)",
                 "    "+" ".join("("+names[l]+" : "+term(l)+")" for l in req)+" : False := by"]
        for k,(conclusion,label,clause) in enumerate(traces[i]):
            proofs=[("alt" if lit==conclusion else names[-lit]) for lit in clause]
            contradiction=impossible(label,proofs)
            if conclusion:
                name=f"t{k}"
                desired="true" if conclusion>0 else "false"
                other="false" if conclusion>0 else "true"
                result += [f"  have {name} : {term(conclusion)} := by",
                           "    cases alt : "+" ".join(term(conclusion).split()[:4])+" with",
                           f"    | {desired} => rfl",
                           f"    | {other} => exact False.elim ({contradiction})"]
                names[conclusion]=name
            else:
                result.append("  exact "+contradiction)
        result.append("")
        for case in covered:
            claimed.append(case)
            result += [f"private theorem case{case} : WordExcluded {words[case]} := by",
                       "  intro v L fits","  exact obstruction"+str(j)+" L "+" ".join(
                           f"(fits {adjacent_index(l)})" for l in req),""]
    claimed.sort()
    result += ["def verifiedIndices : List Nat := ["+",".join(str(x) for x in claimed)+"]",
               "def verifiedWords : List Nat := ["+",".join(str(words[x]) for x in claimed)+"]","",
               "private def AllExcluded : List Nat → Prop","  | [] => True",
               "  | w :: rest => WordExcluded w ∧ AllExcluded rest","",
               "private theorem member_excluded (ws : List Nat) (all : AllExcluded ws) {w : Nat}",
               "    (mem : w ∈ ws) : WordExcluded w := by",
               "  induction ws with","  | nil => simp at mem",
               "  | cons head tail ih =>","    rcases List.mem_cons.mp mem with eq | h",
               "    · exact eq ▸ all.1","    · exact ih all.2 h","",
               "theorem verified_words_excluded (w : Nat) (member : w ∈ verifiedWords) : WordExcluded w :=",
               "  member_excluded verifiedWords ⟨"+",".join(f"case{x}" for x in claimed)+",True.intro⟩ member","",
               "end OMA.E107ReachBridge","","#print axioms OMA.E107ReachBridge.verified_words_excluded"]
    return "\n".join(result)+"\n"

for name,plan in [("E107SemanticCasePilot",chosen[:1]),("E107SemanticTranche",chosen)]:
    path=work/(name+".lean")
    path.write_text(emit(plan))
    print(name,len(path.read_bytes()),hashlib.sha256(path.read_bytes()).hexdigest())
print(len(chosen),"templates", sum(len(traces[i]) for i,_,_ in chosen),"selected clauses")
print([(i,len(r),len(c), len(traces[i])) for i,r,c in chosen])
