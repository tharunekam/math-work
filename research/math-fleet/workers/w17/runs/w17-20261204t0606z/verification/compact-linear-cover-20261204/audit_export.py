import json,re,math,hashlib,sys
from pathlib import Path
from fractions import Fraction as F
from functools import reduce
base=Path(__file__).resolve().parent
d=json.loads((base/"original-certificate.json").read_text())
s=(base/"Local13.lean").read_text()
report_old=json.loads((base/"exporter-replay.json").read_text())
n=d["dimension"]
rows_text=s.split("def rows :",1)[1].split("def base :",1)[0]
rows=[(int(c),tuple(map(int,cs.split(",")))) for c,cs in re.findall(r"⟨(-?\d+),!\[([0-9,\-]+)\]⟩",rows_text)]
assert len(rows)==63 and all(len(a)==n for _,a in rows)
base_text=s.split("def base :",1)[1].split("def cells :",1)[0]
ctx=[((int(i),neg=="true"),st=="true") for i,neg,st in re.findall(r"⟨⟨(\d+),(true|false)⟩,(true|false)⟩",base_text)]
assert len(ctx)==50 and not any(st for _,st in ctx)
cell_text=s.split("def cells :",1)[1].split("def tree :",1)[0]
cells=[[(int(i),neg=="true") for i,neg in re.findall(r"⟨(\d+),(true|false)⟩",c)] for c in re.findall(r"\[([^][]*)\]",cell_text)]
assert [len(c) for c in cells]==[6,8]
def signed(atom):
    c,a=rows[atom[0]];sgn=-1 if atom[1] else 1
    return (sgn*c,)+tuple(sgn*x for x in a)
def normal(row):
    fs=[F(row["bound"])]+[-F(x) for x in row["coefficients"]]
    den=math.lcm(*(x.denominator for x in fs))
    z=[int(x*den) for x in fs];g=reduce(math.gcd,map(abs,z),0) or 1
    return tuple(x//g for x in z),F(den,g)
baseexpected=[normal(x)[0] for x in d["region_rows"]+d["global_bounds"]]
for x in d["equalities"]:
    f,_=normal(x);baseexpected += [f,tuple(-v for v in f)]
assert [signed(a) for a,st in ctx]==baseexpected
scales=[str(normal(x)[1]) for x in d["region_rows"]+d["global_bounds"]+d["equalities"]]
assert all(F(x)>0 for x in scales)
for p,cell in zip(d["profiles"],cells):
    expected=[]
    for j,c in enumerate(p["numerators"]):
        if c:
            vec=[F(0)]*n;vec[j]=-1
            f,_=normal({"bound":-F(c,p["denominator"]),"coefficients":vec})
            expected.append(f)
    assert [signed(a) for a in cell]==expected
tree_text=s.split("def tree :",1)[1].split(":=",1)[1].split("set_option",1)[0]
tokens=re.findall(r"\.(?:split|leaf|contradiction)|true|false|-?\d+|[()⟨⟩,\[\]]",tree_text)
assert re.sub(r"\s+","",tree_text)=="".join(tokens)
pos=0
def pop(t=None):
    global pos
    x=tokens[pos];pos+=1
    if t is not None:assert x==t,(pos,x,t)
    return x
def integer():
    x=int(pop());assert x>=0;return x
def atom():
    pop("⟨");i=integer();pop(",");b=pop();assert b in ("true","false");pop("⟩")
    assert i<len(rows)
    return i,b=="true"
def terms():
    pop("[");out=[]
    while tokens[pos]!="]":
        if out:pop(",")
        pop("(");i=integer();pop(",");k=integer();pop(")");out.append((i,k))
    pop("]");return out
def certificate():
    pop("⟨");scale=integer();pop(",");ts=terms();pop("⟩");return scale,ts
def parse():
    pop("(");tag=pop()
    if tag==".split":
        a=atom();left=parse();right=parse();node=("split",a,left,right)
    elif tag==".leaf":
        cell=integer();assert cell<len(cells);pop("[");cs=[]
        while tokens[pos]!="]":
            if cs:pop(",")
            cs.append(certificate())
        pop("]");node=("leaf",cell,cs)
    else:
        assert tag==".contradiction"
        pop("⟨");ts=terms();pop(",");wit=integer();pop("⟩");node=("contradiction",ts,wit)
    pop(")");return node
tree=parse();assert pos==len(tokens)
counts={"split":0,"leaf":0,"contradiction":0}
refutations=[];cellchecks=[]
def combination(ctx,ts):
    total=[0]*(n+1)
    for i,k in ts:
        assert 0<=i<len(ctx) and k>=0
        f=signed(ctx[i][0]);total=[a+k*b for a,b in zip(total,f)]
    return total
def walk(node,ctx,path):
    kind=node[0];counts[kind]+=1
    if kind=="split":
        a=node[1]
        walk(node[2],[(a,False)]+ctx,path+"L")
        walk(node[3],[((a[0],not a[1]),True)]+ctx,path+"R")
    elif kind=="contradiction":
        ts,wit=node[1:];f=combination(ctx,ts)
        assert all(a==0 for a in f[1:])
        strict=False
        if 0<=wit<len(ts):
            i,k=ts[wit];strict=(k>0 and ctx[i][1])
        assert f[0]<0 or (f[0]<=0 and strict)
        refutations.append({"path":path,"constant":f[0],"strict_witness_available":strict,"context_length":len(ctx),"term_count":len(ts)})
    else:
        cell,cs=node[1:];assert len(cs)==len(cells[cell])
        for (scale,ts),goal in zip(cs,cells[cell]):
            assert scale>0
            f=combination(ctx,ts);g=signed(goal)
            assert all(x==scale*y for x,y in zip(f[1:],g[1:])) and f[0]<=scale*g[0]
        cellchecks.append({"path":path,"cell":cell,"guard_count":len(cs)})
walk(tree,ctx,"")
assert counts=={"split":14,"leaf":2,"contradiction":13}
assert [x["constant"] for x in refutations]==[x["constant"] for x in report_old["refutations"]]
N=d["neighbor_masks"];assert len(N)==n
assert all((N[i]>>i)&1==0 for i in range(n))
assert all(((N[i]>>j)&1)==((N[j]>>i)&1) for i in range(n) for j in range(n))
profiles=[]
for i,p in enumerate(d["profiles"]):
    z=p["numerators"];den=p["denominator"]
    mass=sum(z);energy=sum(z[i]*z[j] for i in range(n) for j in range(n) if (N[i]>>j)&1)
    assert all(x>=0 for x in z) and 2*mass==den
    assert energy==p["ordered_integer_energy"] and 25*energy<=den*den
    profiles.append({"id":i,"numerators":z,"denominator":den,"mass":str(F(mass,den)),"ordered_energy":str(F(energy,den**2)),"integer_energy":energy,"margin":str(F(1,25)-F(energy,den**2))})
scope="Exactly the 16 listed weak region inequalities, 16 nonnegative coordinates, 16 upper bounds 1/5, and sum=1. This is not all A37895, not the whole alpha<=7/20 slice, and not target completion."
report={"status":"INDEPENDENT_EXPORTED_LEAN_INTEGER_REPLAY_PASS","input_json_blob":"114769ab237eb5137d0f6493bb9a945b1293834f","export_blob":"939dfc40230767bc37322c91809698538b299826","export_sha256":hashlib.sha256(s.encode()).hexdigest(),"counts":counts,"rows":len(rows),"base_assumptions":len(ctx),"positive_canonical_scales":scales,"all_base_forms_match_original_exactly":True,"all_cell_forms_match_profiles_exactly":True,"all_context_references_in_range":True,"strict_complement_branch":"left: f>=0, right: -f>0","all_refutations_have_negative_constant":all(x["constant"]<0 for x in refutations),"refutations":refutations,"cells":cellchecks,"profiles":profiles,"scope":scope,"kernel_status":"Core repaired by proof agent; this report is an independent exact replay, not a new Lean invocation."}
(base/"independent-replay.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
