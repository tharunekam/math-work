"""Build a semantic Lean certificate from the source-bound E107 parent rows."""
from pathlib import Path
import json,sys,gzip,hashlib
raw=json.loads(Path("base373.json").read_bytes())

def pack(xs,w):
    z=0
    for k in reversed(xs):
        assert 0 <= k < 1<<w
        z=(z<<w)|k
    return z

def clause(row):
    m=[0,0]
    for x in row: m[x%2]|=1<<(x//2)
    return tuple(m)

def expand(c):
    return sorted([2*i+t for t,m in enumerate(c) for i in range(m.bit_length()) if m >> i & 1])

z=gzip.decompress(Path('supports-all.json.gz').read_bytes())
assert hashlib.sha256(z).hexdigest()=='7b641052a7a37e6ddd89645c49b9bf26f82c0b59cde59aa2608fa790a8a63f11'
cases=json.loads(z)
plan=json.loads(Path('short-cover.json').read_bytes())

def emit(out,i):
    trace=cases[i]
    used=sorted({j-9538 for ps in trace['parents'] for j in ps if 9538<=j<9552})
    units=[trace['units'][k] for k in used]
    coverage=plan['coverage'][str(i)]
    assert all(set(units)<=set(cases[j]['units']) for j in coverage)
    def project(k):
        return 9538+used.index(k-9538) if 9538<=k<9552 else k
    out.append(f"private def us{i} : List Nat := {units}")
    out.append(f"private def ids{i} : List Nat := {coverage}")
    assert trace["index"]==i
    data=list(map(clause,raw+[[l] for l in trace["units"]]))
    assert len(data)==9552
    packed=[]
    for ps in trace["parents"]:
        assert all(0 <= j < len(data) for j in ps)
        assert 1 <= len(ps) <= 512
        a,b=data[ps[0]]
        for j in ps[1:]:
            u,v=data[j]
            mask=a&v
            if not mask: a,b,u,v=u,v,a,b; mask=a&v
            assert mask and not mask&(mask-1)
            a,b=(a^mask)|u,b|(v^mask)
        data.append((a,b))
        ps=list(map(project,ps))
        packed.append(ps[0]+((len(ps)-1)<<14)+(pack(ps[1:],14)<<23))
    assert data[-1]==(0,0) and packed
    out.append(f"private def table{i} : Chunks := fun j =>")
    for start in range(9552,len(data),64):
        pos=[]; body=[]
        for c in data[start:start+64]:
            lits=expand(c)
            assert len(lits)<128 and clause(lits)==c
            pos.append(len(body))
            body.extend([m+1 for m in lits]+[0])
        out.append(f"  if j = {(start-9552)//64} then (0x{pack(pos,12):x}, 0x{pack(body,12):x}) else")
    out.append("  (0, 0)\n")
    steps=[f"  have h0 := start us{i} table{i}"]
    for j in range(0,len(packed),32):
        label=j//32
        name=f"block{i}_{label}"
        chunk=packed[j:j+32]
        out.append(f"private def {name} : List Nat := [\n  "+",\n  ".join(hex(w) for w in chunk)+"]")
        out.append(f"private theorem ok{i}_{label} : checks us{i} table{i} {9552+j} {name} = true := by decide +kernel\n")
        steps.append(f"  have h{label+1} : Certified us{i} table{i} {9552+j+len(chunk)} := extend h{label} ok{i}_{label}")
    out.append(f"private theorem last{i} : atId us{i} table{i} {len(data)-1} = Fleet107.empty := by decide +kernel")
    out.append(f"private theorem sub{i} : coversAll us{i} ids{i} = true := by decide +kernel")
    out.append(f"private theorem sample{i} : ∀ j ∈ ids{i}, E107Copy91.Refuted j := by")
    out.extend(steps)
    out.append(f"  exact E107SupportA639.lift us{i} (finalize (k := {len(data)-1}) h{label+1} last{i}) ids{i} sub{i}\n")
    print(i, len(packed), sum(len(r)-1 for r in trace["parents"]))

def module(name,ids):
    assert ids and len(ids)==len(set(ids)) and all(0<=i<990 for i in ids)
    out=["import E107SupportCoreA639","","/- Session sess-20261210-0037-a639. Cases from the original 9538-row solver. -/",
         "set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
         f"namespace {name}","open E107SupportA639",""]
    selection=plan['selected']
    for i in selection: emit(out,i)
    ix={j:i for i in selection for j in plan['coverage'][str(i)]}
    assert set(ix)==set(ids)
    out.append(f"theorem refuted : ∀ i ∈ ({ids} : List Nat), E107Copy91.Refuted i := by")
    out.extend(["  intro i hi","  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi",
                "  rcases hi with "+" | ".join(["rfl"]*len(ids))])
    out.extend(f"  · exact sample{ix[i]} {i} (by decide)" for i in ids)
    out.append(f"\nend {name}\n")
    Path(name+".lean").write_text("\n".join(out))
if __name__=="__main__":
    module("E107SupportShortA639",plan["target"])
