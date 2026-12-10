"""Build a semantic Lean certificate from the source-bound E107 parent rows."""
from pathlib import Path
import json,sys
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

def emit(out,i):
    trace=json.loads(Path(f"case-{i}.json").read_bytes())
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
    steps=[f"  have h0 := start {i} table{i}"]
    for j in range(0,len(packed),32):
        label=j//32
        name=f"block{i}_{label}"
        chunk=packed[j:j+32]
        out.append(f"private def {name} : List Nat := [\n  "+",\n  ".join(hex(w) for w in chunk)+"]")
        out.append(f"private theorem ok{i}_{label} : checks {i} table{i} {9552+j} {name} = true := by decide +kernel\n")
        steps.append(f"  have h{label+1} : Certified {i} table{i} {9552+j+len(chunk)} := extend h{label} ok{i}_{label}")
    out.append(f"private theorem last{i} : atId {i} table{i} {len(data)-1} = Fleet107.empty := by decide +kernel")
    out.append(f"theorem sample{i} : E107Copy91.Refuted {i} := by")
    out.extend(steps)
    out.append(f"  exact finalize (k := {len(data)-1}) h{label+1} last{i}\n")
    print(i, len(packed), sum(len(r)-1 for r in trace["parents"]))

def module(name,ids):
    assert ids and len(ids)==len(set(ids)) and all(0<=i<990 for i in ids)
    out=["import E107MaskCutA639","","/- Session sess-20261210-0037-a639. Cases from the original 9538-row solver. -/",
         "set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
         f"namespace {name}","open E107MaskCutA639",""]
    for i in ids: emit(out,i)
    out.append(f"theorem refuted : ∀ i ∈ ({ids} : List Nat), E107Copy91.Refuted i := by")
    out.extend(["  intro i hi","  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi",
                "  rcases hi with "+" | ".join(["rfl"]*len(ids))])
    out.extend(f"  · exact sample{i}" for i in ids)
    out.append(f"\nend {name}\n")
    Path(name+".lean").write_text("\n".join(out))
if __name__=="__main__":
    module(sys.argv[1],list(map(int,sys.argv[2:])))
