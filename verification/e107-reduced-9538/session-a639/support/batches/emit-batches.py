"""Build a semantic Lean certificate from the source-bound E107 parent rows."""
from pathlib import Path
import json,sys,gzip,hashlib
z=gzip.decompress(Path("supports-all.json.gz").read_bytes())
assert hashlib.sha256(z).hexdigest()=='7b641052a7a37e6ddd89645c49b9bf26f82c0b59cde59aa2608fa790a8a63f11'
cases=json.loads(z)
raw=json.loads(Path("base373.json").read_bytes())
assert len(raw)==9538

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

base=list(map(clause,raw))

def expand(c):
    return sorted([2*i+t for t,m in enumerate(c) for i in range(m.bit_length()) if m >> i & 1])

def emit0(out,i):
    trace=cases[i]
    assert trace["index"]==i
    data=base+[clause([l]) for l in trace["units"]]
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


cache={}
def emit(out,i):
    if i not in cache:
        cache[i]=[]
        emit0(cache[i],i)
    out.extend(cache[i])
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
    return "\n".join(out)

prior=set(json.load(open("short-cover.json"))["target"])|set([10,12,27,33,45,49,53,57,60,63,114,170,174,194,203,207,208,339,504,525,543,567,568,569,579,825,890,894,905,921,928,954,984])|{13,21,22,25,26,373}
others=[i for i in range(990) if i not in prior]
assert len(prior)==182 and len(others)==808
def refs(i): return sum(len(ps) for ps in cases[i]["parents"])
pieces=[]
part=[]
n=0
for i in others:
    if part and (len(module('E107SupportBatchA63900',part+[i]).encode())>490000 or n+refs(i)>92000 or len(part)>=48):
        pieces.append(part);part=[];n=0
    n+=refs(i);part.append(i)
pieces.append(part)
print(len(pieces),max(map(len,pieces)),sum(refs(i) for i in others))
outputs=[]
for j,ids in enumerate(pieces):
    name=f"E107SupportBatchA639{j:02}"
    code=module(name,ids).encode()
    outputs.append(dict(name=name,indices=ids,references=sum(map(refs,ids)),bytes=len(code),
        sha256=hashlib.sha256(code).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(code)).encode()+b'\0'+code).hexdigest()))
    if '--emit' in sys.argv:
        Path('batch').mkdir(exist_ok=True)
        (Path('batch')/(name+'.lean')).write_bytes(code)
assert [i for x in outputs for i in x['indices']]==others
assert max(x['bytes'] for x in outputs)<=490000
print('largest',max(x['bytes'] for x in outputs),'total',sum(x['bytes'] for x in outputs))
pool=[[] for _ in range(8)]
for p in sorted(outputs,key=lambda x:-x['references']):
    min(pool,key=lambda pp:sum(x['references'] for x in pp)).append(p)
print([sum(x['references'] for x in pp) for pp in pool])
Path('batches.json').write_text(json.dumps(dict(prior=sorted(prior),batches=outputs,workers=[[p['name'] for p in pp] for pp in pool]),indent=2)+'\n')
