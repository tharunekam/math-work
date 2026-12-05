"""Make bounded ordinary Lean proofs for signed W02 guard certificates on the original 278-cell geometry."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import struct
import zipfile

AP = [(a, d, tuple(a+k*d for k in range(17))) for d in range(1,18) for a in range(278-16*d)]
AP.append((261,1,tuple(range(261,276))))
assert len(AP)==2279
def sha(b): return sha256(b).hexdigest()
def lean_list(xs): return "[" + ",".join(map(str,xs)) + "]"
def packed(words):
    chunks=[]
    for i in range(0,len(words),48):
        n=1
        for w in reversed(words[i:i+48]): n=n*8192+w
        chunks.append(hex(n))
    return lean_list(chunks)

@lru_cache(maxsize=None)
def completions(x,y):
    if x==y: return 0
    a,b=sorted((x,y));d=b-a
    return (1<<(b+d)) | (1<<(a-d) if a>=d else 0) | (1<<(a+d//2) if not d%2 else 0)
def mark(reds,blue,x):
    for y in reds: blue|=completions(x,y)
    return ((x,)+reds,blue)

@dataclass
class Tree:
    state: tuple
    word: int
    children: list
    size: int
    height: int
@dataclass
class Ref:
    index: int
    size: int=1
    height: int=1

def partition(words,red,blue,limit=96):
    chunks=[]
    cursor=0
    counts=[0,0,0]
    def cut(node):
        data=[];refs=[]
        def emit(n):
            if isinstance(n,Ref):
                data.append(5000+len(refs));refs.append(n.index)
            else:
                data.append(n.word)
                for child in n.children: emit(child)
        emit(node)
        assert node.size==len(data)<=limit and node.height<=18
        chunks.append((node.state,data,refs))
        return Ref(len(chunks)-1)
    def visit(rs,bs):
        nonlocal cursor
        idx=words[cursor]-1;cursor+=1
        assert 0<=idx<len(AP)
        a,d,e=AP[idx]
        assert not any(x in rs for x in e)
        state=(rs,bs);kids=[]
        for x in e:
            if bs>>x&1:continue
            kids.append(visit(*mark(rs,bs,x)))
            bs|=1<<x
        counts[min(2,len(kids))]+=1
        while True:
            n=1+sum(k.size for k in kids);h=1+max((k.height for k in kids),default=0)
            if n<=limit and h<=18:break
            if h>18:pick=max(range(len(kids)),key=lambda j:kids[j].height)
            else:pick=max(range(len(kids)),key=lambda j:kids[j].size)
            assert kids[pick].size>1
            kids[pick]=cut(kids[pick])
        return Tree(state,8191 if len(e)==15 else a+278*(d-1),kids,n,h)
    rs=(278,);bs=(1<<276)|(1<<277)
    for x in red:rs,bs=mark(rs,bs,x)
    for x in blue:bs|=1<<x
    root=cut(visit(rs,bs)).index
    assert cursor==len(words) and sum(len(data)-len(refs) for _,data,refs in chunks)==len(words)
    return chunks,root,counts

def generate(key,receipt,raw,dest):
    assert receipt['id']==key and receipt['formula_sha256']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
    assert sha(raw)==receipt['raw_sha256']
    g=receipt['guard']; red=[v-1 for v in g if v>0];blue=[-v-1 for v in g if v<0]
    words=[v for v, in struct.iter_unpack('<H',raw)]
    chunks,root,stats=partition(words,red,blue)
    assert stats==[receipt['checked'][k] for k in ['conflicts','forced','branch']]
    dest.mkdir(exist_ok=True,parents=True)
    name=f'W117Exact{key}';ns=f'W117ExactGuard{key}'
    modules=[];prev='SignedOfCut'
    opt='set_option maxHeartbeats 160000000\nset_option maxRecDepth 200000\n'
    for start in range(0,len(chunks),16):
        src=[f'import {prev}\n\nnamespace {ns}\nopen GreenHitting\n'+opt]
        for i in range(start,min(start+16,len(chunks))):
            (rs,bs),code,deps=chunks[i]
            cuts=lean_list(f's{j}' for j in deps)
            cert='⟨'+','.join([f'bad{j} hn hp' for j in deps]+['trivial'])+'⟩' if deps else 'trivial'
            src.extend([f'def s{i} : State := ⟨{lean_list(rs)},{hex(bs)}⟩\n',
                f'theorem bad{i} {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) : ¬(s{i}.OK f) :=\n  refuteChunk s{i} {cuts} {packed(code)} (by decide +kernel) hn hp {cert}\n'])
        src.extend([f'end {ns}\n',f'#print axioms {ns}.bad{i}\n'])
        prev=name+f'Part{start//16:03}';modules.append(prev)
        (dest/(prev+'.lean')).write_text(''.join(src))
    source=f'''import {prev}

namespace {ns}
open GreenHitting
{opt}
def reds : List Nat := {lean_list(red)}
def blues : List Nat := {lean_list(blue)}
theorem inDomain : (reds ++ blues).all (fun y => decide (y < 278)) = true := by decide +kernel

theorem excluded {{f : Nat → Bool}} (hn : NoTriple f) (hp : HasEdges f) (hi : initial.OK f)
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False := by
  have seed : same (blues.foldl blue (assumeRed reds)) s{root} = true := by decide +kernel
  obtain ⟨j,hj,hred⟩ := signedOfCut hn hi s{root} reds blues seed (bad{root} hn hp) hr
  exact Bool.noConfusion ((hb j hj).symm.trans hred)

end {ns}
#print axioms {ns}.excluded
'''
    final=name+'Joined';modules.append(final);(dest/(final+'.lean')).write_text(source)
    canonical=name+'Original'
    source=f'''import {final}
import SignedOriginal

namespace {ns}
theorem original (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False := by
  apply W117SignedReplay.originalGuard (reds := reds) (blues := blues) _ excluded f hf hr hb
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp inDomain x hx)

end {ns}
#print axioms {ns}.original
'''
    modules.append(canonical);(dest/(canonical+'.lean')).write_text(source)
    return dict(id=key,guard=g,independently_checked_nodes=len(words),independently_checked_conflicts=stats[0],source_sha256=receipt['raw_sha256'],cuts=len(chunks),cut_edges=sum(len(dep) for _,_,dep in chunks),modules=modules,source_files={m:sha((dest/(m+'.lean')).read_bytes()) for m in modules})

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path);p.add_argument('selected',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    wanted=set(json.loads(a.selected.read_bytes()));output={}
    for zpath in sorted(a.input.glob('*.zip')):
        with zipfile.ZipFile(zpath) as z:
            for name in z.namelist():
                if not name.removesuffix('.json').isdigit() or not name.endswith('.json'):continue
                key=int(name[:-5])
                if key not in wanted:continue
                receipt=json.loads(z.read(name));raw=gzip.decompress(z.read(str(key)+'.u16.gz'))
                assert key not in output
                output[key]=generate(key,receipt,raw,a.out/str(key))
    assert set(output)==wanted
    (a.out/'case-manifest.json').write_text(json.dumps(list(sorted(output.values(),key=lambda v:v['id'])),separators=(',',':'))+'\n')
    print(len(output),sum(x['independently_checked_nodes'] for x in output.values()),sum(x['cuts'] for x in output.values()),flush=True)
