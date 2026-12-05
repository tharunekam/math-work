"""Split the exhaustive tree into checked segments with explicit frontier states."""
from dataclasses import dataclass
from pathlib import Path
import argparse,json
from generate_certificate import candidate_forms

base=Path(__file__).resolve().parent
args=argparse.ArgumentParser()
args.add_argument('--size',type=int,default=14)
args.add_argument('--limit',type=int)
opts=args.parse_args()
data=json.loads((base/'phantom167772161.json').read_text())
divisors=dict(data['proper_divisors'])
groups=[]
@dataclass
class Frag:
    key:int
    state:tuple
    term:str
    size:int
    seams:list

def state_string(state):
    roots,n,d,l=state
    return f'⟨{roots},{n},{d},{l}⟩'

def seal(f):
    groups.append(f)
    return Frag(f.key,f.state,'.tail',0,[(f.key,f.state)])

def node(i,low,roots,n,d):
    m,cs=data['nodes'][i]
    state=roots,n,d,low+1
    if not m:return Frag(i,state,'.over',1,[])
    forms=sorted(x for x,_ in candidate_forms(roots,low,m))
    def advance(l,h,term):
        if l==h:return term
        ws=sorted({divisors[x] for x in forms if l<=x<h})
        return f'(.advance {h} {ws} {term})'
    children=[(x,node(k,x,[r for r in roots if (x+1)%r]+[x],n*(x+1),d*x)) for x,k in cs]
    while 1+sum(c.size for _,c in children)>opts.size:
        idx=max(range(len(children)),key=lambda a:children[a][1].size)
        x,c=children[idx]
        children[idx]=(x,seal(c))
    term='.tail';hi=m+1
    for x,c in reversed(children):
        term=f'(.choose {c.term} {advance(x+1,hi,term)})'
        hi=x
    term=advance(low+1,hi,term)
    return Frag(i,state,term,1+sum(c.size for _,c in children),[s for _,c in children for s in c.seams])
seal(node(0,2,[],1,1))
blocks=[]
for f in groups[:opts.limit]:
    roots,n,d,l=f.state
    bs=', '.join(state_string(s) for _,s in f.seams)
    chain='sealed_nil'
    for k,s in reversed(f.seams):
        chain=f'(sealed_cons (s:={state_string(s)}) (no_group_{k} model) {chain})'
    defs=f"""def fragment{f.key} : Cert := {f.term}
def boundary{f.key} : List Boundary := [{bs}]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed{f.key} : segmentCheck boundary{f.key} fragment{f.key} {roots} {n} {d} {l} = true := by decide +kernel
theorem no_group_{f.key} (model : Model I) : ¬ I {roots} {n} {d} {l} :=
  segment_sound model (bs:=boundary{f.key}) {chain} _ passed{f.key}
"""
    blocks.append(defs)
source='import Segments\nnamespace Phantom167\nvariable {I : List Nat → Nat → Nat → Nat → Prop}\n'
if opts.limit is None: source+='\n'.join(blocks)+'\n#print axioms no_group_0\n'
else:source+='\n'.join(blocks)
source+='end Phantom167\n'
name='SegmentCertificate' if opts.limit is None else 'SegmentSample'
(base/f'{name}.lean').write_text(source)
print(len(groups),'segments,',len(source.encode()),'bytes; maximum open boundaries',max(len(f.seams) for f in groups))
