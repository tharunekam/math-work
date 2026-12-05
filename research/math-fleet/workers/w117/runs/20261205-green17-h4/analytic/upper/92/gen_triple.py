"""Emit a fully explicit ordinary-Lean search certificate for one four-band quota."""
from pathlib import Path
import argparse,hashlib,json
ap=argparse.ArgumentParser()
ap.add_argument('out',type=Path);ap.add_argument('quota',type=int,nargs=3)
ap.add_argument('--budget',type=int,default=150)
a=ap.parse_args();initial=tuple(a.quota);p,m,r=initial;root=(((23,m),(46,r)),23,0,0,p)
def children(st):
    qs,n,l,b,k=st
    if k==0:
        if not qs:return 'sol',()
        return 'band',((qs[1:],qs[0][0],l<<n,b>>n,qs[0][1]),)
    if n==0 or (int.bit_count(((1<<n)-1)&~b)<k):return 'cut',()
    no=(qs,n-1,l<<1,b>>1,k)
    if b&1:return 'skip',(no,)
    return 'split',(no,(qs,n-1,(l<<1)|2,(b|l)>>1,k-1))
def budget(st,available):
    tag,cs=children(st)
    if tag=='sol':raise AssertionError('actual satisfying branch')
    count=1
    for c in cs:
        if count>available:return count
        count+=budget(c,available-count)
    return count
def ls(qs):return '['+','.join('('+str(w)+','+str(q)+')' for w,q in qs)+']'
def typ(st):
    qs,n,l,b,k=st
    return f'walk (program {ls(qs)}) {n} {l} {b} {k}=false'
lines=[];leaves=0;tags={}
def emit(st):
    global leaves
    qs,n,l,b,k=st
    if budget(st,a.budget)<=a.budget:
        proof='by decide +kernel';leaves+=1
    else:
        tag,cs=children(st);ns=[emit(c) for c in cs];tags[tag]=tags.get(tag,0)+1
        if tag=='split':proof=f'branch {ls(qs)} {n-1} {l} {b} {k-1} node{ns[0]} node{ns[1]}'
        elif tag=='skip':proof=f'forbidden {ls(qs)} {n-1} {l} {b} {k-1} (by decide) node{ns[0]}'
        elif tag=='band':proof=f'pass_band {ls(qs[1:])} {qs[0][0]} {qs[0][1]} {n} {l} {b} node{ns[0]}'
        else:raise AssertionError(tag)
    idx=len(lines)
    lines.append(f'private theorem node{idx} : {typ(st)} := {proof}')
    return idx
i=emit(root);label='triple_'+'_'.join(str(q) for q in initial)
raw='\n'.join(['import Triple92','','namespace Green17Upper.Quota92','set_option maxHeartbeats 0','set_option maxRecDepth 100000','']+lines+['',f'theorem {label} : triple {p} {m} {r}=false := node{i}',f'#print axioms {label}','end Green17Upper.Quota92',''])
a.out.write_text(raw)
r={'quota':initial,'nodes':len(lines),'ground_subclaims':leaves,'joins':tags,'source_bytes':len(raw.encode()),'sha256':hashlib.sha256(raw.encode()).hexdigest(),'root':label}
a.out.with_suffix('.json').write_text(json.dumps(r,indent=2)+'\n');print(r,flush=True)
