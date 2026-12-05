"""Emit small kernel proofs whose parent types check every intermediate graph state."""
import argparse
from pathlib import Path
from c00_ray_optimum import N, HIGH

ROOT=Path(__file__).resolve().parent

def state(mask,pivot):
    full={i for i in range(13) if mask>>i&1}
    c=full&HIGH
    o=full-HIGH
    edges=[(i,j) for i in full for j in N[i] if j in full and i<j]
    s=(len(c),len(o),sum(i in c and j in c for i,j in edges),
       sum((i in c)!=(j in c) for i,j in edges),sum(i in o and j in o for i,j in edges),
       len(c.intersection(N[pivot])),len(o.intersection(N[pivot])))
    return '(Counts.mk '+' '.join(map(str,s))+')'

def position(pivot,n,mask):
    return 'walk '+str(pivot)+' '+str(n)+' '+str(mask)+' '+state(mask,pivot)

def emit(pivot,target,depth=4,chunk=32):
    assert 0<=pivot<13 and 0<=depth<13 and chunk>=1
    groups=[]
    def states(n,mask):
        if n==depth:
            groups.append(mask)
            return
        i=n-1
        states(i,mask)
        if i!=pivot:
            states(i,mask+(1<<i))
    states(13,0)
    prefix='RayP'+str(pivot).zfill(2)
    target.mkdir(parents=True,exist_ok=True)
    primitives='prelude\nimport RayPolicyKernel\n\nnamespace VegaRayPolicies\n'
    prefix_open='prelude\nimport RayPolicyKernel\n'
    names=[]
    for start in range(0,len(groups),chunk):
        name=prefix+'S'+str(start//chunk).zfill(2); names.append(name)
        text=primitives+'set_option maxRecDepth 65536\nset_option maxHeartbeats 4000000\n'
        for mask in groups[start:start+chunk]:
            text+='theorem '+name_of(pivot,depth,mask)+' : Eq ('+position(pivot,depth,mask)+') true := rfl\n'
        (target/(name+'.lean')).write_text(text+'end VegaRayPolicies\n')
    prefix_open+=''.join('import '+s+'\n' for s in names)
    out=[prefix_open,'namespace VegaRayPolicies']
    out.append('private theorem join {a b : Bool} (ha : Eq a true) (hb : Eq b true) :\n'
               '    Eq (VegaC00Primitive.both a b) true :=\n'
               '  Eq.trans (congrArg (fun x => VegaC00Primitive.both x b) ha) hb')
    def glue(n,mask):
        nm=name_of(pivot,n,mask)
        if n==depth:
            return nm
        i=n-1
        no=glue(i,mask)
        expr=no if i==pivot else 'join '+no+' '+glue(i,mask+(1<<i))
        out.append('private theorem '+nm+' : Eq ('+position(pivot,n,mask)+') true := '+expr)
        return nm
    top=glue(13,0)
    theorem='pivot'+str(pivot)
    out+=[f'theorem {theorem} : Eq (verify {pivot}) true := {top}','end VegaRayPolicies',
          '#print axioms VegaRayPolicies.'+theorem]
    (target/(prefix+'.lean')).write_text('\n'.join(out)+'\n')
    return names+[prefix]

def name_of(p,n,m):
    return 'p'+str(p)+'n'+str(n)+'m'+str(m)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('output',type=Path)
    args.add_argument('--pivot',type=int,action='append')
    args.add_argument('--depth',type=int,default=4)
    args.add_argument('--chunk',type=int,default=32)
    opts=args.parse_args()
    for p in (opts.pivot or list(range(13))):
        print(' '.join(emit(p,opts.output,opts.depth,opts.chunk)))
