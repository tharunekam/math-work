"""Verify individual physical pencil contradictions on the unconditioned specimen 323."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy


def require(value, message):
    if not value:
        raise ValueError(message)


def verifier(flag_bytes, catalogue, model, lib):
    add, neg, rep = lib['add'], lib['negative'], lib['rep']
    sub = lambda x,y: add(x, neg[y])
    truth = lambda f,x: flag_bytes[2187*f+x]
    _, natives = lib['initial'](catalogue)
    D = {1: 0}
    for signed, arms, line in natives:
        for arm in arms:
            D[arm] = signed
    for d,t in model['cells']:
        require(d not in D or D[d] == t, 'conflicting host signs')
        D[d] = t
    space = {0} | set(model['space']) | {neg[x] for x in model['space']}

    def check(C):
        L = tuple(C['line']);t=C['sum']
        require(len(set(L))==3 and add(add(*L[:2]),L[2])==t and D.get(rep[sub(L[0],L[1])])==t,'not a physical line')
        def owns(f,s):
            return f!=2 and sum(truth(f,sub(z,s))==1 for z in L)>=2
        def flag(f,s,x):
            return truth(f,sub(x,s))
        p={}
        def root(x):
            while x in p: x=p[x]
            return x
        for x,z,why in C.get('steps',[]):
            require(x not in L and z not in L,'line member assigned to outside block')
            kind,*m=why
            if kind=='vector_host':
                require(m==[model['support']] and set(L)<space and x in space and z in space,'unverified complete vector plane')
            elif kind=='fragment':
                f,s=m;require(owns(f,s) and flag(f,s,x)==flag(f,s,z)==1,'a translated fragment incidence failed')
            elif kind in ('at_line','same_plane_pair'):
                y,ss=m;require(x!=y and D.get(rep[sub(x,y)])==ss==add(add(x,y),z),'unverified signed join')
                require(y in L if kind=='at_line' else y not in L and root(x)==root(y),'prior incidence missing')
            else:
                raise ValueError(kind)
            i,j=root(x),root(z)
            if i!=j:p[i]=j
        method=C.get('mode','capacity')
        if method=='capacity':
            Q=set(C['component']);require(len(Q)>24 and not Q.intersection(L) and len({root(x)for x in Q})==1,'invalid pencil capacity count')
        elif method=='pencil_class_opposite_memberships':
            f,s=C['owner'];x,y=C['members'];require(owns(f,s) and root(x)==root(y) and flag(f,s,x)==1 and flag(f,s,y)==2,'opposite memberships in one pencil class failed')
        else:
            (f,s,x),(g,t,y)=C['owners'];require(owns(f,s) and owns(g,t) and x not in L and y not in L and flag(f,s,x)==flag(g,t,y)==1,'two translated owners missing')
            if method=='mutual_owner_membership':require({flag(f,s,y),flag(g,t,x)}=={1,2},'reciprocal-membership contradiction missing')
            elif method=='same_owner_planes':
                z=C['witness'];q=C['positive_owner']; require(root(x)==root(y) and [flag(f,s,z),flag(g,t,z)]==([1,2] if q==1 else [2,1]),'disagreement on equal planes missing')
            else:raise ValueError(method)
        return method
    return check


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('models',type=Path);parser.add_argument('flags',type=Path);parser.add_argument('checkpoints',type=Path,nargs='+');args=parser.parse_args()
    source=args.models.read_bytes(); data=json.loads(source);lib=runpy.run_path(str(Path(__file__).with_name('verify-native-equivalences.py')));flags=args.flags.read_bytes();require(sha256(flags).hexdigest()=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0','wrong physical input')
    models={m['id']:m for m in data['models']};total=0;seen=set();counts={}
    for path in sorted(args.checkpoints):
        group=json.loads(path.read_bytes());require(group['input_sha256']==sha256(source).hexdigest(),'wrong candidate table')
        lo,hi=group['ordinals'];require(group['model_ids']==[m['id']for m in data['models'][lo:hi]],'wrong candidate membership')
        for row in group['hits']:
            i=row['id'];require(i not in seen and i in group['model_ids'],'duplicate or missing host'); seen.add(i)
            mode=verifier(flags,data['catalogue'],models[i],lib)(row['rejection']);counts[mode]=counts.get(mode,0)+1;total+=len(row['rejection'].get('steps',[]))
    print(json.dumps(dict(verified_models=len(seen),traced_pair_unions=total,methods=counts),sort_keys=True))


if __name__=='__main__':main()
