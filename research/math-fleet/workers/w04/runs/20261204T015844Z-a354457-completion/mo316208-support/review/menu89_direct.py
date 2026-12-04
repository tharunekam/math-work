"""Constrain exact direct residue and degree feasibility to the preverified lower-menu interface."""
import hashlib,json
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import numpy as np
from paired_audit import acyclic,context,group
from direct_geometry import doubled_terms
from triangle_direct import exact_support
from field_cover import nullspace
HERE=Path(__file__).resolve().parent
def main():
    pre,tail,O,I,_,out,inc,_=context();fixed=pre+tail
    Fs={10,16,38};Rs={2,6,28}
    route_lib=HERE/'C181-direct-triangle-pool.json';raw=route_lib.read_bytes()
    E={tuple(e) for e in json.loads(raw) if min(e)>=0 or (e[1]<0 and -e[1] in Fs) or (e[0]<0 and -e[0] in Rs)}
    base3=len(E);steps=[];trace=[]
    while True:
        poles=defaultdict(dict)
        for e in sorted(E):
            for p,w in doubled_terms(e):poles[p][e]=w
        fail={}
        for p,W in poles.items():
            ds=defaultdict(list);L=lcm(*(v.denominator for v in W.values()))
            for e in W:ds[abs(e[0]-e[1]) if min(e)>=0 else -2*min(e)].append(e)
            cols=[]
            for d,es in ds.items():
                opts=[]
                for k in range(len(es)+1):
                    for s in combinations(es,k):
                        if acyclic(fixed+list(s)):opts.append((s,int(L*sum(W[e]for e in s))))
                vals=sorted({v for s,v in opts});cols.append((opts,vals,gcd(*vals)))
            bad,_=exact_support(cols,25000);assert bad is not None
            for e in bad:fail.setdefault(e,p)
        steps.append(len(fail));trace.append([[x,y,p] for (x,y),p in sorted(fail.items())])
        if not fail:break
        E.difference_update(fail)
    poolpath=HERE/'C181-menu89-direct-pool.json';poolpath.write_text(json.dumps(sorted(E),separators=(',',':'))+'\n')
    O=sorted(O);I=sorted(I);P=sorted(poles)
    primary={u:group(u,1,True) for u in range(3,184,2) if all(a in out and b in inc and b!=143 for a,b in group(u,1,True)) and acyclic(fixed+group(u,1,True))}
    flags=list(sorted(E))+list(primary);long_in=sorted(Fs);long_out=sorted(Rs)
    equations=[('O',v) for v in O]+[('I',v) for v in I]+[('F',r) for r in long_in]+[('R',r) for r in long_out]+[('P',p) for p in P]+[('one_primary',0)]
    ix={eq:i for i,eq in enumerate(equations)}
    matrix=np.zeros((len(flags),len(ix)),dtype=np.int64)
    scales={p:lcm(*(w.denominator for w in row.values())) for p,row in poles.items()}
    for i,key in enumerate(flags):
        es=[key] if isinstance(key,tuple) else primary[key]
        for a,b in es:
            if a>=0:matrix[i,ix['O',a]]+=1
            elif isinstance(key,tuple):matrix[i,ix['R',-a]]+=1
            if b>=0:matrix[i,ix['I',b]]+=1
            elif isinstance(key,tuple):matrix[i,ix['F',-b]]+=1
        if isinstance(key,tuple):
            for p,q in doubled_terms(key):matrix[i,ix['P',p]]=int(scales[p]*q)
        else:matrix[i,ix['one_primary',0]]=1
    rhs=np.array([int(k!='P' and (k,v)!=('I',143)) for k,v in equations]);allowed=set(O);results={}
    for mod in [2,3,5,7]:
        M=(matrix%mod).astype(np.int16);basis,piv,ns=nullspace(M,mod)
        assert not((M@ns.T)%mod).any()
        sinks=[v for v in O if np.array_equal((ns@rhs)%mod,ns[:,ix['O',v]]%mod)]
        allowed.intersection_update(sinks);results[mod]={'rank':len(piv),'nullity':len(ns),'allowed_sinks':sinks}
        print('F',mod,'sinks',len(sinks),'joint',len(allowed),flush=True)
    report={'initial_pool_sha256':hashlib.sha256(raw).hexdigest(),'fixed_optional_F_low':long_in,'fixed_optional_R_low':long_out,
           'initial_interface_arc_count':base3,'local_exact_removed':steps,'local_exact_trace':trace,
           'final_flags':dict(Counter('HH' if min(e)>=0 else 'F' if e[0]>=0 else 'R' for e in E)),
           'surviving_pool_sha256':hashlib.sha256(poolpath.read_bytes()).hexdigest(),'number_primary_centers':len(primary),'number_exact_poles':len(P),
           'fields':results,'intersected_sink_classes':sorted(allowed),'scope':'Necessary local exact-sum and field-span conditions for only the target low interface; no whole-cap existence implication.'}
    (HERE/'C181-menu89-direct-summary.json').write_text(json.dumps(report,separators=(',',':'))+'\n');print('summary',steps,len(E),len(allowed),flush=True)
if __name__=='__main__':main()
