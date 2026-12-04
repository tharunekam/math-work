"""Exact local residue support using physical three-vertex groups at every doubled pole."""
import argparse,hashlib,json
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
from direct_geometry import doubled_terms
from paired_audit import acyclic,context
from trace_direct_pruning import classify,digest,prime_powers

def ordered_groups(groups):
    remaining=list(groups);order=[]
    while len(remaining)>1:
        g=gcd(*(x[2] for x in remaining))
        primes=set()
        for x in remaining:
            for q in prime_powers(x[2]//g):
                primes.add(next(t for t in range(2,q+1) if q%t==0))
        batches=[[i for i,x in enumerate(remaining) if (x[2]//g)%p] for p in primes]
        batches=[x for x in batches if 0<len(x)<len(remaining)]
        if not batches:break
        selected=min(batches,key=lambda z:(len(z),sum(len(remaining[i][0]) for i in z)))
        order.extend(remaining[i] for i in selected)
        remaining=[x for i,x in enumerate(remaining) if i not in selected]
    return order+sorted(remaining,key=lambda x:-max(map(abs,x[1])))

def exact_support(groups,limit):
    groups=ordered_groups(groups);n=len(groups);gg=[0]*(n+1);lo=[0]*(n+1);hi=[0]*(n+1)
    for i in reversed(range(n)):
        val=groups[i][1];gg[i]=gcd(gg[i+1],groups[i][2]);lo[i]=lo[i+1]+min(val);hi[i]=hi[i+1]+max(val)
    layers=[{0}];peak=1
    for i,(_,vals,_) in enumerate(groups):
        low,high,mod=-hi[i+1],-lo[i+1],gg[i+1]
        nxt={z for a in layers[-1] for v in vals if low<=(z:=a+v)<=high and(not mod or z%mod==0)}
        if len(nxt)>limit or sum(map(len,layers))+len(nxt)>limit*4:return None,max(peak,len(nxt))
        layers.append(nxt);peak=max(peak,len(nxt))
    assert layers[-1]=={0}
    tail={0};bad=set()
    for i in reversed(range(n)):
        options,vals,_=groups[i];supported=set();before=set()
        for z in tail:
            for v in vals:
                if z-v in layers[i]:before.add(z-v);supported.add(v)
        bad.update({e for es,v in options for e in es}-{e for es,v in options if v in supported for e in es});tail=before
    assert tail=={0}
    return bad,peak

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--state-limit',type=int,default=25000);a=ap.parse_args();here=Path(__file__).parent
    pre,tail,O,I,_,ro,ri,_=context();fixed=pre+tail
    E={(x,y) for x in O for y in I-{143} if x!=y}|{(x,-r) for x in O for r in range(4,39,2) if -r in ri}|{(-r,y) for r in range(2,39,2) if -r in ro for y in I-{143}}
    E={e for e in E if acyclic(fixed+[e])};tr0=json.loads((here/'C181-direct-pruning-trace.json').read_bytes())
    E.difference_update((x,y) for batch in tr0['certificates_by_pass'] for x,y,p,m in batch);assert digest(E)==tr0['final_pool_sha256']
    tr=[];peak=0
    while True:
        poles=defaultdict(dict)
        for e in sorted(E):
            for p,w in doubled_terms(e):poles[p][e]=w
        no={};skips=[];counts=[]
        for p,ws in sorted(poles.items()):
            L=lcm(*(w.denominator for w in ws.values()));groups=defaultdict(list)
            for (x,y),w in ws.items():
                radius=abs(x-y) if min(x,y)>=0 else -2*min(x,y)
                groups[radius].append((x,y))
            cols=[]
            for r,edges in groups.items():
                opts=[]
                for k in range(len(edges)+1):
                    for es in combinations(edges,k):
                        if acyclic(fixed+list(es)):opts.append((es,int(L*sum(ws[e] for e in es))))
                vals=sorted({v for es,v in opts});g=gcd(*vals);assert g
                cols.append((opts,vals,g))
            bad,m=exact_support(cols,a.state_limit);peak=max(m,peak)
            if bad is None:skips.append(p)
            else:
                counts.append(len(bad))
                for e in bad:no.setdefault(e,p)
        stage={'start':len(E),'start_sha256':digest(E),'removed':len(no),'skipped_exact_poles':skips,'deletions':[[x,y,p]for (x,y),p in sorted(no.items())]};tr.append(stage)
        print('stage',len(E),len(no),'skipped',len(skips),'peak',peak,flush=True)
        if not no:break
        E.difference_update(no)
    (here/'C181-direct-triangle-pool.json').write_text(json.dumps(sorted(E),separators=(',',':'))+'\n')
    report={'start_trace_sha256':hashlib.sha256((here/'C181-direct-pruning-trace.json').read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'final_counts':classify(E),'final_pool_sha256':digest(E),'state_limit':a.state_limit,'max_observed_layer_size':peak,'stages':tr,
          'proof':'At each integer pole p and r, every local flag uses only vertices p-r,p+r,-r. Pure high arcs at a half-integral pole form opposite directed pairs. All subsets of each group are explicitly checked against the fixed translated graph and true tail for valid in/out degrees and no cycles. A cap restricts to one accepted subset in every group. Forward integer-sum DP and backward reachability enumerate which subset weights can sum to exactly zero. Skipped large poles cannot cause any elimination.'}
    (here/'C181-direct-triangle-trace.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
if __name__=='__main__':main()
