"""Produce a literal per-edge modular non-support certificate for the C181 direct filter."""
import argparse,hashlib,json
from collections import defaultdict,Counter
from itertools import combinations
from math import lcm
from pathlib import Path
from paired_audit import context,acyclic
from direct_geometry import doubled_terms

def local_subsets(edges, ac):
    options=[]
    for size in range(len(edges)+1):
        for comb in combinations(edges,size):
            if len({a for a,b in comb})!=size or len({b for a,b in comb})!=size:continue
            if ac and any((b,a) in comb for a,b in comb):continue
            options.append(comb)
    return options

def prime_powers(L):
    out=[];v=L
    for p in range(2,187):
        if v%p:continue
        power=1
        while v%p==0:power*=p;v//=p
        out.append(power)
    assert v==1
    return out

def rotate(bits,k,m,mask):
    k%=m
    return ((bits<<k)|(bits>>(m-k)))&mask

def transfer(bits,vals,m,mask):
    out=0
    for k in vals:out|=rotate(bits,k,m,mask)
    return out

def classify(E):
    return dict(Counter('HH' if min(e)>=0 else 'F' if e[0]>=0 else 'R' for e in E))

def digest(E):
    return hashlib.sha256(json.dumps(sorted(E),separators=(',',':')).encode()).hexdigest()

def run(ac):
    pre,tail,O,I,_,lo,li,_=context();fixed=pre+tail
    allE={(a,b) for a in O for b in I-{143} if a!=b}
    allE|={(a,-r) for a in O for r in range(4,39,2) if -r in li}
    allE|={(-r,b) for r in range(2,39,2) if -r in lo for b in I-{143}}
    E={e for e in allE if not ac or acyclic(fixed+[e])}
    raw_count=classify(E);raw_hash=digest(E);prior=[];traces=[];des=None
    while True:
        poles=defaultdict(dict)
        for e in sorted(E):
            for p,w in doubled_terms(e):poles[p][e]=w
        excluded={};bits=0
        for p,W in sorted(poles.items()):
            L=lcm(*(w.denominator for w in W.values()));bits=max(bits,L.bit_length());groups=defaultdict(list)
            for e in W:
                key=('lo',min(e)) if min(e)<0 else ('hh',*sorted(e))
                groups[key].append(e)
            opts=[];weights={e:int(w*L) for e,w in W.items()}
            for k,es in sorted(groups.items()):
                opts.append([(tuple(ss),sum(weights[e] for e in ss)) for ss in local_subsets(es,ac)])
            for m in prime_powers(L):
                mask=(1<<m)-1;active=[];pref=[1]
                for op in opts:
                    vals={v%m for es,v in op}
                    if vals=={0}:continue
                    active.append((op,vals));pref.append(transfer(pref[-1],vals,m,mask))
                backwards=1
                for i in range(len(active)-1,-1,-1):
                    op,vals=active[i];possible={v for v in vals if rotate(pref[i],v,m,mask)&backwards}
                    for e in set(x for s,v in op for x in s)-set(x for s,v in op if v%m in possible for x in s):
                        excluded.setdefault(e,(p,m))
                    backwards=transfer(backwards,{-v for v in vals},m,mask)
        prior.append({'start_size':len(E),'start_sha256':digest(E),'removed':len(excluded)})
        if not excluded:
            des={'rows':len(poles),'max_lcm_bits':bits,'max_terms':max(map(len,poles.values())),'range':[min(poles),max(poles)]};break
        traces.append([[a,b,*excluded[a,b]] for a,b in sorted(excluded)]);E.difference_update(excluded)
    return {'acyclic':ac,'initial_counts':raw_count,'raw_pool_sha256':raw_hash,'passes':prior,'final_counts':classify(E),'final_pool_sha256':digest(E),'final_poles':des,
            'trace_fields':['source','destination','doubled_pole','impossible_modulus'],
            'certificates_by_pass':traces,'soundness':'For each indicated pole and prime power of its current common denominator, every literal incidence-compatible choice containing the rejected edge has no modular complement among all other low-label/HH-pair groups. Every valid cap induces such a complementary assignment. Each pass uses only exclusions from earlier passes.'}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--degree-only',action='store_true');ap.add_argument('output',type=Path);a=ap.parse_args();res=run(not a.degree_only)
    a.output.write_text(json.dumps(res,separators=(',',':'))+'\n');print({k:v for k,v in res.items() if k not in ['certificates_by_pass','soundness']},flush=True)
if __name__=='__main__':main()
