"""Replay a rational escape from a finite capacity bank; no external solver."""
import argparse, gzip, json
from fractions import Fraction
def audit(path,w=None,d=9309000):
    N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
    if w is None: w=[188383,0,288578,297887,0,252342,1153316,0,1092157,1356910,848323,1125389,305992,1227788,0,1171935]
    assert sum(w)==d
    mass=[0]*65536; e=[0]*65536; ind=[True]*65536
    for s in range(1,65536):
        b=s&-s; j=b.bit_length()-1; t=s^b
        mass[s]=mass[t]+w[j]; e[s]=e[t]+2*w[j]*mass[t&N[j]]
        ind[s]=ind[t] and not(t&N[j])
    bank=json.load(gzip.open(path,'rt'))
    hit=sum(all(1000*mass[m]>=d*q for m,q in z) for z in bank)
    assert len(bank)==62014 and hit==0
    best=None; pair=None; eligible=0; sparse=0; paired=0
    for s in range(65536):
        res=d-2*mass[s]
        if res<0: continue
        avail=65535^s
        while avail:
            b=avail&-avail; avail^=b; j=b.bit_length()-1
            if 2*w[j]<res: continue
            eligible+=1; u=65535^s^b
            c=e[s]+res*mass[s&N[j]]
            p=c+e[u]+(2*w[j]-res)*mass[u&N[j]]
            sparse+=25*c<=d*d; paired+=25*p<=2*d*d
            key=(c,s,j); pk=(p,s,j)
            if best is None or key<best: best=key
            if pair is None or pk<pair: pair=pk
    def fmt(x): return dict(ordered_energy=str(Fraction(x[0],d*d)),saturated_mask=x[1],pivot=x[2])
    I=[s for s in range(65536) if ind[s]]
    return dict(weights=w,denominator=d,profiles=len(bank),templates_hit=hit,eligible=eligible,sparse_witnesses=sparse,paired_obstruction_violations=paired,minimum_single=fmt(best),minimum_paired=fmt(pair),max_independent_mass=str(Fraction(max(mass[s] for s in I),d)),maximum_degree=str(Fraction(max(mass[s] for s in N),d)),scope='true weights; template-bank escape only, not an H1 counterexample')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('profiles');p.add_argument('--weights',type=json.loads);p.add_argument('--denominator',type=int,default=9309000);x=p.parse_args();print(json.dumps(audit(x.profiles,x.weights,x.denominator),indent=2))
