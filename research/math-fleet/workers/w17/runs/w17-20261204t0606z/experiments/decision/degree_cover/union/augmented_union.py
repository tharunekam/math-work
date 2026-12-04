"""Probe the intersection of all archived profiles and additional proved or external necessary conditions."""
import gzip,json,sys,hashlib,itertools,re
from fractions import Fraction as F
from pathlib import Path
from merge_capacity import N,ALL,V,vs,nbr,qval,solver
def project(bankquery,colorings,seconds):
    q=gzip.open(bankquery,'rt').read().split('(check-sat)')[0]
    q=re.sub(r':timeout [0-9]+',':timeout '+str(1000*seconds),q)
    extra=[]
    def A(s):extra.append('(assert '+s+')')
    def m(k):return '(+ '+' '.join(['0']+['w'+str(i) for i in vs(k)])+')'
    for cap,den in [([1]*16,15),([1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1],61),([3,9,3,3,9,3,9,9,15,15,18,15,15,18,3,3],146)]:
        A('(or '+' '.join(f'(> (* {den} w{i}) {cap[i]})' for i in V)+')')
    A('(or '+' '.join(f'(> (* 500 {m(k)}) 171)' for k in N)+')')
    cs=[]
    for line in Path(colorings).read_text().splitlines():
        row=list(map(int,line.split()));s=row[0];v=vs(s);c=row[1:];assert len(c)==len(v)
        for i,x in enumerate(v):
            for j,y in enumerate(v):
                if N[x]>>y&1:assert (c[i]-c[j])%5 in (1,4)
        cs.append(s);A(f'(> (* 300 {m(ALL^s)}) 1)')
    assert len(cs)==175
    for s in range(1,65536):
        if s&nbr(s):continue
        t=ALL^(s|nbr(s))
        A(f'(or (< (* 50 {m(s)}) 11) (< (* 2 {m(s|t)}) 1))')
    return q+'\n'.join(extra)+'\n(check-sat)\n'
if __name__=='__main__':
    q=project(sys.argv[1],sys.argv[2],int(sys.argv[3]))
    r={'extra_scope':'three Lean cap profiles; degree>.342 and 175 deleted-C5 external subcases; Lean independent-Mantel fill; 62,014 capacity witnesses','query_sha256':hashlib.sha256(q.encode()).hexdigest(),'query_bytes':len(q),'target_verified':False,**solver(q)}
    print(json.dumps(r,indent=2))
