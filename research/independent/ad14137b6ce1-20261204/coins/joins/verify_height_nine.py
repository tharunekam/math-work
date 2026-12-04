"""Replay complete finite height nine from independently frozen lower receipts."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb,isqrt
from pathlib import Path
import hashlib,json

from finite_bins import dual_bound,histogram
from finite_height_seven import rooms
from wide_bin_moments import moments
from next_low_catalog import catalog, weights

HERE=Path(__file__).resolve().parent

@cache
def exact_bad(m,caps):
    inf=m+1
    @cache
    def odd(A,B,mp,mn):
        vals=[min(A[i-1] if i else inf,B[i]+1) for i in range(mp+1)]
        vals=[x if x<=mn else inf for x in vals]
        return tuple(vals+[vals[-1]]*(m-mp))
    states={((0,)*(m+1),(inf,)+(0,)*m):1};old=(0,0)
    for p,n in caps:
        assert old[0]<=p<=m and old[1]<=n<=m
        old=p,n
        dest=Counter()
        for (A,B),cnt in states.items():
            C=odd(A,B,p,n);dest[A,C]+=cnt;dest[C,B]+=cnt
        states=dest
    assert sum(states.values())==1<<len(caps)
    return sum(n for (A,_),n in states.items() if A[m]>m)

def lower(R,q,j):
    if q<=2:return F(0)
    table=R[q]
    old=table[min(j,max(table))] if j>=min(table) else F(9)
    return min(old,F(3,64)) if 64*q<=7*j else old

def main():
    R=rooms()
    sharp=json.loads((HERE.parent/'lower-tail/separated-lower-rooms.json').read_bytes())['room']
    for q,table in sharp.items():
        q=int(q)
        if q in R:
            for k,v in table.items():
                k=int(k);R[q][k]=min(R[q].get(k,F(9)),F(v))
    r3=json.loads((HERE.parent/'archive/resume-basis/height3-exact-rooms.json').read_bytes())['room']
    for j,v in r3.items(): R[3][int(j)]=min(R[3].get(int(j),F(9)),F(v))
    lower8=json.loads((HERE/'height-eight-receipt.json').read_bytes())['rows']
    lower7=json.loads((HERE/'height-seven-receipt.json').read_bytes())['rooms']
    R[7]={int(j):F(v['room']) for j,v in lower7.items()}
    for j,v in lower8['7'].items():
        j=int(j);R[7][j]=min(R[7].get(j,F(9)),F(v['room']))
    R[8]={int(j):F(v['room']) for j,v in lower8['8'].items()}
    out={}
    choices=json.loads((HERE/'height-nine-choices.json').read_bytes())
    for h in (9,):
        m=h-1;limit=(64*h+6)//7
        future=F(3,64);seen={}
        for ix,row in enumerate(choices[str(h)]):
            s=row['s'];assert s==limit-1-ix
            phase=max(lower(R,q,s-h+q+1) for q in range(3,h))
            if row['kind']=='fingerprint':
                M=sum((h-i)*comb(s,i) for i in range(h))
                W=(4**(2*m+1)-1)//3+2*M*M+1
                reserve=F(0);detail={'W':str(W)}
            elif row['kind']=='catalog':
                reserve=F(row['reserve'])
                ban,pp=catalog(h,s,row['bits'],reserve,tables=R)
                W,d,sh=row['W'],row['d'],row['shift']
                bad=((~ban)&((1<<d)-1)&~1).bit_count()
                upper=dual_bound(weights(s,m,W,d,sh),bad)
                assert upper<W
                detail={'upper':str(upper),'bad':bad,'protected':pp}
            else:
                l,w=row['l'],row['w'];W=1<<w
                assert 0<l<s and 0<w<s
                if row['kind']=='allcaps':
                    caps=((m,m),)*l
                    reserve=max(lower(R,q,s-l+q-1) for q in range(3,h))+F(1<<(l+1),1<<s)
                else:
                    assert row['kind']=='prefix'
                    reserve=F(row['reserve']);caps=[]
                    for e in range(l-1,-1,-1):
                        ab=[]
                        for extra in (1,0):
                            k=0;v=F(1<<(l+extra),1<<s)
                            for q in range(1,h):
                                if q>s-e or (q>2 and v+lower(R,q,s-e)>=reserve):break
                                k=q
                            ab.append(k)
                        caps.append(tuple(ab))
                    caps=tuple(caps)
                bad=exact_bad(m,caps)
                M1,M2=moments(s,m,l,w)
                upper=min(M1+isqrt(4*bad*M2),dual_bound(histogram(s,m,l,w),bad))
                assert upper<W,(h,s,upper,W)
                detail={'W':str(W),'bad':bad,'upper':str(upper)}
            future=F(W+(1<<h),1<<s)+max(phase,future,reserve)
            seen[s]={**row,**detail,'room':str(future)}
        assert min(seen)==3*h+1 and future<F(98,100),(h,min(seen),float(future))
        print(h, len(seen), min(seen),future,float(future),flush=True)
        if h==7:
            base=json.loads((HERE/'height-seven-receipt.json').read_bytes())['rooms']
            R[7]={int(j):F(v['room']) for j,v in base.items()}
            for j,v in seen.items():R[7][j]=min(R[7].get(j,F(9)),F(v['room']))
        out[h]=seen
    files=['height-nine-choices.json','verify_height_nine.py','height-eight-receipt.json','next_low_catalog.py','search_next_height.py','finite_bins.py','wide_bin_moments.py','height-seven-receipt.json','../lower-tail/separated-lower-rooms.json','../archive/resume-basis/height3-exact-rooms.json']
    receipt={'scope':'complete height nine on checked lower rooms','rows':out,'root_solved':False,'lean_certificate':False,'input_sha256':{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in files}}
    (HERE/'height-nine-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':main()
