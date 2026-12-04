"""Degree two permits a term proportional to the modulus in the third square root."""
import sys,json
from pathlib import Path
from itertools import product
from full_conic_pilot import Prime,classes
import sympy as S
def run(p):
 a=Prime(p);R,z=a.R,a.z;d=2;m=a.M**d;m2=m*m;rows=[]
 for ix,L in enumerate(classes()):
    A,B,C=[S.prod((a.facs[s] for s in t),start=R.one) for t in L]
    l,j,h=[d+i-f.degree()//2 for i,f in enumerate((A,B,C))]
    if min(l,j,h)<0:continue
    for s,t in product((1,a.nonsquare),repeat=2):
        S1=a.root(a.Nv*A,s*B,2*d);S2=a.root(a.Nc*A,t*C,2*d)
        row=[ix,s,t,l+1+int(h==2*d)]
        if S1 is None or S2 is None:rows.append(row+[-1]);continue
        U=(s*B*S1*a.inv(a.Nv-a.D,m2))%m2;V=(t*C*S2*a.inv(a.Nc-a.D**2,m2))%m2
        cols=[]
        for i in range(l+1+int(h==2*d)):
            F=z**i if i<=l else R.zero;g=(S1*F)%m;hh=(S2*F)%m
            if i>l:hh+=m
            W=(U*(S1*F-g)-V*(S2*F-hh))%m2;assert not W%m
            W=W.exquo(m)
            cols.append([int(g.get((n,),0)) for n in range(j+1,2*d)]+[int(hh.get((n,),0)) for n in range(h+1,2*d)]+[int(W.get((n,),0)) for n in range(2*d)])
        inds=a.rank([list(r) for r in zip(*cols)]);rows.append(row+[len(inds)]+inds)
 print('degree2',len(rows),'survivors',[r[:5] for r in rows if 0<=r[4]<r[3]],flush=True)
 Path(__file__).with_name(f'full-conic-2-p{p}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
