"""Search alternate explicit quartic coverings outside the subgroup of supplied points."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
import argparse,json,subprocess
from integral_classes import kernel,mask,integer,root
from special_fiber_rank import gp
def known_classes(e,S,points):
    n=len(S);entries=[0]
    for x,y in [tuple(map(Q,p)) for p in points]+[(e[0],0),(e[1],0)]:
        cs=[mask(x-r if x!=r else prod(r-s for s in e if s!=r),S) for r in e[:2]]
        v=cs[0]+(cs[1]<<n)
        entries=sorted(set(entries)|{w^v for w in entries})
    return set(entries)
def input_data(t):
    rec=next(r for r in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if r['t']==t)
    r=next(json.loads(p.read_text()) for p in root.glob('fiber-*-*-*.json') if json.loads(p.read_text()).get('t')==t)
    S,sel=kernel(rec); e=rec['roots'];K=known_classes(e,S,r['points'])
    assert K.issubset(sel)
    b,c,A=-e[0],-e[1],-e[2];n=len(S);M=(1<<n)-1
    def ds(v):
        u,w=v&M,v>>n
        return [integer(z^mask(d,S),S) for z,d in [(u^w,A),(w,c),(u,b)]]
    return [1,b,c],S[1:],sorted((ds(v) for v in set(sel)-K),key=lambda v:(min(v)<0,max(map(abs,v))))
def run(t,height,limit):
    a,pr,classes=input_data(t)
    script=r'''
default(parisizemax,350000000);
pointfrom(z,mm,T,aa,dd,i,j,k)={my(v,w,u,xx,yy);v=mm*[numerator(z),denominator(z)]~;w=T*[v[1]^2,v[1]*v[2],v[2]^2]~;if(w[3]==0,return(0));xx=(dd[i]*(w[1]/w[3])^2-1)/aa[i];if(!issquare(prod(l=1,3,1+aa[l]*xx),&yy),error("projection failed"));if(!issquare((1+aa[k]*xx)/dd[k]),error("class mismatch"));print("FOUND ",xx," ",yy," ",i," ",j," ",dd);return(1);}
tryclass(aa,dd,i,j,k,pr,H)={my(G,S,T,W,F,G1,G2,m1,m2,g,rr,z,M,sol);G=matdiagonal([aa[j]*dd[i],-aa[i]*dd[j],aa[i]-aa[j]]);G=G/content(G);S=qfsolve(G);if(type(S)!="t_COL",error("conic obstruction ",S));T=qfparam(G,S);W=T*[x^2,x,1]~;if(W~*G*W!=0,error("conic identity"));F=aa[i]*dd[k]*(aa[k]*dd[i]*W[1]^2+(aa[i]-aa[k])*W[3]^2);g=core(content(F),1)[2];F=F/g^2;G1=hyperellminimalmodel(F,&m1,pr);G2=hyperellred(G1,&m2);M=m1[2]*m2[2];if(issquare(polcoef(4*G2[1]+G2[2]^2,4)),if(pointfrominf(M,T,aa,dd,i,j,k),return(1)));sol=hyperellratpoints(G2,H,1);if(#sol,return(pointfrom(sol[1][1],M,T,aa,dd,i,j,k)));return(0);}
pointfrominf(M,T,aa,dd,i,j,k)={my(N=M*[0,1;1,0]);return(pointfrom(0,N,T,aa,dd,i,j,k));}
'''
    inputs=f'aa={a};pr={pr};D={classes[:limit]};H={height};\n'
    end='for(l=1,#D,print("class ",l," ",D[l]);for(i=1,3,j=i%3+1;k=j%3+1;if(tryclass(aa,D[l],i,j,k,pr,H),quit())));\n'
    (root/f'alternate-{t}-{height}.gp').write_text(script+inputs+end)
    with (root/f'alternate-{t}-{height}.log').open('w') as out:
        proc=subprocess.run([str(gp),'-fq','-s','64000000'],input=script+inputs+end,text=True,stdout=out,stderr=out)
    if proc.returncode:raise RuntimeError(proc.returncode)
if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))
