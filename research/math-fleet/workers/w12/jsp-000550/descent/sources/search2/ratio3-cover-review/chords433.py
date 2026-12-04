"""Rebuild the 433-adic quartic jets by elliptic chord additions, then test every tuple."""
import argparse
import ast
import collections
import hashlib
import itertools
import json
import math
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
PROD=HERE.parents[1]/'c/next-ratio'
P=433
M=P**2
H=P**3


def evalpoly(coeff,x):
    out=0
    for v in reversed(coeff):
        out=out*x+v
    return out


def at(val,r):
    denom,v=val
    return evalpoly(v,r)*pow(denom,-1,H)%H


def add(pt,qt,a,b,dbl=False):
    x,y=pt
    z,w=qt
    if dbl:
        s=(3*x*x+2*a*x+b)*pow(2*y,-1,H)%H
    else:
        s=(w-y)*pow(z-x,-1,H)%H
    u=(s*s-a-x-z)%H
    return u,(s*(x-u)-y)%H


def chord(a,b,pt,n):
    if pt is None:
        return 0
    x,y=pt
    if not y%P:
        d=2
        reciprocal=2*y*pow(3*x*x+2*a*x+b,-1,H)%H
    else:
        u,v=add(pt,pt,a,b,True)
        d=3
        while (u-x)%P:
            u,v=add((u,v),pt,a,b)
            d+=1
            assert d<=n
        assert (v+y)%P==0
        reciprocal=(u-x)*pow(v-y,-1,H)%H
    assert n%d==0 and n%P and reciprocal%P==0
    return (reciprocal//P)*pow(d,-1,M)%M


def lift(r,f,df):
    for mod in (M,H):
        r=(r-f(r)*pow(df(r),-1,mod))%mod
    assert f(r)%H==0
    return r


def field_roots(f):
    der=[i*v for i,v in enumerate(f) if i]
    return [lift(r,lambda z:evalpoly(f,z),lambda z:evalpoly(der,z)) for r in range(P) if evalpoly(f,r)%P==0]


sqr=collections.defaultdict(list)
for k in range(P):
    sqr[k*k%P].append(k)


def build(curve,roots):
    label,T0,de,qe,ge,model,ct=curve
    embs=[]
    live=set(range(P+1))
    for i,root in enumerate(roots,1):
        q=at(qe,root)
        g=[at(s,root) for s in ge]
        aa,bb,cc=[at(v,root) for v in model]
        assert g[0]==q*q%H
        assert q%P and g[4]%P and (aa*aa*bb*bb-4*bb**3-4*aa**3*cc-27*cc*cc+18*aa*bb*cc)%P
        ordE=1+sum(len(sqr.get(((x+aa)*x*x+bb*x+cc)%P,())) for x in range(P))
        localpoints=[(at(row[3],root),at(row[4],root)) for row in ct]
        logs=[chord(aa,bb,pt,ordE) for pt in localpoints]
        targets={r for r in range(P) if evalpoly(g,r-T0)%P in sqr}
        if g[4]%P in sqr:
            targets.add(P)
        assert not any(evalpoly(g,r)%P==0 and evalpoly([j*g[j] for j in range(1,5)],r)%P==0 for r in range(P))
        live &= targets
        embs.append((q,g,aa,bb,cc,ordE,logs))
    jets={}
    for r in sorted(live):
        places=[]
        for q,g,aa,bb,cc,n,L in embs:
            _,d,c,b,a=g
            der=[j*g[j] for j in range(1,5)]
            if r==P:
                vals=[]
                for w0 in sqr[a%P]:
                    w=lift(w0,lambda w:w*w-a,lambda w:2*w)
                    pt=(2*q*w%H,(q*b+d*w)%H)
                    assert (pt[1]**2-((pt[0]+aa)*pt[0]**2+bb*pt[0]+cc))%H==0
                    vals.append((w0,0,2*w%M,(b-4*a*T0)%P,chord(aa,bb,pt,n)))
            else:
                T=T0 if (r-T0)%P==0 else r
                z=T-T0
                zs=[]
                for w0 in sqr[evalpoly(g,z)%P]:
                    if w0:
                        w=lift(w0,lambda w:w*w-evalpoly(g,z),lambda w:2*w)
                        zs.append((z,w))
                    else:
                        zz=lift(z,lambda z:evalpoly(g,z),lambda z:evalpoly(der,z))
                        zs.append((zz,0))
                vals=[]
                for z,w in zs:
                    if not z%P:
                        assert (z%H)==0
                        if w%P==q%P:
                            pt=None
                        else:
                            x=(d*d*pow(4*q*q,-1,H)-c)%H
                            pt=(x,(-d*x-2*q*q*b)*pow(2*q,-1,H)%H)
                    else:
                        x=(2*q*(w+q)+d*z)*pow(z,-2,H)%H
                        pt=x,((x*x-4*q*q*a)*z-d*x-2*q*q*b)*pow(2*q,-1,H)%H
                    if pt:
                        assert (pt[1]**2-((pt[0]+aa)*pt[0]**2+bb*pt[0]+cc))%H==0
                    mu=chord(aa,bb,pt,n)
                    if not w%P:
                        assert (2*mu-L[0])%M==0
                    vals.append((w%P,((T0+z-r)%H)//P,-2*w%M,evalpoly(der,z)%P,mu))
            places.append(sorted(vals))
        jets[r]=places
    known=[]
    for j,row in enumerate(ct):
        t=row[0]*pow(row[1],-1,P)%P
        pre=[at(row[2],z)%P for z in roots]
        for own in (True,False):
            vector=[0]*len(ct)
            if own:
                vector[j]=1
                ws=pre
            else:
                vector[0]=1
                vector[j]-=1
                ws=[-w%P for w in pre]
            known.append((3*t%P,tuple(ws),tuple(m%P for m in vector)))
    return [(i,z%P,e[5],e[6]) for i,(z,e) in enumerate(zip(roots,embs),1)],jets,known


def lin(A,b):
    """Solve all rows together. Return a particular solution, kernel and row-pivot minor."""
    rank=len(A[0]);n=len(A)
    mat=[list(x)+[v%P] for x,v in zip(A,b)]
    pivot=0
    idx=list(range(n))
    cols=[]
    minor=1
    for j in range(rank):
        k=next((i for i in range(pivot,n) if mat[i][j]%P),None)
        if k is None:
            continue
        mat[k],mat[pivot]=mat[pivot],mat[k]
        idx[k],idx[pivot]=idx[pivot],idx[k]
        coeff=mat[pivot][j]%P
        minor=minor*coeff%P
        inv=pow(coeff,-1,P)
        mat[pivot]=[w*inv%P for w in mat[pivot]]
        for i in range(n):
            if i!=pivot:
                t=mat[i][j]%P
                if t:
                    mat[i]=[(w-t*s)%P for w,s in zip(mat[i],mat[pivot])]
        cols.append(j)
        pivot+=1
    if any(mat[k][-1]%P for k in range(pivot,n)):
        return None
    base=[0]*rank
    for i,j in enumerate(cols):
        base[j]=mat[i][-1]
    ker=[]
    for j in range(rank):
        if j in cols:
            continue
        vec=[0]*rank
        vec[j]=1
        for i,k in enumerate(cols):
            vec[k]=-mat[i][j]%P
        ker.append(vec)
    return base,ker,[idx[i] for i in range(pivot)],minor


def analyze(k,logs,jets,known):
    L=[v[3] for v in logs]
    assert len(L)==7
    check=lin(L,[0]*7)
    assert not check[1]
    stats=collections.Counter()
    winners=[]
    for r,places in jets.items():
        stats['directions']+=1
        for points in itertools.product(*places):
            stats['residue_tuples']+=1
            # Eliminate the common target digit by subtracting the first equation.
            aa=[[q[2]*v%P for v in ll] for q,ll in zip(points,L)]
            bb=[q[1]-q[2]*q[4] for q in points]
            mat=[[(x-y)%P for x,y in zip(row,aa[0])] for row in aa[1:]]
            rhs=[bb[0]-b for b in bb[1:]]
            first=lin(mat,rhs)
            if first is None:
                continue
            base,ker,idx,minor=first
            for co in itertools.product(range(P),repeat=len(ker)):
                m=[(v+sum(z*h[j] for z,h in zip(co,ker)))%P for j,v in enumerate(base)]
                stats['first_coefficients']+=1
                fg=[]
                for (w,c,d,e,mu),ll in zip(points,L):
                    u=sum(x*y for x,y in zip(m,ll))-mu
                    fg.append(c+d*u+P*e*u*u)
                assert all((fg[0]-z)%P==0 for z in fg)
                second=lin(mat,[(fg[0]-z)//P for z in fg[1:]])
                if second is None:
                    continue
                assert len(ker)==0 and not second[1]
                stats['second_coefficients']+=1
                seen=(r,tuple(row[0] for row in points),tuple(m))
                assert seen in known
                winners.append([seen,idx,minor,second[0]])
    assert sorted(z[0] for z in winners)==sorted(known)
    return {'winner_data':[[v[0][0],list(v[0][1]),list(v[0][2]),v[3]] for v in winners], 'counts':dict(stats),'log_minor_rows':[i+1 for i in check[2]],'log_minor':check[3],
            'control_minors':[w[2] for w in winners],'control_directions_mod433':sorted({z[0][0] for z in winners})}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--gp',default='gp')
    args=parser.parse_args()
    alg=PROD/'algebra.json'
    jetfile=PROD/'jets433.txt'
    inter=PROD/'intersection433.json'
    raw=json.loads(alg.read_text())
    link=HERE/'linkage.gp'
    run=subprocess.run([args.gp,'-fq','-s','500000000'],input=f'raw={raw};\n'+link.read_text(),text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    assert run.stdout.splitlines()==['EXACT [8, 3, 9, 0]']
    roots=field_roots(raw[0])
    assert len(roots)==7
    ref=json.loads(inter.read_text())
    lines=jetfile.read_text().splitlines()
    totals={}
    for q in raw[3]:
        k=q[0]
        logs,jets,known=build(q,roots)
        obtainedlogs=[[k,*row] for row in logs]
        truelogs=[l for line in lines if line.startswith('ELOG ') for l in [ast.literal_eval(line[5:])] if l[0]==k]
        assert obtainedlogs==truelogs
        trows={tuple(l) for line in lines if line.startswith('QJET ') for l in [ast.literal_eval(line[5:])] if l[0]==k}
        got={(k,i,r,*row) for r,places in jets.items() for i,rows in enumerate(places,1) for row in rows}
        assert got==trows
        totals[k]=analyze(k,logs,jets,known)
        assert totals[k]['counts']==ref[str(k)]['counts']
        expected=sorted([w['direction'],w['ordinates'],w['m'],w['next']] for w in ref[str(k)]['survivors'])
        assert sorted(totals[k].pop('winner_data'))==expected
        totals[k]['common_infinity_direction']=P in jets
        totals[k]['finite_branch_jets']=sum(1 for r,places in jets.items() if r!=P for place in places for row in place if row[0]==0)
        totals[k]['group_orders_mod433']=[row[2] for row in logs]
        totals[k]['verified_local_jets']=len(got)
        totals[k]['control_t_fractions']=[[row[0],row[1]] for row in q[-1]]
    files=[Path(__file__),link,alg,jetfile,inter]
    print(json.dumps({'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
                      'field_roots_mod433':[z%P for z in roots],'twists':totals},indent=2))


if __name__=='__main__':
    main()
