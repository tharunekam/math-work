"""Reconstruct second-order 449-adic directions via elliptic chords and exact residues."""
import ast
import itertools
import json
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'chabauty-review'))
from chord_replay import P, MOD, HIGH, add, f6, reconstruct

CUBE=P**3
C=HERE.parents[1]/'c/chabauty43_higher'


def chord_log(pt,a,b,group_size):
    x,y=pt
    assert y%P
    pt=(x,y)
    u,v=add(pt,pt,a,b,CUBE,True)
    d=3
    while (u-x)%P:
        u,v=add((u,v),pt,a,b,CUBE)
        d+=1
        assert d<=group_size
    assert (v+y)%P==0 and group_size%d==0
    reciprocal=(u-x)*pow(v-y,-1,CUBE)%CUBE
    assert reciprocal%P==0
    return (reciprocal//P)*pow(d,-1,MOD)%MOD


def reconstruct_all():
    data=json.loads((C/'algebra43.json').read_text())
    roots=[r for r in range(P) if f6(r)%P==0]
    assert len(roots)==6
    logs=[]
    rows=set()
    pts_dict={}
    sq=defaultdict(list)
    for y in range(P):
        sq[y*y%P].append(y)
    for i,r in enumerate(roots,1):
        z=r
        for mod in (MOD,HIGH):
            z=(z-f6(z)*pow(6*z**5-24*z**3-18*z*z+108*z-12,-1,mod))%mod
        assert f6(z)%HIGH==0
        vv=[sum(v*z**j for j,v in enumerate(poly))*pow(d,-1,HIGH)%HIGH for d,poly in data]
        eta,D,a,b,c=vv[:5]
        assert (eta,D,a,b,c)==reconstruct(z)
        f=lambda x:((x+a)*x+b)*x+c
        der=lambda x:(3*x+2*a)*x+b
        pts=list(zip(vv[5::2],vv[6::2]))
        assert len(pts)==4 and all((f(x)-y*y)%HIGH==0 for x,y in pts)
        p18,h=pts[:2]
        q6=add(add(h,h,a,b,HIGH,True),(p18[0],-p18[1]),a,b,HIGH)
        assert (eta+D*pow(p18[0],-1,HIGH)-486*pow(17,-1,HIGH))%HIGH==0
        assert (eta+D*pow(q6[0],-1,HIGH)-162)%HIGH==0
        pts_dict[i]=[(p18[0]%P,p18[1]%P),(q6[0]%P,q6[1]%P)]
        reduced=[(x,y) for x in range(P) for y in sq.get(f(x)%P,())]
        group_size=len(reduced)+1
        logs.append([i,r,group_size,[chord_log(pt,a,b,group_size) for pt in pts]])
        rows.add((i,eta%P,-1,-1,(eta//P)%MOD,0,D%P,0))
        for x0,y0 in reduced:
            x,y=x0,y0
            if y:
                for mod in (MOD,CUBE):
                    y=(y-(y*y-f(x))*pow(2*y,-1,mod))%mod
                m=chord_log((x,y),a,b,group_size)
            else:
                for mod in (MOD,CUBE):
                    x=(x-f(x)*pow(der(x),-1,mod))%mod
                m=0
            assert (y*y-f(x))%CUBE==0
            if x0:
                t=(eta+D*pow(x,-1,CUBE))%CUBE
                r0=t%P
                dx=-D*pow(x,-2,MOD)
                dxx=D*pow(x,-3,P)
            else:
                de=eta*x+D
                t=x*pow(de,-1,CUBE)%CUBE
                r0=P
                dx=D*pow(de,-2,MOD)
                dxx=-eta*D*pow(de,-3,P)
            d=2*y*dx%MOD
            e=(dx*der(x)+dxx*(2*y)**2)%P
            rows.add((i,r0,x0,y0,t//P,d,e,m))
    lines=(C/'jets_rank4.txt').read_text().splitlines()
    outlogs=[ast.literal_eval(s[4:]) for s in lines if s.startswith('LOG ')]
    outrows=[tuple(ast.literal_eval(s[4:])) for s in lines if s.startswith('JET ')]
    assert logs==outlogs and rows==set(outrows) and len(rows)==len(outrows)==2772
    return logs,rows,pts_dict


def det(a):
    if not a:
        return 1
    if len(a)==1:
        return a[0][0]%P
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]))%P


class LinearMap:
    """Cramer's rule on a maximal minor, then test the remaining equations."""
    def __init__(self,mat):
        self.mat=mat
        for rank in range(min(4,len(mat)),-1,-1):
            for ir in itertools.combinations(range(len(mat)),rank):
                for ic in itertools.combinations(range(4),rank):
                    sub=[[mat[i][j] for j in ic] for i in ir]
                    determinant=det(sub)
                    if determinant:
                        self.ir,self.ic,self.rank,self.minor=ir,ic,rank,determinant
                        inv=pow(determinant,-1,P)
                        self.inv=[[(-1)**(k+j)*inv*det([r[:j]+r[j+1:] for m,r in enumerate(sub) if m!=k])%P
                                   for k in range(rank)] for j in range(rank)]
                        self.free=[j for j in range(4) if j not in ic]
                        self.extra=[i for i in range(len(mat)) if i not in ir]
                        return

    def section(self,b):
        x=[0]*4
        for j,rr in zip(self.ic,self.inv):
            x[j]=sum(k*b[i] for k,i in zip(rr,self.ir))%P
        return x

    def obstruction(self,b):
        x=self.section(b)
        return tuple((sum(a*c for a,c in zip(self.mat[i],x))-b[i])%P for i in self.extra)

    def kernel(self):
        out=[]
        for j in self.free:
            h=self.section([-r[j] for r in self.mat])
            h[j]=1
            out.append(h)
        return out


def solve_tuple(rows,logs):
    aff=[(c-d*mu)%P for _,_,_,_,c,d,e,mu in rows]
    linear=[[r[5]*s%P for s in L] for r,L in zip(rows,logs)]
    mtx=[[(x-y)%P for x,y in zip(r,linear[0])] for r in linear[1:]]
    rhs=[aff[0]-a for a in aff[1:]]
    M=LinearMap(mtx)
    if any(M.obstruction(rhs)):
        return 0,[]
    base=M.section(rhs)
    ker=M.kernel()
    def defect(coeffs):
        v=[z+sum(c*h[j] for c,h in zip(coeffs,ker)) for j,z in enumerate(base)]
        ds=[]
        for (_,_,_,_,c,d,e,mu),L in zip(rows,logs):
            u=sum(a*b for a,b in zip(v,L))-mu
            ds.append(c+d*u+P*e*u*u)
        assert all((ds[0]-b)%P==0 for b in ds)
        return M.obstruction([(ds[0]-b)//P for b in ds[1:]])
    # Each consistency residual divided by p is a quadratic polynomial
    # in freely lifted kernel coefficients, since the degree-one part
    # has constant zero reduction and the quadratic part carries p.
    n=len(ker)
    assert n<=2
    zero=(0,)*n
    const=defect(zero)
    q=[[a] for a in const]
    for i in range(n):
        vp=defect(tuple(int(i==j) for j in range(n)))
        vm=defect(tuple(-int(i==j) for j in range(n)))
        for co,pl,mi,eq in zip(const,vp,vm,q):
            eq.extend([((pl-mi)*pow(2,-1,P))%P,((pl+mi-2*co)*pow(2,-1,P))%P])
    if n==2:
        both=defect((1,1))
        for eq,v in zip(q,both):
            eq.append((v-sum(eq))%P)
    winners=[]
    for z in itertools.product(range(P),repeat=n):
        mon=([1] if n==0 else [1,z[0],z[0]**2] if n==1 else [1,z[0],z[0]**2,z[1],z[1]**2,z[0]*z[1]])
        if any(sum(a*b for a,b in zip(eq,mon))%P for eq in q):
            continue
        assert not any(defect(z))
        winners.append(([ (v+sum(c*h[j] for c,h in zip(z,ker)))%P for j,v in enumerate(base)], M.rank,M.minor))
    return P**n,winners


def main():
    logs,rows,controls=reconstruct_all()
    L=[v[3] for v in logs]
    integral=LinearMap(L)
    assert integral.rank==4
    ds=defaultdict(lambda:defaultdict(list))
    for row in sorted(rows):
        ds[row[1]][row[0]].append(row)
    counts=Counter()
    survivors=[]
    distribution=Counter()
    for r,groups in sorted(ds.items()):
        if len(groups)!=6:
            continue
        counts['common_directions']+=1
        for t in itertools.product(*(groups[i] for i in range(1,7))):
            counts['residue_tuples']+=1
            num,winners=solve_tuple(t,L)
            distribution[num]+=1
            counts['first_coefficients']+=num
            for coeff,rank,minor in winners:
                counts['third_order_coefficients']+=1
                assert rank==4
                matches=[]
                for j,vec in enumerate(([1,0,0,0],[-1,2,0,0])):
                    for s in (1,-1):
                        if list((s*x)%P for x in vec)==coeff and all(
                            (row[2],row[3])==(controls[i][j][0],s*controls[i][j][1]%P) for i,row in enumerate(t,1)):
                            matches.append(['P18' if j==0 else 'P6',s])
                assert len(matches)==1
                survivors.append([r,coeff,minor,matches[0]])
    ref=json.loads((C/'intersection_rank4.json').read_text())
    assert dict(counts)==ref['counts']
    assert sorted([r,coeff,m] for r,coeff,_,m in survivors)==sorted(
        [s['direction'],s['m'],s['matches'][0]] for s in ref['survivors'])
    import hashlib
    files=[Path(__file__),HERE.parent/'chabauty-review/chord_replay.py',C/'algebra43.json',C/'jets_rank4.txt',C/'intersection_rank4.json']
    print(json.dumps({'input_sha256':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
        'local_jets':len(rows),'log_digits_mod_449_squared':24,'unit_log_minor':integral.minor,
        'unit_log_minor_rows':[i+1 for i in integral.ir],'linear_solution_counts_per_tuple':dict(sorted(distribution.items())),
        'counts':dict(counts),'survivors':[dict(direction=r,coefficients=v,unit_minor=m,control=c) for r,v,m,c in survivors]},indent=2))


if __name__=='__main__':
    main()
