"""Independent regulator-ratio audit by root disks, rational exponential bounds and Bareiss."""
import argparse
import hashlib
import itertools
import json
import math
import subprocess
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
LANE=HERE.parents[1]
DATA=LANE/'c/ratio2-brauer/fields.json'
TEN=LANE/'search2/ratio2-degree10/degree10.json'
OUTER=LANE/'general/ratio2/outer_fields.gp'
S=10**120
W=10**170


def ceil(a,b):
    return -((-a)//b)


def det(a):
    mat=[list(r) for r in a]
    prev=1
    sign=1
    for k in range(len(a)-1):
        i=next((h for h in range(k,len(a)) if mat[h][k]),None)
        if i is None:
            return 0
        if i!=k:
            mat[i],mat[k]=mat[k],mat[i]
            sign=-sign
        pivot=mat[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                n=mat[i][j]*pivot-mat[i][k]*mat[k][j]
                assert n%prev==0
                mat[i][j]=n//prev
        prev=pivot
    return sign*mat[-1][-1]


def exp_box(z):
    """Fixed-point enclosure of exp(z/S), with positive terms and a geometric tail."""
    k=abs(z)
    steps=0
    while 2*k>S*(1<<steps):
        steps+=1
    assert (k*(W//S))%(1<<steps)==0
    v=k*(W//S)//(1<<steps)
    lo=hi=termlo=termhi=W
    for j in range(1,176):
        termlo=termlo*v//(W*j)
        termhi=ceil(termhi*v,W*j)
        lo+=termlo
        hi+=termhi
    hi+=2*ceil(termhi*v,W*176)
    for _ in range(steps):
        lo=lo*lo//W
        hi=ceil(hi*hi,W)
    if z<0:
        return W*W//hi,ceil(W*W,lo)
    return lo,hi


def ln_box(a,b):
    assert a>0 and b>0
    # Approximations choose endpoints only; acceptance is by integer exp inequalities.
    with localcontext() as ctx:
        ctx.prec=145
        mid=int((Decimal(a)/Decimal(b)).ln()*Decimal(S))
    lower,upper=mid-3,mid+3
    assert exp_box(lower)[1]*b<=a*W and exp_box(upper)[0]*b>=a*W
    return lower,upper


def homogeneous(co,z,b):
    a,c=0,0
    bp=1
    for u in reversed(co):
        a,c=a*z[0]-c*z[1]+u*bp,a*z[1]+c*z[0]
        bp*=b
    return a,c


def regulator(field):
    poly=field['poly']
    n=len(poly)-1
    bases=[tuple(c) for c in field['centers']]
    r1,r2=field['signature']
    allz=bases+[(x,-y) for x,y in bases if y]
    assert len(allz)==n and sum(y==0 for x,y in bases)==r1
    assert sum(y>16 for x,y in bases)==r2 and poly[-1]==1
    assert all(max(abs(x-h),abs(y-k))>32 for ((x,y),(h,k)) in itertools.combinations(allz,2))
    b=10**field['root_digits'];rows=[]
    for x,y in bases:
        z=x,y
        maxrad=abs(x)+abs(y)+16
        f0=homogeneous(poly,z,b)
        df=homogeneous([j*c for j,c in enumerate(poly) if j],z,b)
        remainder=128*sum(j*(j-1)*abs(v)*maxrad**(j-2)*b**(n-j) for j,v in enumerate(poly) if j>=2)
        assert sum(map(abs,f0))+remainder<16*max(map(abs,df))
        row=[]
        for den,co in field['units']:
            d=len(co)-1
            ar,ai=homogeneous(co,z,b)
            er=16*sum(j*abs(c)*maxrad**(j-1)*b**(d-j) for j,c in enumerate(co) if j)
            perturb=2*(abs(ar)+abs(ai))*er+er**2
            mag=ar*ar+ai*ai
            divisor=(den*b**d)**2
            lo=ln_box(mag-perturb,divisor)[0]
            hi=ln_box(mag+perturb,divisor)[1]
            row.append((lo,hi) if y else (lo//2,ceil(hi,2)))
        rows.append(row)
    # Remove the FIRST archimedean row. The product formula makes any cofactor valid.
    logmat=rows[1:];rank=len(logmat)
    assert all(len(row)==rank for row in logmat)
    mid=[[(lo+hi)//2 for lo,hi in row] for row in logmat]
    err=max(max(hi-mid[i][j],mid[i][j]-lo) for i,row in enumerate(logmat) for j,(lo,hi) in enumerate(row))
    # Multilinearity gives at most n*n!*err*max_entry^(n-1).
    high=max(abs(z) for row in mid for z in row)+err
    bound=rank*math.factorial(rank)*err*high**(rank-1)
    reg=abs(det(mid))
    assert reg>bound
    return Fraction(reg-bound,S**rank),Fraction(reg+bound,S**rank)


def calc_chars(f):
    poly=f['poly'];us=[[1,[-1]]]+f['units'];w=[]
    dimension=len(us)
    for p in range(3,2500,2):
        if any(p%j==0 for j in range(2,math.isqrt(p)+1)) or any(den%p==0 for den,_ in us):
            continue
        def value(c,r):
            t=0
            for z in reversed(c):
                t=(t*r+z)%p
            return t
        for r in range(p):
            if value(poly,r) or value([i*z for i,z in enumerate(poly) if i],r)==0:
                continue
            bits=[value(co,r)*pow(den,-1,p)%p for den,co in us]
            if min(bits)==0:
                continue
            row=sum((pow(z,(p-1)//2,p)==p-1)<<i for i,z in enumerate(bits))
            remaining={m for m in range(1<<dimension) if all((m&a[2]).bit_count()%2==0 for a in w)}
            if any((m&row).bit_count()%2 for m in remaining):
                w.append([p,r,row])
                if len(w)==dimension:
                    assert not any(m for m in range(1<<dimension) if all((m&a[2]).bit_count()%2==0 for a in w))
                    return w
    raise ArithmeticError("missing residue characters")


def char_table():
    # Direct action on labelled partitions, using integer bit masks for the six labels.
    pts=list(range(6)); pairs=[(1<<i)|(1<<j) for i,j in itertools.combinations(pts,2)]
    match=[tuple(sorted(a)) for a in itertools.combinations(pairs,3) if a[0]|a[1]|a[2]==63]
    outer=[tuple(sorted(v)) for v in itertools.combinations(match,5) if len(set(sum(v,())))==15]
    trip=[min(m,63-m) for m in range(64) if m.bit_count()==3 and m<63-m]
    def cycles(g):
        todo=set(pts);sz=[]
        while todo:
            j=min(todo);k=0
            while j in todo:
                todo.remove(j);k+=1;j=g[j]
            sz.append(k)
        return ','.join(map(str,sorted(sz)))
    table={}
    for g in itertools.permutations(pts):
        cyc=cycles(g)
        if cyc in table:continue
        mg=lambda m:sum(1<<g[i] for i in pts if m>>i&1)
        md=lambda m:tuple(sorted(mg(t) for t in m))
        of=lambda o:tuple(sorted(md(v) for v in o))
        fp=sum(g[j]==j for j in pts);fd=sum(mg(m)==m for m in pairs)
        fm=sum(md(m)==m for m in match);fo=sum(of(v)==v for v in outer)
        ft=sum(min(mg(m),63-mg(m))==m for m in trip)
        assert fd+1==fp+ft and fm+1==fo+ft
        table[cyc]=[fp,fo,ft,fd,fm]
    assert len(table)==11
    return table


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--gp',default='gp');gp=ap.parse_args().gp
    fields=json.loads(DATA.read_text());names=['point','outer','ten','pair','matching']
    cert10=json.loads(TEN.read_text())
    assert fields['ten']['units']==cert10['fundamental_units'] and cert10['full_certification']==1
    assert cert10['class_number']==2 and cert10['torsion_order']==2
    raw=[[fields[k][t] for t in ('poly','units','disc','signature')] for k in names]
    script='raw='+str(raw)+';\nrsix=Polrev(raw[1][1]);\n'+OUTER.read_text()+'\n'+(HERE/'fields.gp').read_text()
    run=subprocess.run([gp,'-fq','-s','500000000'],input=script,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    check=[line for line in run.stdout.splitlines() if line.startswith(('NATURAL CERTIFIED','OUTER CERTIFIED','FIELD CHECK'))]
    assert len(check)==7
    regs={k:regulator(fields[k]) for k in fields}
    original=DATA.parent/'proof.json'
    producer=json.loads(original.read_text())
    scale=producer['fixed_point_scale']
    for k,(lo,hi) in regs.items():
        pmin,pmax=producer['fields'][k]['regulator']
        assert max(lo,Fraction(pmin,scale))<=min(hi,Fraction(pmax,scale))
    chars={k:calc_chars(fields[k]) for k in ('pair','matching')}
    report={}
    for large,small,factor in [('pair','point',2),('matching','outer',4)]:
        a,b,c=fields[large],fields[small],fields['ten']
        assert a['disc']==b['disc']*c['disc']
        assert [a['signature'][0]+1,a['signature'][1]]==[x+y for x,y in zip(b['signature'],c['signature'])]
        low=factor*regs[small][0]*regs['ten'][0]/regs[large][1]
        high=factor*regs[small][1]*regs['ten'][1]/regs[large][0]
        hb=2**(15+2*a['signature'][1])*abs(a['disc'])
        # Pair ratio h15/I15. Matching ratio 2*I6*h15/(h6*I15).
        ib=1 if large=='pair' else ceil((regs[small][1]*10**20).numerator,(regs[small][1]*10**20).denominator)
        num_bound=(1 if large=='pair' else 2*ib)*hb
        den_bound=2*num_bound
        assert Fraction(1,2)<low<=1<=high and max(1-low,high-1)*den_bound<1
        wid=max(1-low,high-1)
        report[large]={'class_number_upper':hb,'outer_unit_index_upper':ib if large=='matching' else None,
                       'rational_denominator_upper':den_bound,'distance_to_one_below':f'1/{wid.denominator//wid.numerator}',
                       'scaled_interval_10^100':[low.numerator*10**100//low.denominator,ceil(high.numerator*10**100,high.denominator)],
                       'proved_ordinary_class_number_odd':True}
    files=[Path(__file__),HERE/'fields.gp',DATA,TEN,OUTER,original,DATA.parent/'MANIFEST.sha256']
    print(json.dumps({'sources':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
        'fields_exact':check,'S6_character_table':char_table(),'candidate_squareclass_witnesses':chars,
        'candidate_regulator_integer_bounds':{k:[v[0].numerator//v[0].denominator,ceil(v[1].numerator,v[1].denominator)] for k,v in regs.items()},
        'relations':report},indent=2))


if __name__=='__main__':
    main()
