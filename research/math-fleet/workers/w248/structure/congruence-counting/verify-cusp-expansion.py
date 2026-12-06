"""Check signed sphere expansion on arbitrarily many integer-slope parabolic tubes."""
import csv
import json
import sys
from itertools import combinations
from pathlib import Path


def mul(x, y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def inv(x):
    a,b,c,d=x
    return d,-b,-c,a


def neg(x):
    return tuple(-t for t in x)


def rowkey(c,d):
    return min((c,d),(-c,-d))


def admissible(n,r,c=1):
    a,b=2,3
    for _ in range(2*r+3):
        a,b=b,3*b+a
    return n>c and (n-c)**4>a


def integral_rows(radius):
    reached={(0,-1):0}
    front=set(reached)
    for j in range(1,radius+1):
        nxt={rowkey(x,y) for c,d in front for x,y in ((d,-c),(c,d+c),(c,d-c))}
        front=nxt-reached.keys()
        reached.update(dict.fromkeys(front,j))
    return reached


def sections(n,r):
    identity=(1,0,0,1)
    byrow={(0,1):identity,(0,n-1):(n-1,0,0,n-1)}
    wave=[identity]
    for _ in range(r):
        nxt=[]
        for a,b,c,d in wave:
            for xa,xb,xc,xd in ((b,-a,d,-c),(a,b+a,c,d+c),(a,b-a,c,d-c)):
                w=tuple(v%n for v in (xa,xb,xc,xd))
                if w[2:] in byrow: continue
                opposite=tuple(-v%n for v in w)
                byrow[w[2:]]=w
                byrow[opposite[2:]]=opposite
                nxt.append(w)
        wave=nxt
    return byrow



I=(1,0,0,1)
S=(0,-1,1,0)


def integer_section(j):
    return (j,-1,1,0)


def representative(label):
    kind,j=label
    if kind=='infty': return I
    if kind=='integer': return integer_section(j)
    recip=mul(S,integer_section(j))
    if kind=='reciprocal': return recip
    return mul((1,1 if kind=='right' else -1,0,1),recip)


def lifts(residue,n,bound):
    return range(-bound+(residue+bound)%n,bound+1,n)


def collision(n,L,mat,rho):
    a,b,c,d=mat
    if c<0: a,b,c,d=neg(mat)
    for aa in lifts(a,n,c*L):
        for dd in lifts(d,n,c*L):
            product=aa*dd-1
            if product%c: continue
            bb=product//c
            if (bb-b)%n: continue
            lower=max(rho.get(rowkey(c,dd),L+2),rho.get(rowkey(aa,bb),L+2)-1)
            parity=int((aa+dd)%2==0 and (aa%2,bb%2,c%2,dd%2)!=(1,0,0,1))
            if lower+(parity-lower)%2<=L: return True
    return False


def separated(n,r,target,rho):
    active=[(representative(i),ks) for i,ks in target.items() if ks]
    for (h,p),(v,q) in combinations(active,2):
        a,b,c,d=mul(inv(h),v)
        assert c
        if not admissible(n,r,abs(c)): return False
        for k in p:
            aa,bb=a-k*c,b-k*d
            for l in q:
                if collision(n,2*r+2,(aa,aa*l+bb,c,c*l+d),rho): return False
    return True


def examine(n,D,X,r,width,leaves,section,rho):
    infinity=('infty',0)
    zero=('integer',0)
    dirs=[infinity,zero]+[('integer',s*k) for k in range(1,width+1) for s in (1,-1)]
    if leaves: dirs += [('reciprocal',s*k) for k in range(3,width+1) for s in (1,-1)]
    counts={i:0 for i in dirs}
    phases={i:set() for i in dirs}
    singles=two_below=0
    for x in X:
        for i in dirs:
            a,b,c,d=(v%n for v in mul(inv(representative(i)),x))
            w=section.get((c,d))
            if w is None: continue
            k=(w[0]*b-w[1]*a)%n
            assert (a,b)==((w[0]+k*c)%n,(w[1]+k*d)%n)
            phases[i].add(k)
            counts[i]+=1
            if tuple(-v%n for v in x) not in X:
                assert i==infinity and (a,c,d)==(n-1,0,n-1)
                singles+=1
                two_below+=min(b,n-b)==D-2
            break
    target={i:set(ks) for i,ks in phases.items()}
    target[zero].update(phases[infinity])
    for s in (1,-1):
        for k in range(1,width+2):
            prev=('integer',s*(k-1))
            target.setdefault(('integer',s*k),set()).update(phases[prev])
            if 2<=k<=width:
                leaf=('reciprocal',s*k)
                target.setdefault(leaf,set()).update(phases[('integer',s*k)])
                if leaf in phases:
                    target[('left',s*k)]=phases[leaf]
                    target[('right',s*k)]=phases[leaf]
    if not separated(n,r,target,rho): return None
    a,b=counts[infinity],counts[zero]
    lower=max((3*a+1)//2,(7*(a-singles)+3)//4+max(singles,2*two_below))
    lower+=max((7*b+3)//4,a+singles)
    for s in (1,-1):
        prev=b
        for k in range(1,width+1):
            cur=counts[('integer',s*k)]
            lower+=max((7*cur+3)//4,prev)
            if k>=2:
                leaf=counts.get(('reciprocal',s*k),0)
                lower+=max((7*leaf+3)//4,cur)+2*leaf
            prev=cur
        lower+=prev
    covered=sum(counts.values())
    assert 40*lower+19*singles>=81*covered
    if not leaves: assert 1820*lower+853*singles>=3697*covered
    if width==1: assert 436*lower+199*singles>=891*covered
    return dict(r=r,width=width,reciprocals=leaves,counts=[counts[i] for i in dirs],covered=covered,
                singles=singles,two_below=two_below,lower=lower)
def read_cases(directory,extra):
    cases={}
    for f in sorted(directory.glob('*.jsonl'))+extra:
        for line in f.read_text().splitlines():
            x=json.loads(line)
            if 'matrices' in x: n,D,X=x['n'],x['D'],x['matrices']
            elif 'signed' in x and 'terminal' in x: n,D,X=x['n'],len(x['signed'])-1,x['terminal']
            else: continue
            if n<4: continue
            value=D,frozenset(map(tuple,X))
            assert n not in cases or cases[n]==value
            cases[n]=value
    return cases



def main():
    directory=Path(sys.argv[1])
    widths=((1,False),(2,False),(3,False),(4,False),(6,False),(3,True),(4,True),(6,True))
    cases=read_cases(directory,list(map(Path,sys.argv[2:])))
    cap=0
    while admissible(max(cases),cap+1): cap+=1
    rho=integral_rows(2*cap+3)
    result=[]
    for n,(D,X) in sorted(cases.items()):
        best={'r':-1,'width':0,'counts':[],'lower':0,'covered':0}
        per_width=[0]*len(widths)
        if D>=6:
            for r in range(cap+1):
                if not admissible(n,r): break
                sec=sections(n,r)
                for index,(width,leaves) in enumerate(widths):
                    hit=examine(n,D,X,r,width,leaves,sec,rho)
                    if hit:
                        per_width[index]=max(per_width[index],hit['lower'])
                        if (hit['lower'],hit['covered'])>(best['lower'],best['covered']): best=hit
        result.append(dict(n=n,D=D,m=len(X),certificate=best['lower']>=2*len(X),
                           lowerByWidth=per_width,**best))
    ref={v['n']:v for v in result}
    with (directory/'signed-sphere-polynomials-2-1024.csv').open() as stream:
        reader=csv.reader(stream)
        next(reader)
        for line in reader:
            n=int(line[0])
            if n not in ref: continue
            h=list(map(int,line[1:]))
            v=ref[n]
            assert len(h)-1==v['D'] and h[-1]==v['m'] and h[-1]+h[-2]>=v['lower']
    print(json.dumps(result,separators=(',',':')))


if __name__=='__main__':
    main()
