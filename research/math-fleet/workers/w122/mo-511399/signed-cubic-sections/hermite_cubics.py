"""Construct cubic contacts with repeated marks and with rational two-torsion abscissas."""
from collections import Counter
from itertools import combinations_with_replacement,product
from math import comb,prod
import json
from conic_sections import P,Rat,X,root,clear,vec

def polynomial_product(A,B):
    r=[Rat(0) for _ in range(len(A)+len(B)-1)]
    for i,a in enumerate(A):
        for j,b in enumerate(B):r[i+j]+=a*b
    return r
def series_at(A,x,k):
    return sum((comb(j,k)*a*x**(j-k) for j,a in enumerate(A) if j>=k),start=Rat(0))
def divide(A,x):
    r=[Rat(0)]*(len(A)-1);r[-1]=A[-1]
    for j in range(len(r)-2,-1,-1):r[j]=A[j+1]+r[j+1]*x
    assert not (A[0]+r[0]*x).n
    return r
def setup():
    chart=json.loads((root/'five-conic-family.json').read_bytes())
    def take(key,den):return [Rat(P(p),P(chart[den])) for p in chart[key]]
    C=take('coefficients','coefficient_denominator');xs=take('inputs','input_denominator');ys=take('ordinates','ordinate_denominator')
    F=[Rat(1)]
    for c in C:F=polynomial_product(F,[Rat(1),c])
    for c in C:xs.append(Rat(-1)/c);ys.append(Rat(0))
    jets=[]
    for x,y in zip(xs,ys):
        terms=[y]
        if y.n:
            for k in range(1,4):
                a=series_at(F,x,k)-sum((terms[j]*terms[k-j] for j in range(1,k)),start=Rat(0))
                terms.append(a/(2*y))
        jets.append(terms)
    return F,xs,jets
def basis(xs,jets,nodes):
    multiplicity=Counter(nodes);parts={}
    for i,order in multiplicity.items():
        if i>=6:continue
        B=[Rat(1)]
        for j in nodes:
            if j!=i:B=polynomial_product(B,[-xs[j],Rat(1)])
        b=[series_at(B,xs[i],j) for j in range(order)];c=[]
        for j in range(order):
            u=jets[i][j]-sum((b[k]*c[j-k] for k in range(1,j+1)),start=Rat(0))
            c.append(u/b[0])
        powers=[Rat(1)];cubic=[Rat(0) for _ in range(4)]
        for v in c:
            for j,a in enumerate(polynomial_product(B,powers)):cubic[j]+=a*v
            powers=polynomial_product(powers,[-xs[i],Rat(1)])
        parts[i]=cubic
    return parts
def run():
    F,xs,jets=setup();f=root/'hermite-cubics.jsonl'
    done={tuple(v['nodes']) for v in map(json.loads,f.read_text().splitlines())} if f.exists() else set()
    with f.open('a') as out:
        for nodes in combinations_with_replacement(range(9),4):
            if nodes in done or any(nodes.count(j)>1 for j in range(6,9)):continue
            if len(set(nodes))==4 and nodes[-1]<6:continue
            parts=basis(xs,jets,nodes);active=sorted(parts);results=[]
            for tail in product((1,-1),repeat=max(0,len(active)-1)):
                signs=(1,*tail);q=[sum((parts[i][j]*s for i,s in zip(active,signs)),start=Rat(0)) for j in range(4)]
                A=polynomial_product(q,q)
                for j,a in enumerate(F):A[j]-=a
                for i in nodes:A=divide(A,xs[i])
                H,_=clear(A)
                common=H[0]
                for a in H[1:]:common=common.gcd(a)
                H=[p//common for p in H]
                while not H[-1]:H.pop()
                results.append(dict(signs=signs,H=[vec(p) for p in H]))
            out.write(json.dumps(dict(nodes=nodes,rows=results),separators=(',',':'))+'\n');out.flush()
            print(nodes,len(results),flush=True)
if __name__=='__main__':run()
