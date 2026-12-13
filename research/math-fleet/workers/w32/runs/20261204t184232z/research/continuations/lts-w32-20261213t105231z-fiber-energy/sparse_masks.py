from experiment import *
from line_stars import make,det

POOL=[(3,100),(46,89),(35,94),(50,87),(408,913),(134,991),(9,1000),(46,999),(529,9986),(7,10000),(5108,8597),(9,10000),(5183,8552),(678,9977)]

def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def pool(k):return POOL[:4]+POOL[4:8]+POOL[8:k]

def make_mask(k,seed,shift,den):
    pairs=pool(k);ps=list(map(norm,pairs));P=prod(ps);U=[];V=[];cx=cy=0
    state=seed
    def nxt():
        nonlocal state
        state=(1664525*state+1013904223)%2**32
        return state
    for j,((a,b),p) in enumerate(zip(pairs,ps)):
        w=1+nxt()%(p-1);x=nxt()%p;y=nxt()%p;e=(P//p)*pow(P//p,-1,p)
        if shift:cx+=e*x;cy+=e*y
        if j%2:U.append((0,e*a*w));V.append((e*b*w,0))
        else:U.append((e*a*w,0));V.append((0,e*b*w))
    def cloud(W):
        S=[(cx,cy)]
        for a,b in W:S=[(x+s*a,y+s*b) for x,y in S for s in (-1,1)]
        return [z for x,y in S if den*den*norm(z:=(center(x,P),center(y,P)))<=P*P]
    return ps,cloud(U),cloud(V)

def summary(r):
    return [r['n'],r['K'],r['P'],r['R2'],r['gcd'],*[ [t[x] for x in ('T','secant_pairs','max_fiber','max_bisector','nontrivial_Q','multi_pin_pairs','multi_pin_Q','checks','sharp_span','weights')] for t in r['totals']]]

def main():
    assert all(prime(norm(z)) for z in POOL)
    out=[]
    for k in (10,12,14):
        for den in (8,16,32):
            for shift in (False,True):
                candidates=[(seed,*make_mask(k,seed,shift,den)) for seed in range(1,13)]
                seed,ps,U,V=max(candidates,key=lambda x:(min(len(x[2]),len(x[3])),-x[0]))
                n=min(len(U),len(V));A=sorted(U,key=lambda z:(norm(z),z))[:n];B=sorted(V,key=lambda z:(norm(z),z))[:n]
                if not n:continue
                r=census(ps,A,B);out.append(['random',k,den,int(shift),seed,len(U),len(V),*summary(r)]);print(out[-1][:10],flush=True)
    for j,qp in enumerate(([(2,1)],[(2,1),(3,2)])):
        ps,Q,u,U,V=make(qp,pool(12));P=prod(ps)
        for den in (8,16,32):
            S=[z for z in U if den*den*norm(z)<=P*P];T=[z for z in V if den*den*norm(z)<=P*P];n=min(len(S),len(T))//2
            if not n:continue
            for kind in ('line','compact'):
                if kind=='line':A=sorted(S,key=lambda z:(abs(dot(z,u)),norm(z),z))[:n];B=sorted(T,key=lambda z:(abs(det(z,u)),norm(z),z))[:n]
                else:A=sorted(S,key=lambda z:(norm(z),z))[:n];B=sorted(T,key=lambda z:(norm(z),z))[:n]
                r=census(ps,A,B);out.append([kind,j,den,0,0,len(S),len(T),*summary(r)]);print(out[-1][:10],flush=True)
    with open('sparse-results.json','w') as f:json.dump(out,f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
