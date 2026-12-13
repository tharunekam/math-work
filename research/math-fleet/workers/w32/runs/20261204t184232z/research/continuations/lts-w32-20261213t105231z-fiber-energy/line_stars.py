from experiment import *

def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k):return a[0]*k,a[1]*k
def perp(a):return -a[1],a[0]
def det(a,b):return a[0]*b[1]-a[1]*b[0]

CASES=[([(2,1)],[(3,2),(4,1),(5,2),(28,15),(23,22),(30,11),(32,3)]), ([(3,2)],[(2,1),(4,1),(5,2),(28,15),(23,22),(30,11),(32,3)]), ([(2,1),(3,2)],[(4,1),(5,2),(10,1),(10,3),(8,7),(11,4),(232,215),(291,124)]), ([(4,1),(5,2)],[(2,1),(3,2),(10,1),(10,3),(8,7),(11,4),(232,215),(291,124)])]

def make(Qpool,Tpool):
    u=(1,0)
    for z in Qpool:u=mul(u,z)
    Q=norm(u);pool=Qpool+Tpool;ps=[norm(z) for z in pool];P=prod(ps);U=[];V=[]
    iu=perp(u);w=(iu[0],-iu[1]);assert gcd(abs(u[0]),abs(u[1]))==1
    for j,((a,b),p) in enumerate(zip(pool,ps)):
        c=P//p;e=c*pow(c,-1,p)
        if j<len(Qpool):aa=[iu,w];bb=[(0,0),(iu[0]+w[0],iu[1]+w[1])]
        else:
            aa=[scale(iu,Q*a*pow(b,-1,p)),scale(iu,-Q*a*pow(b,-1,p))];bb=[scale(u,Q),scale(u,-Q)]
        U.append([scale(z,e) for z in aa]);V.append([scale(z,e) for z in bb])
    def cloud(T):
        S=[(center(sum(z[0] for z in word),P),center(sum(z[1] for z in word),P)) for word in product(*T)]
        return [z for z in S if 4*norm(z)<P*P]
    return ps,Q,u,cloud(U),cloud(V)

def main():
    out=[]
    for j,(qp,tp) in enumerate(CASES):
        ps,Q,u,U,V=make(qp,tp); n=min(len(U),len(V))//2
        A=sorted(U,key=lambda z:(abs(dot(z,u)),norm(z),z))[:n];B=sorted(V,key=lambda z:(abs(det(z,u)),norm(z),z))[:n]
        A0=sorted(U,key=lambda z:(norm(z),z))[:n];B0=sorted(V,key=lambda z:(norm(z),z))[:n]
        for kind,S,T in [('line',A,B),('compact',A0,B0)]:
            r=census(ps,S,T);a=[z for z in S if not dot(z,u)];b=[z for z in T if not det(z,u)];op=sum(scale(z,-1) in set(b) for z in b)//2
            assert all(norm(sub(x,y))==norm(sub(x,scale(y,-1))) for x in a for y in b if scale(y,-1) in set(b))
            r.update(case=j,kind=kind,Q=str(Q),u=u,A_line=len(a),B_line=len(b),B_opposite_pairs=op,line_certificates=len(a)*op,eligible=[len(U),len(V)])
            out.append(r);print(j,kind,n,r['K'],len(a),len(b),op,r['totals'][0]['multi_pin_Q'],r['totals'][0]['max_bisector'],r['delta'],flush=True)
    with open('line-results.json','w') as f:json.dump(out,f,indent=2);f.write('\n')
if __name__=='__main__':main()
