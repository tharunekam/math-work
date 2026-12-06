"""Exact polygon proof of the half minimum for all regular Vega graphs of index >= 3."""
from itertools import product
from math import gcd, lcm
import json

# Affine coefficients in the order (1,x,t); quadratics in (1,x,t,x²,xt,t²).
O=(0,0,0)
ONE=(1,0,0)
X=(0,1,0)
T=(0,0,1)

def plus(p,q):return tuple(a+b for a,b in zip(p,q))
def minus(p,q):return tuple(a-b for a,b in zip(p,q))
def times(p,k):return tuple(a*k for a in p)
def mult(a,b):
    u,v,w=a;f,g,h=b
    return (u*f,u*g+v*f,u*h+w*f,v*g,v*h+w*g,w*h)
def at(q,P):
    x,t,d=P
    return q[0]*d+q[1]*x+q[2]*t
def eval_q(q,P):
    x,t,d=P
    return q[0]*d*d+q[1]*x*d+q[2]*t*d+q[3]*x*x+q[4]*x*t+q[5]*t*t
def normal(P):
    x,t,d=P
    assert d
    g=gcd(gcd(x,t),d)
    if d<0:g=-g
    return x//g,t//g,d//g
def cross(P,Q,R):
    a,b,c=P;d,e,f=Q;x,y,z=R
    return (b*f-c*e)*x+(c*d-a*f)*y+(a*e-b*d)*z
def center(poly):
    den=lcm(*(p[2] for p in poly))
    return normal((sum(p[0]*(den//p[2]) for p in poly),
        sum(p[1]*(den//p[2]) for p in poly),den*len(poly)))

def clip(poly,line):
    points=[]
    for i,P in enumerate(poly):
        Q=poly[(i+1)%len(poly)]
        a,b=at(line,P),at(line,Q)
        if a>=0:points.append(P)
        if a*b<0:points.append(normal(tuple(a*y-b*x for x,y in zip(P,Q))))
    # Collapsed polygons can have coincident endpoints.
    return tuple(dict.fromkeys(points))

def split(polys,line):
    result=[]
    for poly in polys:
        signs=[at(line,p) for p in poly]
        if min(signs)<0<max(signs):
            result.extend((clip(poly,line),clip(poly,times(line,-1))))
        else:result.append(poly)
    return result

def verify_quadratic(q,poly,stats):
    vs=[eval_q(q,p) for p in poly]
    assert min(vs)>=0,(q,poly,"vertex")
    stats["vertex_tests"]+=len(vs)
    for i,P in enumerate(poly):
        j=(i+1)%len(poly);Q=poly[j]
        b2=eval_q(q,plus(P,Q))-vs[i]-vs[j]
        assert b2>=0 or b2*b2<=4*vs[i]*vs[j],(q,P,Q,"edge")
        stats["edge_tests"]+=1
    det=4*q[3]*q[5]-q[4]*q[4]
    if det<=0 or q[3]<=0 or len(poly)<3:return
    if not any(cross(poly[0],poly[i-1],poly[i]) for i in range(2,len(poly))):return
    P=(-2*q[5]*q[1]+q[4]*q[2],-2*q[3]*q[2]+q[4]*q[1],det)
    if all(cross(pt,poly[(i+1)%len(poly)],P)>=0 for i,pt in enumerate(poly)):
        assert eval_q(q,P)>=0,(q,P,"interior")
        stats["interior_tests"]+=1

def break_lines():
    vertical={(1,1),(2,1)}
    for a,b,c in product(range(3),range(3),range(2)):
        num,den=-a+2*b+c,1-a+b
        if den<0:num,den=-num,-den
        if den and den<num<2*den:
            g=gcd(num,den);vertical.add((num//g,den//g))
    return [(-n,d,0) for n,d in sorted(vertical)]+[(-1,1,-1)]

CAP=((6,0,2),(6,0,2),(6,0,0),(6,0,2),(6,0,2),(6,0,0),
    (0,0,2),(0,0,2),(0,0,2),(0,0,2))
TARGET=times(mult((3,0,1),(9,0,2)),2)
DOMAIN=((0,0,1),(3,0,1),(6,1,2),(0,1,2))

def check_external(mask,p,stats):
    z=[a if mask>>i&1 else O for i,a in enumerate(CAP)]
    shift=(27,-6,8)
    for v in z:shift=minus(shift,v)
    if p is None:
        # -shift is six times (selected total mass minus H).
        dom=clip(DOMAIN,times(shift,-1))
    else:
        z[p]=shift
        dom=clip(clip(DOMAIN,shift),minus(CAP[p],shift))
    if not dom:return
    stats["feasible_exterior_charts"]+=1
    polys=[dom]
    for line in break_lines():polys=split(polys,line)
    pa=plus(plus(z[0],z[3]),z[9]);pb=plus(plus(z[1],z[4]),z[8]);pc=plus(z[2],z[5])
    prices=(minus(pa,times(T,6)),pa,minus(pb,times(T,6)),pb,pc)
    for i in range(5):
        for j in range(i):polys=split(polys,minus(prices[i],prices[j]))
    ext=times(TARGET,-1)
    if p is None:
        # Subtract 36*(1+t/3)*(selected mass-H), in addition to the half target.
        ext=plus(ext,mult((6,0,2),shift))
    for j in range(6):ext=plus(ext,mult(z[j],plus(z[(j+1)%6],z[6+j%2])))
    ext=plus(ext,mult(z[6],z[7]))
    ext=plus(ext,mult(z[8],plus(plus(z[0],z[3]),z[9])))
    ext=plus(ext,mult(z[9],plus(z[1],z[4])))
    for poly in polys:
        stats["quadratic_cells"]+=1
        v=center(poly);x,t,d=v
        form=ext
        if x>=2*d:form=plus(form,times(mult((1,0,-1),(-3,2,0)),18))
        elif x>=d+t:form=plus(form,times(mult((-1,1,-1),(-1,1,0)),18))
        f=O if x<=d else ONE if x>=2*d else (-1,1,0)
        if x>d:form=plus(form,times(mult(T,(-1,1,0)),72))
        caps=(f,minus(ONE,f),f,minus(ONE,f),ONE)
        left=X
        for j in sorted(range(5),key=lambda j:at(prices[j],v)):
            done=at(left,v)<=at(caps[j],v)
            take=left if done else caps[j]
            form=plus(form,times(mult(take,prices[j]),6))
            if done:break
            left=minus(left,take)
        verify_quadratic(form,poly,stats)

def main():
    stats=dict(charts=0,feasible_exterior_charts=0,quadratic_cells=0,vertex_tests=0,edge_tests=0,interior_tests=0)
    for mask in range(1024):
        for p in range(10):
            if not(mask>>p&1):
                stats["charts"]+=1
                check_external(mask,p,stats)
    assert stats["charts"]==5120 and stats["quadratic_cells"]>16000
    half_stats=stats
    stats=dict(charts=0,feasible_exterior_charts=0,quadratic_cells=0,vertex_tests=0,edge_tests=0,interior_tests=0)
    for mask in range(1024):
        stats["charts"]+=1
        check_external(mask,None,stats)
    assert stats["quadratic_cells"]>4000
    rows=(300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)
    weights=(1,3,3,1,3,4,4,3,4,4,3,1,1)
    positive=0
    for mask in range(8192):
        mass=sum(w for j,w in enumerate(weights) if mask>>j&1)
        if 2*mass<35:continue
        positive+=1
        E=sum(weights[u]*weights[v] for v in range(13) for u in range(v)
            if (mask>>u)&(mask>>v)&(rows[u]>>v)&1)
        assert E>=4*(mass-12)
    assert positive==4096
    print(json.dumps({"half":half_stats,"above_half_binary_exterior":stats,
        "index_two_above_half_binary_checks":positive},sort_keys=True))

if __name__=="__main__":main()
