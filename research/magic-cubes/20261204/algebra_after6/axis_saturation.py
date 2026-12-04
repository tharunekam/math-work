"""Good specialization certificates for the three full rank-two axis groups."""
from pathlib import Path
import sys
from sympy import primerange
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'algebra4'))
from function_field_verify import jeq,jmul,affine,mat_rank

def direct_points(p,u):
    a,b=1,u;axes=[]
    for i in range(5):
        if i%2==0:axes.append((a,b))
        if i==4:break
        a3,b3=pow(a,3,p),pow(b,3,p)
        q=pow((a3+b3)%p,-1,p)
        a,b=b*(2*a3-b3)*q%p,a*(2*b3-a3)*q%p
    return axes

def direct(A,B,p):
    gap=(B**3-A**3)%p
    den=pow((B-A)%p,-1,p)
    x=12*gap*den%p;y=36*gap*(B+A)*den%p
    assert (y*y-x**3+432*gap*gap)%p==0
    return (x,y,1)

def main():
    for i,j in ((0,1),(0,2),(1,2)):
        for ell in ([2,3,5,17] if (i,j)==(0,2) else [2,3,5]):
            rows=[]
            for p0 in primerange(5,3000):
                p=int(p0)
                if p%3!=2 or (p+1)%ell or (p+1)%(ell*ell)==0:continue
                for u in range(1,p):
                    try:
                        t=direct_points(p,u)
                        d=(t[j][0]**3-t[i][0]**3)%p
                        if not d or not (u**3-1)%p:continue
                        PQ=[direct(t[i][w],t[j][w],p) for w in (0,1)]
                    except ValueError:continue
                    xy=[jmul((p+1)//ell,G,p) for G in PQ]
                    J=next((g for g in xy if g[2]),None)
                    if J is None:continue
                    row=tuple(next(i for i in range(ell) if jeq(jmul(i,J,p),g,p)) for g in xy)
                    if mat_rank(rows+[row],ell)>len(rows):
                        rows.append(row)
                        print('axis',i+1,j+1,'ell',ell,'p,u,J,rel',p,u,affine(J,p),row,flush=True)
                    if len(rows)==2:break
                if len(rows)==2:break
            print('complete',i+1,j+1,ell,len(rows),flush=True)

if __name__=='__main__':main()
