"""Complete anchor deformation for squarepart u <= chosen bound."""
import sys,math,json
import sympy as sym

def fctsplit(x):
    return dict(sym.factorint(x))
def allk(r,u):
    m=(r*r-1)//math.gcd(4,r*r-1)
    assert math.gcd(r*u,m)==1
    if m==1: return range(1-u,u)
    pp=[int(p**e) for p,e in fctsplit(m).items()]
    c=[m//q*pow(m//q,-1,q)*r*u for q in pp]
    remainders={0}
    for e in c: remainders|={(z+e)%m for z in remainders}
    return sorted(z for t in remainders for z in range(t-((t+u-1)//m)*m,u,m) if 0<abs(z)<u)
def go(U,small_oracle=0):
    stats={'max_u':U,'eligible_u':0,'root_classes':0,'exact_squareparts':0,'modular_k':0,'integral_b':0,'integral_b_cases':[],'models':[]};seen=set()
    for u in range(2,U+1):
        ufs=fctsplit(u)
        if any(p%4!=1 for p in ufs):continue
        stats['eligible_u']+=1
        for root in sym.sqrt_mod(-1,u*u,all_roots=True):
            r=int(root)
            # r=u² or u²+1 cannot solve r²+1=0 mod u² for u>1
            if r<2:continue
            stats['root_classes']+=1
            X=r*r-1;c=r*r+1;h=c//(u*u)
            if not sym.mobius(h):continue
            stats['exact_squareparts']+=1
            for k in allk(r,u):
                stats['modular_k']+=1
                z=h*u*k-r
                if (z*z-1)%X:continue
                b=(z*z-1)//X
                if not 1<b<c:continue
                stats['integral_b']+=1
                stats['integral_b_cases'].append({'r':r,'u':u,'h':h,'k':k,'s':z,'b':b})
                if z==r or (r**3-z)%(z-r):continue
                t=(r**3-z)//(z-r)
                if t*t%c:continue
                y=t*t//c-1
                if y<1 or y==X:continue
                assert (r*X)%(t+1)==0
                ys=[]
                for x in (y,X):
                    value=(1+x)*(1+b*x)*(1+c*x);w=math.isqrt(value);assert w*w==value
                    ys.append(w)
                seen.add((r,b,c,y,X))
                stats['models'].append({'r':r,'u':u,'h':h,'k':k,'t':t,'s':z,'b':b,'c':c,'xs':[y,X],'ys':ys})
    if small_oracle:
        from lift import check
        truth=set()
        for r in range(2,small_oracle+1):
            fs=fctsplit(r*r+1);u=math.prod(int(p**(e//2)) for p,e in fs.items())
            if u>U:continue
            for q in check(r):
                truth.add((r,q['b'],q['c'],*q['xs']))
        assert truth=={z for z in seen if z[0]<=small_oracle}
        stats['independent_divisor_oracle_r_through']=small_oracle
    return stats
if __name__=='__main__': print(json.dumps(go(*map(int,sys.argv[1:])),indent=2))
