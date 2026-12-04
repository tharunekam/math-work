"""Find all linear polynomial square inputs in u in the parameterized four-point family."""
from pathlib import Path
import json,sys
import sympy as sp
sys.path.insert(0,str((Path(__file__).resolve().parent.parent/'independent-route').resolve()))
import family_structure as f
k,u=f.K,f.U;r=sp.Symbol('r')
b,c=f.b,f.c
U0=[-sp.S.One,-2/(k+1),(k-2)/k]
V=[(1-2*k)/k**2,(k-1)/(k+1)]

def can(x):return sp.factor(sp.cancel(x))
def num(x):return sp.cancel(x).as_numer_denom()[0]
def ratroots(x):
    x=sp.factor(x)
    return set() if not x or not x.has(k) else set(sp.ground_roots(x,k))
def good(z):return z!=0 and abs(z)<1
def isratroot(q):
    if not q.is_Rational or q<0:return False
    return sp.integer_nthroot(q.p,2)[1] and sp.integer_nthroot(q.q,2)[1]
def square_test(uu,rr,B,C):
    x=can(rr*(u-uu)-1)
    if sp.degree(num(x),u)!=1:return False
    F=can((1+x)*(1+B*x)*(1+C*x));N,D=F.as_numer_denom()
    return not sp.degree(D,u) and all(e%2==0 for _,e in sp.factor_list(N,u)[1]) and isratroot(can(sp.Poly(N,u).LC()/D))
def generic_run():
    out={'separate_roots':[],'double_root':[],'exceptional_points':[]}
    for i,z in enumerate(U0):
      for j,v in enumerate(V):
        bv=can(b.subs(u,v));dif=can(v-z);excluded=ratroots(num(dif))|ratroots(num(bv))
        if not bv or not dif:out['separate_roots'].append({'u0':i,'v':j,'impossible':True});continue
        slope=can((bv-1)/(bv*dif)); x=can(slope*(u-z)-1)
        F=can((1+x)*(1+b*x)*(1+c*x));N,D=F.as_numer_denom()
        P=sp.Poly(N,u);lc=P.LC()
        if P.degree()!=6:raise ArithmeticError(('unexpected generic degree',i,j,P.degree()))
        aa=[can(P.nth(jj)/lc) for jj in range(7)]
        g2=can(aa[5]/2);g1=can((aa[4]-g2**2)/2);g0=can((aa[3]-2*g2*g1)/2)
        errors=[can(aa[2]-g1**2-2*g2*g0),can(aa[1]-2*g1*g0),can(aa[0]-g0*g0)]
        fail=[num(x) for x in errors if x]
        common=sp.S.Zero if not fail else sp.factor(sp.gcd_list(fail))
        extra=ratroots(common)|ratroots(lc)|ratroots(D)|excluded
        item={'u0':i,'v':j,'slope':str(slope),'generic_square_over_closure':not fail,'residual_gcd':str(common),'candidates':list(map(str,sorted(z for z in extra if good(z)))),'solutions':[]}
        if not fail:item['generic_x']=str(x)
        for z0 in extra:
            if not good(z0):continue
            zz=z.subs(k,z0);vv=v.subs(k,z0);bb=can(b.subs(k,z0));cc=can(c.subs(k,z0));bbv=can(bb.subs(u,vv))
            if zz==vv or not bbv:continue
            rr=can((bbv-1)/(bbv*(vv-zz)))
            if square_test(zz,rr,bb,cc):item['solutions'].append([str(z0),str(can(rr*(u-zz)-1))])
        out['separate_roots'].append(item)
    for i,z in enumerate(U0[1:],1):
        x=can(r*(u-z)-1)
        f2=can(1+b*x);f3=can((1+c*x)/(u-z));assert sp.degree(f3.as_numer_denom()[1],u)==0
        d2=sp.factor(num(sp.discriminant(f2,u)));d3=sp.factor(num(sp.discriminant(f3,u)))
        gg=sp.factor(sp.gcd(sp.Poly(d2,r),sp.Poly(d3,r)).as_expr())
        G=sp.Poly(gg,r).monic().as_expr();a=sp.cancel(d2/G);b2=sp.cancel(d3/G)
        result=sp.factor(num(sp.resultant(num(a),num(b2),r)))
        candidates=ratroots(result)|ratroots(sp.Poly(d2,r).LC())|ratroots(sp.Poly(d3,r).LC())
        item={'u0':i,'double_discriminant':str(d2),'remaining_discriminant':str(d3),'generic_common_factor':str(G),'resultant':str(result),'candidates':list(map(str,sorted(z for z in candidates if good(z)))),'solutions':[]}
        if sp.degree(G,r)>0:item['generic_common_roots']=list(map(str,sp.solve(G,r)))
        for z0 in candidates:
            if not good(z0):continue
            zz=z.subs(k,z0);bb=can(b.subs(k,z0));cc=can(c.subs(k,z0))
            vals=sp.ground_roots(d2.subs(k,z0),r)
            for rr in vals:
                if rr and d3.subs({k:z0,r:rr})==0 and square_test(zz,rr,bb,cc):
                    item['solutions'].append([str(z0),str(rr),str(can(rr*(u-zz)-1))])
        out['double_root'].append(item)
    return out
if __name__=='__main__':
    out=generic_run()
    Path('all-linear-sections.json').write_text(json.dumps(out,indent=2)+'\n')
    for case in ('separate_roots','double_root'):
        for row in out[case]:
            print(case,row.get('u0'),row.get('v'),row.get('generic_x'),row.get('generic_common_roots'),row.get('solutions'))
