"""Small, brute comparisons for projected squareclasses, all CF roots, and native convergent signs."""
import itertools,json,subprocess,sys,tempfile
from pathlib import Path
from math import isqrt
from audit import here,src,project,sha
sys.path.insert(0,str(src))
import projected
import fast_residue as fr
from sympy import factorint

def pell_brute(D,L,umax):
    out=set()
    for v in range(1,isqrt((umax*umax-L*L)//D)+1):
        n=D*v*v+L*L;u=isqrt(n)
        if u*u==n:out.add((u,v))
    return out

def decode(pts,b,c,k):
    out=set()
    for u,v in pts:
        n=u-b-1
        if n<=0 or n%(2*b) or v%2:continue
        x=n//(2*b);w=c*x+1
        if w%k==0 and isqrt(w//k)**2==w//k:out.add(x)
    return out

def original(b,c,xmax):
    return {x for x in range(1,xmax+1) if (lambda n:isqrt(n)**2==n)((x+1)*(b*x+1)*(c*x+1))}

def native_cases(executable,b,c,xmax,ks):
    L=b-1;F=factorint(L);umax=2*b*xmax+b+1
    native=[];rows={};branches=0;terms=0;num_points=0;square_cases=0
    for k in ks:
        D=b*k;want=pell_brute(D,L,umax)
        original_pts,nt,ns=fr.getpts(D,L,F,umax)
        assert original_pts==want,(D,L,umax,want-original_pts,original_pts-want)
        if isqrt(D)**2==D:square_cases+=1;continue
        # Generate all M=S² branches by direct modular enumeration independently.
        mods=[]
        for S in range(1,L+1):
            if L%S:continue
            m=S*S;mods.extend((L//S,m,z) for z in range(m) if (z*z-D)%m==0)
        assert len(mods)==ns
        native.extend([f'{k} {len(mods)}',*(f'{g} {m} {z}' for g,m,z in mods)])
        rows[k]=(ns,nt,len(want),decode(want,b,c,k));branches+=ns;terms+=nt;num_points+=len(want)
    packet='\n'.join([f'{b} {c} {xmax} {len(rows)}',*native])+'\n'
    out=subprocess.run([str(executable)],input=packet,text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(out)==len(rows)
    for line in out:
        k,ns,nt,np,nx,*xs=map(int,line.split())
        assert (ns,nt,np,set(xs))==rows.pop(k) and len(xs)==nx
    assert not rows
    return len(ks),square_cases,branches,terms,num_points

def small_case(executable):
    sf=[k for k in range(1,32) if all(e==1 for e in factorint(k).values())]
    stats=[0]*5
    for b in range(2,26):
        one=native_cases(executable,b,2*b+1,25,sf)
        stats=[x+y for x,y in zip(stats,one,strict=True)]
    roots_tested=0
    for p,e in ((2,4),(3,3),(5,2),(7,2)):
        for D in range(2,110):
            if D%(p*p)==0:continue   # Impossible here if p divides L.
            expect={}
            for j in range(e+1):
                m=p**(2*j);rs={z for z in range(m) if (z*z-D)%m==0}
                if rs:expect[m]=rs
            got={m:set(rs) for _,m,rs in fr.local_roots(D%p**(2*e),p,e)}
            assert expect==got;roots_tested+=1
    return dict(curve_classes=stats[0],square_D_cases=stats[1],nonsquare_root_streams=stats[2],
                convergents_compared=stats[3],nonsquare_pell_points=stats[4],
                prime_power_root_tests=roots_tested)

def end_to_end():
    cases=[]
    for t,s in ((4,27),(47,274)):
        r=projected.prepare(dict(t=t,s=s,index=-1));aa=project(r);b,c=r['b'],r['c'];F=factorint(b-1)
        for bound in sorted(set((0,t-1,t,89,5000))):
            want=original(b,c,bound);got=set()
            for k in r['squareclasses']:
                if all(fr.local(1%m,b%m,c%m,k%m,m) for m in fr.mods):
                    pts,_,_=fr.getpts(b*k,b-1,F,2*b*bound+b+1);got.update(decode(pts,b,c,k))
            assert got==want,(t,bound,got,want)
            cases.append(dict(t=t,bound=bound,projected_count=aa['possible'],all_x=sorted(got)))
    return cases
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        exe=Path(tmp)/'stream'
        subprocess.run(['g++','-O2','-std=c++17',str(src/'stream_cf.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        result=dict(pell_controls=small_case(exe),end_to_end=end_to_end(),native_source=sha(src/'stream_cf.cpp'))
        (here/'bounded-controls.json').write_text(json.dumps(result,indent=2)+'\n')
        print(result['pell_controls'])
