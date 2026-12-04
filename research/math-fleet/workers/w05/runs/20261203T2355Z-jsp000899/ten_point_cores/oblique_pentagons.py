"""Find additional exact patterns via oblique concentric pentagons."""
from itertools import combinations,permutations
from pathlib import Path
import json,sympy as s
from circular_patterns import invariant

base=Path(__file__).parent;h=s.sqrt(5);K=s.QQ.algebraic_field(h)
T=K.from_sympy((h-1)/2);a=K.from_sympy((5-h)/2);b=K.from_sympy((5+h)/2)
cs=[K(2),T,-K.one-T,-K.one-T,T]
X,Y,R=s.symbols('X Y R',real=True)
seeds=[];singular=[]
def det(M):
    return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def solve(M,z,meta):
    d=det(M)
    if d:
        out=[]
        for i in range(3):
            N=[row.copy() for row in M]
            for j in range(3):N[j][i]=z[j]
            out.append(det(N)/d)
        x,y,r=out
        if x*x+T*x*y+y*y==r:seeds.append((tuple(K.to_sympy(v) for v in out),meta))
    else:
        mm=s.Matrix([[K.to_sympy(v) for v in row]for row in M]);zz=s.Matrix([K.to_sympy(v)for v in z]);res=s.linsolve((mm,zz),(X,Y,R))
        for row in res:
            free=set().union(*(q.free_symbols for q in row))
            if len(free)>1:singular.append({'meta':meta,'unresolved':str(row)});continue
            expr=s.factor(row[0]**2+(h-1)/2*row[0]*row[1]+row[1]**2-row[2])
            if not free:
                if expr==0:seeds.append((tuple(row),meta))
            else:
                t=next(iter(free))
                if expr==0:singular.append({'meta':meta,'unresolved':str(row)});continue
                for root in s.solve(expr,t):seeds.append((tuple(s.simplify(q.subs(t,root))for q in row),meta))

values=[(a,K.zero),(b,K.zero),(K.zero,a),(K.zero,b)]
for js in combinations(range(5),3):
    for ids in permutations(range(4),3):
        M=[];z=[]
        for j,i in zip(js,ids):
            aa,bb=values[i];M.append([cs[j],cs[(j-1)%5],bb-K.one]);z.append(K.one-aa)
        solve(M,z,{'spokes':js,'old_indices':ids})
for radius in [a/b,b/a]:
    vv=list(set([a,b,radius*a,radius*b]))
    for js in combinations(range(5),2):
        for vals in permutations(vv,2):
            M=[[cs[js[0]],cs[(js[0]-1)%5],-K.one],[cs[js[1]],cs[(js[1]-1)%5],-K.one],[K.zero,K.zero,K.one]]
            solve(M,[K.one-vals[0],K.one-vals[1],radius],{'fixed_R':str(K.to_sympy(radius)),'spokes':js})

oldrows=json.loads((base/'combined_with_pentagons.json').read_text());known={r['invariant']for r in oldrows};new=[];physical=0
for (xx,yy,rr),meta in seeds:
    nums=[complex(v.evalf(40))for v in [xx,yy,rr]]
    if any(abs(v.imag)>1e-25 for v in nums)or not(1e-20<nums[2].real<1-1e-20):continue
    physical+=1
    F=s.QQ.algebraic_field(h,xx,yy,rr);x,y,r=[F.from_sympy(v)for v in [xx,yy,rr]];AA=[F.from_sympy((5-h)/2),F.from_sympy((5+h)/2)];CC=[F.from_sympy(K.to_sympy(v))for v in cs]
    assert x*x+F.from_sympy((h-1)/2)*x*y+y*y==r
    pal=[];m=[[0]*10 for _ in range(10)]
    for i in range(10):
        for j in range(i):
            if i//5==j//5:
                step=min((i-j)%5,(j-i)%5);d=AA[step-1]*(r if i>=5 else F.one)
            else:
                delta=((j%5)-(i%5))%5;d=F.one+r-x*CC[delta]-y*CC[(delta-1)%5]
            if d not in pal:pal.append(d)
            m[i][j]=m[j][i]=pal.index(d)+1
    if len(pal)>6:continue
    key=invariant(m)
    if key in known:continue
    known.add(key);new.append({'family':'oblique_concentric_pentagons','x':str(xx),'y':str(yy),'R':str(rr),'matrix':m,'palette':[str(F.to_sympy(v))for v in pal],'invariant':key,'source':meta})
(base/'oblique_pentagons.json').write_text(json.dumps(new,indent=2)+'\n')
(base/'combined_oblique.json').write_text(json.dumps(oldrows+new,indent=2)+'\n')
print(json.dumps({'algebraic_descriptions':len(seeds),'physical_descriptions':physical,'unresolved_singular':singular,'new':len(new),'total':len(oldrows)+len(new),'new_parameters':[(r['x'],r['y'],r['R'])for r in new]},indent=2))
