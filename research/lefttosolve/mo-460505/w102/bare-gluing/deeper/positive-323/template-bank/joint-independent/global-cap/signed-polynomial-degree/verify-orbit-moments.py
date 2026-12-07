"""Check the coordinate polynomial and signed-fibre moment matrix of the 36 protected orbits."""
from pathlib import Path
from hashlib import sha256
import itertools, json
N = 2187
POW = (1,3,9,27,81,243,729)
def digits(x):
    return tuple((x//p)%3 for p in POW)
def number(xs):
    return sum(p*(x%3) for p,x in zip(POW,xs))
def rank(matrix):
    m = [list(x) for x in matrix]
    p = 0
    for col in range(len(m[0])):
        pivot = next((r for r in range(p,len(m)) if m[r][col]),None)
        if pivot is None:
            continue
        m[p],m[pivot]=m[pivot],m[p]
        v=m[p][col]
        m[p]=[(v*a)%3 for a in m[p]]
        for r in range(p+1,len(m)):
            v=m[r][col]
            m[r]=[(a-v*b)%3 for a,b in zip(m[r],m[p])]
        p+=1
        if p==len(m):break
    return p
def main():
    doc=json.loads(Path('native-36-moments.json').read_text())
    table=[[0]*7 for _ in range(N)]
    used=set()
    for t,axes in doc['protected_signed_orbits']:
        td=digits(t)
        d=digits(axes[0])
        calc={number(s*(v+k*w) for v,w in zip(d,td)) for s in (1,2) for k in range(3)}
        physical={v for a in axes for v in (a,number(-z for z in digits(a)))}
        assert calc==physical and len(calc)==6 and used.isdisjoint(calc)
        used.update(calc)
        for a in calc: table[a]=list(td)
    assert len(used)==216
    # Interpolate the full P₀ function one univariate three-point fibre at a time.
    for p in POW:
        for start in range(0,N,3*p):
            for j in range(start,start+p):
                f0,f1,f2=table[j],table[j+p],table[j+2*p]
                linear=[(h-g)%3 for g,h in zip(f1,f2)]
                quadratic=[(g-f-l)%3 for f,g,l in zip(f0,f1,linear)]
                table[j+p],table[j+2*p]=linear,quadratic
    assert not any(table[-1])
    assert all(not any(row) for e,row in enumerate(table) if sum(digits(e))%2)
    moments=[[] for _ in range(7)]
    for i in range(7):
        for k in range(i,7):
            missing=[2]*7
            missing[i]-=1;missing[k]-=1
            coeff=table[number(missing)]
            for component,value in enumerate(coeff):moments[component].append(-value%3)
    assert moments==doc['component_moments'] and rank(moments)==7
    distribution=[0]*8
    for code in range(1,N):
        weights=digits(code)
        if code>number(-v for v in weights):continue
        M=[[0]*7 for _ in range(7)]
        idx=0
        for i in range(7):
            for k in range(i,7):
                M[i][k]=M[k][i]=sum(w*r[idx] for w,r in zip(weights,moments))%3
                idx+=1
        distribution[rank(M)]+=1
    assert distribution==doc['rank_distribution_1093_projective_functionals']==[0,0,0,0,5,59,342,687]
    print(json.dumps({'protected_nonzero_inputs':len(used),'highest_reduced_degree':12,
        'moment_map_rank':rank(moments),'projective_rank_distribution':distribution,
        'coefficient_table_sha256':sha256(bytes(k for r in table for k in r)).hexdigest()}))
if __name__=='__main__':
    main()
