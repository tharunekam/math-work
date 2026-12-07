"""Exact face-stationarity check for five balanced consecutive class pairs."""
from fractions import Fraction as F
from itertools import permutations
import json

def linear_solution(rows):
    """Return the unique solution or None if this square system is singular."""
    a=[list(map(F,row)) for row in rows]
    n=len(a)
    for k in range(n):
        i=next((j for j in range(k,n) if a[j][k]),None)
        if i is None:return None
        a[k],a[i]=a[i],a[k]
        c=a[k][k];a[k]=[x/c for x in a[k]]
        for j in range(n):
            if j==k or not a[j][k]:continue
            c=a[j][k];a[j]=[x-c*y for x,y in zip(a[j],a[k])]
    return [r[-1] for r in a]

def ordered_partitions():
    for p in permutations(range(5)):
        for cuts in range(16):
            q=[[p[0]]]
            for i in range(4):
                if cuts>>i&1:q.append([])
                q[-1].append(p[i+1])
            if all(g==sorted(g) for g in q):
                yield q
edges=[(i,(i+1)%5)for i in range(5)]
def check():
    chamber_count=face_count=singular=feasible=0;minimum=None;winners=set()
    for groups in ordered_partitions():
        chamber_count+=1;k=len(groups)
        site={v:i for i,g in enumerate(groups) for v in g}
        for fix0 in (0,1):
            for fix1 in (0,1):
                if k<fix0+fix1:continue
                free=list(range(fix0,k-fix1));n=len(free)
                if not n:continue # All coordinates would be integral; sum 5/2 forbids this.
                face_count+=1
                index={g:j for j,g in enumerate(free)}
                H=[[0]*n for _ in range(n)];C=[F(0)]*n
                for u,v in edges:
                    j,h=site[u],site[v]
                    for left,right in [(j,h),(h,j)]:
                        if left in index:
                            i=index[left]
                            if right in index:H[i][index[right]]+=1
                            elif right==k-1 and fix1:C[i]+=1
                    smallest=min(j,h)
                    if smallest in index:C[index[smallest]]-=F(1,4)
                mult=[len(groups[g]) for g in free]
                rows=[[*H[j],-mult[j],-C[j]]for j in range(n)]
                rows.append([*mult,0,F(5,2)-(len(groups[-1])if fix1 else 0)])
                sol=linear_solution(rows)
                if sol is None:singular+=1;continue
                vals=([F(0)] if fix0 else [])+sol[:-1]+([F(1)] if fix1 else [])
                if vals[0]<0 or vals[-1]>1 or any(x>y for x,y in zip(vals,vals[1:])):continue
                a=tuple(vals[site[i]]for i in range(5));assert sum(a)==F(5,2)
                v=sum(a[i]*a[j]-F(1,4)*min(a[i],a[j]) for i,j in edges)-F(3,8)
                feasible+=1
                if minimum is None or v<minimum:minimum=v;winners={a}
                elif v==minimum:winners.add(a)
    return {'ordered_partitions':chamber_count,'affine_face_systems':face_count,
        'singular_face_systems':singular,'admissible_stationary_points_with_face_multiplicity':feasible,
        'least_polynomial_slack':str(minimum),'distinct_minimizing_stationary_witnesses':len(winners),
        'witnesses_orbits':sorted({min(tuple(str(t[(i+k*s)%5])for k in range(5))
        for i in range(5) for s in (-1,1))for t in winners})}
if __name__=='__main__':
    result=check()
    print(json.dumps(result,indent=2))
    assert result['least_polynomial_slack']=='0'
