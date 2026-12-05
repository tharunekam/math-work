"""Independent exact replay of the nine-vertex routing certificate."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json

def check(path):
    d=json.loads(path.read_text())
    V=d['vertices_deci_thirds'];SS=d['simplices'];C=d['base'];L=d['forms'];B=d['barycentric_halfspaces']
    E=((0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,8),(3,4),(3,5),(3,8),(4,7),(5,6))
    ind=[m for m in range(512) if not any(m>>i&1 and m>>j&1 for i,j in E)]
    maximal=[m for m in ind if all((m|1<<i) not in ind for i in range(9) if not m>>i&1)]
    assert C==[[int(i==j) for i in range(9)] for j in range(9)]+[[2-5*int(m>>i&1) for i in range(9)] for m in maximal]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    assert all(len(v)==9 and sum(v)==30 and all(dot(c,v)>=0 for c in C) for v in V)
    for s,b in zip(SS,B):
        assert len(set(s))==9 and len(b)==9
        ds=[dot(row,V[i]) for row,i in zip(b,s)]
        assert min(ds)>0
        assert all(dot(b[i],V[v])==(ds[i] if i==j else 0) for i in range(9) for j,v in enumerate(s))
        for h in range(9):
            for k in range(9):
                assert sum(F(V[v][h]*row[k],den) for v,row,den in zip(s,b,ds))==int(h==k)
    seen=set();vis=set();stats=[0,0]
    def visit(i,tr):
        if i>=0:
            assert i not in seen
            seen.add(i);j,yes,no=d['nodes'][i]
            visit(yes,tr+[[j,1]]);visit(no,tr+[[j,-1]])
            return
        i=-i-1;assert i not in vis;vis.add(i)
        leaf=d['leaves'][i];assert leaf['trail']==tr and leaf['simplex'] is not None
        rows=C+[[sign*x for x in L[g]] for g,sign in tr]
        assert len(leaf['duals'])==9
        for t,du in zip(B[leaf['simplex']],leaf['duals']):
            assert all(0<=j<len(rows) and v>=0 and den>0 for j,v,den in du)
            assert all(sum(F(v,den)*rows[j][k] for j,v,den in du)==t[k] for k in range(9))
            stats[0]+=1
        stats[1]=max(stats[1],len(tr))
    visit(d['root'],[])
    assert len(seen)==len(d['nodes']) and len(vis)==len(d['leaves'])
    return {'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'vertices':len(V),
        'simplices':len(SS),'routing_nodes':len(seen),'routing_leaves':len(vis),
        'maximum_routing_depth':stats[1],'checked_linear_implications':stats[0],
        'lexicographic_boundary_cases_required':False}

if __name__=='__main__':
    print(json.dumps(check(Path(__file__).with_name('router-certificate.json')),indent=2))
