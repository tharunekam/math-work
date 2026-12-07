"""Check native exact-cover and rollback behavior against independent tiny brute force."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
BIN=HERE/'row_dlx'


def oracle(ncols,ncomp,rows,ids):
    cs=Counter(c for i in ids for c in rows[i][0])
    if cs!=Counter(range(ncols)):
        return False
    graph={u:v for i in ids for u,v in rows[i][1]}
    edges=[e for i in ids for e in rows[i][1]]
    assert len(graph)==len(edges) and len({v for u,v in edges})==len(edges)
    seen=set()
    for start in range(ncomp):
        local=set()
        while start not in seen and start in graph:
            if start in local:
                return False
            local.add(start)
            start=graph[start]
        seen.update(local)
    return True


def brute(ncols,ncomp,rows):
    return any(oracle(ncols,ncomp,rows,subset)
        for k in range(len(rows)+1) for subset in combinations(range(len(rows)),k))


def native(directory,ncols,ncomp,rows,seed=0,nodes=0):
    f=directory/'tiny.dlx'
    with f.open('w') as stream:
        print(ncols,ncomp,len(rows),file=stream)
        for cols,edges in rows:
            print(len(cols),len(edges),*cols,*(v for edge in edges for v in edge),file=stream)
    run=subprocess.run([str(BIN),str(f),'10',str(nodes),str(seed)],check=True,capture_output=True,text=True)
    return json.loads(run.stdout)


def check():
    rng=random.Random(316208)
    totals=Counter()
    with TemporaryDirectory(dir=HERE) as tmp:
        work=Path(tmp)
        # Each slot occurs once. All three individual arcs are forced.
        path=[([0,3,6],[(0,1)]),([1,4],[(1,2)]),([2,5],[(2,3)])]
        closed=[([0,3,6],[(0,1)]),([1,4],[(1,2)]),([2,5],[(2,0)])]
        intra=[([0,1,2,3,4],[(0,1),(1,0)])]
        assert native(work,7,4,path)['status']=='FOUND'
        assert native(work,7,3,closed)['status']=='EXHAUSTED'
        assert native(work,5,2,intra)['cycle_rejects']==1
        assert native(work,7,4,path,nodes=1)['status']=='BUDGET'
        assert native(work,7,4,path[:-1])['status']=='EXHAUSTED'
        for _ in range(90):
            n=rng.randrange(2,5); tail=list(range(n));head=list(range(1,n+1))
            rows=[]
            for _ in range(rng.randint(5,10)):
                k=rng.choice([1,1,2])
                tt=rng.sample(tail,k);hh=rng.sample(head,k)
                cols=tt+[n+v-1 for v in hh]
                if rng.randrange(4)==0:
                    cols.append(2*n)
                rows.append((cols,list(zip(tt,hh))))
            # Half of the cases include a full known directed path.
            if rng.randrange(2):
                rows.extend(([u,n+u]+([2*n] if u==0 else []),[(u,u+1)]) for u in tail)
            expected=brute(2*n+1,n+1,rows)
            for seed in (0,316208):
                r=native(work,2*n+1,n+1,rows,seed)
                assert r['status']==('FOUND' if expected else 'EXHAUSTED')
                if expected:
                    assert oracle(2*n+1,n+1,rows,r['row_ids'])
                totals[r['status']]+=1
                totals['cycles_rejected']+=r['cycle_rejects']
    m=json.loads((HERE/'controls/C90.receipt.json').read_text())
    old=json.loads((HERE.parent/'four-row-results/C90-original-s0-z10-build.receipt.json').read_text())
    keys=['free_slots','chain_components','real_edges','propagation_rounds','rows','raw_supported_arcs',
          'rows_by_kind','row_catalog_sha256']
    assert all(m[k]==old[k] for k in keys)
    return dict(tiny_domains=90,free_path_positive=True,closed_path_negative=True,
                within_row_cycle_negative=True,uncovered_slot_negative=True,node_budget_status='BUDGET',
                seeded_runs=totals,C90_build_only={k:m[k] for k in keys},
                C90_problem_sha256=m['problem_sha256'],
                source_sha256={k:sha256((HERE/k).read_bytes()).hexdigest()
                               for k in ['row_dlx.cpp','row_dlx','run.py','check.py']})


if __name__=='__main__':
    print(json.dumps(check(),indent=2,sort_keys=True))
