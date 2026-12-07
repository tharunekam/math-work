"""Regenerate all ten degree caps, all true subdivisions, all physical half costs and all surjections."""
from pathlib import Path
from collections import Counter
import base64, hashlib, json, lzma, os, subprocess, sys, tempfile
import numpy as np

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from physical_degree import capacities, edge, graph, intersect
index = json.loads((here/'ten-physical-targets.json').read_bytes())
raw = lzma.decompress(base64.b64decode((here/'physical-pull.json.xz.b64').read_text().strip(),validate=True))
assert hashlib.sha256(raw).hexdigest()==index['pulled_packet_sha256']
pull = json.loads(raw)
assert pull['mask']==32731
targets = {int(m) for m in index['small_targets']} | {32731}
assert len(targets)==10
prior = json.loads((here.parent.parent/'bispo-domains/bispo-domains.json').read_bytes())
residual = set(prior['remaining'])
assert len(residual)==108 and residual==set(index['original_residual_masks'])
for source, item in index['surjections'].items():
    source=int(source);target,word=item
    assert source in residual and target in targets and len(word)==16
    phi=[int(c,16) if c!='-' else -1 for c in word]
    assert set(i for i in range(16)if phi[i]>=0)=={i for i in range(16)if source>>i&1}
    assert sum(1<<v for v in set(phi)if v>=0)==target
    assert all(edge(phi[i],phi[j]) for j in range(16) for i in range(j)
               if source>>i&1 and source>>j&1 and edge(i,j))
uncovered=residual-set(map(int,index['surjections']))
assert len(uncovered)==14
assert all(not any(u&m==u for u in uncovered) for m in set(range(65536))-uncovered)

stats=Counter()
def geometry(mask, cap):
    adj=graph(mask);k=len(adj)
    vertices=capacities(mask,33,100)
    if vertices and cap:
        a,b=cap
        simplex=[[int(i==j) for j in range(k)] for i in range(k)]
        degree=[[100*((r>>j)&1)-33 for j in range(k)] for r in adj]
        maximal=[s for s in range(1<<k) if all(bool(s>>i&1)==(not(s&r)) for i,r in enumerate(adj))]
        cuts=[[a-b*((s>>j)&1) for j in range(k)] for s in maximal]
        vertices=intersect(vertices,simplex+degree,cuts)
    return adj,vertices

def format_rows(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

def vertex_bytes(adj,vertices):
    return format_rows([[len(vertices),len(adj)],adj,*vertices]).encode()

with tempfile.TemporaryDirectory() as directory:
    work=Path(directory)
    exe=work/'verify'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20','-UNDEBUG',
                    here.parent/'verify-direct.cpp','-o',exe],check=True)
    def check(mask, adj, vertices, rules, squares):
        vfile=work/'vertices';rfile=work/'rules'
        vfile.write_bytes(vertex_bytes(adj,vertices))
        rfile.write_text(format_rows([[len(rules),len(squares)],*[[p,*v]for p,v in rules],
                                     *[[p,*v]for p,v in squares]]))
        counts=list(map(int,subprocess.check_output([exe,str(mask),vfile,rfile]).split()))
        assert counts==[len(vertices),len(rules),len(squares),len(vertices)*(len(vertices)+1)//2]
        return counts[-1]
    for m, cert in index['small_targets'].items():
        m=int(m);adj,vertices=geometry(m,cert['cap'])
        assert len(vertices)==cert['vertices']
        canonical=vertex_bytes(adj,vertices)
        assert hashlib.sha256(canonical).hexdigest()==cert['sha256']
        if vertices:
            stats['direct_controls']+=check(m,adj,vertices,cert['rules'],cert['squares'])
        print('Physical target',m,'extreme points',len(vertices),flush=True)
    mask=pull['mask'];adj,vertices=geometry(mask,None)
    assert hashlib.sha256(vertex_bytes(adj,vertices)).hexdigest()==pull['vertex_sha256']
    V=np.array(vertices,dtype=np.int64);n,k=V.shape
    A=((np.asarray(adj)[:,None]>>np.arange(k))&1)
    rows=np.vstack([np.eye(k,dtype=np.int64),100*A-33])
    tight=[frozenset(np.flatnonzero(z==0).tolist())for z in rows@V.T]
    nodes=pull['nodes'];seen=set()
    def visit(name,face,apices):
        assert name not in seen
        seen.add(name);rec=nodes[name]
        if 'apex' in rec:
            a=rec['apex'];assert a in face
            possible={face&t for t in tight if a not in t and face&t}
            facets={v for v in possible if not any(v<c for c in possible)}
            actual=[face&tight[i] for i in rec['facets']]
            assert len(actual)==len(facets) and set(actual)==facets and facets
            stats['subdivisions']+=1
            for j,child in enumerate(actual):
                visit(name+('' if name=='p' else '-')+str(j),child,apices+(a,))
            return
        ids=sorted(face|set(apices))
        if 'local_rules' in rec:
            rules=rec['local_rules'];squares=rec['local_squares'];stats['local_square_leaves']+=1
        else:
            rules=[[t,pull['order_bank'][j]]for t,j in rec['rules']]
            squares=[[c,[pull['square_bank'][j][i]for i in ids]]for c,j in rec['squares']]
        stats['pulled_controls']+=check(mask,adj,[vertices[i] for i in ids],rules,squares)
        stats['leaves']+=1;stats['orders']+=len(rules);stats['squares']+=len(squares)
    visit('p',frozenset(range(n)),())
    assert seen==set(nodes) and stats['leaves']==1234 and stats['pulled_controls']==2798968
    print(json.dumps(dict(stats),sort_keys=True))
    print('Covered occupied masks',65536-len(uncovered),'remaining',sorted(uncovered))
