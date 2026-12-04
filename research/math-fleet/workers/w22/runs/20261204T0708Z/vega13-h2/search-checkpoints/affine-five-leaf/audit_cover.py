"""Second-agent exact audit of an immutable snapshot of a Vega13 cover tree.

This checker imports no discovery code or earlier certificate checker. Endpoint
energy is expanded from its 13 vertex-weight linear forms and 28 undirected
edges, independently of the discovery program's endpoint-margin formula.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json
import sys
import datetime

N = 13
MON = tuple(combinations_with_replacement(range(N), 2))
EDGE_LIST = [(0,2),(0,3),(1,3),(1,4),(2,4),
             (0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),
             (5,6),(6,7),(7,8),(8,9),(9,10),(5,10),
             (5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)]
STRICT = {4, *range(13,34), 37}


def check(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def product(a, b):
    d = {m:F(0) for m in MON}
    for i,x in enumerate(a):
        if not x: continue
        for j,y in enumerate(b):
            if y: d[tuple(sorted((i,j)))] += F(x)*F(y)
    return tuple(d[m] for m in MON)


def add(target, polynomial, coefficient):
    for k,x in enumerate(polynomial):
        if x: target[k] += coefficient*x


S2 = product((1,)*N, (1,)*N)
Q = tuple(F(2 if (i,j) in EDGE_LIST else 0) for i,j in MON)
DENSITY = tuple(25*q-4*s for q,s in zip(Q,S2))


@lru_cache(None)
def endpoint(mask, j):
    check(0<=mask<8192 and 0<=j<13 and not(mask>>j&1), 'Invalid endpoint')
    full = tuple(mask>>i&1 for i in range(N))
    vectors = []
    for i in range(N):
        if full[i]: vectors.append(tuple(F(int(k==i)) for k in range(N)))
        elif i==j: vectors.append(tuple(F(1,2)-v for v in full))
        else: vectors.append((F(0),)*N)
    energy = [F(0)]*91
    for a,b in EDGE_LIST:
        add(energy,product(vectors[a],vectors[b]),F(2))
    return tuple(s-25*q for s,q in zip(S2,energy))


def expected_base():
    indep=[]
    for m in range(8192):
        if all(not(m>>a&1 and m>>b&1) for a,b in EDGE_LIST): indep.append(m)
    iset=set(indep)
    maximal=[m for m in indep if all(m>>j&1 or (m|(1<<j)) not in iset for j in range(N))]
    check(len(indep)==177 and len(maximal)==21,'Graph inventory differs')
    rows=[tuple(int(i==j) for j in range(N)) for i in range(N)]
    rows += [tuple(2-5*(m>>i&1) for i in range(N)) for m in maximal]
    rows += [tuple(int(i==a)-int(i==b) for i in range(N)) for a,b in [(5,6),(5,8),(8,9)]]
    rows += [tuple(1 if i<5 else -1 for i in range(N))]
    return rows


BASE=expected_base()


def form_values(forms):
    result=[]
    for form in forms:
        c=form['coefficients']
        check(len(c)==13 and all(type(v) is int for v in c),'Malformed integer linear form')
        result.append(tuple(c))
    return result


def implication(d, forms, target):
    check(d['target']==list(target),'Implication target differs')
    result=[F(0)]*13
    for t in d['terms']:
        c=F(t['multiplier']);i=t['form']
        check(c>=0 and type(i)is int and 0<=i<len(forms),'Invalid implication multiplier/index')
        for k,v in enumerate(forms[i]): result[k]+=c*v
    check(result==list(target),'False rational linear implication')


def verify_leaf(path):
    raw=path.read_bytes();d=json.loads(raw)
    check(d['status']=='exact','Leaf is not marked exact')
    forms=form_values(d['forms']);check(forms[:38]==BASE,'Leaf base assumptions differ')
    lhs=[F(0)]*91;alpha=F(0);witnesses=[]
    for e in d['endpoints']:
        a=F(e['alpha']);check(a>=0,'Negative witness coefficient');alpha+=a
        m,j=e['mask'],e['partial'];r=endpoint(m,j)
        check(r==tuple(map(F,e['margin_coefficients'])),'Endpoint formula mismatch')
        f=tuple(m>>i&1 for i in range(N))
        check(tuple(1-2*x for x in f)in forms,'Missing lower endpoint feasibility')
        check(tuple(2*x+2*int(i==j)-1 for i,x in enumerate(f))in forms,'Missing upper endpoint feasibility')
        add(lhs,r,a)
        if a: witnesses.append((m,j,str(a)))
    check(alpha==1,'Witness coefficients do not sum to one')
    rhs=[F(0)]*91
    for t in d['nonnegative_terms']:
        a=F(t['multiplier']);check(a>=0,'Negative generator multiplier')
        kind=t['kind']
        if kind=='linear_product':
            i,j=t['indices'];check(type(i)is int and type(j)is int and 0<=i<len(forms) and 0<=j<len(forms),'Invalid product index')
            poly=product(forms[i],forms[j])
        elif kind=='square':
            c=tuple(map(F,t['linear_coefficients']));check(len(c)==13,'Malformed square')
            poly=product(c,c)
        elif kind=='density': poly=DENSITY
        else: raise ValueError('Unknown generator kind')
        check(poly==tuple(map(F,t['coefficients'])),'Generator coefficients differ')
        add(rhs,poly,a)
    check(lhs==rhs,'False quadratic identity')
    return forms,{'path':path.name,'sha256':hashlib.sha256(raw).hexdigest(),'witnesses':witnesses,'quadratic_equations':91}


def signatures(extra):
    return [(tuple(x['coefficients']),bool(x.get('strict'))) for x in extra]


def append_signature(existing,c,strict):
    result=list(existing)
    for i,(old,s) in enumerate(result):
        if old==c: result[i]=(old,s or strict);return result
    return result+[(c,strict)]


def cell_root_signatures(cell):
    check(type(cell)is int and 0<=cell<32,'Invalid outer complement cell')
    pairs=[(0,1),(0,4),(1,2),(2,3),(3,4)]
    expected=[]
    for k,pair in enumerate(pairs):
        if not(cell>>(4-k)&1):
            form=tuple(11-50*int(i in pair)for i in range(N))
        else:
            crown={j for j in range(5,N)if all((i,j)not in EDGE_LIST for i in pair)}
            support=set(pair)|crown
            form=tuple(1-2*int(i in support)for i in range(N))
        expected.append((form,False))
    return expected


def audit(directory,destination,subtree_source=None):
    raw=(directory/'cover-tree.json').read_bytes();tree=json.loads(raw)
    destination.mkdir(exist_ok=True)
    (destination/'cover-tree.snapshot.json').write_bytes(raw)
    check(form_values(tree['base_forms'])==BASE,'Tree base differs from exact graph')
    check(set(tree['base_strict_indices'])==STRICT,'Strict base hypotheses differ')
    expected=cell_root_signatures(tree['cell'])
    provenance=None
    if subtree_source is not None:
        provenance=json.loads(subtree_source.read_bytes())
        source_raw=(subtree_source.parent/'source-cover-tree.snapshot.json').read_bytes()
        check(hashlib.sha256(source_raw).hexdigest()==provenance['source_tree_sha256'],'Source snapshot digest differs')
        source=json.loads(source_raw)
        check(form_values(source['base_forms'])==BASE and set(source['base_strict_indices'])==STRICT,'Source base differs')
        check(tree['cell']==0 and source['cell']==0 and provenance['source_node']==2 and provenance['source_parent']==0,'Unexpected subtree scope')
        source_root=source['nodes'][0];source_node=source['nodes'][2]
        check(source_root['parent']is None and signatures(source_root['extra_forms'])==expected,'Source cell0 root differs')
        check(source_root['status']=='split' and source_root['negative']==2,'Subtree is not the first negative branch')
        split=tuple(source_root['split']['coefficients'])
        check(len(split)==13 and all(x in[-1,1]for x in split),'Malformed parent split')
        expected=append_signature(expected,tuple(-x for x in split),True)
        check(source_node['parent']==0 and source_node['status']=='pending','Source node was not pending')
        check(signatures(source_node['extra_forms'])==expected,'Subtree drops strict branch assumption')
        check(provenance['source_node_state']==source_node and provenance['parent_split']==source_root['split'],'Provenance differs from source')
        check(tree.get('source_subtree')==provenance,'Subtree provenance header differs')
    nodes=tree['nodes'];check(nodes[0]['parent']is None and signatures(nodes[0]['extra_forms'])==expected,'Wrong cover root context')
    seen=set();counts={};leaves=[];pending=[]
    def visit(nid):
        check(type(nid)is int and 0<=nid<len(nodes) and nid not in seen,'Invalid/cyclic/shared node')
        seen.add(nid);n=nodes[nid];check(n['id']==nid,'Node ID mismatch')
        status=n['status'];counts[status]=counts.get(status,0)+1
        forms=BASE+form_values(n['extra_forms'])
        if status=='split':
            f=tuple(n['split']['coefficients']);check(len(f)==13 and all(x in[-1,1]for x in f),'Unexpected split form')
            sig=signatures(n['extra_forms'])
            for key,c,strict in [('nonnegative',f,False),('negative',tuple(-x for x in f),True)]:
                child=nodes[n[key]];check(child['parent']==nid,'Child parent mismatch')
                check(signatures(child['extra_forms'])==append_signature(sig,c,strict),'Nonexhaustive branch/context mismatch')
                visit(n[key])
        elif status=='certificate':
            path=directory/n['certificate'];check(path.parent==directory and path.suffix=='.json' and path.name.startswith(('leaf-','graft2-leaf-')),'Bad leaf path')
            required,receipt=verify_leaf(path);known=set(forms)
            for item in n.get('implied_forms',[]):
                target=tuple(item['form']['coefficients']);implication(item['identity'],forms,target);known.add(target)
            check(all(f in known for f in required),'Leaf silently adds hypotheses')
            receipt['node']=nid;leaves.append(receipt)
        elif status=='linear_contradiction':
            d=n['contradiction']
            if d['kind']=='negative_total': implication(d['identity'],forms,(-1,)*13)
            else:
                check(d['kind']=='strict_positive_zero','Unknown contradiction')
                strict=STRICT|{38+i for i,f in enumerate(n['extra_forms'])if f.get('strict')}
                check(set(d['strict_indices'])==strict,'Strict closure indices differ')
                total=[F(0)]*13;positive=F(0)
                for term in d['terms']:
                    a=F(term['multiplier']);i=term['form'];check(a>=0,'Negative Farkas multiplier')
                    if i=='total': c=(1,)*13
                    else:
                        check(type(i)is int and 0<=i<len(forms),'Invalid Farkas index');c=forms[i]
                        if i in strict:positive+=a
                    for k,v in enumerate(c):total[k]+=a*v
                check(positive==1 and total==[0]*13,'Invalid strict-zero contradiction')
        elif status=='pending':pending.append(nid)
        else:raise ValueError('Unknown node status')
    visit(0)
    check(seen==set(range(len(nodes))),'Unreachable nodes')
    check(len(set(tree['pending']))==len(tree['pending']) and set(tree['pending'])==set(pending),'Pending queue mismatch')
    check(tree['complete']==(not pending),'Premature complete flag')
    check(tree['counts']==counts,'Stored tree counts differ')
    w=[F(x,500)for x in [40,54,54,40,70,35,35,32,35,35,40,11,19]]
    nid=0;route=[]
    while nodes[nid]['status']=='split':
        n=nodes[nid];value=sum(F(a)*b for a,b in zip(n['split']['coefficients'],w))
        route.append({'node':nid,'value':str(value),'branch':'nonnegative'if value>=0 else'negative'})
        nid=n['nonnegative']if value>=0 else n['negative']
    report={'audited_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'EXACT_SNAPSHOT_AUDIT_PASSED',
            'scope':('Reserved node2 subtree only'if provenance else f'Cell{tree["cell"]} tree snapshot only')+'; every pending node remains unproved. Lean compilation is an additional gate.',
            'outer_cell':tree['cell'],
            'tree_sha256':hashlib.sha256(raw).hexdigest(),'nodes':len(nodes),'counts':counts,'complete':not pending,
            'pending_nodes':sorted(pending),'leaf_receipts':leaves,'independent_endpoint_formula':'Expanded directly from vertex weight vectors and undirected edges',
            'rational_obstruction_route':route,'rational_obstruction_terminal':{'id':nid,'status':nodes[nid]['status']},
            'full_h2_verified':False}
    if provenance is not None:
        report['subtree_source']={'source_tree_sha256':provenance['source_tree_sha256'],'source_node':2,'strict_branch_preserved':True}
    (destination/'REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items()if k not in['leaf_receipts','rational_obstruction_route']}),flush=True)


if __name__=='__main__':
    audit(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve()if len(sys.argv)>3 else None)
