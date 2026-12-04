"""Search a disjoint group of C181 mandatory centers for an exact, acyclic upper cap."""
import argparse,gzip,hashlib,json,time
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
from ortools.sat.python import cp_model

ROOT = Path(__file__).resolve().parents[1]

SEED_PATH = ROOT / 'input' / 'caps' / 'bridge-pack-77.jsonl'

PACKET = [(5, 9), (10, 4), (17, -3), (22, -8), (8, 2), (-1, 11), (-4, 14), (-13, 23)]

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def frozen_seed():
    manifest = json.loads((ROOT / 'input' / 'manifest.json').read_text())
    expected = next(row['blob'] for row in manifest['files'] if row['path'] == 'caps/bridge-pack-77.jsonl')
    data = SEED_PATH.read_bytes()
    assert git_blob(data) == expected
    selected = [s for line in data.splitlines() if (s := json.loads(line))['seed'] == 931
                and s['C'] == 77 and s['remaining'] == 9 and s['cycles'] == 0]
    assert len(selected) == 1
    return selected[0], expected

def pole_table(edges):
    coeff = defaultdict(Fraction)
    for a, b in edges:
        if min(a, b) >= 0:
            coeff[Fraction(a + b, 2)] += Fraction(1, 2 * (b - a))
        else:
            assert (a < 0) != (b < 0)
            u, ell, sign = (a, -b, 1) if b < 0 else (b, -a, -1)
            coeff[u + ell] += Fraction(sign, 2 * ell)
            coeff[u - ell] -= Fraction(sign, 2 * ell)
    return {p: q for p, q in coeff.items() if q}
def cycle_sets(edges):
    nxt=dict(edges);assert len(nxt)==len(edges) and len(set(nxt.values()))==len(edges)
    seen=set();result=[]
    for u in nxt:
        if u in seen:continue
        trace={};v=u
        while v in nxt and v not in seen:
            trace[v]=len(trace);seen.add(v);v=nxt[v]
        if v in trace:
            cycle=list(trace)[trace[v]:];result.append([(v,nxt[v]) for v in cycle])
    return result
def input_data(s):
    seed,_=frozen_seed();C=77+s;roof=C+5
    base=[tuple(x+s if x>=0 else x for x in e) for e in seed['edges']]
    bulk=[(C+8*j-a,C+8*j-b) for j in range(100) for a,b in PACKET]
    occupied=bulk+base
    outs=sorted(set(range(roof+1))-{a for a,b in occupied});ins=sorted(set(range(roof+1))-{b for a,b in occupied})
    assert not pole_table(base)
    return C,base,bulk,outs,ins
def prime_powers(value):
    result = []
    prime = 2
    while prime * prime <= value:
        power = 1
        while value % prime == 0:
            power *= prime
            value //= prime
        if power > 1:
            result.append(power)
        prime += 1
    if value > 1:
        result.append(value)
    return result

BRIDGES = {
    'f4': [(4,-2),(7,5),(1,3)],
    'f82': [(82,-52),(160,108),(4,56)],
    'f82r87f9': [(82,-52),(160,108),(4,56),(-46,87),(110,156),(64,18),(9,-2),(12,10),(6,8)],
    'f82r87f8': [(82,-52),(160,108),(4,56),(-46,87),(110,156),(64,18),(8,-2),(11,9),(5,7)],
}

def add_neutrality(model, terms, scale):
    # |sum(w*x)| < 257*scale since there are fewer than 257 signed arcs at a midpoint.
    assert len(terms) < 257 and scale%257
    if sum(abs(w) for flag,w in terms) < 1<<39:
        model.add(sum(flag*w for flag,w in terms) == 0)
        return
    for modulus in [*prime_powers(scale), 257]:
        normalized = [(flag,(w+modulus//2)%modulus-modulus//2) for flag,w in terms]
        normalized = [(flag,w) for flag,w in normalized if w]
        if not normalized:
            continue
        lo = -(-sum(min(w,0) for _,w in normalized)//modulus)
        hi = sum(max(w,0) for _,w in normalized)//modulus
        quotient = model.new_int_var(lo,hi,'')
        model.add(sum(flag*w for flag,w in normalized) == modulus*quotient)
def neutral_group(center,k,forward):
    edges=[(center,-2*k),(center+3*k,center+k),(center-3*k,center-k)]
    return edges if forward else [(b,a) for a,b in edges]

def geometry(float_sink=False,float_source=False):
    width,seed,bulk,initial_out,initial_in=input_data(104)
    prefix=seed+BRIDGES['f82r87f9'][:6]
    fixed=bulk+prefix
    occupied_out={a for a,b in fixed}
    occupied_in={b for a,b in fixed}
    high_out=set(initial_out)-occupied_out
    high_in=set(initial_in)-occupied_in
    low_pool={-2*k for k in range(1,20)}
    low_out=low_pool-occupied_out
    low_in=low_pool-occupied_in
    open_out=high_out|low_out
    open_in=high_in|low_in
    parent={}
    def root(x):
        if x not in parent:parent[x]=x
        if parent[x]!=x:parent[x]=root(parent[x])
        return parent[x]
    for a,b in fixed:
        x,y=root(a),root(b)
        assert x!=y
        parent[x]=y
    reps=sorted({root(v) for v in open_out|open_in})
    numbering={x:i+1 for i,x in enumerate(reps)}
    outs={v:numbering[root(v)] for v in open_out}
    ins={v:numbering[root(v)] for v in open_in}
    assert len(set(outs.values()))==len(outs) and len(set(ins.values()))==len(ins)
    candidates={}
    for center in sorted(high_out|high_in):
        for k in range(1,20):
            if center<3*k:continue
            for forward in (True,False):
                mandatory=forward and k==1
                if mandatory and center%2==0:continue
                edges=neutral_group(center,k,forward)
                if any(a not in outs or b not in ins or (a==131 and not float_sink) or (b==143 and not float_source) for a,b in edges):continue
                if cycle_sets(fixed+edges):continue
                assert not pole_table(edges)
                candidates[center,k,forward]=edges
    return width,prefix,bulk,outs,ins,candidates

DEFAULT=ROOT/'review'/'C181-direct-triangle-automata.json.gz'
def load(path=DEFAULT):
    return json.loads(gzip.decompress(Path(path).read_bytes()))

def attach(model,edge_flags,path=DEFAULT):
    """Attach to an acyclic direct model; edge_flags maps optional physical (a,b) to a BoolVar."""
    profile=load(path);E=list(map(tuple,profile['edges']));domain=set(E)
    # Add zero restrictions for the 206 flags in the earlier 7000-edge pool.
    # A caller may itself omit flags; those are treated as false in local patterns.
    for e,f in edge_flags.items():
        if e not in domain:model.add(f==0)
    for pole in profile['poles']:
        symbols=[]
        for g in pole['groups']:
            literal=[(j,edge_flags[E[r]]) for j,r in enumerate(g['edges']) if E[r] in edge_flags]
            mask_allowed=sum(1<<j for j,v in literal)
            table=[[(mask>>j)&1 for j,v in literal]+[sg] for mask,sg in g['patterns'] if not(mask&~mask_allowed)]
            assert table
            symbol=model.new_int_var(min(row[-1] for row in table),max(row[-1] for row in table),'')
            model.add_allowed_assignments([v for j,v in literal]+[symbol],table);symbols.append(symbol)
        model.add_automaton(symbols,pole['start'],[pole['end']],pole['transitions'])
    return {'poles':len(profile['poles']),'direct_flags_in_pool':len(set(edge_flags)&domain),
            'group_tables':sum(len(x['groups']) for x in profile['poles']),'transitions':sum(len(x['transitions']) for x in profile['poles'])}
def poles(edge):
    a,b=edge
    if min(a,b)>=0:return [(a+b,Fraction(1,b-a))]
    high,low,sign=(a,-b,1)if a>=0 else(b,-a,-1)
    return [(2*(high+low),Fraction(sign,low)),(2*(high-low),Fraction(-sign,low))]

def local_bad(weights,scale,acyclic):
    # At each low label only one incoming and one outgoing long edge may be used.
    # At a fixed midpoint an unordered high pair may take either orientation.
    grouped=defaultdict(list)
    for edge in weights:
        a,b=edge;key=('low',min(a,b))if min(a,b)<0 else ('high',min(a,b),max(a,b));grouped[key].append(edge)
    options=[]
    for key,es in grouped.items():
        variants=[()]+[(e,) for e in es]
        if key[0]=='low':
            variants += [(e,f)for e in es if e[0]>=0 for f in es if f[0]<0 and(not acyclic or e!=f[::-1])]
        elif not acyclic and len(es)==2:variants.append(tuple(es))
        options.append([(v,sum(weights[e] for e in v))for v in variants])
    bad=set()
    for q in prime_powers(scale):
        active=[group for group in options if any(n%q for vs,n in group)]
        prefix=[{0}];residues=[]
        for group in active:
            vals={n%q for _,n in group};residues.append(vals);prefix.append({(x+y)%q for x in prefix[-1]for y in vals})
        suffix={0}
        for i in reversed(range(len(active))):
            group=active[i];possible={n for n in residues[i] if any((-n-x)%q in suffix for x in prefix[i])}
            all_edges={e for vs,n in group for e in vs};viable={e for vs,n in group if n%q in possible for e in vs};bad|=all_edges-viable
            suffix={(x+y)%q for x in suffix for y in residues[i]}
    return bad

def prepare(acyclic):
    width,prefix,bulk,O,I,rows=geometry(True,False);primary={u:t for (u,k,f),t in rows.items()if k==1 and f};hiO={x for x in O if x>=0};hiI={x for x in I if x>=0 and x!=143}
    edges={(a,b)for a in hiO for b in hiI if a!=b}|{(a,b)for a in hiO for b in I if b<0 and b!=-2}|{(a,b)for a in O if a<0 for b in hiI}
    if acyclic:edges={e for e in edges if O[e[0]]!=I[e[1]]}
    tables=defaultdict(dict)
    for e in sorted(edges):
        for s,fr in poles(e):tables[s][e]=fr
    stats=[]
    while True:
        bad=set();normalized={}
        for s,tab in tables.items():
            active={e:v for e,v in tab.items()if e in edges}
            if not active:continue
            scale=lcm(*(v.denominator for v in active.values()));weights={e:int(v*scale)for e,v in active.items()};normalized[s]=(scale,weights);bad|=local_bad(weights,scale,acyclic)
        stats.append(len(bad))
        if not bad:break
        edges-=bad
    return width,prefix,bulk,O,I,primary,sorted(edges),normalized,stats

def run(args):
    C,prefix,bulk,O,I,primary,edges,tables,pruned=prepare(not args.degree_only);byout=defaultdict(list);byin=defaultdict(list);routes=defaultdict(list);model=cp_model.CpModel()
    def insert(a,b,v):byout[a].append(v);byin[b].append(v);routes[O[a],I[b]].append(v)
    centers={u:model.new_bool_var('')for u in primary};model.add_exactly_one(centers.values())
    requested=set(args.centers)
    if not requested or not requested<=centers.keys():raise ValueError(f'Invalid requested centers: {sorted(requested-centers.keys())}')
    model.add(sum(centers[u]for u in requested)==1)
    for u,t in primary.items():
        for a,b in t:insert(a,b,centers[u])
    vars={e:model.new_bool_var('')for e in edges};F=[];R=[];HH=[]
    for e,flag in vars.items():
        a,b=e;insert(a,b,flag)
        (HH if min(e)>=0 else F if a>=0 else R).append(flag)
        if not args.degree_only and a<b and (b,a)in vars:model.add_at_most_one(flag,vars[b,a])
    q=model.new_int_var(0,13,'each_low_direction');model.add(sum(F)==q);model.add(sum(R)==q)
    for s,(scale,ws) in tables.items():
        terms=[(vars[e],w) for e,w in ws.items()];add_neutrality(model,terms,scale)
        if scale%2==0:
            odd=[flag for flag,w in terms if w%2];model.add_bool_xor([*odd,1])
    automata_stats=attach(model,vars)
    out_missing={a:model.new_bool_var('')for a in O};in_missing={b:model.new_bool_var('')for b in I}
    for a,v in out_missing.items():model.add_exactly_one(byout[a]+[v]);routes[O[a],0].append(v)
    for b,v in in_missing.items():model.add_exactly_one(byin[b]+[v]);routes[0,I[b]].append(v)
    model.add(in_missing[143]==1)
    if not args.degree_only:
        nodes=set(O.values())|set(I.values());
        for n in nodes-set(O.values()):routes[n,0].append(1)
        for n in nodes-set(I.values()):routes[0,n].append(1)
        compact=[]
        for (a,b),flags in routes.items():
            v=flags[0]
            if len(flags)>1:v=model.new_bool_var('');model.add(sum(flags)==v)
            compact.append((a,b,v))
        model.add_multiple_circuit(compact)
    highO={a for a in O if a>=0};highI={b for b in I if b>=0};pre_delta=sum(a%2 for a in highO)-sum(b%2 for b in highI)-1;assert pre_delta==0
    odd_long=sum(v for (a,b),v in vars.items()if a>=0 and b<0 and a%2)-sum(v for(a,b),v in vars.items()if a<0 and b>=0 and b%2)
    odd_missing=sum(out_missing[a]for a in highO if a%2)-sum(in_missing[b]for b in highI if b%2)
    model.add(pre_delta-odd_long-odd_missing==4*model.new_int_var(-40,40,''))
    score=model.new_int_var(0,100,'high_slots_filled');model.add(score==sum(HH)+q)
    if args.full:model.add(score==100)
    else:model.maximize(score)
    if args.hint:
        hint=json.loads(args.hint.read_text());center=hint['center']
        if 'direct_edges'in hint:suggested={tuple(e)for e in hint['direct_edges']}
        else:
            suggested={tuple(e)for e in hint['hh_edges']}|{e for u,k,f in hint.get('optional_rows',[])for e in neutral_group(u,k,f)}|{tuple(e)for e in hint.get('joint_edges',[])}|{tuple(e)for e in hint.get('digon_edges',[])}
        assert suggested<=vars.keys(),sorted(suggested-vars.keys())
        fo=sum(b<0 for a,b in suggested);re=sum(a<0 for a,b in suggested);assert fo==re
        for e,v in vars.items():model.add_hint(v,e in suggested)
        for u,v in centers.items():model.add_hint(v,u==center)
        covered=suggested|set(primary[center]);ou={a for a,b in covered};ins={b for a,b in covered}
        for a,v in out_missing.items():model.add_hint(v,a not in ou)
        for b,v in in_missing.items():model.add_hint(v,b not in ins)
        model.add_hint(q,fo);model.add_hint(score,len(suggested)-fo)
    assert not model.validate(),model.validate()
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=args.seconds;solver.parameters.num_search_workers=args.threads;solver.parameters.random_seed=args.seed
    report={'C':C,'allowed_centers':sorted(requested),'automata':automata_stats,'mandatory_centers':len(primary),'high_high':len(HH),'long_forward':len(F),'long_reverse':len(R),'doubled_pole_range':[min(tables),max(tables)],'pole_equations':len(tables),'maximum_common_denominator_bits':max(l.bit_length()for l,_ in tables.values()),'max_terms':max(len(ws)for _,ws in tables.values()),'unviable_pruned_per_pass':pruned,'degree_only':args.degree_only,'full_only':args.full,'source':143,'sink':'floating','max_optional_each_direction':13,'maximum_optional_low':38,'seed':args.seed,'seconds':args.seconds,'threads':args.threads}
    print(report,flush=True)
    class Incumbent(cp_model.CpSolverSolutionCallback):
        def __init__(self):super().__init__();self.best=-1
        def on_solution_callback(self):
            chosen=[e for e,v in vars.items()if self.value(v)];center=next(u for u,v in centers.items()if self.value(v));forward=sum(b<0 for a,b in chosen);assert forward==sum(a<0 for a,b in chosen)
            covered=primary[center]+chosen;achieved=len(chosen)-forward
            if achieved<=self.best:return
            self.best=achieved
            cap=prefix+covered;assert not pole_table(cap)
            cycles=cycle_sets(bulk+cap)
            if not args.degree_only:assert not cycles
            missing_out=sorted(highO-{a for a,b in covered});missing_in=sorted(highI-{b for a,b in covered});assert len(missing_out)==len(missing_in)==101-achieved
            data={'score':achieved,'center':center,'direct_edges':chosen,'forward':forward,'high_high':len(chosen)-2*forward,'missing_out':missing_out,'missing_in':missing_in,'cycle_sizes':[len(c)for c in cycles],'seconds':self.wall_time}
            args.output.with_suffix('.incumbent.json').write_text(json.dumps(data)+'\n');print('score',achieved,'low pairs',forward,'cycles',len(cycles),'u',center,flush=True)
            if achieved==100:
                assert missing_in==[143] and len(missing_out)==1 and missing_out!=missing_in
                path=args.output.parent/('upper-candidate.json' if not cycles else args.output.stem+'.cyclic-degree.json');path.write_text(json.dumps({'C':C,'source':143,'sink':missing_out[0],'edges':cap,'cycles':cycles})+'\n')
    if args.validate_only:
        report['solver_status']='VALIDATED_ONLY';args.output.write_text(json.dumps(report,indent=2)+'\n');return
    callback=Incumbent();st=solver.solve(model,callback);report.update(solver_status=solver.status_name(st),best_score=callback.best,statistics=solver.response_stats());args.output.write_text(json.dumps(report,indent=2)+'\n');print(report['solver_status'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--centers',required=True,nargs='+',type=int)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--seconds',default=1200,type=int)
    p.add_argument('--threads',default=1,type=int)
    p.add_argument('--seed',default=970,type=int)
    p.add_argument('--validate-only',action='store_true')
    p.add_argument('--hint',type=Path)
    args=p.parse_args();args.full=True;args.degree_only=False
    args.output.parent.mkdir(parents=True,exist_ok=True)
    run(args)
