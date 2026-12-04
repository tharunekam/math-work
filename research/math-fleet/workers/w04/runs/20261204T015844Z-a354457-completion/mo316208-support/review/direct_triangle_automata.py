"""Exact C181 direct-pole CP-SAT constraints using physical triangle choices and finite-state sums."""
import argparse,gzip,hashlib,json
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
from paired_audit import acyclic,context
from direct_geometry import doubled_terms
from triangle_direct import ordered_groups

HERE=Path(__file__).resolve().parent
DEFAULT=HERE/'C181-direct-triangle-automata.json.gz'

def per_pole(p,W,fixed,ids):
    L=lcm(*(w.denominator for w in W.values()));radius=defaultdict(list)
    for e in W:
        a,b=e;key=abs(a-b) if min(e)>=0 else -2*min(e);radius[key].append(e)
    cols=[]
    for _,edges in sorted(radius.items()):
        edges.sort();options=[]
        for k in range(len(edges)+1):
            for es in combinations(edges,k):
                if acyclic(fixed+list(es)):
                    mask=sum(1<<edges.index(e) for e in es);v=int(sum(W[e] for e in es)*L);options.append((mask,v))
        vals=sorted({v for mask,v in options});g=gcd(*vals)
        cols.append((options,vals,g,edges))
    cols=ordered_groups(cols);n=len(cols);G=[0]*(n+1);low=[0]*(n+1);high=[0]*(n+1)
    for i in reversed(range(n)):
        opts,vals,g,es=cols[i];G[i]=gcd(g,G[i+1]);low[i]=low[i+1]+min(vals);high[i]=high[i+1]+max(vals)
    possible=[{0}]
    for i,(_,vals,g,es) in enumerate(cols):
        possible.append({y for x in possible[-1] for v in vals if -high[i+1]<=(y:=x+v)<=-low[i+1] and(not G[i+1] or y%G[i+1]==0)})
    assert possible[-1]=={0}
    states=[None]*(n+1);states[-1]={0};trans=[None]*n;groups=[None]*n
    for i in reversed(range(n)):
        opts,vals,g,es=cols[i]
        tx=[(z-v,v//g,z) for z in sorted(states[i+1]) for v in vals if z-v in possible[i]];assert tx and len(set(tx))==len(tx)
        states[i]={x for x,sg,z in tx};labels={sg for x,sg,z in tx};trans[i]=tx
        groups[i]={'edges':[ids[e] for e in es],'unit':g,'patterns':[[mask,v//g] for mask,v in opts if v//g in labels]}
        assert len(es)<=6 and all(v%g==0 for m,v in opts)
    assert states[0]=={0}
    labels=[];offset=0
    for ss in states:
        labels.append({v:offset+j for j,v in enumerate(sorted(ss))});offset+=len(ss)
    steps=[[labels[i][x],symbol,labels[i+1][z]] for i,tx in enumerate(trans) for x,symbol,z in tx]
    assert len({(src,symbol) for src,symbol,dst in steps})==len(steps)
    return {'pole':p,'scale':L,'groups':groups,'start':0,'end':labels[-1][0],'transitions':steps,'states':offset}

def make():
    E=list(map(tuple,json.loads((HERE/'C181-direct-triangle-pool.json').read_bytes())));assert E==sorted(E)
    ids={e:i for i,e in enumerate(E)};pre,tail,*_=context();tables=defaultdict(dict)
    for e in E:
        for p,w in doubled_terms(e):tables[p][e]=w
    profiles=[per_pole(p,W,pre+tail,ids) for p,W in sorted(tables.items())]
    use=Counter(i for row in profiles for g in row['groups'] for i in g['edges'])
    assert all(use[i]==len(doubled_terms(e)) for i,e in enumerate(E))
    return {'version':1,'domain':'C181, fixed translated seed+F82/R87, mandatory odd F, source143, mobile sink, optional even lows through38, acyclic','edges':E,'poles':profiles}

def load(path=DEFAULT):
    return json.loads(gzip.decompress(Path(path).read_bytes()))

def accepts(profile,selected):
    edges=list(map(tuple,profile['edges']));lookup={e:i for i,e in enumerate(edges)}
    if not selected<=lookup.keys():return False
    chose={lookup[e] for e in selected}
    for pole in profile['poles']:
        transition={(x,k):y for x,k,y in pole['transitions']};state=pole['start']
        for g in pole['groups']:
            mask=sum((index in chose)<<j for j,index in enumerate(g['edges']))
            symbol=dict(g['patterns']).get(mask)
            if symbol is None or (state,symbol) not in transition:return False
            state=transition[state,symbol]
        if state!=pole['end']:return False
    return True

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

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=DEFAULT);arg=ap.parse_args();profile=make()
    blob=gzip.compress(json.dumps(profile,separators=(',',':')).encode(),compresslevel=6,mtime=0);arg.output.write_bytes(blob)
    prof=load(arg.output);q=json.loads((HERE.parent/'search/C181-direct-long.incumbent.json').read_bytes());sample=set(map(tuple,q['direct_edges']))
    assert accepts(prof,sample) and accepts(prof,set()) and not accepts(prof,{next(iter(sample))})
    poles=prof['poles'];meta={'sha256':hashlib.sha256(blob).hexdigest(),'size':len(blob),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
       'optional_edges':len(prof['edges']),'poles':len(poles),'group_tables':sum(len(x['groups']) for x in poles),
       'triangle_patterns':sum(len(g['patterns']) for x in poles for g in x['groups']),'states':sum(x['states'] for x in poles),
       'transitions':sum(len(x['transitions']) for x in poles),'max_transitions_one_pole':max(len(x['transitions']) for x in poles),
       'maximum_group_flags':max(len(g['edges']) for x in poles for g in x['groups']),
       'checks':{'actual_direct_incumbent_score':q['score'],'incumbent_accepted':True,'all_zero_accepted':True,'isolated_nonzero_edge_rejected':True,
                 'all_HH_incidences_once_all_longs_twice':True},
       'scope':'Automata enforce exact rational residue at each pole and preserve every literal local assignment in some rational-zero sum at that pole. Global degree, primary, q, endpoints and acyclicity remain with caller.'}
    (HERE/'C181-direct-triangle-automata-summary.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta))
if __name__=='__main__':main()
