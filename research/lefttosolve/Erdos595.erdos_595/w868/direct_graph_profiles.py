"""Find graph-native clausal certificates for normalized critical graph profiles.

Every row is an ordinary disjunction of edge tests. The recorded witness determines
which graph hypothesis entails it. PySAT is used only to search for missing rows.
"""
import argparse
import gzip
import hashlib
import json
import time
from collections import Counter
from itertools import combinations
from pathlib import Path


def problem(name):
    tokens = name.split('-')
    n = int(tokens[0][1:]); groups = [tuple(map(int, token.split('x'))) for token in tokens[1:]]
    if not (len(groups) == 4 and all(1 <= t <= s for s,t in groups) and 1 + sum(s for s,_ in groups) == n):
        raise ValueError(name)
    parts, reps, offset = [], [], 1
    for s,t in groups:
        parts.append(tuple(range(offset,offset+s)));reps.extend(range(offset,offset+t));offset+=s
    pairs = list(combinations(range(n),2)); num = {edge:k+1 for k,edge in enumerate(pairs)}
    fixed = {(0,v): v in reps for v in range(1,n)}
    for part in parts:
        fixed.update((e,False) for e in combinations(part,2))
    return n,parts,reps,pairs,num,fixed


def find_colorings(adjacencies, maximum):
    n=len(adjacencies); col=[-1]*n; solutions=[]
    def dfs(used):
        best=None
        for i,neighbors in enumerate(adjacencies):
            if col[i]>=0:continue
            blocked={col[j] for j in neighbors}
            avail=[c for c in range(min(used+1,4)) if c not in blocked]
            if not avail:return
            rank=(len(avail), -len(neighbors), i)
            if best is None or rank < best[0]:best=rank,avail
        if best is None:
            solutions.append(''.join(map(str,col)));return
        vertex=best[0][2]
        for value in best[1]:
            col[vertex]=value;dfs(max(used,value+1));col[vertex]=-1
            if len(solutions)>=maximum:break
    dfs(0)
    return solutions


def generate(name, maps, limit, include_independence, canonical=False, wide_budget=False, checkpoint=None):
    from pysat.solvers import Solver
    n,parts,reps,pairs,num,fixed=problem(name); d=len(reps)
    rows={}; free=[e for e in pairs if e not in fixed]
    def store(clause,reason):
        key=tuple(clause)
        if key in rows:return False
        rows[key]=reason;return True
    def map_clause(word):
        if any(val and word[i]==word[j] for (i,j),val in fixed.items()):return None
        return tuple(num[i,j] for i,j in free if word[i]==word[j])
    for v in range(n):
        degree=sum(val for e,val in fixed.items() if v in e)
        terms=[e for e in free if v in e]; need=d-degree
        if need<=0:continue
        for chosen in combinations(terms,max(0,len(terms)-need+1)):
            store([num[e] for e in chosen],{'degree_vertex':v,'free_neighbors':[e[1] if e[0]==v else e[0] for e in chosen]})
    for q in combinations(range(n),4):
        el=list(combinations(q,2))
        if any(fixed.get(e) is False for e in el):continue
        store([-num[e] for e in el if e not in fixed],{'not_clique':q})
    if include_independence:
        for q in combinations(range(n),(20+d-1)//d):
            el=list(combinations(q,2))
            if any(fixed.get(e) is True for e in el):continue
            store([num[e] for e in el if e not in fixed],{'not_independent':q})
    for word in maps:
        row=map_clause(word)
        if row is not None:store(row,{'four_coloring':word})
    key=[name,include_independence,canonical,wide_budget]
    if checkpoint and checkpoint.exists():
        old=json.loads(checkpoint.read_text())
        if old['options']!=key:raise ValueError('incompatible checkpoint')
        for clause,witness in old['rows']:store(clause,witness)
    def snapshot():
        if checkpoint:
            data={'options':key, 'rows':list(rows.items())}
            temporary=checkpoint.with_suffix('.pending');temporary.write_text(json.dumps(data,separators=(',',':')));temporary.replace(checkpoint)
    # A fixed independent class S meets at least d|S| edges, all outside G-S.
    # Use the empty set as well, giving the ordinary global 28-edge cut.
    cuts=[(),*parts];rounds=0;start=time.monotonic()
    # Compare only vertices carrying the same color and neighborhood tag.
    # A lex-max graph labelling satisfies every such ordered row comparison.
    swaps=[(i,j) for part in parts for i,j in combinations(part,2) if (i in reps)==(j in reps)]
    def lex_cuts(positive):
        for i,j in swaps:
            prefix=[]; guard=[]
            for k in range(n):
                if k in (i,j):continue
                a=tuple(sorted((i,k)));b=tuple(sorted((j,k)))
                if a in fixed:
                    assert a in fixed and b in fixed and fixed[a]==fixed[b]
                    continue
                x,y=num[a],num[b];left=x in positive;right=y in positive
                if left!=right:
                    if right:
                        yield (*guard,x,-y), {'canonical_rows':{'left':i,'right':j,'pivot':k,'prefix':prefix}}
                    break
                prefix.append([k,int(left)])
                guard.append(-y if left else x)
    with Solver(name='cadical195',bootstrap_with=rows) as sol:
        while sol.solve():
            rounds+=1
            if rounds%500==0:snapshot()
            if time.monotonic()-start > limit:
                snapshot();raise TimeoutError(f'{name}: {rounds} models, {len(rows)} rows')
            positive={x for x in sol.get_model() if x>0}
            if canonical:
                learned=False
                for clause,reason in lex_cuts(positive):
                    if store(clause,reason):sol.add_clause(clause);learned=True
                if learned:continue
            adj=[set() for _ in range(n)];present=[]
            for i,j in pairs:
                if fixed.get((i,j),num[i,j] in positive):
                    adj[i].add(j);adj[j].add(i);present.append((i,j))
            words=find_colorings(adj,16)
            if words:
                for word in words:
                    row=map_clause(word)
                    assert row is not None and all(x not in positive for x in row)
                    if store(row,{'four_coloring':word}):sol.add_clause(row)
                continue
            fixedyes={e for e in present if fixed.get(e) is True}; choices=[]
            for S in cuts:
                residual=[e for e in present if not any(v in S for v in e)]
                bound=28-d*len(S)
                if len(residual)<=bound:continue
                trivial=[e for e in residual if e in fixedyes];terms=[e for e in residual if e not in fixedyes]
                k=bound+1-len(trivial)
                choices.append((k,tuple(S),terms[:k],trivial))
            if not choices:raise AssertionError((name,present))
            ranked=[]
            for _,cut,terms,trivial in choices:
                ranked.append((tuple(-num[e] for e in terms), {'independent_complement_budget':cut,'residual_edges':terms+trivial}))
            if wide_budget:
                for size in range(4, max(2,min(6,n//2))+1):
                    for cut in combinations(range(n),size):
                        internal=list(combinations(cut,2))
                        if any(v in adj[u] for u,v in internal):continue
                        outside=[e for e in present if e[0] not in cut and e[1] not in cut]
                        limit_edges=28-d*size
                        if len(outside)<=limit_edges:continue
                        trivial=[e for e in outside if e in fixedyes]
                        terms=[e for e in outside if e not in fixedyes][:max(0,limit_edges+1-len(trivial))]
                        guard=[num[e] for e in internal if e not in fixed]
                        row=tuple(guard+[-num[e] for e in terms])
                        if not guard:
                            witness={'independent_complement_budget':cut,'residual_edges':terms+trivial}
                        else:
                            witness={'conditional_complement_budget':cut,'residual_edges':terms+trivial}
                        ranked.append((row,witness))
            ranked.sort(key=lambda pair:len(pair[0]));added=0
            for row,witness in ranked:
                if store(row,witness):
                    sol.add_clause(row);added+=1
                if added >= (10 if wide_budget else 1):break
            assert added
    return rows,parts,reps,n,rounds


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name');parser.add_argument('outdir',type=Path)
    parser.add_argument('--maps',type=Path,default=Path(__file__).with_name('critical-lower-maps.json.gz'))
    parser.add_argument('--limit',type=float,default=90)
    parser.add_argument('--no-independence',action='store_true')
    parser.add_argument('--canonical',action='store_true')
    parser.add_argument('--wide-budget',action='store_true')
    parser.add_argument('--checkpoint',type=Path)
    args=parser.parse_args();args.outdir.mkdir(exist_ok=True,parents=True)
    with gzip.open(args.maps,'rt') as f:maps=json.load(f)[args.name]
    rows,classes,reps,n,rounds=generate(args.name,maps,args.limit,not args.no_independence,args.canonical,args.wide_budget,args.checkpoint)
    variables=n*(n-1)//2
    data=(f'p cnf {variables} {len(rows)}\n'+''.join(' '.join(map(str,(*c,0)))+'\n' for c in rows)).encode()
    p=args.outdir/args.name;p.with_suffix('.cnf').write_bytes(data)
    meta={'case':args.name,'classes':classes,'representatives':reps,'minimum_degree':len(reps),'variables':variables,'dimacs_sha256':hashlib.sha256(data).hexdigest(), 'rounds':rounds,'rows':[{'literals':c,**w} for c,w in rows.items()]}
    p.with_suffix('.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
    print(args.name,len(rows),'clauses',rounds,'models',dict(Counter(next(iter(w)) for w in rows.values())),flush=True)


if __name__=='__main__':
    main()
