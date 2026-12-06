"""Balance the verified even-progression cases and emit four complete numeric Lean proofs."""
import argparse
import json
from pathlib import Path
from compact_parallel import extent
from render_leaves import source
from render_reduction import BASE,GOAL,MOD,ID,PARENT,build,b,or_term
from render import gitblob

EVENS=list(range(56,84,2))
def data_by_case(tree):
    out=[];i=0
    for p in EVENS:
        assert tree[i]==p,(i,p,tree[i])
        j=extent(tree,i+1);out.append(tree[i+1:j]);i=j
    out.append(tree[i:]);return out

def extra(k):
    return [(v,False) for v in EVENS[:k]]+([(EVENS[k],True)] if k<len(EVENS) else [])
def predicate(k):
    return '('+' ∧ '.join(f'c {i} = {b(c)}' for i,c in extra(k))+')'
def term(k):
    cells=['x'+str(i) for i,_ in extra(k)]
    return '⟨'+', '.join(cells)+'⟩' if len(cells)>1 else cells[0]
def balance(weights):
    order=sorted(range(len(weights)),key=lambda i:-weights[i])
    best=[None,10**20]
    groups=[[] for _ in range(4)];sums=[0]*4
    def fill(n):
        if n==len(order):
            if max(sums)<best[1]:best[:]=[[sorted(g) for g in groups],max(sums)]
            return
        k=order[n];seen=set()
        for j in sorted(range(4),key=sums.__getitem__):
            if sums[j] in seen:continue
            seen.add(sums[j])
            if sums[j]+weights[k]>=best[1]:continue
            groups[j].append(k);sums[j]+=weights[k];fill(n+1);sums[j]-=weights[k];groups[j].pop()
    fill(0)
    return sorted(best[0],key=lambda g:g[0])
def reduction(donor,groups):
    natural=build(donor);header=natural[:natural.index('def H1 : Prop')]
    header=header[:header.index('The four obligations classify')]+'''The four obligations partition the first red site among the even cells 56
through 82, with one further profile when all these cells are blue. Cases of
comparable verified tree size are grouped. Each obligation produces a complete
red triple or blue progression of length fifteen on 218 cells. The endpoint
argument adapts @minimumnz's registered first-red proof. The immediate P110
parent reduction is by @gw2dzs2c2b-oss.
'''+header[header.index('https://'):];s=header
    args=' '.join('e'+str(i) for i,_ in BASE)
    for j,g in enumerate(groups,1):
        s+=f'def H{j} : Prop :=\n  ∀ c : Nat → Bool,\n    '+' → '.join(f'c {i} = {b(c)}' for i,c in BASE)+' →\n    ('+' ∨\n     '.join(predicate(k) for k in g)+') →\n    '+GOAL+'\n\n'
    start=natural.index('theorem main :');end=natural.index('  cases x56 :',start);s+=natural[start:end]
    def conclude(k):
        j=next(j for j,g in enumerate(groups) if k in g)
        g=groups[j];return f'exact h{j+1} c {args} '+or_term(g.index(k),len(g),term(k))
    def loop(k,d):
        if k==len(EVENS):return d+conclude(k)+'\n'
        p=EVENS[k]
        return d+f'cases x{p} : c {p} with\n'+d+'| true => '+conclude(k)+'\n'+d+'| false =>\n'+loop(k+1,d+'  ')
    return s+loop(0,'  ')+f'\nend OMA.{MOD}\n'
def child_solution(j,g):
    name='OMA.solution';a=[f'e{i}' for i,_ in BASE];s=f'theorem {name} : OMA.{MOD}.H{j+1} := by\n  intro c '+' '.join(a)+' hcase\n'
    if len(g)>1:s+='  rcases hcase with '+' | '.join('case'+str(i) for i in range(len(g)))+'\n'
    for i,k in enumerate(g):
        v=f'case{i}' if len(g)>1 else 'hcase';prefix='  · ' if len(g)>1 else '  ';extra_args=['x'+str(t) for t,_ in extra(k)]
        if len(extra_args)>1:
            s+=prefix+f'rcases {v} with ⟨'+', '.join(extra_args)+'⟩\n';prefix='    ' if len(g)>1 else '  '
        else:extra_args=[v]
        s+=prefix+f'exact OMA.W315FirstRed.goal{i} c '+' '.join(a+extra_args)+'\n'
    return s
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('donor',type=Path);p.add_argument('tree',type=Path);p.add_argument('out',type=Path);p.add_argument('--rounds',nargs='+',type=int,required=True);p.add_argument('--fixed-groups',type=Path);a=p.parse_args()
    items=data_by_case(a.tree.read_bytes())
    weights=[len(blob)+4000 for blob in items]
    groups=json.loads(a.fixed_groups.read_text()) if a.fixed_groups else balance(weights)
    assert sorted(k for g in groups for k in g)==list(range(len(items)))
    (a.out/'reductions').mkdir(exist_ok=True,parents=True);(a.out/'proofs').mkdir(exist_ok=True,parents=True)
    (a.out/'groups.json').write_text(json.dumps(groups)+'\n')
    (a.out/'reductions'/(ID+'.lean')).write_text(reduction(a.donor,groups))
    for j,g in enumerate(groups):
        cases=[(BASE+extra(k),items[k]) for k in g]
        s,stats=source(a.donor,j,a.rounds,cases,solution=child_solution(j,g));q=a.out/'proofs'/(ID+f'.H{j+1}.lean');q.write_text(s);print(json.dumps(dict(role=f'H{j+1}',cases=g,bytes=q.stat().st_size,blob=gitblob(q.read_bytes()),terminal_lanes=sum(x['leaves'] for x in stats))),flush=True)
