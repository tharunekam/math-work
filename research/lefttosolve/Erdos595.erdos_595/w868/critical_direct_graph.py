"""Derive a graph colorability result from the leaf theorem for one direct RUP core.

The leaf rows and candidate escapes/colorings are untrusted hints. Lean checks
each degree, clique or coloring justification against the exact literal list
that the kernel-certified no_assignment theorem requires.
"""
import argparse
import json
from pathlib import Path
import re


def vector(values):
    return ','.join(str(v) for v in values)


def lean_clause(row):
    return '['+','.join(f'({abs(v)-1},{str(v>0).lower()})' for v in row)+']'


def generate(data,module,name):
    shape=re.fullmatch(r'n(\d+)-((?:\d+x\d+-){3}\d+x\d+)',data['case'])
    partial=re.fullmatch(r'n10-partial-([1-6]{4})',data['case'])
    if not shape and not partial:
        raise ValueError('a structured four-class profile is required')
    n=10 if partial else int(shape[1])
    groups=[(int(c),1) for c in partial[1]] if partial else [tuple(map(int,word.split('x'))) for word in shape[2].split('-')]
    cls=data['classes']
    marked=set(data['representatives'])
    if [len(c) for c in cls] != [s for s,_ in groups]:
        raise ValueError('class sizes do not match the registered profile')
    tags={v:i for i,c in enumerate(cls) for v in c}
    if [v for c in cls for v in c]!=list(range(1,n)):
        raise ValueError('classes are not consecutive in encoder order')
    if any((v in marked) != (j<b) for c,(_,b) in zip(cls,groups) for j,v in enumerate(c)):
        raise ValueError('marked vertices do not match the profile ordering')
    d=len(marked)
    use_budget=any('not_independent' in row or 'independent_complement_budget' in row for row in data['leaves'])
    use_degree=use_budget or any('degree_vertex' in row for row in data['leaves'])
    def absent(x,y):
        if x==0 or y==0:
            return max(x,y) not in marked
        return tags[x]==tags[y]
    def edge(x,y):
        lo,hi=sorted((x,y))
        return lo*(2*n-lo-1)//2+hi-lo
    has_independent=any('not_independent' in row for row in data['leaves'])
    source=['import W868Draft.'+('DirectBudgetLeaves' if use_budget else 'DirectDegreeLeaf'),
            *(['import W868Draft.WeightedGraphLeaf'] if has_independent else []),f'import {module}',
            'import Mathlib.Data.Fin.VecNotation','',f'namespace {name}','',
            'open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles W868.GraphLeaves Std.Sat','',
            f'def profile : Profile := (({vector(s for s,_ in groups)}),({vector(b for _,b in groups)}))','',
            f'/- Direct edge-variable CNF SHA-256 {data["dimacs_sha256"]}.',
            f'RUP SHA-256 {data["proof_sha256"]}; {data["rup_steps"]} additions. -/',
            'set_option maxHeartbeats 4800000 in','set_option maxRecDepth 16000 in',
            f'theorem colorable (G : SimpleGraph (Fin {n})) (free : G.CliqueFree 4)',
            f'    (numbering : ∀ (x y : Fin {n}) b, prescribed profile x y = some b → (G.Adj x y ↔ b=true))',
            *(['    (cap : Nat.card G.edgeSet ≤ 28)'] if use_budget else []),
            *( [f'    (degree : ∀ x : Fin {n}, {d} ≤ Nat.card (G.neighborSet x)) : G.Colorable 4 := by'] if use_degree else ['    : G.Colorable 4 := by']),
            '  classical','  by_contra hard', f'  have support : Supported {n} := by simp [Supported]',
            f'  let a := edgeValue G','  have agrees : ∀ k ∈ allVariables '+str(n)+', a k = edgeValue G k := fun _ _ => rfl',
            '  apply no_assignment a']
    prior=-1
    for r in data['leaves']:
        index=r['index']
        if index<=prior: raise ValueError('leaf IDs must increase')
        prior=index
        clause=lean_clause(r['literals'])
        if 'degree_vertex' in r:
            v=r['degree_vertex']
            escapes=[u for u in range(n) if u!=v and not absent(u,v) and edge(u,v) not in r['literals']]
            if len(escapes)>=d: raise ValueError(f'row {index} does not force a present incident edge')
            finset='({'+vector(escapes)+'} : Finset (Fin '+str(n)+'))' if escapes else '(∅ : Finset (Fin '+str(n)+'))'
            source.extend([f'  · exact degree_leaf support G profile numbering a agrees {d} {v} (degree {v})',
                           f'      {clause} {finset} (by decide) (by decide)'])
        elif 'not_clique' in r:
            source.append(f'  · exact clique_leaf support G profile numbering free a agrees {clause} ![{vector(r["not_clique"])}] (by decide)')
        elif 'four_coloring' in r:
            source.append(f'  · exact colour_leaf support G profile numbering hard a agrees {clause} ![{vector(r["four_coloring"])}] (by decide)')
        elif 'not_independent' in r:
            S='{'+vector(r['not_independent'])+'}'
            source += [f'  · exact weighted_independence_leaf support G profile numbering free cap hard {d} degree',
                       f'      {clause} {S} (by decide) (by decide)']
        elif 'independent_complement_budget' in r:
            S='{'+vector(r['independent_complement_budget'])+'}' if r['independent_complement_budget'] else '∅'
            pairs='{'+','.join(f'({x},{y})' for x,y in r['residual_edges'])+'}'
            source += [f'  · exact residual_leaf support G profile numbering a agrees {d} cap degree',
                       f'      {clause} {S} {pairs} (by decide) (by decide) (by decide)']
        else:
            raise ValueError(f'unsupported original row {index}')
    result='\n'.join(source+['',f'end {name}','',f'#print axioms {name}.colorable',''])
    if partial:
        if use_degree:
            raise ValueError('partial case requires unsupplied vertex degree hypotheses')
        result=result.replace('import W868Draft.DirectDegreeLeaf',
                              'import W868Draft.GraphMaskLeaves\nimport W868Draft.TenWeakProfiles')
        result=result.replace('W868.GraphLeaves Std.Sat','W868.GraphMaskLeaves Std.Sat')
        result=result.replace('prescribed profile x y','weakMask profile.1 x y')
        result=result.replace('clique_leaf support G profile','clique_mask_leaf support G (fun x y => weakMask profile.1 x y)')
        result=result.replace('colour_leaf support G profile','colour_mask_leaf support G (fun x y => weakMask profile.1 x y)')
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('leaves',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--module',required=True)
    p.add_argument('--namespace',required=True)
    a=p.parse_args()
    if any(not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*',s) for s in (a.module,a.namespace)):
        p.error('invalid Lean namespace or module')
    a.output.write_text(generate(json.loads(a.leaves.read_text()),a.module,a.namespace))
