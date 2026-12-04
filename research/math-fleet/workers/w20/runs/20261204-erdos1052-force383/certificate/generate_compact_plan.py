"""Emit ordinary preorder certificates that skip all branch-node leaf bounds.

Only the existing tree reconstruction and child ordering are reused. Python
proposes opcodes; Lean must independently compute each chosen leaf predicate
or the complete child list. No numerical result is installed as a theorem.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path

from generate_subtrees import HERE, MATH, Tree, composite, divisors, state_literal


S = 2**80
B = 2**200
SCAN = 2**50


def ceildiv(x, y):
    assert x >= 0 and y > 0
    return (x + y - 1) // y


@lru_cache(maxsize=200000)
def floor(d, N):
    # Same fuel and threshold as CertificateEngine.dyadicIndex.
    a = 1
    for _ in range(100):
        r = d * 2**a - 1
        if not (r < N or (r < SCAN and composite(r))):
            break
        a += 1
    return d * 2**a - 1


@lru_cache(maxsize=200000)
def rounded_charge(r):
    k = 1
    for _ in range(40):
        g = 2 * k * r - 1
        if not (g < SCAN and composite(g)):
            break
        k += 1
    g = 2 * k * r - 1
    assert r > 1 and g > 1
    return ceildiv(S * (r + 1) * (g + 1), r * (g - 1))


@lru_cache(maxsize=200000)
def rounded_pure(N):
    out = S
    for a in (2, 3, 5, 7, 13, 17, 19, 31):
        r = 2**a - 1
        if N <= r:
            out = ceildiv(out * rounded_charge(r), S)
    return ceildiv(out * ceildiv(S * 2**59, 2**59 - 1), S)


def cost_tokens(d, ps):
    result = []
    for q in ps:
        if 1 < q and d % q == 0:
            result.append(q)
            d //= q
    assert d == 1
    return result


def checked_greedy(state):
    from math import prod
    from fractions import Fraction
    ps, v, N = state
    ds = sorted(set(divisors(ps)))
    keys = sorted(set(ps))
    m = Counter(ps)
    prices = {d: rounded_charge(floor(d, N)) for d in ds if d > 1}
    weights = {q: prices[q] - S for q in keys}
    rows = [(d, cost_tokens(d, ps)) for d in ds if d > 1]
    for d, factors in rows:
        deficit = prices[d] - S - sum(weights[q] for q in factors)
        if deficit > 0:
            used = Counter(factors)
            q = min(used, key=lambda q: (Fraction(m[q], used[q]), -weights[q], q))
            weights[q] += ceildiv(deficit, used[q])
    assert all(prod(factors) == d and prices[d] <= S + sum(weights[q] for q in factors)
               for d, factors in rows)
    value = S
    for q in ps:  # Actual Lean state-token order, including duplicates.
        value = ceildiv(value * (S + weights[q]), S)
    value = ceildiv(value * rounded_pure(N), S)
    need_num = 9 * prod(ps) * B * (B - 1)
    need_den = 2**v * (B + 1)**2
    return value * need_den < S * need_num


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reconstruct_plans():
    trees = [Tree('no383', MATH / 'search_no383_v2.result.json.gz',
                  ((3, 3, 3, 3, 31, 47, 127), 27, 414)),
             Tree('with281', MATH / 'search281_cert_v2.result.json.gz',
                  ((3, 3, 3, 31, 127, 281), 28, 681))]
    for tree in trees:
        deployment = json.loads((MATH / 'separable_fallback' /
                                 (tree.name + '-deployment.json')).read_text())
        prior_exceptions = {tuple(x['path']) for x in deployment['greedy_divisor_exceptions']}
        tree.plans = {}
        tree.actual_exceptions = set()
        tree.shape = Counter()

        def visit(path):
            rec = tree.records[path]
            if rec['kind'] == 'pruned':
                if checked_greedy(tree.states[path]):
                    code = [0]
                    tree.shape['separable_leaves'] += 1
                else:
                    code = [1]
                    tree.shape['fast_dp_leaves'] += 1
                    tree.actual_exceptions.add(path)
            else:
                children = tree.ordered_children[path]
                code = [2 + len(children)]
                tree.shape['branch_nodes'] += 1
                if not children:
                    tree.shape['empty_branches'] += 1
                for child in children:
                    code.extend(visit(child))
            assert len(code) == tree.size(path)
            tree.plans[path] = code
            return code

        visit(())
        tree.exception_delta = {'new': sorted(tree.actual_exceptions - prior_exceptions),
                                'removed': sorted(prior_exceptions - tree.actual_exceptions)}
        print(json.dumps({'tree': tree.name, 'nodes': tree.size(()),
                          'shape': tree.shape, 'exception_delta': tree.exception_delta}), flush=True)
    return trees


def op_declarations(tag, ops, chunk=128):
    groups = [ops[i:i + chunk] for i in range(0, len(ops), chunk)]
    if len(groups) == 1:
        return [f'private def p{tag} : List ℕ := [' + ','.join(map(str, ops)) + ']']
    lines = []
    for i, group in enumerate(groups):
        lines.append(f'private def p{tag}c{i} : List ℕ := [' + ','.join(map(str, group)) + ']')
    # A small chunk list is flattened only once at the start of this frontier.
    lines.append(f'private def p{tag} : List ℕ := [' +
                 ','.join(f'p{tag}c{i}' for i in range(len(groups))) + '].flatten')
    return lines


def emit(trees, node_budget):
    suffix = 'Full' if not node_budget else 'Budget' + str(node_budget)
    namespace = 'FleetCertificate.Compact' + suffix
    lines = ['import Mathlib', '',
             '/-! Generated preorder plan. Every chosen cap and branch is a kernel obligation.',
             '    No Python result is a theorem or an axiom. -/', '',
             'open W20CompositeOracle', '', 'namespace ' + namespace, '',
             'private theorem compactPlanRoot (code : List ℕ) (s : State)',
             '    (ok : checkPlan (leafOKSeparable isComposite) (leafOKFast isComposite)',
             '      (children isComposite) code [s] = true) : ¬ Counterexample s :=',
             '  checkPlan_root_sound Counterexample (leafOKSeparable isComposite)',
             '    (leafOKFast isComposite) (children isComposite)',
             '    (leafOKSeparable_sound isComposite (fun _ h => isComposite_sound h))',
             '    (leafOKFast_sound isComposite (fun _ h => isComposite_sound h))',
             '    (children_sound isComposite (fun _ h => isComposite_sound h)) code s ok', '']
    details = []
    for tree in trees:
        if node_budget:
            selected, front, split, postorder = tree.cut('budget', node_budget)
        else:
            selected, front, split, postorder = [()], {()}, set(), [()]
        ids = {p: ('n' if tree.name == 'no383' else 'w') + str(i)
               for i, p in enumerate(selected)}
        initial = 'no383Initial' if tree.name == 'no383' else 'with281Initial'
        for path in selected:
            state = initial if not path else state_literal(tree.states[path])
            lines.append(f'private def s{ids[path]} : State := {state}')
        lines.append('')
        for path in postorder:
            tag = ids[path]
            if path in front:
                lines.extend(op_declarations(tag, tree.plans[path]))
                lines.extend(['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                              f'private theorem v{tag} : checkPlan (leafOKSeparable isComposite)',
                              f'    (leafOKFast isComposite) (children isComposite) p{tag} [s{tag}] = true := by',
                              '  decide +kernel',
                              f'private theorem c{tag} : ¬ Counterexample s{tag} := compactPlanRoot p{tag} s{tag} v{tag}', ''])
            else:
                kids = tree.ordered_children[path]
                literal = '[' + ','.join('s' + ids[q] for q in kids) + ']'
                lines.extend(['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                              f'private theorem v{tag} : children isComposite s{tag} = some {literal} := by',
                              '  decide +kernel', f'private theorem c{tag} : ¬ Counterexample s{tag} := by',
                              '  apply branch_closed_of_children isComposite (fun _ h => isComposite_sound h)',
                              f'    s{tag} {literal} v{tag}', '  intro t ht'])
                if not kids:
                    lines.extend(['  simp at ht', ''])
                elif len(kids) == 1:
                    lines.extend([f'  have same : t = s{ids[kids[0]]} := by simpa using ht',
                                  '  subst t', f'  exact c{ids[kids[0]]}', ''])
                else:
                    lines.extend(['  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht',
                                  '  rcases ht with ' + ' | '.join('rfl' for _ in kids)])
                    lines.extend('  · exact c' + ids[q] for q in kids)
                    lines.append('')
        lines.extend([f'theorem {tree.name}_initial_absent : ¬ Counterexample {initial} := c{ids[()]}', ''])
        details.append({'tree': tree.name, 'search_decompressed_sha256': tree.sha256,
                        'node_count': tree.size(()), 'root_height': tree.height(()),
                        'shape': dict(tree.shape), 'exception_delta_vs_prior_audit': tree.exception_delta,
                        'maximum_opcode': max(tree.plans[()]),
                        'root_opcodes_sha256': sha(bytes(tree.plans[()])),
                        'frontiers':len(front),'external_branch_theorems':len(split),
                        'maximum_frontier_nodes':max(len(tree.plans[p]) for p in front),
                        'exported_theorem':namespace+'.'+tree.name+'_initial_absent'})
    lines.extend(['end ' + namespace, ''])
    data='\n'.join(lines).encode()
    return data, {'status':'GENERATED_NOT_LEAN_CHECKED','proof_status':'NOT_CHECKED',
                  'official_checked':False,'mode':suffix,'node_budget':node_budget,
                  'source_bytes':len(data),'source_sha256':sha(data),'namespace':namespace,
                  'opcode_meaning':{'0':'separable leaf','1':'Fast DP leaf','k+2':'branch with exact computed arity k'},
                  'trees':details}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path,default=HERE/'compact-plans')
    args=parser.parse_args();args.output.mkdir(exist_ok=True)
    trees=reconstruct_plans()
    summary=[]
    for budget in [0,512,1024,1536,2048,4096]:
        source,manifest=emit(trees,budget)
        stem='Compact'+manifest['mode']
        (args.output/(stem+'.lean')).write_bytes(source)
        (args.output/(stem+'.manifest.json')).write_text(json.dumps(manifest,indent=2)+'\n')
        summary.append({k:v for k,v in manifest.items() if k!='trees'} |
                       {'frontiers':sum(t['frontiers'] for t in manifest['trees']),
                        'external_branch_theorems':sum(t['external_branch_theorems'] for t in manifest['trees']),
                        'max_frontier_nodes':max(t['maximum_frontier_nodes'] for t in manifest['trees'])})
    (args.output/'variants.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary))


if __name__=='__main__':
    main()
