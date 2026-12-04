"""Generate partitioned Lean root certificates from exact singleton-half DFS programs."""

from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from generate_compact_plan import op_declarations
from generate_subtrees import state_literal

HERE = Path(__file__).resolve().parent
MATH = HERE.parent / 'mathematics'
sys.path.insert(0, str(MATH))
from singleton_half_search import ROOTS, Stats, children, ratio, singleton_half


class LinearTree:
    def __init__(self, label):
        self.label = label
        folder = MATH / 'singleton-half-search'
        row = json.loads((folder / (label + '-pure.json')).read_text())['variants'][0]
        assert row['complete_python_replay'] and row['open_count'] == 0
        self.code = (folder / (label + '-singleton_only.ops')).read_bytes()
        self.digest = hashlib.sha256(self.code).hexdigest()
        assert self.digest == row['preorder_sha256']
        self.states = {}
        self.tails = {}
        self.kids = {}
        self.stats = Stats()
        end = self.read(0, ROOTS[label][1])
        assert end == len(self.code)

    def read(self, index, state):
        self.states[index] = state
        op = self.code[index]
        current = index + 1
        num, den = ratio(state)
        kids = []
        if op == 0:
            assert singleton_half(state, num, den)
        else:
            assert op >= 2
            actual, reason = children(state, num, den, self.stats)
            assert reason is None and len(actual) == op - 2
            for _, child in actual:
                kids.append(current)
                current = self.read(current, child)
        self.kids[index] = kids
        self.tails[index] = current
        return current

    def cut(self, budget):
        selected = []
        post = []
        branch = set()

        def visit(i):
            selected.append(i)
            if budget and self.tails[i] - i > budget:
                branch.add(i)
                for child in self.kids[i]:
                    visit(child)
            post.append(i)

        visit(0)
        return selected, post, branch


HEADER = '''import Mathlib

/-! Kernel calculations for both singleton-half search roots. -/

open W20CompositeOracle

namespace {namespace}

private def runPlan (code : List ℕ) (s : State) : Bool :=
  checkPlan (leafOKLinear isComposite) (leafOKLinear isComposite)
    (children isComposite) code [s]

private theorem rootOfPlan (code : List ℕ) (s : State)
    (ok : runPlan code s = true) : ¬ Counterexample s :=
  checkPlan_root_sound Counterexample (leafOKLinear isComposite)
    (leafOKLinear isComposite) (children isComposite)
    (leafOKLinear_sound isComposite (fun _ h => isComposite_sound h))
    (leafOKLinear_sound isComposite (fun _ h => isComposite_sound h))
    (children_sound isComposite (fun _ h => isComposite_sound h)) code s ok

private theorem rootOfChildren (s : State) (cs : List State)
    (eq : children isComposite s = some cs) (closed : ∀ t ∈ cs, ¬ Counterexample t) :
    ¬ Counterexample s := by
  intro bad
  obtain ⟨t, ht, next⟩ := children_sound isComposite
    (fun _ h => isComposite_sound h) s cs eq bad
  exact closed t ht next
'''


def emit(trees, budget):
    mode = 'Full' if not budget else 'Budget' + str(budget)
    namespace = 'FleetCertificate.LinearCompact' + mode
    lines = [HEADER.format(namespace=namespace)]
    details = []
    for tree in trees:
        selected, post, branch = tree.cut(budget)
        initial = 'no383Initial' if tree.label == 'no281' else 'with281Initial'
        tag = 'n' if tree.label == 'no281' else 'w'
        for index in selected:
            literal = initial if not index else state_literal(tree.states[index])
            lines.append(f'private def s{tag}{index} : State := {literal}')
        lines.append('')
        for index in post:
            name = tag + str(index)
            if index not in branch:
                code = tree.code[index:tree.tails[index]]
                lines.extend(op_declarations(name, code))
            lines.extend(['set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
                          f'private theorem c{name} : ¬ Counterexample s{name} := by'])
            if index not in branch:
                lines.extend([f'  apply rootOfPlan p{name}', '  decide +kernel', ''])
            else:
                kids = tree.kids[index]
                literal = '[' + ', '.join('s' + tag + str(i) for i in kids) + ']'
                lines.extend([f'  apply rootOfChildren s{name} {literal} (by decide +kernel)',
                              '  intro t ht'])
                if not kids:
                    lines.append('  simp at ht')
                elif len(kids) == 1:
                    row = tag + str(kids[0])
                    lines.extend([f'  have eq : t = s{row} := by simpa using ht', '  subst t', f'  exact c{row}'])
                else:
                    lines.extend(['  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht',
                                  '  rcases ht with ' + ' | '.join('rfl' for _ in kids)])
                    lines.extend('  · exact c' + tag + str(i) for i in kids)
                lines.append('')
        theorem = ('no383' if tree.label == 'no281' else 'with281') + '_initial_absent'
        lines.extend([f'theorem {theorem} : ¬ Counterexample {initial} := c{tag}0', ''])
        front = [i for i in selected if i not in branch]
        details.append({'root':tree.label,'opcodes':len(tree.code),'opcode_sha256':tree.digest,
                        'frontier_theorems':len(front),'explicit_branch_theorems':len(branch),
                        'max_frontier_nodes':max(tree.tails[i] - i for i in front),
                        'declaration':namespace+'.'+theorem})
    lines.extend(['end ' + namespace, ''])
    data='\n'.join(lines).encode()
    return data, {'status':'GENERATED_AWAITING_LEAN_COMPILATION','node_budget':budget,
                  'namespace':namespace,'source_bytes':len(data),
                  'sha256':hashlib.sha256(data).hexdigest(),'roots':details}


def main():
    trees = [LinearTree(label) for label in ROOTS]
    folder = HERE / 'linear-plans'
    folder.mkdir(exist_ok=True)
    summary = []
    for budget in [0,512,1024,2048,4096]:
        data, receipt = emit(trees,budget)
        stem = receipt['namespace'].split('.')[-1]
        (folder / (stem+'.lean')).write_bytes(data)
        summary.append(receipt)
        print(stem,len(data),[r['frontier_theorems'] for r in receipt['roots']],flush=True)
    (folder/'variants.json').write_text(json.dumps(summary,indent=2)+'\n')


if __name__=='__main__':
    main()
