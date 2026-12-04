"""Generate an independently kernel-replayable case from a DIMACS core and full tree."""
import argparse
from pathlib import Path
from replay_boards import replay

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('cnf',type=Path);args.add_argument('tree',type=Path);args.add_argument('out',type=Path)
    a=args.parse_args()
    receipt=replay(a.cnf,a.tree)
    inputs=a.cnf.read_text().splitlines()
    ids=iter(map(int,a.tree.read_text().split()))
    def render():
        value=next(ids)
        if value==0:return '.leaf'
        yes,no=render(),render()
        return f'(.split {value-1} {yes} {no})'
    tree=render()
    if next(ids,None) is not None:raise ValueError('Trailing tree token')
    clauses=[]
    for line in inputs[1:]:
        xs=list(map(int,line.split()))
        assert xs.pop()==0
        clauses.append('['+', '.join(f'({abs(l)-1}, {str(l>0).lower()})' for l in xs)+']')
    # Python initializes unit columns first. One extra sweep is sufficient in Lean.
    # Remaining slack also covers differences in within-clause update order.
    rounds=len(receipt['cumulative_refuted'])+2
    a.out.write_text('import ParallelCheck\n\nnamespace W40BoardCase\nopen W40Board\n'
        +'def tree : Tree := '+tree+'\n\nset_option maxRecDepth 8192 in\n'
        +'def formula : List (List Lit) := [\n  '+',\n  '.join(clauses)+'\n]\n\n'
        +f'def verified := check tree formula {receipt["variables"]} {rounds}\n\n'
        +'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\n'
        +'theorem accepted : verified = true := by decide +kernel\n\n'
        +'theorem refuted (v : Nat → Bool) : ¬ ∀ c ∈ formula, modelsClause v c :=\n'
        +f'  check_sound tree formula {receipt["variables"]} {rounds} accepted v\nend W40BoardCase\n'
        +'#print axioms W40BoardCase.refuted\n')
    print(receipt)
if __name__=='__main__':
    main()
