"""Generate kernel checks binding each geometric case's numeric signs to its original coloring cube."""
import argparse
import itertools
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('out',type=Path)
    args=parser.parse_args()
    m=json.loads((HERE/'manifest.json').read_bytes())
    retained=set(json.loads((HERE.parent/'reflection/hybrid.json').read_bytes())['objectives']['only_unit_pairs']['selected'])
    triples=list(itertools.combinations(range(16),3))
    source=['import CoverLeaf','namespace W40CoverInputs',
            'open W40Reflection W40CoverLeaf W40SplitCases W40PackedBoard']
    for c in m['cases']:
        k=c['node']
        if k not in retained:continue
        f,s=[('true','true'),('true','false'),('false','true'),('false','false')][c['canonical_case']-1]
        outer=m['outer_nodes'][k]['units'];assert outer[2:]==c['prefix_units']
        cube='['+','.join(f'({abs(x)-1},{str(x>0).lower()})' for x in c['prefix_units'])+']'
        geometric=[]
        for x in reversed(outer):
            a,b,d=triples[abs(x)-1];geometric.append(f'(({a},{b},{d}),{str(x>0).lower()})')
        q='['+','.join(geometric)+']'
        source.extend([f'def {k} : Cube := {q}',f'theorem hit{k} : agrees {f} {s} {cube} {k} = true := by decide +kernel',
                       f'theorem use{k} (proof : Concludes {f} {s} {cube}) : Needed Target (.leaf true) {k} := exactLeaf proof hit{k}'])
    source+=['end W40CoverInputs','#print axioms W40CoverInputs.usen00039','#print axioms W40CoverInputs.usen00174']
    args.out.write_text('\n'.join(source)+'\n')


if __name__=='__main__':main()
