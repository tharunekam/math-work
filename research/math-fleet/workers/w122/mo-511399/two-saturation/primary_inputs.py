"""Construct bases and exact original-subgroup coset tests for the joint 2,3-saturation."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import gzip,json,sys

def run(label):
    third={tuple(d['abc']):d for d in json.load(open(Path('extension-witnesses.json') if Path('extension-witnesses.json').exists() else Path('../three-saturation/extension-witnesses.json')))} if label=='orig' else {}
    result=Counter()
    files=sorted(Path('.').glob('two-'+label+'-part-*.jsonl.gz')) or [Path('two-'+label+'-certificates.jsonl.gz')]
    rows=[]
    for source in files:
        with gzip.open(source,'rt') as f:rows.extend(map(json.loads,f))
    with open('primary-'+label+'-input.txt','w') as out:
        for row in rows:
            abc=tuple(row['abc']);basis=[p for p in row['initial']];steps=[];index=row['index']
            for change in row['steps']:
                basis[change['replaced_index']]=change['half']
                T=change['torsion'];tag=int(bool(T and Q(T[1])!=0))
                steps.append((change['mask'],change['replaced_index'],tag))
            has3=int(abc in third);index*=3**has3;result[index]+=1
            if index==1:continue
            points=basis+[third[abc]['third']] if has3 else basis
            tors=[t for t in row['torsion'] if t]
            print(*abc,len(basis),has3,len(steps),len(tors),
                  *(v for q in points for v in q),*(v for q in tors for v in [*q,int(Q(q[1])!=0)]),
                  *(v for s in steps for v in s),file=out)
    print(label,dict(sorted(result.items())))
if __name__=='__main__':run(sys.argv[1])
