"""Read the full 44-point search receipt and independently positive-test the pencil criterion."""
import json,random,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
base=[json.loads(s) for s in (here.parent/'all-565-native.jsonl').read_text().splitlines()]
actual=[[int(n) for n in s.split()] for s in (here/'per-matrix.txt').read_text().splitlines()]
assert len(actual)==len(base)==565
assert actual==[[r['index'],r['layers'][4]] for r in base]
assert sum(n for _,n in actual)==538987
assert (here/'survivors.jsonl').read_bytes()==b''
if len(sys.argv)>1:
    for name in ['direction-design-1','klein-four-design']:
        table=here.parents[3]/'new-direction-designs'/(name+'.json')
        blocks=json.loads(table.read_text())['blocks']
        for seed in range(3):
            keep=sorted(random.Random(seed).sample(range(66),44))
            traces=[[keep.index(x) for x in b if x in keep] for b in blocks]
            raw=''.join(' '.join(map(str,[len(r)]+r))+'\n' for r in traces)
            p=subprocess.run([sys.argv[1]],input=raw,capture_output=True,text=True,check=True)
            print(name,seed,p.stdout.strip())
print('565 matrices, 538987 four-layer traces, 0 survivors.')
