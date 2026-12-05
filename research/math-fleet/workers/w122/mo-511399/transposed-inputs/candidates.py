import gzip,json
from pathlib import Path
from itertools import chain
root=Path('..')/'prescribed'
with gzip.open(root/'wide-complete.jsonl.gz','rt') as wide, open(root/'projected.jsonl') as deep:
    data=[json.loads(line) for line in chain(wide,deep)]
coefficients=sorted({x for row in data for x,_ in row['marks']})
inputs=sorted({x for row in data for x in row['abc']}|set(range(1,10001)))
for p,values in [('coefficients.txt',coefficients),('inputs.txt',inputs)]:
    Path(p).write_text(''.join(f'{z}\n' for z in values))
