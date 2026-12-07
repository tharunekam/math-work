from pathlib import Path
import math,json
D=Path(__file__).parent;v=json.loads((D/'gap-769552.json').read_bytes())
p=[i for i in range(2,105534)if all(i%j for j in range(2,math.isqrt(i)+1))]
assert len(p)==10070
(D/'pairs-input.txt').write_text(''.join(f'{q} {a}\n'for q,a in zip(p,v['residues'])))
