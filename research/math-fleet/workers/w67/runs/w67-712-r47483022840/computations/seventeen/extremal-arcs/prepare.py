from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import sys

here=Path(__file__).resolve().parent
data=gzip.decompress((here/'markstrom-405.gz').read_bytes())
assert len(data)==2028*85
models=[int.from_bytes(data[i:i+85],'little') for i in range(0,len(data),85)]
assert len(set(models))==2028 and all(x.bit_count()==405 for x in models)
index={tri:i for i,tri in enumerate(combinations(range(17),3))}
fours=[sum(1<<index[t] for t in combinations(q,3)) for q in combinations(range(17),4)]
for model in models:
    assert all(model&quad!=quad for quad in fours)
words=''.join(format(m,'0680b')[::-1]+'\n' for m in models)
print('Checked 2028 families and 4826640 four-sets. Roster SHA-256',sha256(words.encode()).hexdigest())
Path(sys.argv[1]).write_text(words)
