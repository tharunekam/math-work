import re,sys,collections,hashlib
from pathlib import Path
a,b=(Path(x).read_text().splitlines() for x in sys.argv[1:])
clean=lambda l: re.sub(r' nodes=\d+','',l)
assert len(a)==len(b)==1041
assert [clean(l) for l in a]==[clean(l) for l in b]
assert len({tuple(l.split()[:4]) for l in a})==1041
counts=collections.Counter(l.split()[-1] for l in a)
assert counts=={'degenerate':41,'complement':88,'covered':25,'graph=excluded':865,'hit=0':22},counts
print(dict(sorted(counts.items())))
for x in sys.argv[1:]: print(hashlib.sha256(Path(x).read_bytes()).hexdigest(),x)
