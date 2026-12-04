"""Independent Leibniz-sum verification of the small palette certificates."""
import datetime, hashlib, itertools, json
from pathlib import Path

here=Path(__file__).resolve().parent
source=here.parent/'global_forcing/independent_palette.md'
expected='e66ed899d7249eaf26ace93d39e62e4adf3954690a12401ebaf66d7e1832b538'
assert hashlib.sha256(source.read_bytes()).hexdigest()==expected
def det(matrix):
 total=0
 for p in itertools.permutations(range(len(matrix))):
  sign=(-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
  term=sign
  for i,j in enumerate(p):term*=matrix[i][j]
  total+=term
 return total
def row(x,y):return [1,x,y,x*x,x*y,y*y]
triples=list(itertools.product((0,1),repeat=3))
matrix=[row(b-a,c-a)+[a] for a,b,c in triples]
values=[det([r for j,r in enumerate(matrix) if j!=i]) for i in range(8)]
assert values==[-4,-4,4,4,4,4,-4,-4]
conic=det([row(x,y) for x,y in [(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)]])
assert conic==4
result={'scope':'Independent integer determinant certificates for palette restrictions, not a whole-target Lean verdict.',
 'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':expected,
 'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'binary_minors':values,'conic_determinant':conic,'verified':True}
(here/'palette_integer_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
