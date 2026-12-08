"""Assemble the exact target while preserving each owned Lean module."""
from pathlib import Path
import hashlib,json
from subprocess import run
root=Path(__file__).resolve().parent
target="Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1"
modules=root if (root/"Force8191Supply.lean").is_file() else root.parents[2]/"lemmas"
names="Forest ForestSupport Euler Seeds Tail BaseBudget ForestBound Reduced Supply ForestRegistered Registered".split()
def sha(s):return hashlib.sha256(s).hexdigest()
rows=[]
parent_import=(modules/'Force8191Supply.lean').read_text().splitlines()[0]
blocks=[parent_import, "-- Credit: @tharunekam\n-- Uses the canonical repeated-41 reduction by @jeffreywong7 and its registered supplier facts."]
for n in names:
    name='Force8191'+n+'.lean'
    raw=(modules/name).read_bytes()
    lines=[x for x in raw.decode().splitlines() if not x.startswith(('import ','#print axioms '))]
    blocks.append('\n'.join(lines).strip())
    rows.append({'module':name,'source_sha256':sha(raw)})
data=('\n\n'.join(blocks)+'\n').encode()
assert data.count(b'theorem OMA.solution :')==1
assert len(data)<524288
path=root/'proofs'/(target+'.lean');path.parent.mkdir(exist_ok=True)
path.write_bytes(data)
manifest={'session':'sess-20261208-1548-a6cb','file':'proofs/'+path.name,
    'source_sha256':sha(data),'bytes':len(data),
    'git_blob':run(['git','hash-object','--stdin'],input=data,capture_output=True,check=True).stdout.decode().strip(),
    'input_modules':rows, 'stock_status':'AWAITING_FULL_IMPORT_CHECK'}
(root/'assembly.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(manifest['git_blob'],len(data),sha(data))
