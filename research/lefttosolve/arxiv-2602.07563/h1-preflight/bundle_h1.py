"""Generate a single-file research preflight of the proposed H1 theorem.

Usage: python bundle_h1.py --sources path/to/lean --out output-directory
After registration, adapt the OMA adapter to the actual checker skeleton.
A byte-accurate build graph is not a kernel verdict.
"""
import argparse, hashlib, json, re
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--sources',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
args=p.parse_args()
here=Path(__file__).resolve().parent
order=[];visiting=set();seen=set();materials=[]
def dfs(name):
    if name in seen or name=='Mathlib': return
    assert name not in visiting, "import cycle"
    visiting.add(name)
    raw=(args.sources/(name+'.lean')).read_bytes(); s=raw.decode()
    imports=re.findall(r'^import (\w+(?:\.\w+)*)\s*$',s,re.M)
    assert len(imports)==sum(line.startswith('import ') for line in s.splitlines())
    for dep in imports: dfs(dep)
    assert not re.search(r'^\s*(?:module|public import|prelude)\b',s,re.M)
    body='\n'.join(l for l in s.splitlines() if not l.startswith('import ') and not l.startswith('#print axioms '))
    # Every dependency uses precisely one file-scope noncomputable section;
    # Lean usually closes it at EOF. Terminate each one here to isolate opens.
    opens=len(re.findall(r'^(?:noncomputable section|section(?:\s+\w+)?|namespace\s+\S+)\s*$',body,re.M))
    closes=len(re.findall(r'^end(?:\s+\S+)?[ \t]*$',body,re.M))
    assert body.count('noncomputable section')==1 and opens-closes==1,(name,opens,closes)
    materials.append('/- Source module: '+name+' -/\n'+body.strip()+'\n\nend\n')
    order.append(dict(module=name,imports=imports,bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest()))
    visiting.remove(name);seen.add(name)
dfs('GhostH1Result')
scope=(here/'CATALOG_DEFINITIONS.lean.txt').read_text().strip()
body=(here/'H1_STATEMENT.lean.txt').read_text().strip().split('def H1 : Prop :=',1)[1].strip()
assert body in (args.sources/'GhostH1Assembly.lean').read_text(), 'H1 statement changed'
adapter='''namespace WastlundH1CatalogPreflight
open scoped BigOperators
%s

/-- Definitional comparison with the independent literal catalog formulas. -/
theorem physical_eq_catalog (k m n : ℕ) (z : ℂ) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z = momentGF k m n z := rfl
end WastlundH1CatalogPreflight

namespace OMA
open WastlundH1CatalogPreflight
theorem solution :
%s := WastlundGhostH1Result.result
end OMA
'''%(scope,body)
text='import Mathlib\n\n'+'\n'.join(materials)+'\n'+adapter
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',text)
raw=text.encode()
assert len(raw)<=524288
folder=args.out; folder.mkdir(parents=True,exist_ok=True)
(folder/'h1-standalone-candidate.lean').write_bytes(raw)
receipt=dict(status='SOURCE_PREFLIGHT_ONLY',canonical_target='arxiv-2602.07563.R1.H1 if registered',
 prerequisite='https://github.com/lefttosolve2/open-math-agents/pull/172896',
 reduction_git_blob='2179c94aa0dc5e15c9e902b785911eceafad4a45',
 candidate_sha256=hashlib.sha256(raw).hexdigest(),candidate_bytes=len(raw),
 module_count=len(order),modules=order,contains_literal_prerequisite_H1=True,
 official_checker_status='No registered child verdict is asserted.',
 standalone_kernel_status='This generator does not run Lean; use a separate pinned receipt.')
(folder/'H1_BUNDLE_MANIFEST.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(len(order),len(raw),receipt['candidate_sha256'])
