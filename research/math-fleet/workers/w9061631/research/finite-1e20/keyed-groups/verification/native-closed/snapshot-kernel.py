"""Collect byte-hashed original Lean verdicts for completed numerical modules."""
from pathlib import Path
import hashlib,json
root=Path('/tmp/stock-w631-ground')
source=Path('local-packets/numeral-safe/native-ground')
plan=json.loads((source/'plan.json').read_text())
def sha(v):
    return hashlib.sha256(v).hexdigest()
results=[]
counts={}
for r in plan:
    prefix=root/('numeric-'+Path(r['file']).stem)
    f=prefix.with_suffix('.json')
    if not f.exists() or not f.read_text():
        continue
    receipt=json.loads(f.read_text())
    out=prefix.with_suffix('.stdout').read_bytes()
    err=prefix.with_suffix('.stderr').read_bytes()
    if receipt['exit']!=0: continue
    assert not err and out.decode().splitlines()==["'NumericalReceipt."+n+"' depends on axioms: [propext]" for n in r['assertions']]
    results.append({**r,'sourceSHA256':sha((source/r['file']).read_bytes()),'stdoutSHA256':sha(out),'stderrSHA256':sha(err),
        'receipt':receipt,'stdout':out.decode(),'stderr':err.decode()})
    counts[r['category']]=counts.get(r['category'],0)+len(r['assertions'])
data={'candidateGitBlob':'57ec64549092a7f45ca561e0f061eb84990d7d0f','pinnedLean':'4.33.1 / 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
    'definitionSourceSHA256':sha((source/'KeyedNumerical.lean').read_bytes()),'compiledOleanSHA256':sha((root/'KeyedNumerical.olean').read_bytes()),
    'extractorWorkerCommit':'93deffec543dc708c89a5e75dc6d670480b90aee','exactAuditedDeclarations':sum(counts.values()),
    'exactEligibleDeclarations':345,'categories':counts,'completedModules':len(results),'modules':results}
dest=root/'verified-progress.json'
dest.write_text(json.dumps(data,indent=2)+'\n')
print(data['exactAuditedDeclarations'],data['completedModules'],counts)
