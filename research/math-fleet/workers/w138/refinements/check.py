"""Check the exact registered reduction and each conditional solver-to-leaf adapter."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys

root=Path.cwd()
canonical=root/'canonical'
formal=root/'formal'
evidence=root/'evidence'
work=evidence/os.environ['FALLBACK']
bridge=evidence/os.environ['BRIDGE']
results=root/'results'
parent_folder=work.parent/'fallback'/'measured'
parent_manifest=json.loads((parent_folder/'manifest.json').read_text())
measured=work/'ft'
manifest=json.loads((measured/'manifest.json').read_text())
target=manifest['reduction']
generated=root/'regenerated'
splitpin=tuple(manifest['leaves'][0]['pins'][-1][:3])
def digest(data):return hashlib.sha256(data).hexdigest()

calls=[]
def run(args,cwd,label,env=None):
    stdout=results/(label+'.stdout')
    stderr=results/(label+'.stderr')
    with stdout.open('wb') as out,stderr.open('wb') as err:
        proc=subprocess.run(args,cwd=cwd,env=env,stdout=out,stderr=err,timeout=2900)
    calls.append(dict(command=list(map(str,args)),cwd=str(cwd),exit=proc.returncode,stdout=stdout.name,stderr=stderr.name))
    (results/'commands.json').write_text(json.dumps(calls,indent=2)+'\n')
    if proc.returncode:
        print(stdout.read_text(errors='replace')[-3000:], stderr.read_text(errors='replace')[-3000:],flush=True)
        if (results/'reducer.verdict.json').exists():print((results/'reducer.verdict.json').read_text()[-2500:],flush=True)
        raise SystemExit(proc.returncode)
    return stdout.read_text()
run([sys.executable,'-I',str(work/'refine.py'),'--parent-dir',str(parent_folder),'--leaf','H2',
     '--out',str(generated),'--pin',','.join(map(str,splitpin))],root,'regenerate')
for path,h in manifest['sha256'].items():
    assert (measured/path).read_bytes()==(generated/path).read_bytes()
    assert digest((measured/path).read_bytes())==h
assert (measured/'manifest.json').read_bytes()==(generated/'manifest.json').read_bytes()
env=dict(os.environ,OMA_FC=str(formal))
parent_path=parent_manifest['reduction']
assert digest((parent_folder/parent_path).read_bytes())==manifest['parent_reduction_sha256']
assert not (canonical/parent_path).exists()
shutil.copyfile(parent_folder/parent_path,canonical/parent_path)
run(['bash','tools/check.sh',parent_path,str(results/'four-way.verdict.json')],canonical,'four-way',env)
prior=json.loads((results/'four-way.verdict.json').read_text())
assert prior['ok'] and prior['verdict']=='accepted' and len(prior['hypotheses'])==4
assert not (canonical/target).exists()
shutil.copyfile(measured/target,canonical/target)
shutil.copyfile(measured/target,results/'reduction.lean')
run(['bash','tools/check.sh',target,str(results/'reducer.verdict.json')],canonical,'reducer',env)
v=json.loads((results/'reducer.verdict.json').read_text())
assert v['ok'] and v['verdict']=='accepted' and len(v['hypotheses'])==2 and 'warning:' not in v['log']
imports=manifest['leaves'][0]['module_import']
dest=formal/(imports.replace('.','/')+'.lean')
shutil.copyfile(canonical/target,dest)
run(['lake','build',imports],formal,'build-measured-reduction')
base=(bridge/'W40SemanticBase.lean').read_text()
# Keep the imported W40 bytes intact and add the audit module's documentation after all imports.
head, separator, body = base.partition('\n\nnamespace W40Coloring\n')
assert separator and all(line.startswith('import ') for line in head.splitlines() if line.strip())
base = head + '\n\n/-! Kernel audit of the exact W138 conditional leaf interface. -/' + separator + body
rows=[]
for case in manifest['leaves']:
    leaf=case['hypothesis']
    fragment=(measured/case['bridge']).read_text()
    out=formal/('Verify'+leaf+'.lean')
    theorem='W138LeafBridge.semanticToLeaf'
    out.write_text('import '+imports+'\nimport Mathlib\n'+base+'\n'+fragment+'\n#print axioms '+theorem+'\n')
    log=run(['lake','env','lean','-j1',str(out)],formal,leaf)
    assert 'warning:' not in log
    found=re.search(re.escape("'"+theorem+"' depends on axioms: ")+r"\[([^\]]+)\]",log)
    assert found and set(map(str.strip,found[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}
    rows.append(dict(leaf=leaf,type=case['type'],pins=case['pins'],axioms=found[1],fragment_sha256=digest(fragment.encode())))
receipt=dict(scope='Measured FT two-child reduction and two conditional solver adapters',source_commit=os.environ['GITHUB_SHA'],
    canonical=os.environ['CANONICAL'],formal_conjectures=os.environ['FORMAL'],lean=(results/'lean-version.txt').read_text().strip(),
    parent_reduction_sha256=manifest['parent_reduction_sha256'],reduction_sha256=digest((measured/target).read_bytes()),reduction_verdict_sha256=digest((results/'reducer.verdict.json').read_bytes()),
    leaves=rows,commands=calls)
(results/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,ensure_ascii=False),flush=True)
