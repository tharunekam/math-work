"""Rebuild the prefix-tree producer with strict C++ diagnostics and match the full certificate."""
from pathlib import Path
import hashlib,json,subprocess,sys,time
root=Path(__file__).resolve().parent
pop=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();out.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((pop/'manifest.json').read_bytes())
args=[]
for c in manifest['chunks']:
    p=pop/c['name'];assert sha(p)==c['sha256']
    args += [str(p),str(c['prior'])]
start=time.monotonic()
report=dict(inputs_sha256=manifest['unpacked_uint64_le_sha256'],header_sha256=sha(root/'census.hpp'),stages=[])
for name in ['one_sided','two_sided']:
    src=root/(name+'.cpp');exe=out/name;table=out/'balanced-crossings.tsv'
    compile_cmd=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(src),'-o',str(exe)]
    cmd=[str(exe),*args]+([str(table)] if name=='two_sided' else [])
    cc=subprocess.run(compile_cmd,check=True,text=True,capture_output=True)
    assert not cc.stderr and not cc.stdout
    p=subprocess.run(cmd,text=True,capture_output=True,check=True)
    assert not p.stderr
    original=json.loads((root.parent/(name.replace('_','-')+'.json')).read_bytes())
    assert p.stdout==original['stdout']
    report['stages'].append(dict(stage=name,compile=compile_cmd,run=cmd,source_sha256=sha(src),stdout=p.stdout,stderr=p.stderr,exit_status=0))
    print(name,p.stdout.splitlines()[0],flush=True)
assert sha(table)==sha(root.parent/'balanced-crossings.tsv')
report.update(witness_sha256=sha(table),seconds=time.monotonic()-start,exit_status=0)
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
