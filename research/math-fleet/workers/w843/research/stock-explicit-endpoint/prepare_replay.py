from pathlib import Path
from hashlib import sha256,sha1
from tempfile import TemporaryDirectory
import json,sys,subprocess,shutil
p=Path(__file__).resolve().parent
archive=p.parent/'msys-47718359717/verified.json'
root=p.parents[1];worker=root/'worker.git';can=root/'canonical.git'
pin='54640755ce8940483db205aaff424070b25b49c1';base='2514378562ce578bd80416e5241b10a8b604a987'
wp='research/math-fleet/workers/w843/research/'
def git(repo,*argv):return subprocess.check_output(['git','-C',str(repo),*argv])
def old(s):return git(worker,'show',pin+':'+s).decode()
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
inputs=json.loads(old(wp+'clean-stock-windows/inputs.json'));m=json.loads((p.parent/'unified/manifest.json').read_bytes());m['base']=base
mem=dict(m['sha256_utf8_files'])
for n,row in mem.items():
 raw=(p/'H1.lean' if n=='H1' else p.parent/'unified/stage'/(n+'.lean')).read_bytes()
 row.update(bytes=len(raw),sha256=sha256(raw).hexdigest(),git_blob=blob(raw))
m['status']='The five members have independent original receipts. The complete H1 analytic closure and corrected H4 await new stock verification.'
(p/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
inputs['base']=base;inputs['files']=mem
(p/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
prep=old(wp+'clean-stock-windows/prepare.py')
a=prep.index('    check([sys.executable, "-X", "utf8", "-I", WORK / "prime-gap-versioned/reconstruct.py"')
b=prep.index('    original_stage = ',a)
prep=prep[:a]+'''    built.mkdir()
    manifest = json.loads((AREA / "manifest.json").read_bytes())
    if manifest["sha256_utf8_files"] != CONTRACT["files"] or manifest["base"] != CONTRACT["base"]:
        raise ValueError("clean replay plan differs")
    import shutil
    for name, entry in CONTRACT["files"].items():
        if name in ("H1","H4"):
            src = AREA / (name+".lean")
        elif name in ("H2","H3"):
            src = ROOT / "accepted-pairs" / ("research/math-fleet/workers/w843/research/prime-gap-versioned/"+name+".lean")
        else:
            src = WORK / "prime-gap-packet/Reduction.lean"
        raw = src.read_bytes()
        if sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError("unverified source " + name)
        (built / (name+".lean")).write_bytes(raw)
    (built/"manifest.json").write_bytes((AREA/"manifest.json").read_bytes())
'''+prep[b:]
(p/'prepare.py').write_text(prep)
stock=old(wp+'clean-stock-windows/stock.sh')
# Order the previously rejected entries first after building the prerequisite to preserve their verdicts.
(p/'stock.sh').write_text(stock.replace('Reduction H1 H2 H3 H4','Reduction H1 H4 H2 H3'))
w=old('.github/workflows/w843-fresh-five-windows.yml').replace('w843-fresh-five-windows.yml','w843-explicit-endpoint-windows.yml').replace('clean-stock-windows','stock-explicit-endpoint').replace(inputs['previous_base'],base).replace('25cb41fcb31d56188156466ed68fedd82516328a',base).replace('w843-clean-prime-gap-msys-','w843-explicit-endpoint-msys-').replace('Check the five current prime-gap submissions on the refreshed base with native Windows Lean','Check the complete published explicit-formula prefix and the corrected density endpoint')
evidence=w.index('      - uses: actions/checkout@',w.index('            /research/math-fleet/workers/w843/research/zero-density-shared/'))
w=w[:evidence]+'''      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          path: accepted-pairs
          ref: 97f88c6bccf837af8fbd98526037961f49e1f9da
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
            /research/math-fleet/workers/w843/research/prime-gap-versioned/H2.lean
            /research/math-fleet/workers/w843/research/prime-gap-versioned/H3.lean
'''+w[evidence:]
w=w.replace("      - 'research/math-fleet/workers/w843/research/stock-explicit-endpoint/inputs.json'","      - 'research/math-fleet/workers/w843/research/stock-explicit-endpoint/inputs.json'\n      - 'research/math-fleet/workers/w843/research/stock-explicit-endpoint/H1.lean'")
(p/'w843-explicit-endpoint-windows.yml').write_text(w)
# Exercise immutable upstream lint under precisely the clean tree named by this checkout.
with TemporaryDirectory(dir=p)as td:
 t=Path(td);co=t/'canonical';stage=t/'stage';stage.mkdir();(p/'lint').mkdir(exist_ok=True)
 try:
  git(can,'worktree','add','--quiet','--no-checkout','--detach',str(co),base)
  patterns=['tools/lint.py','tools/large_proofs.txt','data/catalog.json','data/extra.json','data/placeholders.json','reductions/Erdos687.erdos_687.parts.iii.R3.lean','reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean']
  subprocess.run(['git','-C',co,'sparse-checkout','set','--no-cone','--stdin'],input=('\n'.join('/'+x for x in patterns)+'\n').encode(),check=True)
  git(co,'checkout','--quiet',base)
  for n in mem:shutil.copyfile(p/'H1.lean' if n=='H1' else p.parent/'unified/stage'/(n+'.lean'), stage/(n+'.lean'))
  shutil.copyfile(p/'manifest.json',stage/'manifest.json')
  subprocess.run([sys.executable,'-I',str(p.parent/'unified/prepare.py'),str(stage),str(co),str(p/'lint')],check=True)
 finally:
  if co.exists():git(can,'worktree','remove','--force',str(co))
