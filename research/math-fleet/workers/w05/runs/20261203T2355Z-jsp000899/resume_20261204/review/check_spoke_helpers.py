"""Independent root invocation of two frozen partial Lean helpers."""
import datetime, hashlib, json, os, pathlib, re, subprocess, time

ROOT=pathlib.Path(__file__).resolve().parent
SOURCE=ROOT.parent/'global_forcing'
RUNTIME=pathlib.Path('/workspace/scratch/993f2fea07fd/lean-env')
FC=RUNTIME/'formal-conjectures'
LEAN=RUNTIME/'lean-4.33.1-linux/bin/lean'
LOCK=pathlib.Path('/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh')
EXPECTED={
 'IntegerSpokeMinors.lean':('55453c1a1c6897811063ab91589278db6251bcf63e3f0d8dd8ad15a8cea7a02f','IntegerSpokeMinors',{'binaryInverse','alternatingCube','gridInverse'}),
 'BinarySpokeProfiles.lean':('146fbe35c89568edd0832b5dd6d23c55a7aeaeee77b64f99c94b26e63adaed4d','BinarySpokeProfiles',{'sevenProfilesIndependent','noQuadraticOnSeven','conicInterpolation','threePinIdentity'})}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def revision(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
assert revision(FC)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert revision(FC/'.lake/packages/mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
paths=[FC/'.lake/build/lib/lean',*sorted((FC/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths)))
results=[]
for name,(digest,ns,expected) in EXPECTED.items():
 p=SOURCE/name
 assert sha(p)==digest
 # These two sources contain no local axioms, placeholders, or native-decide escape.
 body=p.read_text()
 # A mathematical comment may say columns "admit" a linear relation.
 # Check Lean tokens outside comments, not ordinary English in docstrings.
 body=re.sub(r'/\-.*?\-/', '', body, flags=re.S)
 body=re.sub(r'--[^\n]*', '', body)
 assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b',body)
 assert not re.search(r'^\s*axiom\s',body,re.M)
 cmd=['bash',str(LOCK),'shared',str(RUNTIME),'--','timeout','60',str(LEAN),'-j1','-DwarningAsError=true',str(p)]
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT,env=env,text=True,capture_output=True)
 axioms={}
 for theorem,group,empty in re.findall("'"+ns+r"\.(\w+)' (?:depends on axioms:\s*\[([^]]*)\]|(does not depend on any axioms))",r.stdout):
  axioms[theorem]=[] if empty else [s.strip() for s in group.split(',') if s.strip()]
 passed=(r.returncode==0 and sha(p)==digest and set(axioms)==expected and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in axioms.values()))
 results.append({'source':name,'sha256':digest,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'stdout':r.stdout,'stderr':r.stderr,'axioms':axioms,'passed':passed})
 print(name,'PASS' if passed else 'FAIL',r.returncode,flush=True)
 if not passed:break
receipt={'scope':'Independent compiler verification of two partial interpolation helpers only; original target is not proved.',
 'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(), 'checker_sha256':sha(pathlib.Path(__file__)),
 'lean_version':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),
 'formal_conjectures_commit':revision(FC),'mathlib_commit':revision(FC/'.lake/packages/mathlib'),
 'checks':results,'all_passed':len(results)==2 and all(r['passed'] for r in results)}
(ROOT/'spoke_helpers_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
(ROOT/'spoke_helpers.log').write_text('\n'.join(r['source']+'\n'+r['stdout']+r['stderr'] for r in results))
raise SystemExit(0 if receipt['all_passed'] else 1)
