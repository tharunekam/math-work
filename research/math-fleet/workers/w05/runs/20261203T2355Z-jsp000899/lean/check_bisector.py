"""Check the isolated bisector geometry using the shared immutable Lean runtime."""
import datetime, hashlib, json, os, pathlib, re, subprocess, time

ROOT=pathlib.Path(__file__).resolve().parent
RUNTIME=pathlib.Path('/workspace/scratch/993f2fea07fd/lean-env')
FC=RUNTIME/'formal-conjectures'
LEAN=RUNTIME/'lean-4.33.1-linux/bin/lean'
LOCK=pathlib.Path('/workspace/scratch/993f2fea07fd/resume-20261203T2156Z/tools/runtime_lock.sh')
source=ROOT/'BisectorPatterns.lean'
paths=[FC/'.lake/build/lib/lean',*sorted((FC/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths)))
command=['bash',str(LOCK),'shared',str(RUNTIME),'--','timeout','120',str(LEAN),'-DwarningAsError=true',str(source)]
source_hash=hashlib.sha256(source.read_bytes()).hexdigest()
expected = {'perpBisector_collinear', 'three_equidistant_collinear',
            'first_missing_pattern', 'second_missing_pattern',
            'forbiddenWords_length', 'forbidden_pattern_not_nontrilinear'}
start=time.monotonic()
result=subprocess.run(command,cwd=ROOT,env=env,text=True,capture_output=True)
def revision(path):
    r=subprocess.run(['git','-C',str(path),'rev-parse','HEAD'],text=True,capture_output=True)
    return r.stdout.strip() if r.returncode==0 else None
# Keep exactly the axiom declarations emitted by the checker, including the
# empty list for fully computational declarations. A successful exit alone
# is insufficient when a declaration is absent or depends on a placeholder.
axioms = {}
for name, group, empty in re.findall(
        r"'BisectorPatterns\.(\w+)' (?:depends on axioms:\s*\[([^]]*)\]|(does not depend on any axioms))",
        result.stdout):
    axioms[name] = [] if empty else [q.strip() for q in group.split(',') if q.strip()]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
metadata_ok = (source_hash == hashlib.sha256(source.read_bytes()).hexdigest()
               and set(axioms) == expected
               and all(set(q) <= allowed for q in axioms.values()))
receipt={
    'scope':'Perpendicular-bisector geometry and 203 explicitly witnessed finite-pattern obstructions; no full sixteen-point or original-target claim.',
    'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source':source.name,'source_sha256':source_hash,'checker_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    'axioms':axioms,'all_expected_axioms_verified':metadata_ok,
    'command':command,'lean_path':list(map(str,paths)),
    'lean_version':subprocess.run([str(LEAN),'--version'],text=True,capture_output=True).stdout.strip(),
    'formal_conjectures_commit':revision(FC),'mathlib_commit':revision(FC/'.lake/packages/mathlib'),
    'exit_code':result.returncode,'stdout':result.stdout,'stderr':result.stderr,'seconds':time.monotonic()-start,
}
(ROOT/'bisector-checker-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
(ROOT/'bisector-checker.log').write_text(result.stdout+result.stderr)
print(json.dumps(receipt,indent=2))
raise SystemExit(result.returncode if result.returncode else int(not metadata_ok))
