"""Run the immutable fleet Lean runtime with a shared read-only check lease."""
import datetime,hashlib,json,os,subprocess,time
from pathlib import Path
p=Path(__file__).resolve().parent
src=p/'PrimeGridPalette.lean';r=Path('/workspace/scratch/993f2fea07fd/lean-env')
fc=r/'formal-conjectures';lean=r/'lean-4.33.1-linux/bin/lean'
libs=[fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=':'.join(map(str,libs)))
cmd=['bash',str(r.parent/'resume-20261203T2156Z/tools/runtime_lock.sh'),'shared',str(r),'--','timeout','450',str(lean),'-j1','-DwarningAsError=true',str(src)]
def checked(cmd):return subprocess.check_output(cmd,text=True).strip()
start=time.monotonic();obs=subprocess.run(cmd,cwd=p,env=env,capture_output=True,text=True)
record={'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source':src.name,
        'exit_code':obs.returncode,'elapsed_seconds':round(time.monotonic()-start,6),
        'stdout':obs.stdout,'stderr':obs.stderr,'command':cmd,'cwd':str(p),'lean_path':list(map(str,libs)),
        'lean_version':checked([str(lean),'--version']),
        'formal_conjectures_commit':checked(['git','-C',str(fc),'rev-parse','HEAD']),
        'mathlib_commit':checked(['git','-C',str(fc/'.lake/packages/mathlib'),'rev-parse','HEAD']),
        'full_target_lean_checked':False,'scope':'set-cardinality saturation and forced common chords for two prime grids only'}
out=p/('prime_grid_palette_lean_receipt.json' if obs.returncode==0 else 'prime_grid_palette_lean_attempt.json')
out.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ['exit_code','elapsed_seconds','source_sha256','stdout','stderr']}),flush=True)
raise SystemExit(obs.returncode)
