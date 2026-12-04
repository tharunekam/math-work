"""Build and rerun the high precision integral certificate, outside the source tree."""
import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
d=Path(__file__).resolve().parents[2]/'c/ratio32-real-periods'
def digest(x):return hashlib.sha256(x).hexdigest()
with tempfile.TemporaryDirectory() as t:
 exe=str(Path(t)/'gmp-period-check')
 cc=subprocess.run(['g++','-std=c++17','-O2',str(d.parent/'ratio2-real-periods/taylor.cpp'),'-lgmpxx','-lgmp','-o',exe],capture_output=True,check=True)
 assert not cc.stderr
 env=dict(os.environ,PYTHONINTMAXSTRDIGITS='0')
 r=subprocess.run([sys.executable,'fast_integrate.py','--digits','18000','--workers','2','--binary',exe],cwd=d,env=env,capture_output=True,check=True)
 assert r.stdout==(d/'periods18000.json').read_bytes() and r.stderr.startswith(b'Taylor panels and terms')
 print(json.dumps(dict(accurate_decimal_places=18000,proved_intervals=16,output_sha256=digest(r.stdout),progress=r.stderr.decode().strip(),independent_compilation=True),indent=2))
