"""Independent compilation and exact comparison with the frozen high precision endpoints."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
d=Path(__file__).resolve().parents[2]/'c/remaining-real-periods'
r=int(sys.argv[1]);dg={4:18000,6:23000,12:23000}[r]
with tempfile.TemporaryDirectory() as t:
 exe=str(Path(t)/'gmp-period-check')
 cc=subprocess.run(['g++','-std=c++17','-O3',str(d.parent/'ratio2-real-periods/taylor.cpp'),'-lgmpxx','-lgmp','-o',exe],capture_output=True,check=True);assert not cc.stderr
 a=subprocess.run([sys.executable,'fast_integrate.py',str(r),'--digits',str(dg),'--workers','3','--binary',exe],cwd=d,check=True,capture_output=True)
 assert a.stdout==(d/f'r{r}'/f'periods{dg}.json').read_bytes()
 assert b'panels' in a.stderr.lower()
 print(json.dumps(dict(ratio=r,decimal_places=dg,intervals=16 if r==4 else 18,recomputed_sha256=hashlib.sha256(a.stdout).hexdigest()),indent=2))
