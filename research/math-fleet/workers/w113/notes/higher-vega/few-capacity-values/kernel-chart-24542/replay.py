"""Rebuild every source dependency, certificate component and physical conclusion with Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,subprocess,hashlib,json
d=Path(__file__).resolve().parent
exe=sys.argv[1]if len(sys.argv)>1 else 'lean'
expected=json.loads((d/'kernel-receipt.json').read_bytes())['modules']
lib=['CapacityQuadratics','CapacityInterpolation','FiniteCapacityInterpolation','SquareCapacityCertificate','SchurCapacityCertificate','IntegerSchurLift','ScaledIntegerSchur','OriginalSchurChart','PhysicalDataLift']
subprocess.run([sys.executable,str(d/'verify-packed-source.py')],check=True)
subprocess.run([sys.executable,str(d.parent/'verify-original-schur-data.py')],check=True)
with TemporaryDirectory()as temp:
    for name in lib+list(expected):
        folder=d if name in expected else d.parent
        target=folder/(name+'.lean')
        if name in expected:assert hashlib.sha256(target.read_bytes()).hexdigest()==expected[name]['source_sha256']
        r=subprocess.run([exe,'-j1','-M850','-o',str(Path(temp)/(name+'.olean')),str(target)],cwd=folder,env={**os.environ,'LEAN_PATH':temp},capture_output=True,text=True)
        full=r.stdout+r.stderr
        if r.returncode or 'error:'in full or 'sorryAx'in full:raise RuntimeError(name+'\n'+full)
        if name in expected:
            for row in expected[name]['kernel_output']:assert row in full.splitlines(),(name,row)
        print(name,flush=True)
