"""Compile and independently replay both complete Q4 enumerations."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import subprocess
import tempfile
import time
ROOT=Path(__file__).resolve().parent
names=['exhaust_q4_joint_normal.cpp','exhaust_q4_joint_direct.cpp']
result={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
        'scope':'Two independent exhaustive integer enumerations for Q4; no higher-dimensional or asymptotic exclusion.',
        'compiler':subprocess.run(['g++','--version'],capture_output=True,text=True,check=True).stdout.splitlines()[0],
        'flags':['-std=c++20','-O3','-Wall','-Wextra','-Werror'],'runs':[]}
for name in names:
    source=ROOT/name
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        exe=Path(tmp)/'enumerator'
        comp=subprocess.run(['g++',*result['flags'],'-o',str(exe),str(source)],capture_output=True,text=True,check=True)
        assert comp.stderr==''
        start=time.monotonic()
        run=subprocess.run([str(exe)],capture_output=True,text=True,check=True)
        assert run.stderr==''
        data=json.loads(run.stdout)
        result['runs'].append({'source':name,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
                               'compile_exit_status':comp.returncode,'run_exit_status':run.returncode,
                               'run_seconds':time.monotonic()-start,'counts':data})
a,b=[r['counts']for r in result['runs']]
for k in ['positive_D_after_all_directions','positive_Q0_after_all_directions',
          'positive_D_after_joint_normalization','positive_Q0_after_joint_normalization']:
    assert a[k]==b[k]
assert a['positive_D_after_all_directions']==0 and a['positive_Q0_after_joint_normalization']==4
assert a['first_joint_positive_Q0_mask']in b['joint_positive_Q0_masks']
result['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
(ROOT/'q4-joint-exhaustion-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
