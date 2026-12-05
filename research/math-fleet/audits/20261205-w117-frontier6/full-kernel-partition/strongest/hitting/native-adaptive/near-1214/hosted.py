"""Test a wider signed 1214 prefix with a verified disjoint split and only original AP ordinals."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

here=Path(__file__).resolve().parent
hitting=here.parent.parent
sys.path.insert(0,str(hitting/'direct-1200-1800'))
from original_ap_replay import verifier

hash256=lambda b:hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
spec=json.loads((here/'partition.json').read_bytes())
formula=Path('research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
raw=formula.read_bytes();assert hash256(raw)==spec['original_sha256']
roots=(hitting/'regional-first-four/canonical-roster.json').read_bytes();assert hash256(roots)==spec['roster_sha256']
assert json.loads(roots)[1214]==spec['canonical_guard'] and spec['guard']==[x for x in spec['canonical_guard']if x!=spec['removed_literal']]
rows=[list(map(int,r.split()[:-1]))for r in raw.decode().splitlines()[1:]]
choices=spec['alternatives'];assert len(choices)==8 and len(set(choices))==8
truth=set(spec['guard']+[-x for x in choices]);hints=spec['original_cover_hints']
for ix,j in enumerate(hints):
    c=rows[j-1];assert all(l not in truth for l in c)
    undecided=[l for l in c if -l not in truth]
    if ix==len(hints)-1:assert not undecided
    else:
        assert len(undecided)==1;truth.add(undecided[0])
replay=verifier(raw);part=int(sys.argv[1]);assert 0<=part<4
out=Path('receipts').resolve();out.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory()as td:
    work=Path(td);src=(hitting/'hitting.cpp').read_bytes();maker=hitting/'make_tree.py'
    assert gitblob(src)=='a18ccffcfde901f82e1cb84aeba3ce9dbfadaf74' and gitblob(maker.read_bytes())=='33e64fc74542c097728ce23fc26ada4007bee613'
    (work/'hitting.cpp').write_bytes(src);subprocess.run([sys.executable,str(maker)],cwd=work,check=True)
    cpp=work/'hitting_tree.cpp';code=cpp.read_text();sentinel='if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");'
    assert code.count(sentinel)==1 and code.count('proof_words>250000')==1
    cpp.write_text(code.replace(sentinel,'if(edge<0)return;').replace('proof_words>250000','proof_words>16000000'))
    subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(cpp),'-o',str(work/'hit')],check=True)
    records=[]
    for ix in [part,part+4]:
        red=choices[ix];guard=spec['guard']+[-v for v in choices[:ix]]+[red]
        inp=work/'guard';inp.write_text(' '.join(map(str,guard))+'\n');proof=work/'hitting-certificate.bin';proof.unlink(missing_ok=True)
        def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        start=time.monotonic();p=subprocess.run([str(work/'hit'),str(formula),'390','cube','guard'],cwd=work,capture_output=True,text=True,preexec_fn=no_core)
        rec={'canonical':1214,'choice':red,'ordinal':ix,'guard':guard,'exit':p.returncode,'seconds':round(time.monotonic()-start,3),'source_compiler_sha256':hash256(cpp.read_bytes()),'stdout':p.stdout[-1400:],'stderr':p.stderr[-1200:],'source_checked':False}
        if p.returncode==20:
            b=proof.read_bytes();obs=replay(b,guard);packed=gzip.compress(b,6,mtime=0)
            (out/f'red{red}.u16.gz').write_bytes(packed);rec.update(source_checked=True,raw_sha256=hash256(b),packed_sha256=hash256(packed),replay=obs)
        elif p.returncode==10:
            rs=set(map(int,next(l for l in p.stdout.splitlines()if l.startswith('model red')).split()[2:]));true=lambda x:(abs(x)in rs)==(x>0)
            assert all(map(true,guard))and all(any(map(true,r))for r in rows);rec['model']=sorted(rs)
        elif not (p.returncode==0 and 'UNKNOWN' in p.stdout or 'bounded proof output exceeded' in p.stderr):
            raise RuntimeError((rec['exit'],rec['stderr']))
        (out/f'red{red}.json').write_text(json.dumps(rec,indent=2)+'\n');records.append(rec)
        print('SUBGUARD',ix,red,rec['exit'],rec.get('raw_sha256'),json.dumps(rec.get('replay',{})),flush=True)
    (out/'scope.json').write_text(json.dumps(dict(head=os.environ['GITHUB_SHA'],source=spec,part=part,checked=[q['choice']for q in records if q['source_checked']],whole_H4_proved=False),indent=2)+'\n')
