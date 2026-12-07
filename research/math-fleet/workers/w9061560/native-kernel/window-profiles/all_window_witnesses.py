"""Recheck the full search independently and bind all 15 initial states to the actual four Lean proofs."""
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import gzip,hashlib,json,re,subprocess

D=Path(__file__).resolve().parent
W=D.parent
P=D/'ordinary/profiles'
submission=W/'balanced-repaired'
groups=json.loads((submission/'groups.json').read_bytes())
bound=json.loads((submission/'verification-clean.json').read_bytes())
assert sorted(sum(groups,[]))==list(range(15)) and len(groups)==4
prog=D/'ordinary/verify_profile'
def read(k):
    p=P/f'profile{k}.windows'
    try:return p.read_bytes()
    except FileNotFoundError:return gzip.decompress(p.with_suffix('.windows.gz').read_bytes())
def blob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def run(k,data):
    return subprocess.run([prog,P/f'profile{k}.units'],input=data,capture_output=True)
roles={}
for role,indices in enumerate(groups,1):
    source='proofs/'+bound['problem']+'.R1.H'+str(role)+'.lean'
    code=(submission/source).read_bytes();text=code.decode()
    assert blob(code) in str(bound['files'][source])
    collect=[]
    for local,k in enumerate(indices):
        units=[[int(v) for v in l.split()]for l in (P/f'profile{k}.units').read_text().splitlines()]
        expected={(108,1),(110,1),(97,-1),(103,-1),(109,-1),(217,-1)}
        expected.update((56+2*j,-1) for j in range(k))
        if k<14:expected.add((56+2*k,1))
        assert set(map(tuple,units))==expected and len(expected)==len(units)
        for label,sign in [('red',1),('blue',-1)]:
            matches=re.findall(r'^def '+label+str(local)+r' : Nat := (0x[0-9a-fA-F]+)\s*$',text,re.M)
            assert len(matches)==1 and int(matches[0],16)==sum(1<<x for x,v in expected if v==sign)
        cert=read(k);out=run(k,cert)
        assert out.returncode==0 and not out.stderr,(k,out.stderr)
        nodes,leaves,depth=map(int,out.stdout.split())
        assert 2*nodes==len(cert)
        py=P/f'profile{k}.json'
        if py.exists():
            previous=json.loads(py.read_bytes())
            assert (nodes,leaves,depth,sha256(cert).hexdigest())==(previous['nodes'],previous['blue_terminal_windows'],previous['max_added_red'],previous['trace_sha256'])
        collect.append({'profile':k,'nodes':nodes,'terminal_progressions':leaves,'max_red_depth':depth,
                       'trace_sha256':sha256(cert).hexdigest(),'unit_sha256':sha256((P/f'profile{k}.units').read_bytes()).hexdigest()})
        print('validated',role,k,nodes,leaves,flush=True)
    roles['H'+str(role)]={'upstream_path':source,'git_blob':blob(code),'byte_length':len(code),'cases':collect}
unit=read(12)
for corrupt in [unit[:-2],unit+b'\0\0',b'\xff\xff'+unit[2:]]:
    assert run(12,corrupt).returncode==1
cases=[j for r in roles.values()for j in r['cases']]
record={'utc':datetime.now(timezone.utc).isoformat(),'exact_target':bound['problem'],'clean_fork_commit':bound['head'],
    'source_files':roles,'profiles':len(cases),'nodes':sum(j['nodes']for j in cases),
    'terminal_progressions':sum(j['terminal_progressions']for j in cases),'three_negative_controls':'truncated, extended and out-of-range certificate each rejected',
    'source_sha256':sha256((D/'verify_profile.cpp').read_bytes()).hexdigest(),'certificate_compiler':subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
    'compilation':'c++ -Wall -Wextra -pedantic -O3 -std=c++20 verify_profile.cpp -o ordinary/verify_profile',
    'replay':'python all_window_witnesses.py','alternative_search':'generate with GREEN_WINDOW_LIMIT=14000000 python solve_profiles.py',
    'scope':'All four exact seed partitions independently verified by exhaustive finite coloring. Hosted stock Lean release remains separate.'}
(submission/'all-four-window-obstructions.json').write_text(json.dumps(record,indent=2)+'\n')
print('COMPLETE',record['profiles'],record['nodes'],record['terminal_progressions'],flush=True)
