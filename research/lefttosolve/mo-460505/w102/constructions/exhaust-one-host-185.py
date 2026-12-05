"""Exhaust one unassigned long orbit in the frozen five-host specimen."""
import ctypes as C
import hashlib
import json
import os
import runpy
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path

root=Path(__file__).resolve().parent
prior_file=root/'guarded-185-five.json'
prior=json.loads(prior_file.read_text())
base_file=root/prior['base']
env=runpy.run_path(str(root/'bose-hosts.py'),init_globals={'fragment_file':base_file})
pg,holes,options,idx,names,line,sec=(
    env[k] for k in ('PG','holes','options','idx','names','line','restline'))
native=1<<idx((0,)*6+(1,))
used=env['base_ns']
forbidden=0
remaining=set(range(36))

def live(i):
    return [t for t in options[i] if not
        (t[0]&(used|native) or t[1]&(used|forbidden) or t[2]&native)]
for record in prior['hosts']:
    i=record['orbit']
    t,=[t for t in live(i) if
        pg[t[-2]]==tuple(record['vertex_v']) and pg[t[-1]]==tuple(record['vertex_a'])]
    ns,sh,fs,v,a=t
    for p in names(sh&~native):
        for q in names(native): forbidden|=sec(p,q)
    used|=ns
    native|=sh
    forbidden|=fs
    remaining.remove(i)

choices={i:live(i) for i in sorted(remaining)}
i=min(choices,key=lambda i:(len(choices[i]),i))
candidate_count=4*len(choices[i])
print('Selected orbit',i,'signed choices',candidate_count,flush=True)
def label(x): return sum(y*3**j for j,y in enumerate(reversed(x)))
ori=[(label(v),label(tuple(-x%3 for x in v)))for v in pg]
with tempfile.TemporaryDirectory(prefix='exhaust-185-') as tmp:
    tmp=Path(tmp)
    so=tmp/'checks.so'
    table_path=tmp/'frozen.txt'
    subprocess.run(['g++','-O2','-std=c++17','-shared','-fPIC',
        str(root/'check-plane-classes.cpp'),'-o',str(so)],check=True)
    subprocess.run([sys.executable,str(root/'verify-filtered-bose.py'),str(prior_file),str(table_path)],
        env={**os.environ,'BOSE_HULL_LIBRARY':str(so)},check=True,capture_output=True)
    table=[-1]*2187
    for row in table_path.read_text().splitlines():
        d,v=map(int,row.split())
        table[d]=v
    lib=C.CDLL(str(so));w=(C.c_int*7)();s=(C.c_longlong*3)();n=C.c_int()
    rejected=Counter();rows=[];surviving=[];direct_hulls={}
    for ns,sh,fs,v,a in choices[i]:
        h=holes[i]
        G1=line(h,a)&~(1<<a)
        G2=line(a,v)&~(1<<v)
        for sig in product(range(2),repeat=2):
            D=(C.c_short*2187)(*table)
            for mask,value in [(G1,ori[a][sig[0]]),(G2,ori[v][sig[1]]),(sh,0)]:
                for p in names(mask):
                    for u in ori[p]:
                        assert D[u] in (-1,value)
                        D[u]=value
            status=lib.check_partial(D,w)
            stage='mandatory triangle'
            if not status:
                n=C.c_int()
                status=lib.check_host_forcing(D,w,C.byref(n))
                stage='forced host'
            if not status:
                n=C.c_int()
                status=lib.possible_vector_hosts(D,w,s,C.byref(n))
                stage='translated planes and host existence'
            record={'orbit':i,'vertex_v':pg[v],'vertex_a':pg[a],'signs':sig}
            shorthand=[v,a,*sig]
            if status:
                rejected[f'{stage}:{status}']+=1
                witness=list(w[:3 if stage=='mandatory triangle' else 4 if stage=='forced host' else 7])
                rows.append([*shorthand,stage,status,witness])
            else:
                surviving.append(record)
                rows.append([*shorthand,'survived',0,[]])
            if len(rows)%250==0: print(len(rows),'/',candidate_count,dict(rejected),flush=True)
    result={'base':base_file.name,'frozen_five':prior_file.name,
        'frozen_sha256':hashlib.sha256(prior_file.read_bytes()).hexdigest(),
        'selected_orbit_zero_based':i,
        'unsigned_counts_by_unassigned_orbit':{str(k):len(x)for k,x in choices.items()},
        'all_three_spaces_through_one_support':121,'signed_models_per_three_space_before_filtering':108,
        'selected_signed_models_after_frozen_incidence_and_cap_constraints':candidate_count,
        'visited':len(rows),'first_rejection_histogram':dict(rejected),
        'survivors':surviving,'witnesses':rows}
    assert len(rows)==candidate_count and len({tuple(row[:4])for row in rows})==candidate_count
    out=root/'exact-one-host-185.json'
    out.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if surviving:
        best={**prior,'hosts':prior['hosts']+[surviving[0]],
            'origin':'first surviving signed model in exact-one-host-185.json'}
        (root/'guarded-185-six.json').write_text(json.dumps(best,indent=2)+'\n')
    print('done',len(rows),dict(rejected),'survived',len(surviving),flush=True)
