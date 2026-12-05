"""Resume sample 323 / 3 / 1392 at an untouched signed third-host interval."""
import argparse
import ctypes
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

TRANSCRIPT='c0c624ed5401118208736d60460faabe0c389c0679edafb8a5ef532b041c87c2'
SOURCE='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
WIDE='43632892ae860022331c6357198d9d4972ce89c4'
PARENT='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7'

CHECKSUMS=[{'screen-one-bose-orbit.py': '10e5d484835eb29601ccca3f65e3d42716a30ea5cdec1016030ef8c1aefac227', 'bose-hosts.py': 'ff18bc965532c054338e0a619e3aa7201b2986b7c4ac1e398d437f00e7941c51', 'verify-filtered-bose.py': '84a76cc3b8c0fdc5dc4eb46222562e619744c23f6e63afda66a6cff8351726fc', 'check-plane-classes.cpp': '6aaca81ddd6be01c65102c2003f15a245cf32cbe6768ee42b81ca2875fd4f6bb', 'check-partial-hulls.cpp': 'bf54ea39377ebf30be80e0000cea3f6fc944c22a6f588a3b4d084cac99ceee56', 'vector-host-availability.hpp': 'de7916a759a604eb4aea811691c819db50768d0c51120e90ecb8eadfa7b79234', 'host-existence-scan.json': '4fb7a1a97e2fe8fe75d541c7df0a9702ae2eef997f7308453042088855505320'}, {'advance.py': 'e27d7083d3faa8afb1e3c70c60d2a3b68377eeaaa2b85bb12d6dc78bc8156e88', 'verify_wide.py': '90b8d6eca76dff269ec2d731bad5c2f91156533043df6252a3acf27609ca48ef', 'wide.mjs': '9a47cb58cbeac029f9db500cb67c54d76952442abcc2850d47fa3292bc4b0bf0', 'discover.mjs': '8f2025f6cab38952ba752f11ad8dc4f8a8eea5b99f76f9440fa264d22b5bb2be'}]

def require(ok,why):
    if not ok:raise ValueError(why)

def interval_allowed(a,b):
    return (a==b==135) or (1178<=a<=b<=2820)

def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('canonical','geometry','transcript','output'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--first',type=int,required=True)
    p.add_argument('--last',type=int,required=True)
    p.add_argument('--checker',type=Path)
    args=p.parse_args()
    require(interval_allowed(args.first,args.last),'Cases 1–1177 are already checkpointed; only deferred case 135 may be replayed')
    require(not sys.flags.optimize,'Assertions disabled')
    require(not args.output.exists(),'An archived result already owns this interval')
    for folder,expected in zip((args.canonical,args.geometry),CHECKSUMS):
        for name,digest in expected.items():require(sha256((folder/name).read_bytes()).hexdigest()==digest,'Changed source input '+name)
    for path in args.output.parent.glob('*.json'):
        existing=json.loads(path.read_bytes())
        if existing.get('parent_sha256')==PARENT and existing.get('third_orbit')==23:
            require(args.last<existing['first_case'] or args.first>existing['last_case'],'An existing slice already covers part of the requested range')
    raw=args.transcript.read_bytes()
    require(sha256(raw).hexdigest()==TRANSCRIPT,'Wrong 1177-case source transcript')
    saved=json.loads(raw);fixed=saved['parent_hosts'];key=sha256(canonical(fixed)).hexdigest()
    require(key==PARENT and saved['signed_case_one_based']==1177 and len(saved['prior_orbit_rows'])==1177,'Incorrect checkpoint identity')
    require([r[0] for r in saved['prior_orbit_rows'] if r[5]=='deferred geometry limit']==[135],'Unexpected deferred cases')
    sys.path.insert(0,str(args.geometry.resolve()))
    from advance import direct_table
    from verify_wide import source_table,replay
    drv=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))
    model=drv['make_base'](323);D0=source_table(args.canonical,323)
    for h in fixed:D0=direct_table(D0,model['long_orbit_seeds'][h['orbit']],h)
    rows=[];geometry={};stages={}
    with tempfile.TemporaryDirectory(prefix='w102-third-orbit-slice-') as td:
        tmp=Path(td);base=tmp/'base.json';base.write_bytes(canonical(model))
        native,opts=drv['options_after'](base,fixed)
        orbit=min(opts,key=lambda i:(len(opts[i]),i));require(orbit==23 and len(opts[orbit])==705,'Wrong orbit universe')
        choices=sorted(opts[orbit],key=lambda o:(o[3],o[4]))
        binary=args.checker.resolve() if args.checker else tmp/'plane.so'
        if args.checker:require(sha256(binary.read_bytes()).hexdigest()=='9fbfb6803f5eccec9aedb331b36b5b53115e0ca432a5ed960a492ec2bf4a3862','Unpinned binary; omit --checker to compile from checked source')
        if not args.checker:
            subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',str(args.canonical/'check-plane-classes.cpp'),'-o',str(binary)],check=True)
        binary_contents=binary.read_bytes();lib=ctypes.CDLL(str(binary));Table=ctypes.c_short*2187
        for case in range(args.first,args.last+1):
            j,sg=divmod(case-1,4);_,_,_,v,a=choices[j];sa,sv=divmod(sg,2)
            h={'orbit':orbit,'vertex_v':list(native['PG'][v]),'vertex_a':list(native['PG'][a]),'signs':[sa,sv]}
            D=direct_table(D0,model['long_orbit_seeds'][orbit],h);values=[D.get(i,-1) for i in range(2187)]
            stage,status,detail=drv['check'](lib,Table(*values))
            row={'case':case,'pg_v':v,'pg_a':a,'sign_a':sa,'sign_v':sv,'stage':stage,'code':status,'detail':detail}
            if status:
                row['classification']='CANONICAL_EXCLUSION'
            else:
                rebuilt,local=drv['reconstructed_table'](tmp,binary,base,fixed+[h])
                require(values==rebuilt and local['vector_hosts']==3,'Independent three-host reconstruction failed')
                row['host']=h;row['independent_local_replay']=local
                path=tmp/'table.json';path.write_bytes(canonical({'sample':323,'defects':sorted(D.items())}))
                try:
                    js=subprocess.run(['node','--max-old-space-size=384',str(args.geometry/'discover.mjs'),str(args.geometry/'wide.mjs'),str(path)],capture_output=True,check=True,timeout=110)
                except subprocess.TimeoutExpired:
                    row['classification']='DEFERRED_GEOMETRY';row['reason']='110-second geometry limit'
                except subprocess.CalledProcessError as e:
                    if e.returncode not in (-9,137,-6,134):raise
                    row['classification']='DEFERRED_GEOMETRY';row['reason']='Geometry memory limit'
                else:
                    result=json.loads(js.stdout)
                    if 'terminal' in result:
                        digest=sha256(canonical(result)).hexdigest()
                        row['classification']='GEOMETRY_EXCLUSION';row['obstruction']=replay(D,result);row['certificate_sha256']=digest
                        geometry[digest]=result
                    else:
                        row['classification']='SURVIVES_BOUNDED_SCREENS'
                        row['geometry']=result
            stages[row['classification']]=stages.get(row['classification'],0)+1
            rows.append(row)
    require([v['case']for v in rows]==list(range(args.first,args.last+1)),'Incomplete slice')
    doc={'sample':323,'first_host_case':3,'second_host_case':1392,'parent_sha256':PARENT,'parent_hosts':fixed,'canonical_source_commit':SOURCE,'geometry_commit':WIDE,'third_orbit':23,'signed_orbit_size':2820,'first_case':args.first,'last_case':args.last,'case_indices_one_based':True,'prior_transcript_commit':'b5d4bba6c0e30ff8d0e64307594ac2f4262e89a7','transcript_sha256':TRANSCRIPT,'counts':stages,'rows':rows,'geometry_certificates':geometry,'checker_sha256':sha256(binary_contents).hexdigest(),'ambient_completion_proved':False}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('xb') as f:f.write(canonical(doc)+b'\n')
    print('Sample 323 / 3 / 1392; orbit 23; signed cases',args.first,args.last,stages,flush=True)

if __name__=='__main__':main()
