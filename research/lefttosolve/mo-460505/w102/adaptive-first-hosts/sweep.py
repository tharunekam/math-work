"""Search only the remaining sample-227 orbit-0 placements using forced intersections."""
import argparse
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time
from replay import assigned_table, demand, encode, neg, replay, source_table

HERE=Path(__file__).resolve().parent
PARENT='research/lefttosolve/mo-460505/w102'
SCOPE=PARENT+'/adaptive-first-hosts'
WORKFLOW='.github/workflows/w102-adaptive-first.yml'
REF='refs/heads/research/math-fleet/w102'
ORIGINAL='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
DETECTOR='d394752bf23d0011f60b5ca5abad085be80d044b'
GUARDS=[SCOPE+'/'+name for name in ('sweep.py','discover.mjs','replay.py','dynamic-frontier.json')]+[WORKFLOW]
CASE_COUNT=4212
STRIDE=8
LANES=4


def binary(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()


def git(*args,env=None,data=None,check=True):
    return subprocess.run(['git',*args],input=data,stdout=subprocess.PIPE,env=env,check=check)


def rev(spec):
    return git('rev-parse','--verify',spec).stdout.decode().strip()


def fresh():
    git('fetch','--quiet','--no-tags','--depth=1','origin',REF)
    tip=rev('FETCH_HEAD')
    for name in GUARDS:
        demand(rev(tip+':'+name)==rev(os.environ['GITHUB_SHA']+':'+name),'Changed search source '+name)
    return tip


def append_receipt(path,body,tmp):
    blob=git('hash-object','-w','--stdin',data=body).stdout.decode().strip()
    env={**os.environ,'GIT_INDEX_FILE':str(tmp/'index')}
    for i in range(8):
        tip=fresh()
        if git('ls-tree',tip,'--',path).stdout:
            demand(rev(tip+':'+path)==blob,'Conflicting immutable case interval')
            return tip
        git('read-tree',tip,env=env)
        git('update-index','--add','--cacheinfo','100644,'+blob+','+path,env=env)
        tree=git('write-tree',env=env).stdout.decode().strip()
        title='mo-460505: record adaptive missing-line screens for '+Path(path).stem
        commit=git('commit-tree',tree,'-p',tip,'-m',title).stdout.decode().strip()
        if git('push','--porcelain','origin',commit+':'+REF,check=False).returncode==0:return commit
        time.sleep(min(2**i,15))
    raise RuntimeError('Unable to safely append an interval to W102')


def run(lane):
    demand(os.environ['GITHUB_REF']==REF and os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work',
           'Unexpected repository/ref')
    demand(rev('HEAD')==os.environ['GITHUB_SHA'] and not sys.flags.optimize,'Unexpected checkout or optimization')
    cfg={'fixed_commit':'f4e3e6538fadc6ac3438c3393574b6c25dcd404d',
         'fixed_path':PARENT+'/constructions/sample-227-first-host-template.json',
         'fixed_sha256':'c55b8caa7996d5b9e8c99eac95cc025b25706584979f290246398e87a6061b5d',
         'excluded_one_based':[1,2,1405,1406,2809,2810]}
    with tempfile.TemporaryDirectory(prefix='w102-missing-line-') as td:
        tmp=Path(td)
        frontier=json.loads((HERE/'dynamic-frontier.json').read_bytes())
        dynamic_commit='80543e5ea3bc4212ae1300648a6e770fd5a0ccea'
        dynamic_file=PARENT+'/constructions/sample-227-fixed-seeds-independent-receipt.json'
        for commit in (ORIGINAL,DETECTOR,cfg['fixed_commit'],dynamic_commit):
            git('fetch','--quiet','--depth=1','--no-tags','origin',commit)
            demand(rev('FETCH_HEAD')==commit,'Failed immutable checkout')
        src=tmp/'source';src.mkdir()
        arc=tmp/'in.tar'
        git('archive','--output='+str(arc),ORIGINAL+':'+PARENT+'/constructions')
        subprocess.run(['tar','-xf',str(arc),'-C',str(src)],check=True)
        detector=tmp/'find-forced-intersections.mjs'
        detector.write_bytes(git('show',DETECTOR+':'+PARENT+'/constructions/'+detector.name).stdout)
        fixed=git('show',cfg['fixed_commit']+':'+cfg['fixed_path']).stdout
        demand(sha256(fixed).hexdigest()==cfg['fixed_sha256'],'Fixed-template certificate changed')
        fixed_cases=cfg['excluded_one_based']
        skip=set(fixed_cases)
        demand(len(skip)==len(fixed_cases) and 1 in skip and all(type(i) is int and 1<=i<=CASE_COUNT for i in skip),
               'Invalid fixed-template exclusion list')
        fixed_result=json.loads(fixed)
        demand(fixed_result['sample_index']==227 and fixed_result['orbit']==0
               and fixed_result['signed_placements']==CASE_COUNT
               and fixed_result['unclassified_by_fixed_template']==4206
               and skip=={x['case_id'] for x in fixed_result['excluded']}, 'Wrong fixed-template manifest')
        dynamic=json.loads(git('show',dynamic_commit+':'+dynamic_file).stdout)
        eligible=frontier['eligible_one_based']
        demand(frontier['source_commit']==dynamic_commit and dynamic['placements']==CASE_COUNT
               and dynamic['order_sha256']==fixed_result['ordered_placements_sha256']
               and eligible==sorted(set(eligible)) and len(eligible)==dynamic['unclassified']==1145
               and set(eligible)<=set(range(1,CASE_COUNT+1)), 'Invalid dynamic frontier')
        old_skip=skip
        skip=set(range(1,CASE_COUNT+1))-set(eligible)
        excluded_digest=sha256(json.dumps(sorted(skip),separators=(',',':')).encode()).hexdigest()
        demand(old_skip<=skip and len(skip)==dynamic['excluded']==3067
               and excluded_digest==dynamic['excluded_ids_sha256']==frontier['excluded_ids_sha256']
               and dynamic['counts']=={'forced-nonnative-line-with-native-hole':3013,'first-seed-oversized':54},
               'Invalid exclusion provenance or IDs')
        driver=runpy.run_path(str(src/'screen-one-bose-orbit.py'))
        base=tmp/'bare.json';base.write_bytes(binary(driver['make_base'](227)))
        tools,options=driver['options_after'](base,[])
        orbit=min(options,key=lambda i:(len(options[i]),i))
        unsigned=sorted(options[orbit],key=lambda t:(t[3],t[4]))
        demand(orbit==0 and 4*len(unsigned)==CASE_COUNT,'Unexpected first-host orbit or count')
        baseD,first_orbit=source_table(src)
        pg=tools['PG']; label=[encode(v) for v in pg]
        states=[]
        for _,short,_,v,a in unsigned:
            for signs in product(range(2),repeat=2):
                states.append((v,a,short,signs))
        positions=[[v,a,*signs] for v,a,short,signs in states]
        order_hash=sha256(json.dumps(positions,separators=(',',':')).encode()).hexdigest()
        demand(order_hash==fixed_result['ordered_placements_sha256'],'Incorrect canonical placement order')
        for record in fixed_result['excluded']:
            demand(positions[record['case_id']-1]==record['placement'],'Incorrect fixed exclusion position')
        # Exclude the results subtree from the stable research-code identity across reruns.
        rules={n:rev(os.environ['GITHUB_SHA']+':'+n) for n in GUARDS}
        key=sha256(binary(rules)).hexdigest()[:16]
        tip=fresh()
        completed={x.decode() for x in git('ls-tree','-r','--name-only','-z',tip,'--',SCOPE+'/results/'+key).stdout.split(b'\0') if x}
        # Reuse any surviving-domain work finished by the six-exclusion pilot.
        prior_root=SCOPE+'/results/1f4e0ccd581b3be8/'
        prior={}
        for entry in git('ls-tree','-r','--name-only','-z',tip,'--',prior_root).stdout.split(b'\0'):
            if not entry:continue
            name=entry.decode()
            old=json.loads(git('show',tip+':'+name).stdout)
            demand(old['original_commit']==ORIGINAL and old['detector_commit']==DETECTOR
                   and old['source_blobs'][SCOPE+'/replay.py']==rules[SCOPE+'/replay.py']
                   and old['source_blobs'][SCOPE+'/discover.mjs']==rules[SCOPE+'/discover.mjs'],
                   'Different pilot algorithm')
            for row in old['rows']:
                i=row['case_one_based']
                if i not in skip:
                    demand(i not in prior,'Duplicated pilot case')
                    prior[i]=(name,rev(tip+':'+name),row)
        deadline=time.monotonic()+39*60
        bounds=[(i,i+3) for i in range(1,17,4)]
        bounds.extend((i,min(CASE_COUNT,i+STRIDE-1)) for i in range(17,CASE_COUNT+1,STRIDE))
        for start,end in bounds[lane::LANES]:
            ids=[i for i in range(start,end+1) if i not in skip]
            if not ids:continue
            path=SCOPE+f'/results/{key}/cases-{start:04d}-{end:04d}.json'
            if path in completed:continue
            if time.monotonic()>=deadline:break
            results=[]
            for i in ids:
                v,a,short,signs=states[i-1]
                host={'orbit':0,'vertex_a':list(pg[a]),'vertex_v':list(pg[v]),'signs':list(signs)}
                D=assigned_table(baseD,first_orbit,host)
                # Rebuild the host increment independently from the canonical mask
                # enumeration before trusting its association with this case number.
                maskD=dict(baseD);h=tools['holes'][0]
                va=neg(label[a]) if signs[0] else label[a]
                vv=neg(label[v]) if signs[1] else label[v]
                for mask,t in ((tools['line'](h,a)&~(1<<a),va),(tools['line'](a,v)&~(1<<v),vv),(short,0)):
                    for point in tools['names'](mask):
                        for d in (label[point],neg(label[point])):
                            demand(maskD.setdefault(d,t)==t,'Canonical mask conflict')
                demand(maskD==D,'Direct incidence and canonical mask disagree')
                pairs=sorted(D.items());data=tmp/'table.json'
                data.write_bytes(binary({'placement':i,'defects':pairs}))
                row={'case_one_based':i,'host':host,'projective_indices':[v,a],
                     'assigned_directed_differences':len(D),'table_sha256':sha256(binary(pairs)).hexdigest()}
                if i in prior:
                    name,blob,old_row=prior[i]
                    demand(all(old_row.get(k)==v for k,v in row.items()),'Different pilot case identity')
                    if old_row['status']=='EXCLUDED':
                        demand(replay(D,old_row['certificate'])==old_row['obstruction'],'Pilot certificate failure')
                    else:
                        demand(old_row['status']=='UNRESOLVED' and 'reason' in old_row,'Unexpected pilot outcome')
                    results.append({**old_row,'reused_receipt':name,'reused_receipt_blob':blob})
                    print('case',i,'reused',blob,flush=True)
                    continue
                try:
                    proc=subprocess.run(['node','--max-old-space-size=2304',str(HERE/'discover.mjs'),str(detector),str(data)],
                                        timeout=75,capture_output=True,check=True)
                except subprocess.TimeoutExpired:
                    row.update(status='UNRESOLVED',reason='75-second single-case bound')
                else:
                    proof=json.loads(proc.stdout)
                    demand(proof['placement']==i,'Detector returned a different case')
                    if 'terminal' in proof:
                        kind=replay(D,proof)
                        row.update(status='EXCLUDED',obstruction=kind,certificate=proof)
                    else:
                        demand('unresolved' in proof,'Malformed unresolved result')
                        row.update(status='UNRESOLVED',reason=proof['unresolved'])
                results.append(row)
                print('case',i,row['status'],row.get('obstruction',row.get('reason')),flush=True)
            receipt={'first_case':start,'last_case':end,'original_commit':ORIGINAL,'detector_commit':DETECTOR,
                     'fixed_commit':cfg['fixed_commit'],'fixed_sha256':cfg['fixed_sha256'],'source_blobs':rules,
                     'trigger_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],
                     'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'dynamic_reference':dynamic_commit,'dynamic_excluded_ids_sha256':excluded_digest,
                     'previously_excluded_in_interval':sorted(skip.intersection(range(start,end+1))),
                     'rows':results,'ambient_completion_proved':False}
            commit=append_receipt(path,binary(receipt),tmp)
            print('PUBLISHED',commit,path,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lane',type=int,choices=range(LANES),required=True)
    run(p.parse_args().lane)
