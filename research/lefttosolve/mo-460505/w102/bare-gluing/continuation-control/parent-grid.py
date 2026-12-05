"""Independently checkpoint every signed second host of sample 323 first case 3."""
import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
from itertools import product
from functools import lru_cache
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

BASE='research/lefttosolve/mo-460505/w102/bare-gluing'
DEEP=BASE+'/deeper'
SCOPE=DEEP+'/positive-323'
CTL=BASE+'/continuation-control'
PLAN=CTL+'/parent-domains/sample-323-orbit-13.json'
FLOW='.github/workflows/w102-parent-grid.yml'
BASESHA='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
sys.path.insert(0,str(Path(SCOPE).resolve()))
import extend as E

def insist(v,m):
    if not v:raise ValueError(m)

def real_tip():
    return E.fresh_tip()

def compact(doc):return E.canonical(doc)+b'\n'

def load_path(tip,path):
    if not E.git('ls-tree',tip,'--',path).stdout:return None
    return json.loads(E.git('show',tip+':'+path).stdout)

def prepare(tmp):
    sha=os.environ['GITHUB_SHA']
    insist(os.environ['GITHUB_REF']==E.REF and os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work'
           and E.rev('HEAD')==sha and not sys.flags.optimize,'Unauthorized checkout')
    fixed_tip=E.fresh_tip
    def guarded():
        head=fixed_tip()
        for p in (CTL+'/parent-grid.py',FLOW,PLAN):
            insist(E.rev(head+':'+p)==E.rev(sha+':'+p),'Scoped recovery input changed '+p)
        return head
    E.fresh_tip=guarded
    m=load_path(sha,PLAN)
    insist(m['scope']=='sample-323-first-host-3-compulsory-second-orbit' and m['prefix_sha256']==E.PREFIX and
           m['source_commit']==BASESHA==E.SOURCE and m['signed_placements']==3420 and m['orbit']==13
           and m['lanes']==4 and m['signed_chunk_size']==128,'Incorrect domain manifest')
    for commit in (E.SOURCE,E.ROOTS):
        E.git('fetch','--quiet','--depth=1','--no-tags','origin',commit)
        insist(E.rev('FETCH_HEAD')==commit,'Source mismatch')
    archive=tmp/'source.tar';src=tmp/'canonical';src.mkdir()
    E.git('archive','--output='+str(archive),E.SOURCE+':'+E.WORKER+'/constructions')
    subprocess.run(['tar','-xf',str(archive),'-C',str(src)],check=True)
    start=DEEP+'/results/25dcce1340f4c68e/extensions/positive-323-3.json'
    b=E.git('show',E.ROOTS+':'+start).stdout
    insist(sha256(b).hexdigest()==E.ROOT_HASH,'Initial accepted root receipt mismatch')
    hosts=json.loads(b)['hosts'];insist(E.ident(hosts)==E.PREFIX,'Wrong host')
    spec=importlib.util.spec_from_file_location('parent_exact',src/'screen-one-bose-orbit.py')
    driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver)
    base=tmp/'base.json';base.write_bytes(compact(driver.make_base(323)))
    hf=tmp/'host.json';hf.write_bytes(compact(hosts))
    geometry,opts=driver.options_after(base,hosts);orb=min(opts,key=lambda i:(len(opts[i]),i))
    choices=sorted(opts[orb],key=lambda q:(q[3],q[4]))
    insist(orb==13 and len(choices)==855 and set(opts)==set(range(36))-{9},'Canonical unsigned domain differs')
    checker=tmp/'checks.so'
    subprocess.run(['g++','-O1','-std=c++17','-shared','-fPIC',str(src/'check-plane-classes.cpp'),'-o',str(checker)],check=True)
    return src,driver,geometry,choices,hosts,hf,checker

def part_path(a,b):return SCOPE+f'/intervals/{E.PREFIX}/signed-{4*a:05d}-{4*b:05d}.json'

@lru_cache(maxsize=1)
def projective_points():
    return sorted({min(v,tuple(-x%3 for x in v)) for v in product((0,1,2),repeat=7) if any(v)})

def validate_chunk(doc,choices,hosts,a,b):
    expect=[[v,h,*sg]for _,_,_,v,h in choices[a:b]for sg in product((0,1),repeat=2)]
    meta=doc['durable_interval'];w=doc['witnesses']
    insist(meta['node']==E.PREFIX and meta['signed_range']==[4*a,4*b] and meta['source_commit']==E.SOURCE and
           doc['sample_index']==323 and doc['sample_sha256']==E.SAMPLE and doc['input_hosts']==hosts and
           doc['input_host_sha256']==E.PREFIX and doc['selected_orbit_zero_based']==13 and doc['enumeration_exhausted']
           and doc['signed_placements_checked']==len(w)==len(expect) and [x[:4]for x in w]==expect and
           Counter(x[4]+':'+str(x[5])for x in w)==doc['outcomes'],'Wrong signed checkpoint')
    kept=[x for x in w if not x[5]]
    insist(len(kept)==len(doc['survivors']),'Missing surviving reconstruction')
    for w,child in zip(kept,doc['survivors']):
        local=child['independent_local_replay'];accepted=child['host'];pg=projective_points()
        insist(accepted=={'orbit':13,'vertex_v':list(pg[w[0]]),'vertex_a':list(pg[w[1]]),'signs':w[2:4]},'Survivor does not match signed row')
        insist(w[6]==child['global_necessary_checks'] and local['vector_hosts']==2 and local['every_triangle_class_passes_forced_join_test']
               and local['theorem_complete'] is False,'Missing independent survivor audit')

def worker(lane,tmp,driver,geometry,choices,hosts,hf,checker):
    until=time.monotonic()+35*60
    for i,a in enumerate(range(0,len(choices),32)):
        if i%4!=lane:continue
        b=min(a+32,len(choices));path=part_path(a,b)
        previous=load_path(real_tip(),path)
        if previous is not None:
            validate_chunk(previous,choices,hosts,a,b);continue
        if time.monotonic()>until:
            print('Bounded worker stopped at a saved interval.',flush=True);break
        driver.options_after=lambda _b,_h:(geometry,{13:choices[a:b]})
        doc=json.loads(E.canonical(driver.screen(323,hf,0,checker)))
        doc['durable_interval']={'node':E.PREFIX,'signed_range':[4*a,4*b],'source_commit':E.SOURCE,
                                 'trigger_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],
                                 'attempt':os.environ['GITHUB_RUN_ATTEMPT']}
        validate_chunk(doc,choices,hosts,a,b)
        head=E.publish_files({path:compact(doc)},f'mo-460505: verify signed second-host placements {4*a+1} through {4*b} of sample 323 case 3',tmp)
        print('PUBLISHED interval',head,4*a,4*b,'survivors',len(doc['survivors']),flush=True)

def reconcile(tmp,src,choices,hosts,checker):
    tip=real_tip();missing=[];evidence=[]
    for a in range(0,len(choices),32):
        b=min(a+32,len(choices));path=part_path(a,b);chunk=load_path(tip,path)
        if chunk is None:missing.append([4*a,4*b])
        else:validate_chunk(chunk,choices,hosts,a,b);evidence.append(path)
    if missing:
        baseline=os.environ['GITHUB_SHA']
        new=any(not E.git('ls-tree',baseline,'--',path).stdout for path in evidence)
        print('Missing signed intervals',missing,'new scientific checkpoint',new,flush=True)
        return new
    # All canonical strips exist. The original depth-first engine independently compares each
    # reconstructed signed row with its exact enumerator and joins the full outcome census.
    result,additional=E.node_chunks(src,checker,hosts,E.PREFIX,tmp,time.monotonic()+120)
    insist(result is not None and additional==0,'Incomplete or unexpectedly new interval during aggregation')
    children=E.audit(result,hosts);raw=compact(result)
    node={'node':E.PREFIX,'root_index':3,'root_index_base':1,'depth':1,'input_hosts':hosts,
          'source_commit':E.SOURCE,'roots_commit':E.ROOTS,'root_census_sha256':E.ROOT_HASH,
          'trigger_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],
          'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'sample':323,'selected_orbit':13,'signed_placements':3420,
          'outcomes':result['outcomes'],'survivors':children,'enumeration_exhausted':True,
          'receipt_sha256':sha256(raw).hexdigest(),'ambient_completion_proved':False,'full_prefixes_awaiting_model_verification':[]}
    prior=load_path(tip,SCOPE+'/nodes/'+E.PREFIX+'.json')
    if prior is None:E.publish(E.PREFIX,compact(node),raw,tmp)
    else:
        saved=E.git('show',tip+':'+SCOPE+'/receipts/'+E.PREFIX+'.json').stdout
        insist(E.audit(json.loads(saved),hosts)==children and prior['receipt_sha256']==sha256(saved).hexdigest(),'Conflicting completed root')
    crossing=load_path(tip,SCOPE+'/template-bank/three-certificate-bank.json')
    positives={i for i,w in enumerate(result['witnesses'],1)if w[5]==0}
    old={row['case_id'] for row in crossing['matched_rows']}
    report={'sample':323,'first_host_case':3,'parent_sha256':E.PREFIX,'signed_placements':3420,'orbit':13,
            'canonical_outcomes':result['outcomes'],'canonical_survivors':sorted(positives),'template_bank_commit':'2ba00adb23f9391ac9a403c47d413dee28c68ac0',
            'template_matches':len(old),'canonical_survivors_closed_by_templates':sorted(positives&old),
            'remaining_after_both_screens':sorted(positives-old),'first_case_one_based':True,'ambient_completion_proved':False}
    out=SCOPE+'/parent-census/combined.json'
    current=load_path(real_tip(),out)
    if current is None:E.publish_files({out:compact(report)},'mo-460505: combine the complete 3420 second-host census with 144 template exclusions',tmp)
    else:insist(current==report,'Combined frontier differs')
    print('COMPLETE',result['outcomes'],'after templates',len(positives-old),flush=True);return False

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lane',type=int,choices=range(4));p.add_argument('--reconcile',action='store_true');args=p.parse_args()
    insist((args.lane is None)==args.reconcile,'Choose a worker or the reconciliation step')
    with tempfile.TemporaryDirectory(prefix='w102-parent-recovery-')as td:
        tmp=Path(td);src,drv,g,choices,hosts,hf,checker=prepare(tmp)
        if args.reconcile:
            more=reconcile(tmp,src,choices,hosts,checker)
            with open(os.environ['GITHUB_OUTPUT'],'a')as f:print('more='+str(more).lower(),file=f)
        else:worker(args.lane,tmp,drv,g,choices,hosts,hf,checker)
if __name__=='__main__':main()
