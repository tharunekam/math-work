"""Targeted exact Q5 completions with fixed facet and nearby vertical set."""
from pathlib import Path
from itertools import combinations
from datetime import datetime,timezone
from collections import Counter
import hashlib
import json
import subprocess
import tempfile
import time
from check_direction_witnesses import summary
from direction_targeted_qi import qvalue
from verify_joint_normal_witness import verify_file

ROOT=Path(__file__).resolve().parent


def export_example(label,fixed,sites,variable,which):
    A=[(v,v^(1<<j))for v in range(16)for j in range(4)if not(v>>j)&1]
    E={e for k,e in enumerate(A)if(fixed>>k)&1}
    E|={(a+16,b+16)for k,(a,b)in enumerate(A)if(variable>>k)&1}
    E|={(v,v+16)for v in range(16)if(sites>>v)&1}
    stars=[0]*32
    for a,b in E:stars[a]|=a^b;stars[b]|=a^b
    dat={'summary':summary(5,E),'edges':sorted(E),'directional_terms':[qvalue(stars,i)for i in range(5)],
         'fixed_facet_case':label,'classification':which}
    path=ROOT/f'q5-fixed-facet-{which}-example.json'
    path.write_text(json.dumps(dat,indent=2)+'\n')
    if which=='joint':
        rec=verify_file(path)
        (ROOT/f'q5-fixed-facet-{which}-direct-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
    return dat['summary']


if __name__=='__main__':
    start=time.monotonic();source=ROOT/'joint-flow-milp-q5-positive-Q0.json';raw=json.loads(source.read_text());E={tuple(e)for e in raw['edges']}
    A=[(v,v^(1<<j))for v in range(16)for j in range(4)if not(v>>j)&1]
    records=[];cpp=ROOT/'q5_fixed_facet_search.cpp';found_dir=False;found_joint=False
    with tempfile.TemporaryDirectory(dir=ROOT)as tmp:
        exe=Path(tmp)/'search'
        proc=subprocess.run(['g++','-std=c++20','-O3','-Wall','-Wextra','-Werror','-o',str(exe),str(cpp)],capture_output=True,text=True,check=True)
        assert proc.stderr==''
        for i in range(5):
            ins=lambda z:(z&((1<<i)-1))|((z>>i)<<(i+1))
            orig=sum(1<<z for z in range(16)if(ins(z),ins(z)|(1<<i))in E)
            vertical={orig}
            vertical.update(orig^(1<<v)for v in range(16))
            vertical.update(orig^(1<<a)^(1<<b)for a in range(16)for b in range(16)if(orig>>a)&1 and not(orig>>b)&1)
            for side in range(2):
                fixed=sum(1<<k for k,(a,b)in enumerate(A)if tuple(sorted((ins(a)|(side<<i),ins(b)|(side<<i))))in E)
                cases=[f'axis{i}_side{side}_v{s} {fixed} {s}'for s in sorted(vertical)]
                p=subprocess.run([str(exe)],input='\n'.join(cases)+'\n',text=True,capture_output=True,check=True)
                out=[json.loads(x)for x in p.stdout.splitlines()]
                assert len(out)==len(cases)
                records.extend(out)
                for r in out:
                    if r['example_direction_masks']and not found_dir:
                        print('DIRECTION-CANDIDATE',r['label'],export_example(r['label'],fixed,r['sites'],r['example_direction_masks'][0],'direction'),flush=True);found_dir=True
                    if r['example_joint_masks']and not found_joint:
                        print('JOINT-CANDIDATE',r['label'],export_example(r['label'],fixed,r['sites'],r['example_joint_masks'][0],'joint'),flush=True);found_joint=True
            print('AXIS',i,'cases_so_far',len(records),'positive_dir',sum(r['positive_D_direction_normal']for r in records),
                  'positive_joint',sum(r['positive_D_joint_normal']for r in records),flush=True)
    keys=['nodes','maximal_facets','at_least_40_edges','positive_D','positive_D_and_saturated','positive_D_direction_normal','positive_D_joint_normal']
    total={k:sum(r[k]for r in records)for k in keys}
    receipt={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
             'scope':'Complete conditional searches for each stated fixed-facet/vertical pair; overlapping cases are counted separately. Not an exhaustive Q5 exclusion.',
             'source':source.name,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
             'cpp_sha256':hashlib.sha256(cpp.read_bytes()).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'cases':len(records),'total_case_counts':total,'seconds':time.monotonic()-start,'records':records}
    (ROOT/'q5-fixed-facet-search-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('TOTAL',len(records),total,'seconds',receipt['seconds'],flush=True)
