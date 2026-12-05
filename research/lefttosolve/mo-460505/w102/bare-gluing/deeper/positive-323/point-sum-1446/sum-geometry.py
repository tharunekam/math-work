"""Independently test each canonical nonzero sum against conditional plane intersections."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess,sys,tempfile

def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()

def need(ok,explanation):
    if not ok:raise ValueError(explanation)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for field in ('canonical','geometry','primary-bank','second-bank','original-bank','input','output'):
        p.add_argument('--'+field,type=Path,required=True)
    a=p.parse_args()
    sys.path.insert(0,str(a.geometry.resolve()))
    import verify_wide as V
    V.add=lru_cache(maxsize=150000)(V.add)
    V.sub=lru_cache(maxsize=150000)(V.sub)
    V.neg=lru_cache(maxsize=2187)(V.neg)
    d=1446
    base=V.source_table(a.canonical,323)
    raw=a.input.read_bytes()
    source=json.loads(raw)
    lo,hi=source['sum_range_half_open']
    need(source['sample']==323 and source['direction']==d and source['canonical_source_commit']=='b64214ec2bc8459016e98b38bdd3a4be5cb333ce' and
         [r[0] for r in source['rows']]==list(range(lo,hi)) and 0<hi-lo<=64,'Invalid canonical source or range')
    known={}
    for path in (a.primary_bank,a.second_bank):
        for h,record in json.loads(path.read_bytes())['proof_bank'].items():
            proof=record['certificate']
            need(sha256(canonical(proof)).hexdigest()==h,'Certificate commitment differs')
            known[h]=proof
    for record in json.loads(a.original_bank.read_bytes())['proof_bank']:
        proof=record['proof'];known[sha256(canonical(proof)).hexdigest()]=proof
    positive=[r for r in source['rows'] if r[2]=='survived']
    records=[];proofs={}
    with tempfile.TemporaryDirectory() as td:
        filename=Path(td)/'table.json'
        for t,z,stage,status,checks in positive:
            need(z==V.sub(t,d) and len({0,d,z})==3 and status==0 and checks['relations_tested']>0,'Invalid canonical positive')
            seed=(0,d,z);diffs={V.sub(x,y) for x in seed for y in seed if x!=y}
            need(len(diffs)==6 and V.add(d,z)==t,'Wrong translation orbit')
            D=dict(base)
            for diff in diffs:need(D.setdefault(diff,t)==t,'Translated orbit contradicts prescribed geometry')
            transferred=None
            for h,c in known.items():
                try:kind=V.replay(D,c)
                except ValueError:continue
                transferred=(h,c,kind)
                break
            if transferred:
                h,c,kind=transferred;proofs[h]=c
                records.append({'sum':t,'third':z,'status':'EXCLUDED','kind':kind,'proof_sha256':h,'method':'transfer'})
                continue
            filename.write_bytes(canonical({'sample':323,'defects':sorted(D.items())}))
            try:
                x=subprocess.run(['node','--max-old-space-size=320',str(a.geometry/'discover.mjs'),str(a.geometry/'wide.mjs'),str(filename)],
                                 capture_output=True,check=True,timeout=20)
                c=json.loads(x.stdout)
            except subprocess.TimeoutExpired:
                records.append({'sum':t,'third':z,'status':'UNRESOLVED','reason':'20-second geometry limit'});continue
            except subprocess.CalledProcessError as err:
                if err.returncode not in (-9,-6,134,137):raise
                records.append({'sum':t,'third':z,'status':'UNRESOLVED','reason':'geometry memory limit'});continue
            if 'terminal' in c:
                kind=V.replay(D,c);h=sha256(canonical(c)).hexdigest();proofs[h]=c
                records.append({'sum':t,'third':z,'status':'EXCLUDED','kind':kind,'proof_sha256':h,'method':'conditional hull discovery'})
            else:
                need('unresolved'in c and 'metrics'in c,'Unknown detector output')
                records.append({'sum':t,'third':z,'status':'UNRESOLVED','reason':c['unresolved'],'metrics':c['metrics']})
    counts=Counter(r['status'] for r in records)
    doc={'sample':323,'direction':d,'sum_range_half_open':[lo,hi],'only_sum':None,'canonical_input_sha256':sha256(raw).hexdigest(),
         'canonical_source_commit':source['canonical_source_commit'],'geometry_source_commit':'43632892ae860022331c6357198d9d4972ce89c4',
         'additional_bank_commit':'a59a3288ec8931a93ea0fbeabf2e2d16be932da9','canonical_positives_checked':len(positive),
         'geometry_outcomes':dict(counts),'rows':records,'certificates':proofs,'ambient_completion_proved':False}
    a.output.write_bytes(canonical(doc)+b'\n')
    print('Conditional geometric coverage',lo,hi,len(records),dict(counts),flush=True)

if __name__=='__main__':main()
