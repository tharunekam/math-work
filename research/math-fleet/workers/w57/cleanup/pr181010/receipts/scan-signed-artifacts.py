"""Audit the public receipt hash chain for the Alspach candidate and earlier paper trail."""
import concurrent.futures
from datetime import datetime,timezone
import hashlib
import json
from pathlib import Path
import subprocess

END=56999
ANCHOR='682f8d19eafa01426c142a7afb2b42fe82d3bf27ca64257fc3b88e94fbd6f3da'
TARGET='proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H4.R1.H2.R1.H2.lean'
CANDIDATES={'1a4dc42bc36a0a5afba3e9ab7e2fb2c828a037e0','43668a3693c463924d93f0df3be8e23235c69140','d6b8281555b343f11230069207c79890082fc31055cad17f563619415df4f525','9cc35bd622111ab9fac92f105e80b1578bfae9f24dba9954b9af9f3ec3d73922'}
base=Path(__file__).resolve().parent; output=base/'ledger-pages';output.mkdir(exist_ok=True)
def page(start):
    packed=output/(str(start)+'.json')
    if packed.exists():
        record=json.loads(packed.read_bytes())
        if record['count']==min(1000,END-start):return record
    url='https://www.lefttosolve.com/api/receipts?after='+str(start)+'&limit=1000'
    raw=subprocess.check_output(['curl','-fsSL','--compressed','--retry','2','--max-time','35','--max-filesize','1500000',url]); j=json.loads(raw)
    rows=[v for v in j['receipts'] if int(v['seq'])<=END]
    assert [v['seq'] for v in rows]==list(range(start+1,min(start+1000,END)+1))
    hits=[]; targets=[]
    previous=rows[0]['line'].split()[-1];before=previous
    for row in rows:
        fields=row['line'].split(' ')
        assert len(fields)==10 and fields[0]=='r1' and int(fields[1])==row['seq']
        assert fields[-1]==previous
        previous=hashlib.sha256(row['line'].encode()).hexdigest();assert previous==row['entryHash']
        if fields[5] in CANDIDATES or fields[6] in CANDIDATES:hits.append(row)
        if fields[4]==TARGET:targets.append(row)
    item={'after':start,'count':len(rows),'prev':before,'last':previous,'matching_blobs':hits,'path_receipts':targets}
    tmp=packed.with_suffix('.tmp');tmp.write_text(json.dumps(item,indent=2)+'\n');tmp.replace(packed)
    return item
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    parts=list(pool.map(page,range(0,END,1000)))
prev=parts[0]['prev']
assert prev=='0'*64
for part in parts:assert part['prev']==prev;prev=part['last']
assert prev==ANCHOR
result={'observed_utc':datetime.now(timezone.utc).isoformat(),'source':'https://www.lefttosolve.com/api/receipts','verified_through_seq':END,'verified_head':ANCHOR,'pages':len(parts),'path':TARGET,'candidate_digests_checked':sorted(CANDIDATES),'matching_digests':[r for p in parts for r in p['matching_blobs']],'path_receipts':[r for p in parts for r in p['path_receipts']]}
(base/'signed-artifact-census.json').write_text(json.dumps(result,indent=2)+'\n');print('complete',END,'candidate matches',len(result['matching_digests']),'path receipts',len(result['path_receipts']),flush=True)
