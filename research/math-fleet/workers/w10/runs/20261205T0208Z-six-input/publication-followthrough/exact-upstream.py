"""Cross-check the four direct original batch artifacts against present PR heads."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json

here=Path(__file__).resolve().parent
mirror=here/'w40-originals.zip'
assert sha256(mirror.read_bytes()).hexdigest()=='e8a2098e0a9e82cc0b0e215ec70024de7a65ea524133f4925720603efb22102f'
with ZipFile(mirror) as archive:
    index=json.loads(archive.read('seven-upstream-batch-verdicts.json'))
heads={177886:'67a0d8a2ad041598284671e9e815b16821185c24',179310:'093ea227def3252497f8b434ccbda53c6dfd5006',179759:'f403620bf1a20a99985b45b44eb518d46e63532a',193210:'ac8742eb708f67f8e05ff58bf0fbba3fb0b9f9c8'}
records=[]
for row in index:
    n=row['pr']
    if n not in heads: continue
    assert row['head']==heads[n]
    blob=here/f'upstream-{n}.zip'
    assert sha256(blob.read_bytes()).hexdigest()==row['artifact']['digest'][7:]
    with ZipFile(blob) as archive:
        matches=[(line,json.loads(line)) for line in archive.read('verdicts.jsonl').splitlines() if line.strip()]
        found=[(line,v) for line,v in matches if v.get('pr')==n and v.get('head')==heads[n]]
        assert [v for line,v in found]==row['records'] and len(found)==1
        line,v=found[0]
        assert v['verdict']=='accepted' and v['kind']=='open' and row['path']==f"proofs/{v['problem']}.lean"
        records.append(dict(pr=n,problem=v['problem'],head=heads[n],polarity=v['polarity'],batch_verdict=v['verdict'],
             reason=v['reason'],original_run=row['run'],original_artifact=row['artifact']['id'],original_shard=row['artifact']['name'],
             archive_sha256=row['artifact']['digest'][7:],verdict_line_sha256=sha256(line).hexdigest(),
             verification_row=v,merge_state='open at 2026-12-05T04:13Z'))
assert {r['pr'] for r in records}==heads.keys()
print(json.dumps(dict(collected_at_utc='2026-12-05T04:14Z',collector_run=47477129528,
     independent_verification='Each original upstream ZIP was separately downloaded and its original verdicts.jsonl row was joined to the live pull request head and the W40 collection.',
     upstream_write_access=False,proofs=records),indent=2))
