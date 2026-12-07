"""Turn completed mark tests into a compact, append-only checkable range artifact."""
import base64,json,hashlib,sys,zlib,collections
from pathlib import Path
p=Path(sys.argv[1]).resolve();dirs=p/'global-long';names=[int(v) for v in sys.argv[2:]]
assert len(names)==len(set(names))
records=[];signed=[];hist=collections.Counter()
for m in sorted(names):
    stem=f'mark-{m:02}';j=json.loads((dirs/(stem+'.verified.json')).read_bytes());raw=(dirs/(stem+'.tsv')).read_bytes()
    ks=[int(l.split()[0]) for l in raw.splitlines()];assert len(ks)==j['requested'];coverage=json.loads((dirs/'all-hole-roots.json').read_bytes())
    assert ks==coverage[str(m)] and hashlib.sha256((dirs/(stem+'.txt')).read_bytes()).hexdigest()==j['requested_sha256']
    records.append(dict(mark=m,roots=len(ks),requested_keys_sha256=j['requested_sha256'],outcomes=j['statistics'],operations=j['operations'],signed_keys=j['signed_keys'],all_outcomes_tsv_sha256=hashlib.sha256(raw).hexdigest(),all_outcomes_tsv_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),proof_sha256=j['proof_sha256'],proof_zlib_base64=j['proof_zlib_base64']))
    signed.extend(j['signed_keys']);hist.update(j['statistics'])
assert len(set(signed))==len(signed)
receipt=dict(condition='Native 7#1352; no other native table selected',input_signed_sha256='88cd77d42fa5a48d400867629fc9781ce8e092683c6f79ebb713523e934f0e74',marks=records,root_cases=sum(r['roots'] for r in records),outcomes=dict(hist),additional_long_exclusions=sorted(signed))
print(json.dumps(receipt,separators=(',',':')))
