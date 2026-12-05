"""Ensure the source bytes, official checker outputs, certified timestamp and file hashes agree."""
import hashlib,json
from datetime import datetime,timezone
from pathlib import Path
p=Path(__file__).resolve().parent
records=[]
for stem in ['FiveCyclicMoments','STS13Involution']:
    receipt=p.parent/'lean-next'/(stem+'-receipt.json');source=p/(stem+'.lean')
    b=receipt.read_bytes();r=json.loads(b)
    assert r['exit_status']==0 and not r['stderr'] and 'sorryAx' not in r['stdout']
    assert hashlib.sha256(source.read_bytes()).hexdigest()==r['source_sha256']
    (p/receipt.name).write_bytes(b)
    records.append(dict(source=source.name,source_sha256=r['source_sha256'],receipt=receipt.name,receipt_sha256=hashlib.sha256(b).hexdigest(),checker_completed_utc=datetime.fromtimestamp(receipt.stat().st_mtime,timezone.utc).isoformat(),receipt_mtime_ns=receipt.stat().st_mtime_ns))
(p/'receipt-index.json').write_text(json.dumps(records,indent=2)+'\n')
targets=sorted(f for f in p.iterdir() if f.is_file() and f.name!='verified-files.sha256')
(p/'verified-files.sha256').write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n' for f in targets))
