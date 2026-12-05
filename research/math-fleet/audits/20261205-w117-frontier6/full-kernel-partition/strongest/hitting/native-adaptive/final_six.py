"""Eliminate the final negative parent premise via an original signed opposite-branch refutation."""
from pathlib import Path
import gzip,hashlib,json,sys
from original_ap_replay import verifier
here=Path(__file__).resolve().parent;src=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())/'input/inputs/formula.cnf';old=json.loads((here/'more-flips/current.json').read_bytes());assert old['now']==[262,249,266,215,240,226,-198];loc=Path(sys.argv[1]);r=json.loads((loc/'remaining198.json').read_bytes());raw=gzip.decompress((loc/'remaining198.u16.gz').read_bytes());assert r['guard']==old['now'][:-1]+[198] and hashlib.sha256(raw).hexdigest()==r['raw_sha256']
checked=verifier(src.read_bytes())(raw,r['guard']);assert checked==r['replay']
rep=dict(pure_excluded_reds=sorted(old['now'][:-1]),certified_clause=sorted(-v for v in old['now'][:-1]),blue198_prerequisite=dict(commit='2c10cd2a508eca19db68e31eae8d1610030ed4a9',research='signed-seven/current.json',guard=old['now']),red198_prerequisite=dict(guard=r['guard'],raw_sha256=r['raw_sha256'],words=checked['nodes'],stats=checked),original_sha256=r['original_sha256'],proof='Case split on cell 198. Both signed children have original-source refutations.',whole_H4_proved=False)
(loc/'global-six.json').write_text(json.dumps(rep,indent=2)+'\n')
