"""Extract exactly the five SHA-256-checked sources, and nothing else."""
from pathlib import Path
import argparse,hashlib,json,tarfile
ap=argparse.ArgumentParser();ap.add_argument('evidence',type=Path);ap.add_argument('checker',type=Path);ap.add_argument('results',type=Path);ap.add_argument('part',choices=['direct']);x=ap.parse_args();m=json.loads(Path(__file__).with_name('official-input.json').read_bytes());sha=lambda raw:hashlib.sha256(raw).hexdigest()
a=x.evidence/m['source_archive'];assert sha(a.read_bytes())==m['source_archive_sha256'];assert len(m['files'])==1
with tarfile.open(a)as t:
 for rel,digest in m['files'].items():
  pp=Path(rel);assert pp.parent in (Path('proofs'),Path('reductions')) and pp.suffix=='.lean'
  b=t.extractfile(rel).read();assert sha(b)==digest;dest=x.checker/pp;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
k=[m['target']];assert k[0] in m['files'] and k[0].startswith('proofs/')
assert len(k)==1;x.results.mkdir(exist_ok=True);(x.results/'input.json').write_text(json.dumps(m,indent=2)+'\n');(x.results/'target.txt').write_text(k[0]+'\n');print(x.part,k[0],m['files'][k[0]])
