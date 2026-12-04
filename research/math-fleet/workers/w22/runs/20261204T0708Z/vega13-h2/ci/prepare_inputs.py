"""Extract exactly the five SHA-256-checked sources, and nothing else."""
from pathlib import Path
import argparse,hashlib,json,tarfile
ap=argparse.ArgumentParser();ap.add_argument('evidence',type=Path);ap.add_argument('checker',type=Path);ap.add_argument('results',type=Path);ap.add_argument('part',choices=['parent','1','2','3','4']);x=ap.parse_args();m=json.loads(Path(__file__).with_name('official-input.json').read_bytes());sha=lambda raw:hashlib.sha256(raw).hexdigest()
a=x.evidence/m['source_archive'];assert sha(a.read_bytes())==m['source_archive_sha256'];assert len(m['files'])==5
with tarfile.open(a)as t:
 for rel,digest in m['files'].items():
  pp=Path(rel);assert pp.parent in (Path('proofs'),Path('reductions')) and pp.suffix=='.lean'
  b=t.extractfile(rel).read();assert sha(b)==digest;dest=x.checker/pp;dest.parent.mkdir(exist_ok=True);dest.write_bytes(b)
k=[n for n in m['files']if (n.startswith('reductions/')if x.part=='parent'else n.startswith('proofs/')and n.endswith('.H'+x.part+'.lean'))]
assert len(k)==1;x.results.mkdir(exist_ok=True);(x.results/'input.json').write_text(json.dumps(m,indent=2)+'\n');(x.results/'target.txt').write_text(k[0]+'\n');print(x.part,k[0],m['files'][k[0]])
