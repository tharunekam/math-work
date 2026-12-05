"""Validate both archives and check the elementary conclusions from their sources."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,subprocess,sys,tarfile
D=Path(__file__).resolve().parent
def sha(bs): return hashlib.sha256(bs).hexdigest()
with TemporaryDirectory() as td:
 tmp=Path(td).resolve()
 for a in json.loads((D/'archives.json').read_text()):
  arc=D/'archives'/a['name']; assert sha(arc.read_bytes())==a['sha256']
  rows=json.loads((D/'archives'/a['manifest']).read_text()); want={v['path']:v for v in rows}
  with tarfile.open(arc) as tf:
   assert [v.name for v in tf]==sorted(want)
   for it in tf.getmembers():
    out=tmp/it.name; assert out.resolve().is_relative_to(tmp) and it.isfile()
    buf=tf.extractfile(it).read(); assert len(buf)==want[it.name]['bytes'] and sha(buf)==want[it.name]['sha256']
    if out.exists():assert buf==out.read_bytes()
    else:out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(buf)
 def run(path,file,result):
  d=tmp/path
  z=subprocess.run([sys.executable,file],cwd=d,capture_output=True,check=True)
  assert not z.stderr and z.stdout==(d/result).read_bytes(),file
  return json.loads(z.stdout)
 hits=run('root/shifted-rows','overlaps.py','overlaps.json')
 five=run('root/binomial-seven-ratios','combine.py','combine.json')
 ends=run('root/binomial-seven-ratios','last_two_farey.py','last_two_farey.json')
 ranks=run('c/length7-global','rank_lower.py','rank_lower.json')
 assert len(ranks['rows'])==22 and ranks['universal_residue_determinant']==-576
 print('Five-term LCM equalities (earlier start, later start, common LCM):',five['five_term_equal_lcm_first_terms_and_value'])
 print('Unrestricted binomial index pairs at 4/3 and 3:',[row['binomial_index_pairs'] for row in ends])
 print('All overlap lengths through 60:',hits['overlap_count'],'pairs. Disjoint starting displacements through 60:',len(hits['disjoint']))
 print('Seven-term rank certificates:',len(ranks['rows']))
 print('Both archive manifests and every member hash verified.')
