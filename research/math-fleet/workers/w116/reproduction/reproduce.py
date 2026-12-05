"""Regenerate the five W116 submission sources and compare their SHA-256s."""
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
import argparse,hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent
def get(sha,path):
 url=f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{sha}/{path}'
 with urlopen(url,timeout=45) as stream:return stream.read()
def immutable_blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+bytes([0])+data).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('work',type=Path);p.add_argument('--template',type=Path);p.add_argument('--parent',type=Path);a=p.parse_args()
 a.work.mkdir(parents=True,exist_ok=True);a.work=a.work.resolve()
 sys.path.insert(0,str(base));from generate_proof import TEMPLATE_SHA,TEMPLATE_FILE,TEMPLATE_COMMIT
 c=json.loads((base/'w116.json').read_text());template=base/'vendor'/Path(TEMPLATE_FILE).name;template.parent.mkdir(exist_ok=True)
 if not template.exists():
    buf=a.template.read_bytes() if a.template else get(TEMPLATE_COMMIT,TEMPLATE_FILE)
    assert immutable_blob(buf)==TEMPLATE_SHA;template.write_bytes(buf)
 assert immutable_blob(template.read_bytes())==TEMPLATE_SHA
 parent_path='reductions/'+c['problem'].rsplit('.',1)[0]+'.lean'
 parent=a.parent.read_bytes() if a.parent else get('79b77c7d2e9712f64412e890c98c5c47c0f29502',parent_path)
 h=json.loads((base/'sources.json').read_text());assert hashlib.sha256(parent).hexdigest()==h['parent_sha256']
 path=a.work/'parent.lean';path.write_bytes(parent)
 def run(script,*args):
    subprocess.run([sys.executable,str(base/script),*map(str,args)],check=True)
 run('finite_case.py','--case',base/'w116.json',a.work/'full')
 run('four_cases.py',a.work/'full',a.work/'cases',a.work/'packet')
 run('build_reduction.py',path,a.work/'packet'/'reductions')
 m=json.loads((base/'manifest.json').read_text());actual=sorted(str(f.relative_to(a.work/'packet')) for f in (a.work/'packet').rglob('*.lean'))
 assert actual==sorted(m)
 for f in actual:
    b=(a.work/'packet'/f).read_bytes();assert len(b)==m[f]['bytes'] and hashlib.sha256(b).hexdigest()==m[f]['sha256'],f
 print('All five submitted source files reproduced byte-for-byte.')
if __name__=='__main__':main()
