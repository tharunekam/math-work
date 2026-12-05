"""Preserve direct field witnesses with payload and Git object hashes."""
import gzip,hashlib,json,shutil,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve();out=root/'evidence';out.mkdir(exist_ok=True);rows={}
def record(path):
    return dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),git_blob=subprocess.check_output(['git','hash-object',str(path)],text=True).strip())
for name in ('slice30','gold4','gold14','inverse0','inverse1'):
    raw=(root/(name+'.csv')).read_bytes();path=out/(name+'.csv.gz')
    with path.open('wb') as target:
        with gzip.GzipFile(filename='',mode='wb',compresslevel=6,fileobj=target,mtime=0) as compressed:
            compressed.write(raw)
    assert gzip.decompress(path.read_bytes())==raw
    rows[path.name]=dict(raw_sha256=hashlib.sha256(raw).hexdigest(),**record(path))
for name in ('base6.csv','base10.csv','base12.csv','base15.csv','residual30.tsv','final30.csv'):
    shutil.copyfile(root/name,out/name); rows[name]=record(out/name)
report={'degree30':17,'degree60':3,'projected_orbits':396000,'eliminated_orbits':395997,'direct_six_input_rows':198000,'files':rows}
(out/'RESULT.json').write_text(json.dumps(report,indent=2)+'\n')
print((out/'RESULT.json').read_text())
