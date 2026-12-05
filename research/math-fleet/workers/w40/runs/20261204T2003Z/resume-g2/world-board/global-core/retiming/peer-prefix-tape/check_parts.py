"""Independently kernel-check the peer decoder against every previously recorded row rank."""
import argparse,concurrent.futures,hashlib,json,os,re,subprocess,sys,tarfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('result',type=Path);p.add_argument('checker',type=Path);p.add_argument('lean',type=Path);a=p.parse_args()
a.out.mkdir(exist_ok=True,parents=True)
source=a.source.read_text()
stages=re.findall(r'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 10000000 in\ntheorem stage[0-9]+[^\n]+',source)
assert len(stages)==220 and all(f'theorem stage{i} :' in b for i,b in enumerate(stages))
def compile_part(i):
    name=f'PrefixPart{i:02}';f=a.out/(name+'.lean');txt='import Rice\nnamespace W40PeerTapeChecked\n'+'\n'.join(stages[10*i:10*i+10])+'\nend W40PeerTapeChecked\n#print axioms W40PeerTapeChecked.stage'+str(10*i+9)+'\n';f.write_text(txt)
    result=subprocess.run([sys.executable,str(a.checker),str(a.lean),str(a.out/'obj'),str(f)],capture_output=True,text=True)
    if result.returncode:raise RuntimeError((name,result.stdout[-700:],result.stderr[-700:]))
    return json.loads(f.with_suffix('.json').read_bytes())
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex: receipts=list(ex.map(compile_part,range(22)))
archive=a.result/'full-kernel-checks.tar.xz'
with tarfile.open(archive,'w:xz') as tar:
    for f in sorted(a.out.glob('PrefixPart*')):tar.add(f,arcname=f.name)
out=dict(source_peer='6abfebefe5d3a9f05fc7840d9b07c721edc1bce6',stages=220,visits=52664,modules=len(receipts),kernel_seconds=round(sum(r['elapsed_seconds'] for r in receipts),3),archive_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),all_exit_zero=all(r['exit']==0 for r in receipts),scope='Every peer-decoded stage equals its concrete ordered list of geometric row ranks.')
(a.result/'full-kernel-checks.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
