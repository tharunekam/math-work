"""Stream Lean v4.33.1's official Linux archive into a bounded, kernel-only sysroot."""
import argparse
from pathlib import Path
import shutil, subprocess, tarfile, os, json, re, time

ROOT = Path(__file__).resolve().parent
LIMIT = 540 * 1024**2
def select(n):
    if n == 'bin/lean': return True
    if n.startswith('lib/lean/lib') and n.endswith('.so'):
        return n.startswith('lib/lean/libleanshared') or n.startswith('lib/lean/libInit_shared')
    if n.startswith('lib/') and n.count('/') == 1:
        return bool(re.match(r'^lib/lib(c\+\+|c\+\+abi|unwind|gcc_s|atomic|uv|gmp)\.so',n))
    return (n=='lib/lean/Init.olean' or n.startswith('lib/lean/Init/')) and n.endswith('.olean')

p=argparse.ArgumentParser();p.add_argument('--extra',type=Path);p.add_argument('--core',type=Path);a=p.parse_args()
specific=set(a.extra.read_text().splitlines()) if a.extra else set()
if a.core:
    assert not a.extra
    listed=json.loads(a.core.read_text())['modules']
    assert all(re.fullmatch(r'Init(?:\.[A-Za-z_0-9]+)*',m) for m in listed)
    facets={f'lib/lean/{m.replace(chr(46),chr(47))}{ext}' for m in listed for ext in ('.olean','.olean.server','.olean.private','.ir')}
    specific=facets
def request(n):
    if a.core:return n in specific or (select(n) and not n.endswith('.olean'))
    return n in specific if specific else select(n)
dest=ROOT/'runtime';dest.mkdir(exist_ok=True)
total=sum(p.stat().st_size for p in dest.rglob('*') if p.is_file() and not p.is_symlink())
url='https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst'
data=subprocess.Popen(['curl','--fail','--location','--silent','--show-error','--retry','2',url],stdout=subprocess.PIPE)
unzip=subprocess.Popen(['zstd','-q','-d','-c'],stdin=data.stdout,stdout=subprocess.PIPE)
data.stdout.close()
inventory=[];copied=[]
with tarfile.open(fileobj=unzip.stdout, mode='r|') as tar:
    for entry in tar:
        seg=entry.name.split('/',1)
        if len(seg)!=2:continue
        assert seg[0]=='lean-4.33.1-linux'
        n=seg[1];inventory.append([n,entry.size,entry.linkname])
        if ('..' in Path(n).parts or not request(n)):continue
        out=dest/n
        if out.exists() or out.is_symlink():continue
        out.parent.mkdir(parents=True,exist_ok=True)
        if entry.issym():
            assert not Path(entry.linkname).is_absolute() and '..' not in Path(entry.linkname).parts
            out.symlink_to(entry.linkname);continue
        if not entry.isfile():continue
        if total+entry.size>LIMIT:raise RuntimeError(f'refuse to exceed native storage cap for {n}')
        with out.open('wb') as f:shutil.copyfileobj(tar.extractfile(entry),f)
        out.chmod(entry.mode & 0o755)
        total+=entry.size;copied.append(n)
        if len(copied)%125==0 or n.endswith('.so') or n=='bin/lean':print('extract',n,total,flush=True)
assert unzip.wait()==0 and data.wait()==0
(ROOT/'inventory.json').write_text(json.dumps(inventory,separators=(',',':'))+'\n')
print('finished',len(inventory),len(copied),total,flush=True)
