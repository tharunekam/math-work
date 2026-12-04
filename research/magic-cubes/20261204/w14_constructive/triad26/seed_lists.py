"""Create small downloadable native lists before the local restrictions, and compressed height-160 lists."""
from pathlib import Path
from hashlib import sha256
from subprocess import run
from gzip import GzipFile
h=Path(__file__).resolve().parent;gp=h.parent.parent/'elliptic/runtime/usr/bin/gp'
for r in (9,10):
 txt=(h/f'points{r}_160.gp').read_text().replace('H=160;','H=60;').replace('if(r==9 && (valuation(t-1,3)<3),next);if(r==10 && (valuation(t-1,41)<1),next);','')
 f=h/f'seeds{r}_60.gp';f.write_text(txt)
 z=run([str(gp),'-fq','-s','128000000',str(f)],capture_output=True,check=True);assert not z.stderr
 path=h/f'positive{r}_60.points.gz'
 with path.open('wb') as fp,GzipFile(filename='',fileobj=fp,mode='wb',mtime=0) as dest:dest.write(z.stdout)
 print(path.name,z.stdout.splitlines()[-1].decode(),sha256(z.stdout).hexdigest())
 larger=Path(f'/dev/shm/w14triad{r}_160.points').read_bytes();path=h/f'eligible{r}_160.points.gz'
 with path.open('wb') as fp,GzipFile(filename='',fileobj=fp,mode='wb',mtime=0) as dest:dest.write(larger)
 print(path.name,larger.splitlines()[-1].decode(),sha256(larger).hexdigest())
for r,C in ((7,700),(9,320),(10,320)):
 path=Path(f'/dev/shm/w14triadc{r}_{C}.points');t=sha256()
 with path.open('rb') as f:
  for chunk in iter(lambda:f.read(1048576),b''):t.update(chunk)
 print(path.name,t.hexdigest())
