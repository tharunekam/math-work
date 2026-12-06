import gzip,os,subprocess,sys
from pathlib import Path
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,cwd=R,check=True,capture_output=True,**kw)
run([sys.executable,'make-witness.py'])
run([os.environ.get('CC','cc'),'-O3','-std=c11','arc-witness.c','-o','arc-witness'])
for edge,n,k,log in [(273,15,77,'273-77.log'),(273,15,76,'273-76.log'),(219,14,66,'219-66w.log')]:
    data=gzip.decompress((R/f'ordinary{edge}.txt.gz').read_bytes())
    (R/f'ordinary{edge}.txt').write_bytes(data)
    proc=run([str(R/'arc-witness'),str(n),str(k)],input=data)
    assert proc.stderr==(R/log).read_bytes()
    if k==77: assert proc.stdout==b'';continue
    rows=gzip.decompress((R/f'{edge}-{k}.rows.tsv.gz').read_bytes())
    assert proc.stdout==rows
    (R/f'{edge}-{k}.rows.tsv').write_bytes(rows)
    audit=run(['node','audit-direction-witnesses.cjs',str(n),str(k),f'ordinary{edge}.txt',f'{edge}-{k}.rows.tsv','selected.txt'])
    print(audit.stdout.decode().strip());print(proc.stderr.decode().strip())
