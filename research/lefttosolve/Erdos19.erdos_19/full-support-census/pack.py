from pathlib import Path
import gzip, itertools, json, hashlib, sys, io, decimal
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
menu=[list(map(int,v.split())) for v in (Path(__file__).parent/'menu.txt').read_text().splitlines()]
out=Path(sys.argv[2]) if len(sys.argv)>2 else base/'all-colorings.tsv.gz'
n=0
with out.open('wb') as raw, gzip.GzipFile(fileobj=raw,mode='wb',filename='',compresslevel=9,mtime=0) as g:
 for rank in range(6,12):
  with (base/f'full-hard-{rank}.csv').open() as geom, gzip.open(base/f'nauty-cyclic-{rank}.txt.gz','rt') as cert:
   for idx,(line,row) in enumerate(itertools.zip_longest(geom,cert)):
    assert line is not None and row is not None
    vals=list(map(int,row.split())); assert vals[0]==idx and vals[2:15]==menu[vals[1]-1] and len(vals[15:])==rank
    g.write(f"{line.strip()}\t{vals[1]}\t{','.join(map(str,vals[15:]))}\n".encode('ascii'));n+=1
print(n,hashlib.sha256(out.read_bytes()).hexdigest(),out.stat().st_size)
