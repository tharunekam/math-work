from pathlib import Path
import sys
lo,hi,M=1808757749704855,1999999999999999,7420738134810
for a in sys.argv[1:]:
    rows=[tuple(map(int,x.split())) for x in Path('chunk.'+a).read_text().splitlines()]
    f=Path('stream.'+a).open('rb'); done=0; offset=0; targets=0
    for r,k in rows:
        first=lo+(r-lo)%M; ns=range(first,hi+1,M)
        valid=True
        for n in ns:
            b=f.readline()
            if not b.endswith(b'\n') or len(b.split(b'\t'))!=5 or int(b.split(b'\t',1)[0])!=n:
                valid=False; break
        if not valid: break
        offset=f.tell(); done+=1; targets+=len(ns)
    f.close()
    with Path('stream.'+a).open('r+b') as g:g.truncate(offset)
    Path('resume.'+a).write_text(''.join(f'{r}\t{k}\n' for r,k in rows[done:]))
    print(a,done,targets,len(rows)-done)
