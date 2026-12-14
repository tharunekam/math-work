import sys
from pathlib import Path
lo,hi=1808757749704855,1999999999999999;M=7420738134810
classes=[tuple(map(int,l.split())) for l in open('tail116.tsv')]
for mode in ('primary','audit'):
    src=Path('census-'+mode+'-tail116.tsv'); dst=Path(mode+'-prefix.tsv'); i=0;total=0
    with src.open('rb') as f,dst.open('wb') as o:
        for r,k in classes:
            first=lo+(r-lo)%M
            expected=list(range(first,hi+1,M))
            rows=[]
            for n in expected:
                line=f.readline()
                if not line.endswith(b'\n'):break
                fields=line.rstrip(b'\n').split(b'\t')
                assert len(fields)==5 and int(fields[0])==n
                rows.append(line)
            if len(rows)!=len(expected):break
            o.writelines(rows);i+=1;total+=len(rows)
    print(mode,'complete classes',i,'targets',total,'remaining',len(classes)-i)
    remaining=classes[i:]
    for j in range(0,len(remaining),1600):
        p=Path(f'{mode}-resume-{j//1600:02d}.tsv')
        p.write_text(''.join(f'{r}\t{k}\n' for r,k in remaining[j:j+1600]))
