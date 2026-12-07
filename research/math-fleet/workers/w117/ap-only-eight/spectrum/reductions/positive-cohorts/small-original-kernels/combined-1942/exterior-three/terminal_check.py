from pathlib import Path
import sys,json,hashlib
p=Path(sys.argv[1]);src=(p/'original.cnf').read_text().splitlines();target=[-175,-252,-134,-230,-223,-229,-232,-240,-192,-200,-165,-172,-276,-261]; h=49335; units=[-x for x in target];n=len(units)
(p/'all-global-check.cnf').write_text('p cnf 278 '+str(21602+n)+'\n'+'\n'.join(src[1:])+'\n'+''.join(str(x)+' 0\n' for x in units))
with (p/'all-global.lrat').open() as fi,(p/'all-global-check.lrat').open('w') as output:
 for line in fi:
  w=list(map(int,line.split()));k=w.index(0);id=w[0]+n;hs=[j if j<=21602 else j+n for j in w[k+1:-1]];output.write(' '.join(map(str,[id]+w[1:k]+[0]+hs+[0]))+'\n')
 output.write(' '.join(map(str,[id+1,0]+list(range(21603,21603+n))+[h+n,0]))+'\n')
