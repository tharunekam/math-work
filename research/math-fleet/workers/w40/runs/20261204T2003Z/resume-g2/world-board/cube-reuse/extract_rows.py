"""Expand the 8,779 rows from the actual packed Common.lean into DIMACS."""
from pathlib import Path
import re
from collections import Counter
import sys
s=Path(sys.argv[1]).read_text()
pages={int(i):list(map(lambda x:int(x,16),re.findall(r'0x[0-9a-f]+',r))) for i,r in re.findall(r'private def rowPage(\d+) : Array Nat := #\[([^\]]*)\]',s)}
rows=[]
for j in range(8779):
 ref=(pages[j//256][j//8%32]>>(68*(j%8)))%(1<<68);r=ref>>16
 row=[]
 for k in range((r.bit_length()-1)//12):
  lit=(r>>(12*k))%4096
  row.append((1+lit//2)*(1 if lit%2 else -1))
 rows.append(row)
print(Counter(map(len,rows)),[r for r in rows if len(r)==1])
Path(sys.argv[2]).write_text('p cnf 1040 '+str(len(rows))+'\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
