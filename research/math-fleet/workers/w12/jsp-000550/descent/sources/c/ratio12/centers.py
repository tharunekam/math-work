import sys
from pathlib import Path
h=int(sys.argv[1]); m=1<<h; disks=set()
for t in range(2,m,4):
    A=t**5-12; B=-5*(t**3-12); C=4*(t-12)
    for k in range(1,m,2):
        if ((A*k*k+B)*k*k+C)%m==0:
            disks.add((t,(2*A*k*k+B)%m))
print('cellsD='+str([list(x) for x in sorted(disks)])+';')
