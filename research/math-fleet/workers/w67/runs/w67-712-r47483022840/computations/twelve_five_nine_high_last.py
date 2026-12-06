# Specialize the already executed nine-high certificate generator to the last case.
import sys
from pathlib import Path
src=Path(__file__).with_name('w67_low_cert.py').read_text()
assert len(sys.argv)==2 and sys.argv[1] in ('0','1','2','3')
pairs=[(0,1),(0,2),(0,6),(6,7)]
extra=pairs[int(sys.argv[1])]
sys.argv[1]='1-7-3-4'
# The previous eight cases for z=1,c=7 exclude all smaller/nonmatching minimal links.
# Order the other lows so their link sizes are 3 and 4, respectively.
# Fix the single high pair of excess one up to the automorphisms of the matching at low 9.
needle='    # Rounded deletion for every induced subset of the fixed link graph.'
insert='''    for l,k in ((10,3),(11,4)):
     eq([int(l in t and sum(v<9 for v in t)==2) for t in T],k)
    for u,v,k in ((9,10,3),(9,11,2),(10,11,2)):
     eq([int(u in t and v in t and sum(w<9 for w in t)==1) for t in T],k)
    for v in H:
     add([int(v in t and 10 in t and sum(w<9 for w in t)==2) for t in T],1)
    for p in P:
     eq([int(set(p)<=t) for t in TS],2+int(p==extra))
'''
assert src.count(needle)==1
src=src.replace(needle,insert+needle)
src=src.replace("sys.argv[1] if len(sys.argv)>1 else 'all'", "sys.argv[1]+'-'+str(extra[0])+str(extra[1])")
exec(compile(src,'specialized nine-high generator','exec'))
