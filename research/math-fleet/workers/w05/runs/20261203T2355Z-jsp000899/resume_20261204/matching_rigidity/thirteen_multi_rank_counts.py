"""Summarize all disconnected forest output records without storing per-word ranks."""
import sys
from collections import Counter
counts=Counter();zero=[]
shape=None;num=0;nshapes=0
def finish():
    if shape is not None and not num:zero.append(shape)
for line in sys.stdin:
    a,b,c,d=line.split()
    if a=='shape':
        finish();shape=(b,int(d));components=int(d).bit_count();num=0;nshapes+=1
    else:
        assert a=='word' and len(b)==13 and len(d)==156
        num+=1;counts[components,len(set(b))-1]+=1
finish()
print('hull patterns',nshapes,'survivor words',sum(counts.values()))
print('zero-word patterns (J, deletion bitmask)',zero)
print('totals by (components, observed angle values)',dict(sorted(counts.items())))
assert nshapes==251 and len(zero)==7 and sum(counts.values())==3724
