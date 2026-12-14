from pathlib import Path
from collections import Counter
def read(name):
    rows=[tuple(map(int,line.split())) for line in Path(name).read_text().splitlines()]
    assert len(set(r for r,k in rows))==len(rows)
    return dict(rows)
a=read('global.tsv')
assert len(a)==542 and min(a.values())==113
old={}
for name,count in [('prior-classes.tsv',256),('already-adaptive.tsv',565),('two-coordinate-classes.tsv',512)]:
    b=read(name);assert len(b)==count and not set(b)&set(old);old.update(b)
assert len(old)==1333
assert all(old[r]==k for r,k in a.items() if r in old)
new={r:k for r,k in a.items() if r not in old}
assert len(new)+len(set(a)&set(old))==542
Path('new-classes.tsv').write_text(''.join(f'{r}\t{k}\n' for r,k in sorted(new.items())))
print('global_classes',len(a),'already_covered',len(a)-len(new),'new_classes',len(new))
print('global_hist',sorted(Counter(a.values()).items()))
print('new_hist',sorted(Counter(new.values()).items()))
M=200560490130;lo=2181018628898148;hi=2307211761580027
def lifts(rows):
    return sum((hi-(lo+(r-lo)%M))//M+1 for r in rows)
print('global_lifts',lifts(a),'new_lifts',lifts(new))
