"""Merge marked rational generators after primitive normalization."""
from collections import defaultdict
from math import gcd,prod
from pathlib import Path
import json,sys
sources=json.loads(Path(sys.argv[1]).read_text());groups=defaultdict(dict)
for row in sources:
    abc=tuple(map(int,row['id'].split('-')[1:]));g=gcd(*abc);D=prod(abc)
    primitive=tuple(a//g for a in abc)
    for X,Y in row['points']:
        x,r=divmod(X*g,D);y,s=divmod(Y,D)
        assert r==s==0 and prod(1+a*x for a in primitive)==y*y
        groups[primitive][x]=abs(y)
for abc,marks in sorted(groups.items()):
    print(*abc,len(marks),*(a for xy in sorted(marks.items()) for a in xy))
