"""Stream exact ordered pairs on integer cube gap curves to geometric_chain."""
from pathlib import Path
import sys
root = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'algebra'))
from rectangle_collisions import libraries, upper

files = [
    root/'elliptic/gen2000.txt',
    root/'structure/groups10000-two.tsv',
    root/'structure/groups10000-three.tsv',
    root/'structure/groups400-one.tsv',
    root/'structure/elkies4.tsv',
]
groups = libraries(files, [])
for d,roots in sorted(groups.items()):
    if len(roots) < 2:
        continue
    print(d,len(roots))
    for x in sorted(roots):
        y = upper(d,x)
        assert y.denominator==x.denominator
        print(x.numerator,y.numerator,x.denominator)
