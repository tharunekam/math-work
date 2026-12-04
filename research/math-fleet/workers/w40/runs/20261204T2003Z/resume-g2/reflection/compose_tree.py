"""Compose the original and all 150 certified inner decisions into a single geometric refutation tree."""
import argparse
from pathlib import Path
import json
p=argparse.ArgumentParser(description=__doc__)
for arg in ('tree','inner','output'):p.add_argument(arg,type=Path)
a=p.parse_args();forest=json.loads(a.tree.read_bytes());nodes=forest['nodes']
def visit(k):
    node=nodes[k]
    if node['status']=='solved':
        return list(map(int,(a.inner/k/'stage6.tree').read_text().split()))
    v=node['split_variable'];yes,no=sorted(node['children'],key=lambda u:-nodes[u]['units'][-1])
    return [v,*visit(yes),*visit(no)]
a1,b1,a2,b2=map(visit,forest['roots'])
a.output.write_text(' '.join(map(str,[557,541,*a1,*b1,457,*a2,*b2]))+'\n')
