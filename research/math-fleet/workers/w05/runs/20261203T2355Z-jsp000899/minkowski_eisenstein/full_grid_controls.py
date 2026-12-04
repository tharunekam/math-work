"""Check the graph solver on abstract 16-vertices-in-36-label test inputs.
The positive model has seven colors (cyclic step lengths 1 and 2 merged).
These are synthetic color constraints, not Euclidean coordinates.
"""
import argparse
from itertools import combinations
import subprocess


def source(collinear):
    # Label 0 is the anchor and 16..35 are additional copies of it.
    rep=[*range(16),*([0]*20)]
    def color(p,q):
        k=(p-q)%16;d=min(k,16-k)
        if d<=1:return d
        return d-1
    forms=[(i,0,0,0) for i in range(8)]
    lines=['8 1',*(' '.join(map(str,r)) for r in forms),f'{int(not collinear)} 0 0 0',
        ' '.join(str(color(rep[p],rep[q])) for p,q in combinations(range(36),2)),
        ' '.join('0' for _ in combinations(range(36),3)),'1 1 0 0 0']
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');args=p.parse_args()
    for flag in (False,True):
        proc=subprocess.run([args.binary],input=source(flag),capture_output=True,text=True,check=True)
        assert ('CANDIDATE' in proc.stdout)==(not flag)
        print(('all_triples_forbidden' if flag else 'seven_color_positive'),proc.stdout.strip().replace('\n',' | '))
