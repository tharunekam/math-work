"""Test whether either of the two joined-chain conclusions suffices on its own."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import combinations
import json
import subprocess
import tempfile

from finite_case import generate, variable


def monochromatic(sign, pts, color):
    return all(sign(t)==color for t in combinations(pts,3))


def joined(sign, low_size, high_size):
    examples=[]
    for lo, hi in combinations(range(16),2):
        small=range(lo+1,hi)
        def chains(size,color):
            for mid in combinations(small,size-2):
                pts=(lo,)+mid+(hi,)
                if all(sign(pts[i:i+3])==color for i in range(len(pts)-2)):
                    yield pts
        low=list(chains(low_size,False))
        high=list(chains(high_size,True))
        examples.extend((u,v) for u in low for v in high)
    return examples


def model_report(model):
    def sign(t):
        return variable(t) in model
    triples=list(combinations(range(16),3))
    bits=sum(1<<(variable(t)-1) for t in triples if sign(t))
    quartets=0
    for t in combinations(range(16),4):
        signs=list(map(sign,combinations(t,3)))
        assert sum(x!=y for x,y in zip(signs,signs[1:]))<=1
        quartets+=1
    for t,v in [((6,7,8),True),((6,7,9),True),((6,8,9),False),((7,8,9),False),((4,5,6),False),((9,10,11),False),((5,6,8),False)]:
        assert sign(t)==v
    def mono_count(sz,v):
        return sum(monochromatic(sign,t,v) for t in combinations(range(16),sz))
    mono=[mono_count(5,True),mono_count(5,False),mono_count(6,False)]
    assert mono[0]==0 and mono[1]>0 and mono[2]==0
    j44=joined(sign,4,4);j53=joined(sign,5,3)
    return dict(triple_bits_hex=format(bits,'0140x'),packet_quartets=quartets,
                mono_true5_false5_false6=mono,joined44=len(j44),joined53=len(j53),
                example44=j44[:1],example53=j53[:1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable on PATH or an explicit path')
    binary = parser.parse_args().cadical
    result={}
    with tempfile.TemporaryDirectory() as td:
        for forbid in ['join44','join53']:
            clauses=[l for k,t,l in generate() if not k.startswith('join') or k==forbid]
            path=Path(td)/'test.cnf'
            with path.open('w') as f:
                print('p cnf',560,len(clauses),file=f)
                for l in clauses: print(*l,0,file=f)
            found=subprocess.run([str(binary),'-q',str(path)],text=True,capture_output=True)
            if found.returncode==20:
                result[forbid]={'verdict':'UNSAT'}
                continue
            assert found.returncode==10,found.stderr
            assignment={int(x) for row in found.stdout.splitlines() if row.startswith('v ') for x in row.split()[1:] if x!='0'}
            assert {abs(x) for x in assignment}==set(range(1,561))
            result[forbid]=model_report(assignment)
            assert result[forbid]['joined'+forbid[4:]]==0
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
